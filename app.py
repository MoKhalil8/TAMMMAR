# -*- coding: utf-8 -*-
"""
فاحص روابط سداد تمارا — نسخة ويب (Streamlit Community Cloud)
=============================================================
نفس منطق نوتبوك Tamara_Fast_Checker_v3 (API أولًا)، لكن من غير متصفح:
الملف بيتقرأ في المتصفح، الفحص بيحصل من سيرفر التطبيق، والنتيجة ملف إكسل.

القواعد الأساسية:
- "مدفوع" أو "غير مدفوع" بس لما تمارا تأكد.
- أي خطأ أو رد غامض = ⚠️ يحتاج مراجعة، ومش بيتحسب "غير مدفوع" أبدًا.
- التوازي بيبدأ من 30 وينزل لوحده (30 → 20 → 10 → 5) لو ظهر 403/429،
  ويرجع يطلع تاني بعد فترة نظيفة.
"""

import asyncio
import hashlib
import io
import json
import os
import re
import ssl
import time
from dataclasses import dataclass
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime
from typing import Callable, Optional
from urllib.parse import parse_qs, quote, urlparse

import httpx
import pandas as pd
import streamlit as st

# ============================== ثوابت الفحص ==============================
ALLOWED_HOSTS = {"tmra.pe", "link.tamara.co", "app.tamara.co", "payment-link.tamara.co"}
SHORT_HOSTS = {"tmra.pe", "link.tamara.co"}
PAID_STATUSES = {"paid", "completed", "success", "settled", "closed"}
CONCURRENCY_LEVELS = (30, 20, 10, 5)
MAX_HOPS = 10
HTTP_TIMEOUT = 15.0
ATTEMPTS = 3
USER_AGENT = (
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0 Safari/537.36"
)
CHECKPOINT_DIR = "/tmp"
CHECKPOINT_EVERY = 1000

PAID, UNPAID, REVIEW, INVALID, EMPTY = "PAID", "UNPAID", "REVIEW", "INVALID", "EMPTY"
STATUS_AR = {
    PAID: "✅ تم السداد",
    UNPAID: "❌ لم يتم السداد",
    REVIEW: "⚠️ يحتاج مراجعة",
    INVALID: "⚠️ رابط غير صالح",
    EMPTY: "⚪ بدون رابط",
}


# ============================== نتيجة الفحص ==============================
@dataclass
class CheckResult:
    status: str
    http_status: Optional[int] = None
    final_url: str = ""
    note: str = ""

    @property
    def status_ar(self) -> str:
        return STATUS_AR.get(self.status, STATUS_AR[REVIEW])

    def as_list(self):
        return [self.status, self.http_status, self.final_url, self.note]


def _res(status: str, note: str, http: Optional[int] = None, final: str = "") -> CheckResult:
    return CheckResult(status=status, http_status=http, final_url=final, note=note)


# ============================== أدوات الروابط ==============================
def _parsed(url):
    try:
        p = urlparse(str(url).strip())
        if p.scheme not in ("http", "https"):
            return None
        return p
    except Exception:
        return None


def is_tamara_404_url(url) -> bool:
    p = _parsed(url)
    return bool(p) and p.netloc.lower() == "app.tamara.co" and p.path.rstrip("/") == "/404"


def is_payment_success_url(url) -> bool:
    p = _parsed(url)
    return (
        bool(p)
        and p.netloc.lower() == "payment-link.tamara.co"
        and p.path.rstrip("/") == "/agent/payment-links/thank-you"
    )


def is_payment_link_checkout_url(url) -> bool:
    p = _parsed(url)
    if not p or p.netloc.lower() != "payment-link.tamara.co":
        return False
    parts = [part for part in p.path.rstrip("/").split("/") if part]
    return len(parts) == 3 and parts[:2] == ["agent", "payment-links"] and parts[2].lower() != "thank-you"


def is_direct_collection_url(url) -> bool:
    p = _parsed(url)
    return (
        bool(p)
        and p.netloc.lower() == "app.tamara.co"
        and p.path.rstrip("/") == "/payment-collection"
        and bool(parse_qs(p.query).get("id"))
    )


def valid_tamara_url(url) -> bool:
    """هل الرابط من صيغ تمارا المدعومة أصلًا؟"""
    p = _parsed(url)
    if not p:
        return False
    host = p.netloc.lower()
    if host in SHORT_HOSTS:
        return True
    if host == "app.tamara.co":
        return p.path.rstrip("/") == "/404" or (
            p.path.rstrip("/") == "/payment-collection" and bool(parse_qs(p.query).get("id"))
        )
    if host == "payment-link.tamara.co":
        return p.path.rstrip("/") == "/agent/payment-links/thank-you" or is_payment_link_checkout_url(url)
    return False


def is_same_short_link(original_url, final_url) -> bool:
    """الرابط المختصر فضل زي ما هو (ما اتحولش)."""
    o, f = _parsed(original_url), _parsed(final_url)
    if not o or not f:
        return False
    if o.netloc.lower() not in SHORT_HOSTS or f.netloc.lower() != o.netloc.lower():
        return False
    return (o.path.rstrip("/") or "/") == (f.path.rstrip("/") or "/") and o.query == f.query


# ============================== محرّك الفحص ==============================
class _SoftLimit(Exception):
    """حظر معدل أو خطأ من سيرفر تمارا: نقلل السرعة ونعيد المحاولة."""

    def __init__(self, message: str, retry_after: Optional[float] = None):
        super().__init__(message)
        self.retry_after = retry_after


def _retry_after(resp: httpx.Response) -> Optional[float]:
    raw = resp.headers.get("retry-after")
    if not raw:
        return None
    raw = raw.strip()
    try:
        return max(0.0, float(raw))
    except ValueError:
        pass
    try:
        when = parsedate_to_datetime(raw)
        if when.tzinfo is None:
            when = when.replace(tzinfo=timezone.utc)
        return max(0.0, (when - datetime.now(timezone.utc)).total_seconds())
    except Exception:
        return None


def _is_cert_error(exc: BaseException) -> bool:
    """هل الخطأ سببه شهادة SSL (منتهية أو مش موثوقة)؟"""
    seen = set()
    current: Optional[BaseException] = exc
    while current is not None and id(current) not in seen:
        seen.add(id(current))
        if isinstance(current, ssl.SSLCertVerificationError):
            return True
        text = str(current).lower()
        if "certificate" in text and ("verify" in text or "expired" in text or "ssl" in text):
            return True
        current = current.__cause__ or current.__context__
    return False


class Fetcher:
    """بيلف حول عميل httpx، ولو شهادة موقع الرابط المختصر بايظة بيكمل عليها من غير تحقق الشهادة.

    التحقق بيتخطى لدومينات الروابط المختصرة بس، والقرار النهائي (مدفوع/غير مدفوع) دايمًا
    جاي من API تمارا اللي بيفضل بتحقق كامل.
    """

    def __init__(self, client: httpx.AsyncClient, insecure_client: Optional[httpx.AsyncClient] = None):
        self.client = client
        self.insecure_client = insecure_client
        self.insecure_hits = 0

    async def get(self, url: str, **kwargs):
        try:
            return await self.client.get(url, **kwargs)
        except httpx.HTTPError as exc:
            host = (urlparse(url).hostname or "").lower()
            if self.insecure_client is not None and host in SHORT_HOSTS and _is_cert_error(exc):
                self.insecure_hits += 1
                return await self.insecure_client.get(url, **kwargs)
            raise


async def _classify(client, original: str, current: str, code: Optional[int]):
    """بعد تتبع التحويلات: نقرر الحالة من مسار الصفحة + نداء API تمارا."""
    path = urlparse(current).path.rstrip("/")

    # 1) وصلنا لصفحة نجاح مؤكدة
    if path == "/404" or path == "/agent/payment-links/thank-you":
        return _res(PAID, "الرابط انتهى لصفحة نجاح مؤكدة في تمارا.", code, current)

    # 2) صفحة تحصيل مباشرة: بنسأل API الدفعة
    if path == "/payment-collection":
        cid = parse_qs(urlparse(current).query).get("id", [""])[0]
        if not cid:
            return _res(REVIEW, "صفحة تحصيل بدون معرّف (id).", code, current)
        api = "https://api.tamara.co/repayment/payment-collection?id=" + quote(cid, safe="")
        r = await client.get(api, timeout=HTTP_TIMEOUT)
        if r.status_code == 200:
            return _res(UNPAID, "API: الدفعة عليها مبلغ مستحق.", r.status_code, current)
        message = ""
        try:
            message = str(r.json().get("message", "") or "")
        except Exception:
            pass
        if r.status_code == 400 and "already paid" in message.lower():
            return _res(PAID, "API: الدفعة مسددة بالفعل.", r.status_code, current)
        if r.status_code in (403, 429):
            raise _SoftLimit(f"rate limited ({r.status_code})", _retry_after(r))
        if 500 <= r.status_code < 600:
            raise _SoftLimit(f"server error ({r.status_code})")
        return _res(REVIEW, f"رد API غير متوقع: {r.status_code}", r.status_code, current)

    # 3) صفحة رابط سداد: بنسأل API اللينك
    if path.startswith("/agent/payment-links/"):
        ident = path.split("/")[-1]
        if not ident or ident.lower() == "thank-you":
            return _res(REVIEW, "صفحة رابط سداد بدون معرّف.", code, current)
        api = "https://api.tamara.co/collection/payment-links?identifier=" + quote(ident, safe="")
        r = await client.get(api, timeout=HTTP_TIMEOUT)
        if r.status_code == 200:
            try:
                status = str(r.json().get("status") or "").strip().lower()
            except Exception:
                status = ""
            if status == "pending":
                return _res(UNPAID, "API: حالة الرابط pending.", r.status_code, current)
            if status in PAID_STATUSES:
                return _res(PAID, f"API: حالة الرابط {status}.", r.status_code, current)
            return _res(REVIEW, f"حالة API غير معروفة: {status or 'غير مقروءة'}", r.status_code, current)
        if r.status_code in (403, 429):
            raise _SoftLimit(f"rate limited ({r.status_code})", _retry_after(r))
        if 500 <= r.status_code < 600:
            raise _SoftLimit(f"server error ({r.status_code})")
        return _res(REVIEW, f"رد API غير متوقع: {r.status_code}", r.status_code, current)

    # 4) الرابط المختصر ما اتحولش
    if is_same_short_link(original, current) and code is not None:
        return _res(UNPAID, "الرابط المختصر ظل كما هو ولم يتحول لصفحة سداد.", code, current)

    # 5) أي حاجة تانية = مراجعة
    return _res(REVIEW, "وجهة غير متوقعة بعد التحويلات.", code, current)


async def api_check(client, url: str):
    """يفحص رابط واحد. بيرجع (CheckResult, soft_error: bool, retry_after: float|None)."""
    url = (url or "").strip()
    if not url:
        return _res(EMPTY, "الخانة فارغة."), False, None
    if not valid_tamara_url(url):
        return _res(INVALID, "الرابط لا يطابق صيغ تمارا المدعومة."), False, None
    if is_tamara_404_url(url) or is_payment_success_url(url):
        return _res(PAID, "الرابط يفتح صفحة نجاح مؤكدة في تمارا.", None, url), False, None

    soft = False
    wait: Optional[float] = None

    for attempt in range(ATTEMPTS):
        try:
            current, hops, code = url, 0, None
            while True:
                resp = await client.get(current, follow_redirects=False, timeout=HTTP_TIMEOUT)
                code = resp.status_code
                if code in (403, 429):
                    raise _SoftLimit(f"rate limited ({code})", _retry_after(resp))
                if 500 <= code < 600:
                    raise _SoftLimit(f"server error ({code})")
                if resp.is_redirect and hops < MAX_HOPS:
                    location = resp.headers.get("location", "")
                    if not location:
                        break
                    nxt = str(httpx.URL(current).join(location))
                    if (urlparse(nxt).hostname or "").lower() not in ALLOWED_HOSTS:
                        break
                    current, hops = nxt, hops + 1
                    continue
                break
            return await _classify(client, url, current, code), False, None
        except _SoftLimit as exc:
            soft = True
            wait = exc.retry_after or wait
            if attempt < ATTEMPTS - 1:
                await asyncio.sleep(min(wait or 2.0 * (attempt + 1), 30.0))
                continue
            return _res(REVIEW, f"تعذر الفحص: {exc}"), True, wait
        except Exception as exc:  # أي خطأ شبكة أو قراءة = مراجعة
            soft = True
            if attempt < ATTEMPTS - 1:
                await asyncio.sleep(2.0 * (attempt + 1))
                continue
            return _res(REVIEW, f"تعذر الفحص بعد المحاولات: {type(exc).__name__}"), True, wait

    return _res(REVIEW, "الفحص لم يكتمل."), True, wait


def _fmt_duration(seconds: float) -> str:
    seconds = max(0.0, float(seconds))
    if seconds < 60:
        return f"{seconds:.0f} ثانية"
    if seconds < 3600:
        return f"{seconds / 60:.0f} دقيقة"
    return f"{seconds / 3600:.1f} ساعة"


def _counts(results) -> dict:
    counts = {PAID: 0, UNPAID: 0, REVIEW: 0, INVALID: 0, EMPTY: 0}
    for r in results:
        if r is not None:
            counts[r.status] = counts.get(r.status, 0) + 1
    return counts


def _save_checkpoint(path, filename, urls_hash, total, results, notified):
    payload = {
        "version": 1,
        "filename": filename,
        "urls_hash": urls_hash,
        "total": total,
        "saved_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
        "results": {str(i): r.as_list() for i, r in enumerate(results) if r is not None},
        "notified": sorted(notified),
    }
    tmp = path + ".tmp"
    try:
        with open(tmp, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, ensure_ascii=False)
        os.replace(tmp, path)
    except Exception:
        pass


def _load_checkpoint(path, urls_hash, total):
    if not path or not os.path.exists(path):
        return None, set()
    try:
        with open(path, encoding="utf-8") as fh:
            data = json.load(fh)
        if data.get("urls_hash") != urls_hash or data.get("total") != total:
            return None, set()
        results = [None] * total
        for key, row in data.get("results", {}).items():
            idx = int(key)
            if 0 <= idx < total:
                results[idx] = CheckResult(row[0], row[1], row[2], row[3])
        return results, set(data.get("notified", []))
    except Exception:
        return None, set()


async def run_checks(
    urls,
    identities=None,
    filename: str = "",
    urls_hash: str = "",
    start_concurrency: int = 30,
    on_progress: Optional[Callable] = None,
    on_paid: Optional[Callable] = None,
    on_note: Optional[Callable] = None,
):
    """الفحص على دفعات + تقليل تلقائي للسرعة + نقطة حفظ. بيرجع (results, checkpoint_path)."""
    total = len(urls)
    identities = identities or [""] * total
    checkpoint_path = os.path.join(CHECKPOINT_DIR, f"tamara_cp_{urls_hash[:16]}.json") if urls_hash else ""

    results, notified = _load_checkpoint(checkpoint_path, urls_hash, total)
    if results is None:
        results = [None] * total
        notified = set()
    else:
        ready = sum(1 for r in results if r is not None)
        if ready and on_note:
            on_note(f"♻️ استكمال من نقطة الحفظ: {ready:,} من {total:,} صف جاهزين من قبل.")
        for i, r in enumerate(results):
            if r is not None and r.status == PAID and i not in notified:
                notified.add(i)
                if on_paid:
                    on_paid(i, identities[i], urls[i])

    done = sum(1 for r in results if r is not None)
    if on_progress:
        on_progress(done, total, _counts(results))

    levels = CONCURRENCY_LEVELS
    start_idx = levels.index(start_concurrency) if start_concurrency in levels else 0
    level, conc, clean = start_idx, levels[start_idx], 0
    pending = [i for i in range(total) if results[i] is None]

    headers = {"User-Agent": USER_AGENT, "Accept-Language": "en-US,en;q=0.9", "Accept": "*/*"}
    limits = httpx.Limits(
        max_connections=levels[0] + 10,
        max_keepalive_connections=levels[0] + 10,
        keepalive_expiry=30.0,
    )

    last_saved = done
    last_save_time = time.monotonic()
    cert_warned = False
    async with httpx.AsyncClient(
        limits=limits, headers=headers, follow_redirects=False
    ) as client, httpx.AsyncClient(
        limits=limits, headers=headers, follow_redirects=False, verify=False
    ) as insecure:
        fetcher = Fetcher(client, insecure)
        while pending:
            wave, pending = pending[:conc], pending[conc:]
            gathered = await asyncio.gather(
                *[api_check(fetcher, urls[i]) for i in wave], return_exceptions=True
            )

            soft_count, max_wait = 0, None
            for i, item in zip(wave, gathered):
                if isinstance(item, BaseException):
                    res, soft, wait = _res(REVIEW, f"خطأ غير متوقع: {type(item).__name__}"), True, None
                else:
                    res, soft, wait = item
                results[i] = res
                if soft:
                    soft_count += 1
                if wait:
                    max_wait = max(max_wait or 0.0, wait)
                if res.status == PAID and i not in notified:
                    notified.add(i)
                    if on_paid:
                        on_paid(i, identities[i], urls[i])

            done += len(wave)
            if on_progress:
                on_progress(done, total, _counts(results))

            if checkpoint_path and (
                done == total
                or (
                    done - last_saved >= CHECKPOINT_EVERY
                    and time.monotonic() - last_save_time > 20
                )
            ):
                _save_checkpoint(checkpoint_path, filename, urls_hash, total, results, notified)
                last_saved = done
                last_save_time = time.monotonic()

            if fetcher.insecure_hits and not cert_warned:
                cert_warned = True
                if on_note:
                    on_note(
                        "⚠️ شهادة SSL لموقع الرابط المختصر (tmra.pe) فيها مشكلة، فالتطبيق تخطى "
                        "تحقق الشهادة لموقع الرابط المختصر بس. القرار النهائي لسه من API تمارا نفسه."
                    )

            if soft_count:
                if level < len(levels) - 1:
                    level += 1
                    conc = levels[level]
                    if on_note:
                        on_note(f"⚠️ ظهرت أخطاء/حظر معدل في الدفعة ({soft_count}) — السرعة اتقللت لـ {conc}.")
                pause = max_wait if max_wait else min(30.0, 3.0 * soft_count)
                await asyncio.sleep(min(max(pause, 1.0), 60.0))
                clean = 0
            else:
                clean += 1
                if clean >= 15 and level > start_idx:
                    level -= 1
                    conc = levels[level]
                    clean = 0
                    if on_note:
                        on_note(f"✅ الدفعات الأخيرة نضيفة — رجعت السرعة لـ {conc}.")

    if checkpoint_path and os.path.exists(checkpoint_path):
        try:
            os.remove(checkpoint_path)
        except Exception:
            pass
    return results, checkpoint_path


# ============================== قراءة الملف ==============================
URL_NAMES = {
    "الرابط", "رابط", "رابط السداد", "رابط الدفع", "رابط سداد", "اللينك", "لينك",
    "payment link", "payment_link", "paymentlink", "url", "link", "payment url",
}
ID_NAMES = {
    "رقم هوية العميل", "رقم الهوية", "هوية العميل", "الهوية", "رقم الهوية الوطنية",
    "هوية", "customer id", "customer_id", "customer identity", "national id",
    "national_id", "id number", "identity number", "id", "رقم العميل",
}


def _norm(name) -> str:
    return re.sub(r"\s+", " ", str(name).replace("\u0640", "").strip().lower())


def find_url_column(df):
    norm = {_norm(c): c for c in df.columns}
    for candidate in URL_NAMES:
        if candidate in norm:
            return norm[candidate]
    for key, original in norm.items():
        if "رابط" in key or "لينك" in key or "link" in key or "url" in key:
            return original
    return None


def find_identity_column(df):
    norm = {_norm(c): c for c in df.columns}
    for candidate in ID_NAMES:
        if candidate in norm:
            return norm[candidate]
    for key, original in norm.items():
        if ("هوية" in key or "identity" in key or "national id" in key) and (
            "رقم" in key or "number" in key or "no" in key or "id" in key
        ):
            return original
    return None


@st.cache_data(show_spinner=False)
def sheet_names(file_bytes: bytes, filename: str):
    if filename.lower().endswith(".csv"):
        return ["CSV"]
    with pd.ExcelFile(io.BytesIO(file_bytes)) as xf:
        return list(xf.sheet_names)


@st.cache_data(show_spinner=False)
def load_table(file_bytes: bytes, filename: str, sheet: str, header_row: int) -> pd.DataFrame:
    buf = io.BytesIO(file_bytes)
    if filename.lower().endswith(".csv"):
        last_error = None
        for enc in ("utf-8-sig", "cp1256", "latin-1"):
            try:
                buf.seek(0)
                return pd.read_csv(buf, dtype=str, keep_default_na=False, header=header_row, encoding=enc)
            except Exception as exc:  # جرّب الترميز اللي بعده
                last_error = exc
        raise last_error
    return pd.read_excel(
        buf, dtype=str, keep_default_na=False, header=header_row, sheet_name=sheet or 0
    )


# ============================== ملف النتائج ==============================
def build_results_excel(df: pd.DataFrame, results, filename: str) -> bytes:
    out = df.copy()
    out["حالة السداد"] = [r.status_ar for r in results]
    out["التحويل"] = [r.final_url for r in results]
    out["ملاحظة الفحص"] = [r.note for r in results]

    counts = _counts(results)
    summary = pd.DataFrame(
        {
            "البند": [
                "اسم الملف",
                "إجمالي الصفوف",
                "تم السداد",
                "لم يتم السداد",
                "يحتاج مراجعة",
                "رابط غير صالح",
                "بدون رابط",
                "وقت إنشاء الملف",
            ],
            "القيمة": [
                filename,
                len(results),
                counts[PAID],
                counts[UNPAID],
                counts[REVIEW],
                counts[INVALID],
                counts[EMPTY],
                datetime.now().strftime("%Y-%m-%d %H:%M"),
            ],
        }
    )

    paid_mask = pd.Series([r.status == PAID for r in results], index=out.index)
    paid = out.loc[paid_mask]
    if paid.empty:
        paid = pd.DataFrame({"ملاحظة": ["مفيش روابط مسددة في الفحص ده."]})

    buf = io.BytesIO()
    with pd.ExcelWriter(buf, engine="openpyxl") as writer:
        out.to_excel(writer, index=False, sheet_name="النتائج")
        summary.to_excel(writer, index=False, sheet_name="ملخص")
        paid.to_excel(writer, index=False, sheet_name="المدفوعون")
        for name, frame in (("النتائج", out), ("ملخص", summary), ("المدفوعون", paid)):
            ws = writer.sheets[name]
            ws.freeze_panes = "A2"
            sample = frame.head(300)
            for col_idx, column in enumerate(frame.columns, start=1):
                longest = max([len(str(column))] + [len(str(v)) for v in sample[column].tolist()])
                ws.column_dimensions[ws.cell(row=1, column=col_idx).column_letter].width = min(
                    max(10, longest + 2), 50
                )
    return buf.getvalue()


# ============================== الواجهة ==============================
CSS = """
<style>
  .block-container {padding-top: 2rem; max-width: 1150px;}
  html, body, [class*="css"] {font-family: "Segoe UI", "Tahoma", sans-serif;}
  .rtl {direction: rtl; text-align: right;}
  .stMarkdown, .stText, label, p, li, h1, h2, h3, h4 {direction: rtl; text-align: right;}
  [data-testid="stHorizontalBlock"] {flex-direction: row-reverse;}
  [data-testid="stAppViewContainer"] {flex-direction: row-reverse;}
  [data-testid="stSidebar"] {direction: rtl;}
  [data-testid="stMetricValue"] {direction: ltr;}
  code, pre {direction: ltr; text-align: left;}
</style>
"""


def _sidebar():
    with st.sidebar:
        st.subheader("⚙️ إعدادات الفحص")
        start_conc = st.selectbox(
            "عدد الطلبات المتزامنة في البداية",
            options=list(CONCURRENCY_LEVELS),
            index=0,
            help="لو ظهرت أخطاء أو حظر، التطبيق بيقلل الرقم لوحده (30 ← 20 ← 10 ← 5) ويرجع يرفعه بعد فترة نضيفة.",
        )
        max_rows = st.number_input(
            "أقصى عدد صفوف للفحص (0 = كل الصفوف)",
            min_value=0,
            max_value=50000,
            value=0,
            step=100,
            help="حط مثلًا 100 لعمل تجربة سريعة على جزء من الملف قبل الفحص الكامل.",
        )
        header_row = st.number_input(
            "صف العناوين في الملف",
            min_value=1,
            max_value=10,
            value=1,
            step=1,
            help="غيّره لو أول صف في ملفك عنوان تقرير والعناوين في الصف اللي بعده.",
        )
        st.divider()
        st.caption(
            "البيانات بتعدي على سيرفرات Streamlit (خارج الشركة). "
            "لازم موافقة الشركة قبل رفع ملف فيه بيانات عملاء."
        )
    return int(start_conc), int(max_rows), int(header_row) - 1


def _progress_widgets():
    bar = st.progress(0.0)
    cols = st.columns(5)
    metrics = [col.empty() for col in cols]
    caption = st.empty()
    flash = st.empty()
    log = st.empty()
    note = st.empty()
    return bar, metrics, caption, flash, log, note


def main():
    st.set_page_config(page_title="فاحص روابط سداد تمارا", page_icon="✅", layout="centered")
    st.markdown(CSS, unsafe_allow_html=True)
    st.title("✅ فاحص روابط سداد تمارا")
    st.caption(
        "ارفع ملف الإكسل، والتطبيق يفحص كل رابط سداد ويقولك مدفوع ولا لأ. "
        "أي حالة مش مؤكدة بتتحسب «يحتاج مراجعة» — مش «غير مدفوع»."
    )

    with st.expander("إزاي الفحص بيشتغل؟ (اضغط للمراجعة)", expanded=False):
        st.markdown(
            """
1. بيدور على عمود فيه «رابط السداد» (أو أي عمود فيه رابط / link / url)، وعمود «رقم الهوية» للعرض بس.
2. بيتبع تحويلات الرابط جوه دومينات تمارا فقط (`tmra.pe` → `link.tamara.co` → `app.tamara.co` / `payment-link.tamara.co`).
3. بيسأل API تمارا مباشرة:
   - `repayment/payment-collection?id=` → 200 = غير مدفوع، و400 «already paid» = مدفوع.
   - `collection/payment-links?identifier=` → `pending` = غير مدفوع، و`paid / completed / success / settled / closed` = مدفوع.
4. صفحة `/404` أو `/agent/payment-links/thank-you` = مدفوع. والرابط المختصر اللي ما اتحولش = غير مدفوع.
5. أي خطأ، أو حظر معدل، أو رد غامض = ⚠️ يحتاج مراجعة.
            """
        )

    start_conc, max_rows, header_row = _sidebar()

    uploaded = st.file_uploader(
        "ارفع ملف الإكسل (.xlsx / .xls / .csv)",
        type=["xlsx", "xls", "csv"],
        help="الملف لازم يكون فيه عمود لروابط السداد. باقي الأعمدة بتتنقل زي ما هي في ملف النتائج.",
    )
    if uploaded is None:
        st.info("مستني الملف. أول ما ترفعه هتلاقي عدد الصفوف والأعمدة اللي اتعرّف عليها.")
        return

    file_bytes = uploaded.getvalue()
    filename = uploaded.name

    try:
        sheets = sheet_names(file_bytes, filename)
    except Exception as exc:
        st.error(f"مش قادر أفتح الملف ({type(exc).__name__}). اتأكد إنه ملف إكسل سليم مش محمي بكلمة سر.")
        return

    sheet = sheets[0]
    if len(sheets) > 1:
        sheet = st.selectbox("الملف فيه أكتر من شيت — اختار الشيت المطلوب", options=sheets, index=0)

    try:
        df = load_table(file_bytes, filename, sheet, header_row)
    except Exception as exc:
        st.error(
            f"مش قادر أقرأ الجدول ({type(exc).__name__}). "
            "جرّب تغيّر «صف العناوين» من الإعدادات، أو احفظ الملف بصيغة xlsx."
        )
        return

    if df.empty:
        st.error("الملف فاضي (مفيش صفوف بيانات).")
        return

    url_col = find_url_column(df)
    id_col = find_identity_column(df)

    if url_col is None:
        st.error(
            "ملقتش عمود روابط في الملف. سمّي عمود الروابط «رابط السداد» (أو أي اسم فيه رابط / link / url) "
            "وشغّل تاني."
        )
        st.write("**الأعمدة اللي لقيتها في الملف:**")
        st.write("، ".join(str(c) for c in df.columns))
        st.write("**أول صفوف الملف زي ما هي:**")
        st.dataframe(df.head(8))
        return

    urls_all = df[url_col].fillna("").astype(str).str.strip().tolist()
    idents_all = df[id_col].fillna("").astype(str).str.strip().tolist() if id_col else [""] * len(df)

    st.success(
        f"الملف اتقرأ: **{len(df):,}** صف — عمود الروابط: **{url_col}** — "
        f"عمود الهوية: **{id_col or 'مش موجود'}** — الشيت: **{sheet}**"
    )
    with st.expander("معاينة أول 5 صفوف", expanded=False):
        preview_cols = [c for c in (id_col, url_col) if c] or list(df.columns[:3])
        st.dataframe(df[preview_cols].head(5))

    limit = len(df) if not max_rows else min(int(max_rows), len(df))
    urls = urls_all[:limit]
    idents = idents_all[:limit]
    if limit < len(df):
        st.warning(f"هيتفحص أول {limit:,} صف بس (حسب الإعدادات). الباقي مش هيدخل في النتائج.")

    file_key = f"{filename}|{sheet}|{header_row}|{limit}|{len(urls)}"
    urls_hash = hashlib.sha1(("\n".join(urls) + "|" + file_key).encode("utf-8")).hexdigest()

    results_key = f"results_{urls_hash}"
    xlsx_key = f"xlsx_{urls_hash}"
    saved = st.session_state.get(results_key)
    if saved is not None and len(saved) == len(urls):
        st.info("فيه نتيجة فحص محفوظة لنفس الملف في الجلسة دي. تقدر تنزلها تحت أو تعيد الفحص من الأول.")

    run = st.button("🚀 ابدأ الفحص", type="primary")

    if run:
        st.session_state.pop(xlsx_key, None)
        bar, metrics, caption, flash, log_box, note_box = _progress_widgets()
        paid_lines = []
        started = time.monotonic()

        def on_progress(done, total, counts):
            ratio = done / total if total else 0.0
            bar.progress(min(1.0, ratio))
            elapsed = time.monotonic() - started
            rate = done / elapsed if elapsed > 0 and done else 0.0
            eta = (total - done) / rate if rate else 0.0
            metrics[0].metric("اتفحص", f"\u2066{done:,} / {total:,}\u2069")
            metrics[1].metric("✅ مدفوع", f"{counts[PAID]:,}")
            metrics[2].metric("❌ غير مدفوع", f"{counts[UNPAID]:,}")
            metrics[3].metric("⚠️ مراجعة", f"{counts[REVIEW]:,}")
            metrics[4].metric("⏳ باقي", _fmt_duration(eta) if eta > 1 else "—")
            caption.caption(
                f"بدون رابط أو رابط غير صالح: {counts[EMPTY] + counts[INVALID]:,} — "
                f"السرعة: {rate * 60:.0f} صف/دقيقة — اتفحص في {_fmt_duration(elapsed)}"
            )

        def on_paid(index, ident, url):
            paid_lines.append(f"{ident or '—'} | {url}")
            log_box.code("\n".join(paid_lines[-120:]), language="text")
            flash.success(f"✅ رابط مسدد جديد — إجمالي المدفوعين: {len(paid_lines):,}")

        def on_note(text):
            note_box.info(text)

        try:
            results, _ = asyncio.run(
                run_checks(
                    urls=urls,
                    identities=idents,
                    filename=filename,
                    urls_hash=urls_hash,
                    start_concurrency=start_conc,
                    on_progress=on_progress,
                    on_paid=on_paid,
                    on_note=on_note,
                )
            )
        except Exception as exc:
            st.error(f"الفحص اتوقف بخطأ: {type(exc).__name__}: {exc}")
            st.caption("لو التاب اتقفل أو الاتصال فصل، ارفع نفس الملف واضغط ابدأ تاني — الفحص هيكمل من آخر نقطة حفظ.")
            return

        st.session_state[results_key] = results
        st.success(f"خلص الفحص في {_fmt_duration(time.monotonic() - started)}.")
        saved = results

    if saved is None:
        st.info("اضغط «ابدأ الفحص» ولما يخلص هتلاقي ملف النتائج للتنزيل هنا.")
        return

    # ---------------- النتائج ----------------
    results = saved
    counts = _counts(results)
    st.divider()
    st.subheader("📊 نتيجة الفحص")
    c1, c2, c3, c4 = st.columns(4)
    c1.metric("إجمالي", f"{len(results):,}")
    c2.metric("✅ تم السداد", f"{counts[PAID]:,}")
    c3.metric("❌ لم يتم السداد", f"{counts[UNPAID]:,}")
    c4.metric("⚠️ مراجعة", f"{counts[REVIEW]:,}")

    if st.session_state.get(xlsx_key) is None:
        with st.spinner("بنجهز ملف النتائج..."):
            result_df = df.iloc[: len(results)].copy()
            st.session_state[xlsx_key] = build_results_excel(result_df, results, filename)

    stamp = datetime.now().strftime("%Y-%m-%d_%H-%M")
    st.download_button(
        "⬇️ تنزيل ملف النتائج (Excel)",
        data=st.session_state[xlsx_key],
        file_name=f"Tamara_Payment_Check_Results_{stamp}.xlsx",
        mime="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
        type="primary",
    )
    st.caption("الملف فيه 3 شيتات: النتائج (كل الصفوف) + ملخص + المدفوعون.")

    paid_rows = [
        {"رقم الهوية": idents[i] if i < len(idents) else "", "الرابط": urls[i]}
        for i, r in enumerate(results)
        if r.status == PAID
    ]
    if paid_rows:
        st.subheader(f"✅ المدفوعون ({len(paid_rows):,})")
        st.dataframe(pd.DataFrame(paid_rows), height=300)
        st.download_button(
            "⬇️ تنزيل روابط المدفوعين (CSV)",
            data=pd.DataFrame(paid_rows).to_csv(index=False).encode("utf-8-sig"),
            file_name=f"Tamara_Paid_Links_{stamp}.csv",
            mime="text/csv",
        )
    else:
        st.info("مفيش روابط مسددة في الفحص ده.")

    review_rows = [
        {"رقم الهوية": idents[i] if i < len(idents) else "", "الرابط": urls[i], "ملاحظة": r.note}
        for i, r in enumerate(results)
        if r.status == REVIEW
    ]
    if review_rows:
        with st.expander(f"⚠️ صفوف تحتاج مراجعة ({len(review_rows):,}) — راجعها يدويًا", expanded=False):
            st.dataframe(pd.DataFrame(review_rows), height=300)
            st.download_button(
                "⬇️ تنزيل صفوف المراجعة (CSV)",
                data=pd.DataFrame(review_rows).to_csv(index=False).encode("utf-8-sig"),
                file_name=f"Tamara_Review_Links_{stamp}.csv",
                mime="text/csv",
            )

    if st.button("🔄 مسح النتيجة والفحص من الأول"):
        st.session_state.pop(results_key, None)
        st.session_state.pop(xlsx_key, None)
        st.rerun()


if __name__ == "__main__":
    main()
