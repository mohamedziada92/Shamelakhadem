# -*- coding: utf-8 -*-
"""
ShamelaBooksTool — أداة الكتب والمصوَّرات للمكتبة الشاملة (الإصدار 4 / 1448)
نسخة عامة مفتوحة المصدر (MIT) من أداة إضافة الكتب إلى الشاملة.

يضيف كتاباً من ملف ‎.bok‎ (الشاملة القديمة) أو ‎.txt‎ أو ‎.epub‎ أو ‎.pdf‎ (مصدّرة من إنديزاين) إلى قاعدة بيانات
الشاملة بالطريقة نفسها التي يستورد بها البرنامج كتبه:
  * database/master.db             بيانات الكتاب والمؤلف والقسم
  * database/book/NNN/<id>.db      جدولا الصفحات والعناوين
  * database/store/page , title     نص الصفحات والعناوين (فهارس Lucene)
  * database/store/book , s_book    بطاقة الكتاب والبحث باسمه
  * database/store/author, s_author ترجمة المؤلف (عند إنشاء مؤلف جديد)

لا تحتاج تثبيت بايثون ولا جافا: الفهرسة تتم بجسر جافا صغير (shamela_indexer.jar)
يعمل بآلة جافا ومكتبات Lucene المرفقة مع برنامج الشاملة نفسه على جهاز المستخدم.
عند التشغيل من المصدر: Python 3.8+ و pip install access-parser pypdf python-bidi

مهم: أغلق برنامج الشاملة قبل الإضافة أو الحذف.

الاستعمال:
  ShamelaBooksTool.exe                     واجهة رسومية (يمكن اختيار عدة ملفات أو مجلد كامل)
  ShamelaBooksTool.exe add FILE [FILE ...] [خيارات]   إضافة كتاب أو عدة كتب دفعة واحدة
  ShamelaBooksTool.exe add FOLDER [خيارات]             إضافة كل كتب مجلد (والمجلدات الفرعية افتراضياً)

الإضافة الجماعية: تضاف الكتب واحداً وراء الآخر بنفس القسم، ويؤخذ اسم ومؤلف كل
كتاب من ملفه نفسه. إن فشل كتاب لا تتوقف الدفعة؛ يسجل الخطأ ويستمر العمل في
الباقي، وفي النهاية يظهر ملخص بما نجح وما فشل. خيارا --name و --book-id
لا يعملان مع أكثر من كتاب (لأنهما يخصان كتاباً واحداً).
  ShamelaBooksTool.exe list                عرض الكتب المضافة بهذه الأداة
  ShamelaBooksTool.exe delete BOOK_ID      حذف كتاب أضيف بهذه الأداة
  ShamelaBooksTool.exe categories          عرض الأقسام
"""

import argparse
import atexit
import collections
import datetime
import glob
import hashlib
import html
import json
import os
import platform
import posixpath
import queue
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata
import zipfile
from html.parser import HTMLParser
from urllib.parse import unquote

APP_VERSION = "1.40"

if getattr(sys, "frozen", False):  # ملف تنفيذي مجمّد بـ PyInstaller: الإعدادات بجوار الـ exe
    SCRIPT_DIR = os.path.dirname(os.path.abspath(sys.executable))
else:
    SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))

# مجلد واحد مرتّب لكل بيانات ونسخ وسجلات الأداة بجوار الملف التنفيذي
APP_DATA_DIR = os.path.join(SCRIPT_DIR, "بيانات_ونسخ_الشاملة")
LOGS_DIR = os.path.join(APP_DATA_DIR, "السجلات_والإعدادات")
DEFAULT_SAFE_DIR = os.path.join(APP_DATA_DIR, "النسخة_الآمنة_للكتب_المضافة")
DEFAULT_MIRROR_DIR = os.path.join(APP_DATA_DIR, "النسخة_السريعة_للقاعدة")
DEFAULT_VAULT_DIR = os.path.join(APP_DATA_DIR, "النسخة_الفورية_للكتب_المضافة")
_LEGACY_SETTINGS_PATH = os.path.join(SCRIPT_DIR, "add_book_settings.json")


class OperationCancelled(Exception):
    """استثناء يُرفع عند ضغط المستخدم زر «إيقاف العملية»."""


def _drive_letter(path):
    if not path:
        return ""
    drv = os.path.splitdrive(os.path.abspath(path))[0].upper()
    return drv


def _format_eta(seconds):
    if seconds is None or seconds < 0:
        return ""
    if seconds < 45:
        return "أقل من دقيقة"
    mins = int(round(seconds / 60.0))
    if mins < 60:
        return f"نحو {mins} دقيقة"
    hrs, rem = divmod(mins, 60)
    if rem == 0:
        return f"نحو {hrs} ساعة"
    return f"نحو {hrs} ساعة و{rem} دقيقة"


def _early_settings():
    for path in (os.path.join(LOGS_DIR, "add_book_settings.json"), _LEGACY_SETTINGS_PATH):
        try:
            with open(path, encoding="utf-8") as fh:
                return json.load(fh)
        except Exception:
            continue
    return {}


def find_shamela_home():
    """مجلد الشاملة 4: المختار في نافذة «المسارات»، ثم مجلد الأداة، ثم المتغير SHAMELA_HOME."""
    candidates = [_early_settings().get("shamela_home", ""), SCRIPT_DIR, os.environ.get("SHAMELA_HOME", "")]
    for c in candidates:
        if c and os.path.isfile(os.path.join(c, "database", "master.db")):
            return c
    return SCRIPT_DIR


HOME = find_shamela_home()
CUSTOM_ID_START = 1000001  # أرقام الكتب والمؤلفين المضافة؛ بعيدة عن أرقام موقع الشاملة
SPLITTER = "\r_________\r"  # الفاصل الذي يستعمله البرنامج بين المتن والهامش
DEFAULT_PAGE_SIZE = 2000

# ---------------------------------------------------------------------------
# أدوات عامة
# ---------------------------------------------------------------------------


def normalize_newlines(text):
    return (text or "").replace("\r\n", "\r").replace("\n", "\r")


def clean_lines(lines):
    """يحذف الأسطر الفارغة من الطرفين ويجمع الأسطر بفاصل \\r كما في الشاملة."""
    while lines and not lines[0].strip():
        lines.pop(0)
    while lines and not lines[-1].strip():
        lines.pop()
    return "\r".join(line.rstrip() for line in lines)


def title_span(title_id, text):
    return f'<span data-type="title" id=toc-{title_id}>{text}</span>'


def to_int(value):
    try:
        return int(str(value).strip())
    except (TypeError, ValueError):
        return None


def hijri_today():
    """تاريخ اليوم الهجري (الخوارزمية الكويتية) بصيغة DDMMYYYY كما في meta_data."""
    d = datetime.date.today()
    jd = d.toordinal() + 1721425  # يوم جولياني
    l = jd - 1948440 + 10632
    n = (l - 1) // 10631
    l = l - 10631 * n + 354
    j = ((10985 - l) // 5316) * ((50 * l) // 17719) + (l // 5670) * ((43 * l) // 15238)
    l = l - ((30 - j) // 15) * ((17719 * j) // 50) - (j // 16) * ((15238 * j) // 43) + 29
    month = (24 * l) // 709
    day = l - (709 * month) // 24
    year = 30 * n + j - 30
    return f"{day:02d}{month:02d}{year}"


def find_shamela_pids(home=None):
    """يعيد قائمة [(pid, exe_path)] لعمليات الشاملة الفعلية (shamela.exe / shamela4_mutamad.exe)
    الموجودة داخل مجلد home فقط — ولا يلمس خادم الشاملة أو أي نسخة أخرى."""
    if os.name != "nt":
        return []
    hits = []
    try:
        import ctypes
        from ctypes import wintypes

        TH32CS_SNAPPROCESS = 0x00000002
        PROCESS_QUERY_LIMITED_INFORMATION = 0x00001000
        INVALID_HANDLE_VALUE = wintypes.HANDLE(-1).value
        target_names = {"shamela.exe", "shamela4_mutamad.exe"}

        class PROCESSENTRY32W(ctypes.Structure):
            _fields_ = [
                ("dwSize", wintypes.DWORD),
                ("cntUsage", wintypes.DWORD),
                ("th32ProcessID", wintypes.DWORD),
                ("th32DefaultHeapID", ctypes.c_size_t),
                ("th32ModuleID", wintypes.DWORD),
                ("cntThreads", wintypes.DWORD),
                ("th32ParentProcessID", wintypes.DWORD),
                ("pcPriClassBase", ctypes.c_long),
                ("dwFlags", wintypes.DWORD),
                ("szExeFile", wintypes.WCHAR * 260),
            ]

        k32 = ctypes.windll.kernel32
        k32.CreateToolhelp32Snapshot.argtypes = [wintypes.DWORD, wintypes.DWORD]
        k32.CreateToolhelp32Snapshot.restype = wintypes.HANDLE
        k32.Process32FirstW.argtypes = [wintypes.HANDLE, ctypes.POINTER(PROCESSENTRY32W)]
        k32.Process32FirstW.restype = wintypes.BOOL
        k32.Process32NextW.argtypes = [wintypes.HANDLE, ctypes.POINTER(PROCESSENTRY32W)]
        k32.Process32NextW.restype = wintypes.BOOL
        k32.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
        k32.OpenProcess.restype = wintypes.HANDLE
        k32.QueryFullProcessImageNameW.argtypes = [
            wintypes.HANDLE, wintypes.DWORD, wintypes.LPWSTR, ctypes.POINTER(wintypes.DWORD)
        ]
        k32.QueryFullProcessImageNameW.restype = wintypes.BOOL
        k32.CloseHandle.argtypes = [wintypes.HANDLE]
        k32.CloseHandle.restype = wintypes.BOOL

        prefix = os.path.normcase(os.path.abspath(home)).rstrip("\\/") + os.sep if home else None
        snap = k32.CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0)
        if snap == INVALID_HANDLE_VALUE or not snap:
            raise OSError("CreateToolhelp32Snapshot failed")
        try:
            entry = PROCESSENTRY32W()
            entry.dwSize = ctypes.sizeof(entry)
            ok = k32.Process32FirstW(snap, ctypes.byref(entry))
            buf = ctypes.create_unicode_buffer(1024)
            while ok:
                exe_low = entry.szExeFile.lower()
                if exe_low in target_names:
                    pid = int(entry.th32ProcessID)
                    full_path = ""
                    hproc = k32.OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, False, entry.th32ProcessID)
                    if hproc:
                        try:
                            sz = wintypes.DWORD(len(buf))
                            if k32.QueryFullProcessImageNameW(hproc, 0, buf, ctypes.byref(sz)):
                                full_path = os.path.abspath(buf.value)
                        finally:
                            k32.CloseHandle(hproc)
                    if not prefix:
                        hits.append((pid, full_path))
                    elif full_path and os.path.normcase(full_path).startswith(prefix):
                        hits.append((pid, full_path))
                ok = k32.Process32NextW(snap, ctypes.byref(entry))
            return hits
        finally:
            k32.CloseHandle(snap)
    except Exception:
        pass
    return hits


def is_shamela_running(home=None):
    if os.name != "nt":
        return False
    try:
        return bool(find_shamela_pids(home))
    except Exception:
        pass
    return False


def close_shamela_processes(home=None, log=print, wait_grace_sec=3.0):
    """يغلق عمليات الشاملة التابعة للمجلد المحدد فقط: يحاول الإغلاق اللطيف أولاً،
    ثم الإنهاء القسري (/F /T) إن بقيت العملية عالقة في الخلفية بلا نافذة."""
    if os.name != "nt":
        return {"found": 0, "closed": 0, "remaining": 0, "forced": False}
    initial = find_shamela_pids(home)
    if not initial:
        return {"found": 0, "closed": 0, "remaining": 0, "forced": False}
    cflags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    for pid, _path in initial:
        try:
            subprocess.run(
                ["taskkill", "/PID", str(pid)],
                capture_output=True, text=True, timeout=10, creationflags=cflags,
            )
        except Exception:
            pass
    deadline = time.monotonic() + max(0.0, float(wait_grace_sec))
    rem = find_shamela_pids(home)
    while rem and time.monotonic() < deadline:
        time.sleep(0.25)
        rem = find_shamela_pids(home)
    forced = False
    if rem:
        forced = True
        for pid, _path in rem:
            try:
                subprocess.run(
                    ["taskkill", "/F", "/T", "/PID", str(pid)],
                    capture_output=True, text=True, timeout=10, creationflags=cflags,
                )
            except Exception:
                pass
        deadline2 = time.monotonic() + 2.0
        rem = find_shamela_pids(home)
        while rem and time.monotonic() < deadline2:
            time.sleep(0.25)
            rem = find_shamela_pids(home)
    closed = len(initial) - len(rem)
    if log:
        if not rem:
            log(f"تم إغلاق {closed} عملية للشاملة" + (" (إنهاء قسري لأنها كانت عالقة في الخلفية)." if forced else "."))
        else:
            log(f"تنبيه: بقيت {len(rem)} عملية للشاملة لم تُغلق.")
    return {"found": len(initial), "closed": closed, "remaining": len(rem), "forced": forced}


FOOT_REF = re.compile(r"[\[(]\s*(\d+)\s*[\])]")
FOOT_LINE = re.compile(r"^(\s*)[\[(]\s*(\d+)\s*[\])]")


def convert_footnotes(body, foot):
    """يحول إحالات الهوامش (1) أو [1] إلى صيغة الشاملة الجديدة (¬1)."""
    if not foot:
        return body, foot
    numbers = set()

    def foot_sub(match):
        numbers.add(match.group(2))
        return f"{match.group(1)}(¬{match.group(2)})"

    foot = "\r".join(FOOT_LINE.sub(foot_sub, line) for line in foot.split("\r"))
    if numbers and body:
        body = FOOT_REF.sub(lambda m: f"(¬{m.group(1)})" if m.group(1) in numbers else m.group(0), body)
    return body, foot


_SPLIT_FOOT_RE = re.compile(r"\r?_{5,}\r")


def split_foot(text):
    """يفصل المتن عن الهامش عند سطر من الشرطات السفلية ___ ."""
    text = normalize_newlines(text)
    if "_____" in text:
        match = _SPLIT_FOOT_RE.search(text)
        if match:
            return text[:match.start()].rstrip("\r"), text[match.end():].strip("\r")
    return text, ""


class BookData:
    """صورة موحدة للكتاب قبل كتابته في قاعدة الشاملة."""

    def __init__(self):
        self.name = ""
        self.author_name = ""
        self.author_bio = ""
        self.death = None  # سنة الوفاة الهجرية
        self.bibliography = ""
        self.printed = 2  # 1 = موافق للمطبوع
        self.pages = []   # [{'body','foot','part','page','number'}]
        self.titles = []  # [{'page': رقم الصفحة (من 0), 'level', 'text'}] مرتبة

    def add_page(self, body, foot="", part=None, page=None, number=None):
        self.pages.append({"body": body, "foot": foot, "part": part, "page": page, "number": number})
        return len(self.pages) - 1


# ---------------------------------------------------------------------------
# قارئ ملفات bok (قاعدة Access من الشاملة 3)
# ---------------------------------------------------------------------------


_FIX_BOK_AR_RE = re.compile("[\u0600-\u06ff]")


def fix_bok_text(value):
    """نصوص bok مخزنة بترميز cp1256 ويقرؤها access_parser حرفاً حرفاً."""
    if not isinstance(value, str) or not value:
        return value
    if _FIX_BOK_AR_RE.search(value):
        return value
    try:
        return value.encode("latin1").decode("cp1256", errors="replace")
    except UnicodeEncodeError:
        raw = bytearray()
        for ch in value:
            code = ord(ch)
            if code < 256:
                raw.append(code)
            else:
                try:
                    raw += ch.encode("cp1252")
                except UnicodeEncodeError:
                    raw += b"?"
        return raw.decode("cp1256", errors="replace")


def read_bok(path, convert_notes=True, log=print):
    try:
        from access_parser import AccessParser
    except ImportError:
        raise RuntimeError(f'مكتبة access-parser غير مثبتة في بايثون الذي يشغّل الأداة ({sys.executable}).\n'
                           f'شغّل setup.bat، أو نفّذ:  "{sys.executable}" -m pip install access-parser')
    import logging
    logging.getLogger("access_parser").setLevel(logging.CRITICAL)

    db = AccessParser(path)
    tables = [t for t in db.catalog if not t.startswith("MSys")]

    def table(name):
        data = db.parse_table(name)
        cols = list(data.keys())
        count = len(data[cols[0]]) if cols else 0
        return [{c: fix_bok_text(data[c][i]) for c in cols} for i in range(count)]

    book = BookData()
    main = table("Main")[0] if "Main" in tables else {}
    bk_id = main.get("BkId")
    pages_table = f"b{bk_id}" if f"b{bk_id}" in tables else ("book" if "book" in tables else None)
    titles_table = f"t{bk_id}" if f"t{bk_id}" in tables else ("title" if "title" in tables else None)
    if not pages_table:
        candidates = [t for t in tables if re.fullmatch(r"b\d+", t)]
        if not candidates:
            raise RuntimeError("لم يُعثر على جدول نصوص الكتاب داخل ملف bok")
        pages_table = candidates[0]
        titles_table = "t" + pages_table[1:] if "t" + pages_table[1:] in tables else None

    book.name = (main.get("Bk") or os.path.splitext(os.path.basename(path))[0]).strip()
    book.author_name = (main.get("Auth") or "").strip()
    book.author_bio = normalize_newlines(main.get("AuthInf") or "").strip()
    book.death = to_int(main.get("HigriD")) or to_int(main.get("AD"))
    book.bibliography = normalize_newlines(main.get("Betaka") or "").strip()
    if "موافق للمطبوع" in book.bibliography:
        book.printed = 1

    log(f"قراءة الصفحات من الجدول {pages_table} ...")
    rows = sorted(table(pages_table), key=lambda r: r.get("id") or 0)
    page_index = {}
    for row in rows:
        body, foot = split_foot(row.get("nass") or "")
        if convert_notes:
            body, foot = convert_footnotes(body, foot)
        part = row.get("part")
        part = str(part).strip() if part not in (None, "") else None
        idx = book.add_page(body, foot, part, to_int(row.get("page")), to_int(row.get("hno")))
        page_index[row.get("id")] = idx

    if titles_table:
        trows = table(titles_table)
        trows.sort(key=lambda r: (r.get("id") or 0, r.get("sub") or 0))
        sorted_ids = sorted(k for k in page_index if k is not None)
        for row in trows:
            text = re.sub(r"\s+", " ", normalize_newlines(row.get("tit") or "")).strip()
            if not text:
                continue
            pid = row.get("id")
            if pid not in page_index:  # صفحة محذوفة: أقرب صفحة تالية
                later = [p for p in sorted_ids if p >= (pid or 0)]
                if not later:
                    continue
                pid = later[0]
            book.titles.append({"page": page_index[pid], "level": row.get("lvl") or 1, "text": text})
        wrap_titles_in_text(book)
    log(f"عدد الصفحات: {len(book.pages)}، عدد العناوين: {len(book.titles)}")
    return book




def wrap_titles_in_text(book):
    """يحيط أول ظهور لنص العنوان في صفحته بوسم العنوان كما تفعل الشاملة."""
    for i, title in enumerate(book.titles, 1):
        page = book.pages[title["page"]]
        body = page["body"]
        pos = body.find(title["text"])
        if pos < 0 or "<span" in body[max(0, pos - 60):pos]:
            continue
        end = pos + len(title["text"])
        page["body"] = body[:pos] + title_span(i, body[pos:end]) + body[end:]


# ---------------------------------------------------------------------------
# قارئ ملفات txt
# ---------------------------------------------------------------------------

TXT_HELP = """قواعد ملف النص (txt):
• فاصل الصفحات: سطر فيه === أو حرف \\f (Form feed) أو [صفحة] / [صفحة 12]
  (يمكن تغيير التعبير النمطي)، وإن لم يوجد قُسِّم النص آلياً حسب حجم الصفحة.
• العناوين: الأسطر التي تبدأ بـ # (عنوان رئيس) و ## (فرعي) وهكذا.
• الهامش: ما بعد سطر من الشرطات السفلية _____ داخل الصفحة.
• السطر الذي يبدأ بـ @رقم_الجزء: 2 يغير رقم الجزء للصفحات التالية.
• بيانات الكتاب (اختيارية، في أي موضع): @اسم_الكتاب: ... و @المؤلف: ... و @سنة_الوفاة: 402"""

DEFAULT_TXT_PAGE_REGEX = r"^\s*(?:\f|={3,}|\[\s*صفحة\s*(\d*)\s*\])\s*$"


def read_text_file(path):
    raw = open(path, "rb").read()
    for enc in ("utf-8-sig", "utf-16") if raw[:2] in (b"\xff\xfe", b"\xfe\xff") else ("utf-8-sig", "cp1256"):
        try:
            return raw.decode(enc)
        except UnicodeDecodeError:
            continue
    return raw.decode("utf-8", errors="replace")


def read_txt(path, page_regex=DEFAULT_TXT_PAGE_REGEX, page_size=DEFAULT_PAGE_SIZE,
             auto_titles=False, convert_notes=True, log=print):
    text = read_text_file(path).replace("\r\n", "\n").replace("\r", "\n").replace("\f", "\n\f\n")
    lines = text.split("\n")
    breaker = re.compile(page_regex) if page_regex else None
    auto_title = re.compile(r"^\s*(?:باب|فصل|كتاب|مسألة|المبحث|المطلب|الفصل|الباب)\b")
    book = BookData()
    book.name = os.path.splitext(os.path.basename(path))[0]
    has_breaks = bool(breaker) and any(breaker.match(l) for l in lines)

    state = {"body": [], "foot": [], "in_foot": False, "part": None, "page": None, "size": 0}

    def flush():
        body, foot = clean_lines(state["body"]), clean_lines(state["foot"])
        if body or foot:
            if convert_notes:
                body, foot = convert_footnotes(body, foot)
            book.add_page(body, foot, state["part"], state["page"] or len(book.pages) + 1)
        state.update(body=[], foot=[], in_foot=False, size=0, page=None)

    for line in lines:
        match = breaker.match(line) if breaker else None
        if match:
            flush()
            if match.groups() and match.group(1):
                state["page"] = int(match.group(1))
            continue
        info = re.match(r"^\s*@(اسم_الكتاب|المؤلف|سنة_الوفاة)\s*:\s*(.+?)\s*$", line)
        if info:  # بيانات الكتاب (تُكتب عادة في أول الملف)
            if info.group(1) == "اسم_الكتاب":
                book.name = info.group(2)
            elif info.group(1) == "المؤلف":
                book.author_name = info.group(2)
            else:
                book.death = to_int(info.group(2))
            continue
        meta = re.match(r"^\s*@رقم_الجزء\s*:\s*(.+)$", line)
        if meta:
            flush()
            state["part"] = meta.group(1).strip()
            continue
        if re.match(r"^\s*_{5,}\s*$", line):
            state["in_foot"] = True
            continue
        if state["in_foot"]:
            state["foot"].append(line)
            continue
        heading = re.match(r"^\s*(#{1,6})\s*(.+?)\s*#*\s*$", line)
        level = None
        if heading:
            level, line = len(heading.group(1)), heading.group(2)
        elif auto_titles and auto_title.match(line) and len(line) < 120:
            level, line = 1, line.strip()
        if not has_breaks and state["size"] >= page_size and (level or not line.strip()):
            flush()
        if level:
            if not has_breaks and state["size"] > page_size // 3 and state["body"]:
                flush()  # العنوان الرئيس يبدأ صفحة جديدة في التقسيم الآلي
            book.titles.append({"page": len(book.pages), "level": level, "text": line})
            line = title_span(len(book.titles), line)
        state["body"].append(line)
        state["size"] += len(line)
    flush()
    # العناوين التي سجلت على صفحة فارغة تنقل إلى الصفحة الأخيرة
    for t in book.titles:
        t["page"] = min(t["page"], max(len(book.pages) - 1, 0))
    log(f"عدد الصفحات: {len(book.pages)}، عدد العناوين: {len(book.titles)}")
    return book




# ---------------------------------------------------------------------------
# قارئ ملفات epub
# ---------------------------------------------------------------------------

BLOCK_TAGS = {"p", "div", "li", "tr", "blockquote", "section", "article", "header", "footer",
              "dd", "dt", "pre", "table", "ul", "ol", "figure", "figcaption", "aside", "nav", "body"}
HEADINGS = {"h1": 1, "h2": 2, "h3": 3, "h4": 4, "h5": 5, "h6": 6}
NOTE_TYPES = ("footnote", "endnote", "rearnote", "note")


class XhtmlBlocks(HTMLParser):
    """يحول صفحة xhtml إلى قائمة كتل: ('text'|'heading'|'note', نص, مستوى)."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.blocks = []
        self.buffer = []
        self.heading = None
        self.skip = 0
        self.note_depth = 0
        self.stack = []

    def _flush(self):
        text = re.sub(r"[ \t ]+", " ", "".join(self.buffer)).strip()
        self.buffer = []
        if not text:
            return
        if self.note_depth:
            self.blocks.append(("note", text, 0))
        elif self.heading:
            self.blocks.append(("heading", text, self.heading))
        else:
            self.blocks.append(("text", text, 0))

    def handle_starttag(self, tag, attrs):
        tag = tag.lower()
        attrs = dict(attrs)
        if tag in ("script", "style", "head"):
            self.skip += 1
            return
        kind = (attrs.get("epub:type") or "") + " " + (attrs.get("role") or "") + " " + (attrs.get("class") or "")
        is_note = any(t in kind.lower() for t in NOTE_TYPES) and tag in ("aside", "div", "section", "li", "p", "ol")
        if tag in BLOCK_TAGS or tag in HEADINGS or tag == "br" or is_note:
            self._flush()
        if tag in HEADINGS and not self.note_depth:
            self.heading = HEADINGS[tag]
        if tag not in ("br", "img", "hr", "meta", "link", "input"):
            self.stack.append((tag, is_note))
            if is_note:
                self.note_depth += 1

    def handle_endtag(self, tag):
        tag = tag.lower()
        if tag in ("script", "style", "head"):
            self.skip = max(0, self.skip - 1)
            return
        if tag in BLOCK_TAGS or tag in HEADINGS:
            self._flush()
        if tag in HEADINGS:
            self.heading = None
        while self.stack:
            open_tag, was_note = self.stack.pop()
            if was_note:
                self._flush()
                self.note_depth -= 1
            if open_tag == tag:
                break

    def handle_data(self, data):
        if not self.skip:
            self.buffer.append(data.replace("\n", " "))

    def close(self):
        super().close()
        self._flush()
        return self.blocks


def read_epub(path, page_size=DEFAULT_PAGE_SIZE, chapter_new_page=True, convert_notes=True,
              heading_styles=None, fixed=None, quran_opts=None, log=print):
    zf = zipfile.ZipFile(path)
    names = set(zf.namelist())
    container = zf.read("META-INF/container.xml").decode("utf-8", "replace")
    opf_path = re.search(r'full-path\s*=\s*"([^"]+)"', container).group(1)
    opf = zf.read(opf_path).decode("utf-8", "replace")
    base = posixpath.dirname(opf_path)

    def meta(tag):
        m = re.search(rf"<dc:{tag}[^>]*>(.*?)</dc:{tag}>", opf, re.S | re.I)
        return html.unescape(re.sub("<[^>]+>", "", m.group(1))).strip() if m else ""

    manifest = {}
    for m in re.finditer(r"<item\b([^>]*)/?>", opf, re.I):
        attrs = dict(re.findall(r'([\w:-]+)\s*=\s*"([^"]*)"', m.group(1)))
        if "id" in attrs and "href" in attrs:
            manifest[attrs["id"]] = attrs
    spine = re.findall(r'<itemref\b[^>]*idref\s*=\s*"([^"]+)"', opf, re.I)

    book = BookData()
    book.name = meta("title") or os.path.splitext(os.path.basename(path))[0]
    book.author_name = meta("creator")
    book.bibliography = "\r".join(x for x in (
        f"الكتاب: {book.name}", f"المؤلف: {book.author_name}" if book.author_name else "",
        f"الناشر: {meta('publisher')}" if meta("publisher") else "", meta("description")) if x)

    pages = []  # مسارات صفحات المتن بترتيبها
    for idref in spine:
        item = manifest.get(idref)
        if not item or "nav" in item.get("properties", ""):
            continue
        if "html" not in item.get("media-type", "html"):
            continue
        href = posixpath.normpath(posixpath.join(base, unquote(item["href"])))  # الروابط مرمزة %XX
        if href in names:
            pages.append(href)
    if not pages:
        raise RuntimeError("لم يُعثر على صفحات داخل ملف epub")

    if fixed is None:  # تصدير إنديزاين بتخطيط ثابت: كل صفحة xhtml = صفحة مطبوعة
        fixed = bool(re.search(r'rendition:layout"?[^>]*>\s*pre-paginated', opf)) or \
            "position:absolute" in zf.read(pages[0]).decode("utf-8", "replace")[:20000].replace(" ", "")
    if fixed:
        log("ملف epub بتخطيط ثابت (Fixed Layout): قراءة كل صفحة كما هي ...")
        read_fixed_layout(zf, pages, book, convert_notes, heading_styles, log, quran_opts)
        return book

    state = {"body": [], "foot": [], "size": 0}
    file_first_page = {}

    def flush():
        body, foot = clean_lines(state["body"]), clean_lines(state["foot"])
        if body or foot:
            book.add_page(body, foot, None, len(book.pages) + 1)
        state.update(body=[], foot=[], size=0)

    for href in pages:
        if chapter_new_page:
            flush()
        file_first_page[href] = len(book.pages)
        parser = XhtmlBlocks()
        parser.feed(zf.read(href).decode("utf-8", "replace"))
        for kind, text, level in parser.close():
            if kind == "note":
                state["foot"].append(text)
                continue
            if state["size"] >= page_size and kind != "note":
                flush()
            if kind == "heading":
                book.titles.append({"page": len(book.pages), "level": level, "text": text})
                text = title_span(len(book.titles), text)
            state["body"].append(text)
            state["size"] += len(text)
    flush()

    if not book.titles:  # لا عناوين في النص: نستعمل فهرس الكتاب (nav أو ncx)
        book.titles = epub_toc(zf, opf, manifest, base, file_first_page)
    for t in book.titles:
        t["page"] = min(t["page"], max(len(book.pages) - 1, 0))
    log(f"عدد الصفحات: {len(book.pages)}، عدد العناوين: {len(book.titles)}")
    return book




def epub_toc(zf, opf, manifest, base, file_first_page):
    titles = []
    ncx = next((m for m in manifest.values() if m.get("media-type") == "application/x-dtbncx+xml"), None)
    if not ncx:
        return titles
    ncx_path = posixpath.normpath(posixpath.join(base, unquote(ncx["href"])))
    data = zf.read(ncx_path).decode("utf-8", "replace")
    ncx_base = posixpath.dirname(ncx_path)
    depth = 0
    for token in re.finditer(r"<navPoint\b|</navPoint>|<text>(.*?)</text>|<content[^>]*src\s*=\s*\"([^\"]+)\"", data, re.S):
        s = token.group(0)
        if s.startswith("<navPoint"):
            depth += 1
        elif s.startswith("</navPoint"):
            depth -= 1
        elif token.group(1) is not None:
            label = html.unescape(re.sub(r"\s+", " ", token.group(1))).strip()
        elif token.group(2):
            href = posixpath.normpath(posixpath.join(ncx_base, unquote(token.group(2).split("#")[0])))
            if href in file_first_page and label:
                titles.append({"page": file_first_page[href], "level": max(depth, 1), "text": label})
    return titles


# ---------------------------------------------------------------------------
# epub بتخطيط ثابت (تصدير إنديزاين Fixed Layout): كل ملف xhtml = صفحة
# ---------------------------------------------------------------------------
# في هذا التصدير يُقسَّم كل سطر إلى مقاطع <span> بإحداثيات مطلقة (top/left) وبترتيب
# غير مطابق للقراءة العربية، فنعيد بناء النص: نجمع المقاطع في أسطر حسب top ثم نرتبها
# من اليمين إلى اليسار حسب left، ونعكس تسلسل الأرقام (734/1) لأنها تُكتب من اليسار.

PUA = "-"
NUMERIC_SPAN = re.compile(r"^[\d٠-٩۰-۹/.:\-]+$")
LINE_GAP = 150  # فرق top (بوحدات إنديزاين) الذي يفصل سطراً عن سطر؛ تباعد الأسطر ≥ 400
REF_MARK = "\x01{}\x02"
HEADING_NAME = re.compile(r"عنوان|عناوين|head|title|^h[1-6]\b", re.I)


class FixedPage(HTMLParser):
    """يجمع فقرات الصفحة: [{'cls', 'foot': هل في حاشية, 'note': معرف الحاشية, 'spans': [(top,left,text)]}]."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.paras = []
        self.cur = None
        self.span = None
        self.skip = 0
        self.in_aside = 0
        self.ref_id = None       # داخل رابط إحالة حاشية
        self.note_id = None      # معرف الحاشية الحالية (من رابط العودة)
        self.dom = 0

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag in ("head", "script", "style"):
            self.skip += 1
        elif tag == "aside":
            self.in_aside += 1
            self.note_id = None
        elif tag == "p":
            self.cur = {"cls": (a.get("class") or "").replace("ParaOverride-1", "").strip(),
                        "foot": bool(self.in_aside), "note": None, "spans": []}
            self.paras.append(self.cur)
        elif tag == "a":
            if "noteref" in (a.get("epub:type") or "") or a.get("role") == "doc-noteref":
                self.ref_id = (a.get("id") or "").strip() or None
            elif a.get("role") == "doc-backlink" and self.cur is not None:
                self.cur["note"] = (a.get("href") or "").lstrip("#")
                self.note_id = self.cur["note"]
        elif tag == "span" and self.cur is not None and not self.skip:
            style = a.get("style") or ""
            top = re.search(r"top:\s*(-?[\d.]+)px", style)
            left = re.search(r"left:\s*(-?[\d.]+)px", style)
            self.span = {"top": float(top.group(1)) if top else 0.0, "left": float(left.group(1)) if left else 0.0,
                         "text": [], "ref": self.ref_id}
        elif tag == "img":
            pass

    def handle_endtag(self, tag):
        if tag in ("head", "script", "style"):
            self.skip = max(0, self.skip - 1)
        elif tag == "aside":
            self.in_aside = max(0, self.in_aside - 1)
        elif tag == "a":
            self.ref_id = None
        elif tag == "span" and self.span is not None:
            s, self.span = self.span, None
            text = "".join(s["text"])
            if s["ref"]:
                text = REF_MARK.format(s["ref"])
            if text and self.cur is not None:
                self.dom += 1
                self.cur["spans"].append((s["top"], s["left"], text, self.dom))
        elif tag == "p":
            self.cur = None

    def handle_data(self, data):
        if self.span is not None:
            self.span["text"].append(data)

    # التعليمات <?ACE n?> هي أرقام آلية (ترقيم الحواشي/الصفحات) ولا نص فيها


def fixed_paragraph_text(spans):
    """يعيد ترتيب مقاطع فقرة إلى نص عربي بترتيب القراءة."""
    if not spans:
        return ""
    spans = sorted(spans, key=lambda s: s[0])
    lines, line = [], [spans[0]]
    for s in spans[1:]:
        if s[0] - line[-1][0] > LINE_GAP:
            lines.append(line)
            line = []
        line.append(s)
    lines.append(line)
    out = []
    for line in lines:
        line.sort(key=lambda s: (-s[1], -s[3]))  # اليمين أولاً؛ عند التساوي آخر مقطع في الملف أولاً
        pieces, run = [], []
        for s in line:
            if NUMERIC_SPAN.match(s[2]):
                run.append(s[2])
                continue
            if run:
                pieces.extend(reversed(run))  # الأرقام تُقرأ من اليسار
                run = []
            pieces.append(s[2])
        pieces.extend(reversed(run))
        out.append("".join(pieces))
    return " ".join(out)


QURAN_TAG_FIX = re.compile(r"\{آية#(\d+)\}(?:\s*/?\s*\{آية#(\d+)\})+")  # آية مقطعة إلى أجزاء
QURAN_REF = re.compile(r"\{آية#(\d+)\}((?:\s*\(\d+\))*)\s*\[\s*([^\[\]{}:：]+?)\s*[:：]\s*([^\[\]{}]+?)\s*\]")
QURAN_ANY = re.compile(r"\{آية#(\d+)(?: ([^:}]+):([^}]*))?\}")

# عدد آيات كل سورة (البسملة آية أولى في الفاتحة) — ترقيم الشاملة: رقم الآية العام = مجموع ما قبلها + رقمها
AYAH_COUNTS = [7, 286, 200, 176, 120, 165, 206, 75, 129, 109, 123, 111, 43, 52, 99, 128, 111, 110, 98, 135, 112, 78,
               118, 64, 77, 227, 93, 88, 69, 60, 34, 30, 73, 54, 45, 83, 182, 88, 75, 85, 54, 53, 89, 59, 37, 35, 38,
               29, 18, 45, 60, 49, 62, 55, 78, 96, 29, 22, 24, 13, 14, 11, 11, 18, 12, 12, 30, 52, 52, 44, 28, 28, 20,
               56, 40, 31, 50, 40, 46, 42, 29, 19, 36, 25, 22, 17, 19, 26, 30, 20, 15, 21, 11, 8, 8, 19, 5, 8, 8, 11,
               11, 8, 3, 9, 5, 4, 7, 3, 6, 3, 5, 4, 5, 6]
SURA_NAMES = ["الفاتحة", "البقرة", "آل عمران", "النساء", "المائدة", "الأنعام", "الأعراف", "الأنفال", "التوبة", "يونس",
              "هود", "يوسف", "الرعد", "إبراهيم", "الحجر", "النحل", "الإسراء", "الكهف", "مريم", "طه", "الأنبياء", "الحج",
              "المؤمنون", "النور", "الفرقان", "الشعراء", "النمل", "القصص", "العنكبوت", "الروم", "لقمان", "السجدة",
              "الأحزاب", "سبأ", "فاطر", "يس", "الصافات", "ص", "الزمر", "غافر", "فصلت", "الشورى", "الزخرف", "الدخان",
              "الجاثية", "الأحقاف", "محمد", "الفتح", "الحجرات", "ق", "الذاريات", "الطور", "النجم", "القمر", "الرحمن",
              "الواقعة", "الحديد", "المجادلة", "الحشر", "الممتحنة", "الصف", "الجمعة", "المنافقون", "التغابن", "الطلاق",
              "التحريم", "الملك", "القلم", "الحاقة", "المعارج", "نوح", "الجن", "المزمل", "المدثر", "القيامة", "الإنسان",
              "المرسلات", "النبأ", "النازعات", "عبس", "التكوير", "الانفطار", "المطففين", "الانشقاق", "البروج", "الطارق",
              "الأعلى", "الغاشية", "الفجر", "البلد", "الشمس", "الليل", "الضحى", "الشرح", "التين", "العلق", "القدر",
              "البينة", "الزلزلة", "العاديات", "القارعة", "التكاثر", "العصر", "الهمزة", "الفيل", "قريش", "الماعون",
              "الكوثر", "الكافرون", "النصر", "المسد", "الإخلاص", "الفلق", "الناس"]
SURA_ALIASES = {"براءة": 9, "بني إسرائيل": 17, "المؤمن": 40, "حم السجدة": 41, "السجدة": 32, "الم السجدة": 32,
                "القتال": 47, "الملائكة": 35, "الدهر": 76, "الإنسان": 76, "التوحيد": 112, "الإخلاص": 112, "المعوذتين": 114}
BASMALA = "بسم الله الرحمن الرحيم"


def _sura_key(name):
    name = re.sub(r"[ً-ْٰـ]", "", name)
    name = re.sub(r"^\s*سورة\s+", "", name.strip())
    name = name.translate(str.maketrans("أإآٱىة", "اااايه"))
    return re.sub(r"\s+", " ", name).strip()


SURA_INDEX = {}
for _i, _n in enumerate(SURA_NAMES, 1):
    SURA_INDEX[_sura_key(_n)] = _i
for _n, _i in SURA_ALIASES.items():
    SURA_INDEX.setdefault(_sura_key(_n), _i)


def find_sura(name):
    key = _sura_key(name)
    for k in (key, "ال" + key, key[2:] if key.startswith("ال") else key, key.replace(" ", "")):
        if k in SURA_INDEX:
            return SURA_INDEX[k]
        for n, i in SURA_INDEX.items():
            if n.replace(" ", "") == k.replace(" ", ""):
                return i
    return None


class QuranText:
    """نص الآيات {(سورة، آية): نص}: من فهرس aya في الشاملة، أو من ملف quran.docx."""

    def __init__(self, home=None, docx=None, log=print):
        home = home or HOME
        self.verses = {}
        self.partials = []  # الاقتباسات الجزئية المحتملة التي وُضعت فيها الآية كاملة، للمراجعة
        self.source = ""
        try:
            self._from_shamela(home)
            self.source = "فهرس aya في الشاملة"
        except Exception as e:
            log(f"تعذر قراءة آيات الشاملة ({e}).")
        if len(self.verses) < 6236:
            docx = docx or os.path.join(SCRIPT_DIR, "quran.docx")
            if os.path.isfile(docx):
                self._from_docx(docx)
                self.source = "ملف " + os.path.basename(docx)
        if not self.verses:
            raise RuntimeError("لا مصدر لنص القرآن (لا فهرس aya ولا quran.docx)")
        log(f"مصدر الآيات: {self.source} ({len(self.verses)} آية)")

    def _from_shamela(self, home):
        bridge = JavaLuceneBridge.get(home)
        bases, total = [], 0
        for c in AYAH_COUNTS:
            bases.append(total)
            total += c
        for gid, body in bridge.read_aya():
            sura = next(s for s in range(114, 0, -1) if bases[s - 1] < gid)
            self.verses[(sura, gid - bases[sura - 1])] = body

    def _from_docx(self, path):
        with zipfile.ZipFile(path) as z:
            xml = z.read("word/document.xml").decode("utf-8", "replace")
        sura = 0
        for para in re.findall(r"<w:p[ >].*?</w:p>", xml, re.S):
            text = html.unescape(re.sub(r"<[^>]+>", "", para)).strip()
            head = re.match(r"^سورة\s+(.+?)\s*(?:القرآن الكريم\s*:)?$", text)
            if head and not re.search(r"\(\d+\)", text):
                sura = find_sura(head.group(1)) or sura
                continue
            if sura:
                parts = re.split(r"\((\d+)\)", text)
                for k in range(0, len(parts) - 1, 2):
                    body = parts[k].strip()
                    if int(parts[k + 1]) == 1 and sura not in (1, 9):
                        body = body.replace(BASMALA, "").strip()
                    self.verses.setdefault((sura, int(parts[k + 1])), body)

    def lookup(self, name, spec, words_hint=0, partial="full", where=""):
        """نص الآيات المشار إليها، أو None إن تعذر أو كان المقتبس جزءاً من الآية."""
        sura = find_sura(name)
        nums = [int(x) for x in re.findall(r"\d+", spec.translate(str.maketrans("٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹", "01234567890123456789")))]
        if not sura or not nums:
            return None
        lo, hi = min(nums), max(nums)  # الاتجاه العربي يقلب الأرقام: «3-1» تعني 1-3
        if hi > AYAH_COUNTS[sura - 1] or hi - lo > 30:
            return None
        parts = [self.verses.get((sura, a)) for a in range(lo, hi + 1)]
        if not all(parts):
            return None
        text = " ".join(parts)
        total = len(text.split())
        if words_hint and words_hint < 0.8 * total:  # المقتبس جزء من الآية على الأرجح، وموضعه فيها غير معروف
            if partial == "tag":
                return None
            self.partials.append((where, name.strip(), spec.strip(), words_hint, total))
        return "﴿%s﴾ [%s: %s]" % (text, name.strip(), str(lo) if lo == hi else f"{lo}-{hi}")


def finalize_verse_tags(text, quran, partial="full", where=""):
    """يستبدل وسوم {آية#ن السورة:رقم} بنص الآية، وإلا يبقيها {آية السورة:رقم}."""
    def sub(m):
        words, name, spec = int(m.group(1)), m.group(2), m.group(3)
        if not name:
            return "{آية}"
        if quran:
            found = quran.lookup(name, spec, words, partial, where)
            if found:
                return found
        return "{آية %s:%s}" % (name, spec)
    return QURAN_ANY.sub(sub, text)


def clean_quran_glyphs(text, stats):
    """خطوط المصحف (QCF) ترمز الكلمات برموز PUA لا يمكن استخراجها؛ نضع مكان الآية {آية#ن}
    (ن = عدد الرموز)، وإن تلاها [السورة:رقم] صار {آية#ن السورة:رقم} ثم تحل محله finalize_verse_tags."""
    text = text.replace("", "﴿").replace("", "﴾")  # أقواس الآية في خطوط المصحف
    if not re.search(f"[{PUA}]", text):
        return text

    def count(s):
        return len(re.findall("[%s]" % PUA, s))

    def tag(m):
        stats["verses"] += 1
        return "{آية#%d}" % count(m.group(0))

    def verse(m):  # إحالات الحواشي (2) داخل الآية تبقى خارجها
        stats["verses"] += 1
        return "{آية#%d}" % count(m.group(0)) + "".join(re.findall(r"\(\d+\)", m.group(0)))
    text = re.sub("[ﱞ-ﱣ]", "", text)  # علامات تشكيل قرآنية شاردة
    text = re.sub("﴿(?:[\\s%s/]|\\(\\d+\\)|\\{آية#\\d+\\})*﴾" % PUA, verse, text)
    text = re.sub("[%s](?:[\\s%s])*[%s]" % (PUA, PUA, PUA), tag, text)  # جمل قرآنية بلا أقواس
    text = re.sub("[%s]" % PUA, "", text)  # زخارف مفردة
    text = text.replace("﴿", "").replace("﴾", "")
    text = QURAN_TAG_FIX.sub(lambda m: "{آية#%d}" % sum(int(x) for x in re.findall(r"#(\d+)", m.group(0))), text)
    return QURAN_REF.sub(lambda m: "{آية#%s %s:%s}%s" % (m.group(1), m.group(3).strip(), re.sub(r"\s+", "", m.group(4)),
                                                         re.sub(r"\s+", "", m.group(2))), text)


def heading_level(cls, styles):
    """مستوى العنوان من اسم نمط الفقرة؛ 0 إن لم يكن عنواناً."""
    for name in cls.split():
        if name in styles:
            return styles[name]
    if styles:  # حُددت الأنماط صراحة: لا اكتشاف آلي
        return 0
    for name in cls.split():
        if HEADING_NAME.search(name):
            digit = re.search(r"(\d)\s*$", name)
            if digit:
                return max(1, min(6, int(digit.group(1))))
            return 2 if re.search(r"جانب|فرع|sub|side", name, re.I) else 1
    return 0


def parse_heading_styles(spec):
    """'عنوان-وسط-عريض=1,عنوان-جانبي-عريض=2' → {اسم النمط: مستوى}."""
    if isinstance(spec, dict) or not spec:
        return spec or {}
    styles = {}
    for part in re.split(r"[,،;]", spec):
        if "=" in part:
            name, level = part.rsplit("=", 1)
            styles[name.strip()] = int(level)
    return styles


def read_fixed_layout(zf, pages, book, convert_notes, heading_styles, log, quran_opts=None):
    styles = parse_heading_styles(heading_styles)
    stats = {"verses": 0}
    qo = {"lookup": True, "partial": "full", "docx": None, "home": HOME}
    qo.update(quran_opts or {})
    quran_cache = []

    def fin(text):  # يحل وسوم الآيات بنصها من قاعدة الشاملة
        if "{آية#" not in text:
            return text
        if qo["lookup"] and not quran_cache:
            try:
                quran_cache.append(QuranText(qo["home"], qo["docx"], log))
            except Exception as e:
                log(f"تعذر تحميل نص القرآن: {e}")
                qo["lookup"] = False
        return finalize_verse_tags(text, quran_cache[0] if quran_cache else None, qo["partial"], f"ص {len(book.pages) + 1}")
    seen_styles = {}
    for href in pages:
        parser = FixedPage()
        parser.feed(zf.read(href).decode("utf-8", "replace"))
        body_paras, notes, ms_marks, order = [], {}, [], []
        for p in parser.paras:
            text = fixed_paragraph_text(p["spans"])
            text = re.sub(r"[ \t ​]+", " ", text).strip()
            if not text:
                continue
            if p["foot"]:
                notes.setdefault(p["note"], []).append(text)
                continue
            seen_styles[p["cls"]] = seen_styles.get(p["cls"], 0) + 1
            if "المخطوط" in p["cls"]:  # رقم صفحة المخطوط (49/ب)
                ms_marks.append("[" + text.strip("() ") + "]")
                continue
            text = re.sub(r"^(\d+)\)", r"(\1)", text)  # «(2)» في أول الفقرة يفقد قوسه الأول في التصدير
            body_paras.append((text, heading_level(p["cls"], styles)))

        # ترقيم الحواشي بحسب ظهور إحالاتها في المتن (يعاد من 1 في كل صفحة)
        ref_numbers = {}  # معرف الإحالة (footnote-058) → رقمها في الصفحة
        for text, _ in body_paras:
            for rid in re.findall("\x01(.*?)\x02", text):
                ref_numbers.setdefault(rid, len(ref_numbers) + 1)

        def sub_ref(m):
            return str(ref_numbers.get(m.group(1), "؟"))

        body_lines, titles_here = [], []
        for text, level in body_paras:
            if level:  # نص العنوان في الفهرس بلا إحالات الحواشي
                plain = re.sub(r"\(\s*\)", "", re.sub("\x01(.*?)\x02", "", text))
                plain = fin(clean_quran_glyphs(plain, stats))
                titles_here.append((len(body_lines), level, re.sub(r"\s+", " ", plain).strip()))
            text = re.sub("\x01(.*?)\x02", sub_ref, text)
            text = fin(clean_quran_glyphs(text, stats))
            body_lines.append(text)
        foot_lines = []
        for key, lines in notes.items():
            n = ref_numbers.get(key)
            if n is None:
                n = len(ref_numbers) + len(foot_lines) + 1
            joined = fin(clean_quran_glyphs(" ".join(lines), stats))
            foot_lines.append((n, f"({n}) {joined}"))
        foot_lines.sort()

        body_lines = ms_marks + body_lines
        shift = len(ms_marks)
        if not any(body_lines) and not foot_lines:
            continue  # صفحة صور فقط (غلاف…)
        body = "\r".join(body_lines)
        foot = "\r".join(t for _, t in foot_lines)
        if convert_notes:
            body, foot = convert_footnotes(body, foot)
        idx = book.add_page(body, foot, None, len(book.pages) + 1)
        page = book.pages[idx]
        for _, level, text in titles_here:
            if not text:
                continue
            book.titles.append({"page": idx, "level": level, "text": text})
            pos = page["body"].find(text)
            if pos >= 0:
                page["body"] = page["body"][:pos] + title_span(len(book.titles), text) + page["body"][pos + len(text):]
    log("أنماط الفقرات الموجودة (العدد): " + "، ".join(f"{k or '—'}={v}" for k, v in seen_styles.items()))
    used = sorted({c for c in seen_styles if heading_level(c, styles)})
    log("أنماط العناوين المعتمدة: " + ("، ".join(used) if used else "لا شيء (استعمل --heading-styles)"))
    if stats["verses"]:
        log(f"تنبيه: {stats['verses']} موضع قرآني بخط المصحف الرمزي (QCF) لا يمكن استخراج نصه؛ "
            + ("وُضع نصها من الشاملة بحسب التخريج [السورة:رقم]." if qo["lookup"] else "استبدلت بها {آية السورة:رقم}.")
            + " ما تعذر حله أو كان جزءاً من آية بقي {آية السورة:رقم} للمراجعة.")
    if quran_cache and quran_cache[0].partials:
        log(f"مراجعة: {len(quran_cache[0].partials)} موضعاً يبدو المقتبس فيه جزءاً من الآية (وُضعت الآية كاملة، "
            "قصّها يدوياً إن لزم):")
        for where, name, spec, n, total in quran_cache[0].partials:
            log(f"   {where}: [{name}:{spec}] — رموز المقتبس {n} من نحو {total} كلمة")
    log(f"عدد الصفحات: {len(book.pages)}، عدد العناوين: {len(book.titles)}")


# ---------------------------------------------------------------------------
# قارئ ملفات pdf (يحتاج pypdf:  pip install pypdf)
# ---------------------------------------------------------------------------

AR_COMMON = ("الله", "من", "في", "على", "أن", "إلى", "الذي", "هذا", "ما", "لا", "قال", "عن")


def _ar_score(text):
    return sum(len(re.findall(rf"(?<![ء-ي]){w}(?![ء-ي])", text)) for w in AR_COMMON)


def _visual_to_logical(line):
    try:
        from bidi.algorithm import get_display
        return get_display(line)
    except Exception:
        return line[::-1]


def _pdf_page_lines(page):
    """أسطر صفحة pdf من pypdf: نص وحجم خط وعريض وموضع رأسي وكتلة تقريبية،
    بالصورة نفسها التي كان يعطيها PyMuPDF لمنطق التصنيف التالي."""
    height = float(page.mediabox.height) or 1.0
    frags = []

    def visitor(text, cm, tm, font_dict, font_size):
        if not text or not text.strip():
            return
        scale = (cm[0] ** 2 + cm[1] ** 2) ** 0.5 or 1.0
        x = tm[4] * cm[0] + tm[5] * cm[2] + cm[4]
        y = tm[4] * cm[1] + tm[5] * cm[3] + cm[5]
        base = ""
        try:
            base = str(font_dict.get("/BaseFont", "")) if font_dict else ""
        except Exception:
            base = ""
        frags.append({"text": text, "size": round(float(font_size) * scale, 1),
                      "bold": "Bold" in base, "x": x, "y": y})

    page.extract_text(visitor_text=visitor)
    # تجميع الشظايا في أسطر بحسب القرب الرأسي، من أعلى الصفحة إلى أسفلها
    frags.sort(key=lambda f: (-f["y"], f["x"]))
    grouped = []
    for f in frags:
        if grouped and abs(grouped[-1]["y"] - f["y"]) <= max(2.0, f["size"] * 0.4):
            grouped[-1]["parts"].append(f)
        else:
            grouped.append({"y": f["y"], "parts": [f]})
    out, block, prev_y, prev_size = [], 0, None, None
    for ln in grouped:
        parts = sorted(ln["parts"], key=lambda f: f["x"])
        text = unicodedata.normalize("NFKC", "".join(p["text"] for p in parts)).strip()
        if not text:
            continue
        size = max(p["size"] for p in parts)
        if prev_y is not None and prev_y - ln["y"] > max(prev_size, size) * 1.9:
            block += 1
        out.append({"text": text, "size": size, "bold": any(p["bold"] for p in parts),
                    "y": 1.0 - (ln["y"] / height), "block": block})
        prev_y, prev_size = ln["y"], size
    return out


def read_pdf(path, rtl="auto", convert_notes=True, log=print):
    try:
        from pypdf import PdfReader
    except ImportError:
        raise RuntimeError("قراءة pdf تحتاج مكتبة pypdf: pip install pypdf")
    try:
        reader = PdfReader(path)
        if reader.is_encrypted:
            reader.decrypt("")
    except Exception as e:
        raise RuntimeError(f"تعذر فتح ملف pdf: {e}")
    book = BookData()
    meta = reader.metadata
    book.name = ((meta.title if meta else "") or "").strip() or os.path.splitext(os.path.basename(path))[0]
    book.author_name = ((meta.author if meta else "") or "").strip()

    raw_pages, sizes = [], {}
    for page in reader.pages:
        lines = _pdf_page_lines(page)
        for l in lines:
            sizes[l["size"]] = sizes.get(l["size"], 0) + len(l["text"])
        raw_pages.append(lines)
    if not sizes:
        raise RuntimeError("لا يوجد نص في ملف pdf (قد يكون صوراً ممسوحة ضوئياً — يلزم OCR)")
    body_size = max(sizes, key=sizes.get)

    sample = "\n".join(l["text"] for p in raw_pages[:30] for l in p)
    reversed_text = False
    if rtl == "yes":
        reversed_text = True
    elif rtl == "auto":
        rev = "\n".join(l["text"][::-1] for p in raw_pages[:30] for l in p)
        reversed_text = _ar_score(rev) > _ar_score(sample) * 1.5
    log(f"حجم خط المتن: {body_size}، ترتيب النص في pdf: {'معكوس (سيُصحح)' if reversed_text else 'سليم'}")

    for lines in raw_pages:
        body, foot, cur, cur_block = [], [], [], None
        for l in lines:
            text = _visual_to_logical(l["text"]) if reversed_text else l["text"]
            small = l["size"] <= body_size * 0.85 and l["y"] > 0.55
            if small:
                foot.append(re.sub(r"^\s*[\[(]?(\d+)[\])]?\s+", r"(\1) ", text))
                continue
            level = 0
            if len(text) < 150 and l["size"] >= body_size * 1.2:
                level = 1 if l["size"] >= body_size * 1.5 else 2
            if level:
                if cur:
                    body.append(" ".join(cur))
                    cur = []
                body.append((text, level))
                cur_block = None
                continue
            if cur_block is not None and l["block"] != cur_block and cur:
                body.append(" ".join(cur))
                cur = []
            cur_block = l["block"]
            cur.append(text)
        if cur:
            body.append(" ".join(cur))
        if not body and not foot:
            continue
        titles_here = [b for b in body if isinstance(b, tuple)]
        text_body = "\r".join(b[0] if isinstance(b, tuple) else b for b in body)
        text_foot = "\r".join(foot)
        if convert_notes:
            text_body, text_foot = convert_footnotes(text_body, text_foot)
        idx = book.add_page(text_body, text_foot, None, len(book.pages) + 1)
        for text, level in titles_here:
            book.titles.append({"page": idx, "level": level, "text": text})
            pos = book.pages[idx]["body"].find(text)
            if pos >= 0:
                b = book.pages[idx]["body"]
                book.pages[idx]["body"] = b[:pos] + title_span(len(book.titles), text) + b[pos + len(text):]
    log(f"عدد الصفحات: {len(book.pages)}، عدد العناوين: {len(book.titles)}")
    return book


def read_docx(path, page_size=DEFAULT_PAGE_SIZE, convert_notes=True, log=print):
    """قارئ ملفات Word (.docx) نقيّ بمكتبات بايثون القياسية (بلا أي مكتبات خارجية):
    يستخرج الفقرات والعناوين والجداول والحواشي السفلية والختامية، ويفصل الصفحات عند
    فواصل Word الصريحة/المحسوبة، وإلا قسّمها بالحجم المحدد (page_size)."""
    import xml.etree.ElementTree as ET
    if not zipfile.is_zipfile(path):
        raise RuntimeError("الملف ليس ملف Word (.docx) صالحاً.")
    W_NS = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
    DC_NS = "{http://purl.org/dc/elements/1.1/}"

    def _local(tag):
        return tag.split("}", 1)[-1] if "}" in tag else tag

    def _attr(el, name):
        return el.attrib.get(W_NS + name) if el is not None else None

    def _extract_note_map(zf, member):
        notes = {}
        if member not in zf.namelist():
            return notes
        try:
            root = ET.fromstring(zf.read(member))
        except Exception:
            return notes
        for note in root:
            if _local(note.tag) not in ("footnote", "endnote"):
                continue
            nid = _attr(note, "id")
            if nid is None:
                continue
            try:
                if int(nid) <= 0:
                    continue
            except ValueError:
                continue
            nt = _attr(note, "type")
            if nt in ("separator", "continuationSeparator", "continuationNotice"):
                continue
            paras = []
            for p in note.findall(W_NS + "p"):
                chunks = []
                for el in p.iter():
                    lt = _local(el.tag)
                    if lt == "t" and el.text:
                        chunks.append(el.text)
                    elif lt == "tab":
                        chunks.append("\t")
                    elif lt == "br":
                        chunks.append("\n")
                txt = "".join(chunks).strip()
                if txt:
                    paras.append(txt)
            if paras:
                notes[str(nid)] = "\r".join(paras)
        return notes

    def _heading_levels_from_styles(zf):
        levels = {}
        if "word/styles.xml" not in zf.namelist():
            return levels
        try:
            sroot = ET.fromstring(zf.read("word/styles.xml"))
        except Exception:
            return levels
        for st in sroot.findall(W_NS + "style"):
            if _attr(st, "type") != "paragraph":
                continue
            sid = _attr(st, "styleId") or ""
            name_el = st.find(W_NS + "name")
            sname = (_attr(name_el, "val") or "") if name_el is not None else ""
            lvl = None
            ppr = st.find(W_NS + "pPr")
            if ppr is not None:
                ol = ppr.find(W_NS + "outlineLvl")
                if ol is not None and _attr(ol, "val") is not None:
                    try:
                        ov = int(_attr(ol, "val"))
                        if 0 <= ov <= 5:
                            lvl = ov + 1
                    except ValueError:
                        pass
            if lvl is None:
                m = re.match(r"(?:heading|عنوان)\s*([1-6])$", sname.strip(), re.I)
                if not m:
                    m = re.match(r"heading([1-6])$", sid.strip(), re.I)
                if m:
                    lvl = int(m.group(1))
            if lvl and sid:
                levels[sid] = lvl
        return levels

    def _meta_from_core(zf):
        title, author = "", ""
        if "docProps/core.xml" in zf.namelist():
            try:
                croot = ET.fromstring(zf.read("docProps/core.xml"))
                te = croot.find(DC_NS + "title")
                ce = croot.find(DC_NS + "creator")
                if te is not None and te.text:
                    title = te.text.strip()
                if ce is not None and ce.text:
                    author = ce.text.strip()
            except Exception:
                pass
        return title, author

    book = BookData()
    book.name = os.path.splitext(os.path.basename(path))[0]
    with zipfile.ZipFile(path, "r") as zf:
        if "word/document.xml" not in zf.namelist():
            raise RuntimeError("ملف docx لا يحتوي على word/document.xml.")
        core_title, core_author = _meta_from_core(zf)
        if core_title:
            book.name = core_title
        if core_author:
            book.author_name = core_author
        style_levels = _heading_levels_from_styles(zf)
        fn_map = _extract_note_map(zf, "word/footnotes.xml")
        en_map = _extract_note_map(zf, "word/endnotes.xml")
        doc_root = ET.fromstring(zf.read("word/document.xml"))

    body_el = doc_root.find(W_NS + "body")
    if body_el is None:
        raise RuntimeError("مستند Word فارغ.")

    # استخراج العناصر المتتابعة: فقرات وجداول وفواصل صفحات
    pages = []  # [{"body": [str|(lvl, txt)], "notes": [str]}]
    cur_body, cur_notes = [], []
    has_explicit_breaks = False

    def _flush_page():
        if cur_body or cur_notes:
            pages.append({"body": list(cur_body), "notes": list(cur_notes)})
            cur_body.clear()
            cur_notes.clear()

    def _parse_paragraph(p_el):
        nonlocal has_explicit_breaks
        lvl = 0
        ppr = p_el.find(W_NS + "pPr")
        if ppr is not None:
            if ppr.find(W_NS + "pageBreakBefore") is not None:
                pb = ppr.find(W_NS + "pageBreakBefore")
                pv = (_attr(pb, "val") or "1").lower()
                if pv not in ("0", "false", "off"):
                    has_explicit_breaks = True
                    _flush_page()
            ol = ppr.find(W_NS + "outlineLvl")
            if ol is not None and _attr(ol, "val") is not None:
                try:
                    ov = int(_attr(ol, "val"))
                    if 0 <= ov <= 5:
                        lvl = ov + 1
                except ValueError:
                    pass
            if not lvl:
                ps = ppr.find(W_NS + "pStyle")
                sid = _attr(ps, "val") if ps is not None else ""
                if sid and sid in style_levels:
                    lvl = style_levels[sid]
        parts = []
        p_notes = []
        for el in p_el.iter():
            lt = _local(el.tag)
            if lt == "t" and el.text:
                parts.append(el.text)
            elif lt == "tab":
                parts.append("\t")
            elif lt == "br":
                if (_attr(el, "type") or "").lower() == "page":
                    has_explicit_breaks = True
                    seg = "".join(parts).strip()
                    if seg:
                        cur_body.append((lvl, seg) if lvl and len(seg) < 200 else seg)
                    if p_notes:
                        cur_notes.extend(p_notes)
                        p_notes.clear()
                    parts.clear()
                    _flush_page()
                else:
                    parts.append("\n")
            elif lt == "lastRenderedPageBreak":
                has_explicit_breaks = True
                seg = "".join(parts).strip()
                if seg:
                    cur_body.append((lvl, seg) if lvl and len(seg) < 200 else seg)
                if p_notes:
                    cur_notes.extend(p_notes)
                    p_notes.clear()
                parts.clear()
                _flush_page()
            elif lt == "footnoteReference":
                nid = _attr(el, "id")
                if nid and str(nid) in fn_map:
                    num = len(cur_notes) + len(p_notes) + 1
                    parts.append(f"(¬{num})" if convert_notes else f"({num})")
                    p_notes.append((f"(¬{num}) " if convert_notes else f"({num}) ") + fn_map[str(nid)])
            elif lt == "endnoteReference":
                nid = _attr(el, "id")
                if nid and str(nid) in en_map:
                    num = len(cur_notes) + len(p_notes) + 1
                    parts.append(f"(¬{num})" if convert_notes else f"({num})")
                    p_notes.append((f"(¬{num}) " if convert_notes else f"({num}) ") + en_map[str(nid)])
        txt = "".join(parts).strip()
        if txt:
            cur_body.append((lvl, txt) if lvl and len(txt) < 200 else txt)
        if p_notes:
            cur_notes.extend(p_notes)

    for child in body_el:
        ct = _local(child.tag)
        if ct == "p":
            _parse_paragraph(child)
        elif ct == "tbl":
            for tr in child.findall(W_NS + "tr"):
                cells = []
                for tc in tr.findall(W_NS + "tc"):
                    ctxt = []
                    for p in tc.findall(W_NS + "p"):
                        chunks = [el.text for el in p.iter() if _local(el.tag) == "t" and el.text]
                        s = "".join(chunks).strip()
                        if s:
                            ctxt.append(s)
                    cells.append(" ".join(ctxt))
                row_txt = " | ".join(c for c in cells if c)
                if row_txt:
                    cur_body.append(row_txt)
    _flush_page()

    if not pages:
        raise RuntimeError("ملف Word لا يحتوي على نص قابل للاستخراج.")

    # إن لم توجد فواصل صفحات في Word، قسّم الصفحات بالحجم المطلوب مع حفظ العناوين والحواشي
    if not has_explicit_breaks and len(pages) == 1 and page_size and page_size > 0:
        all_body = pages[0]["body"]
        all_notes = pages[0]["notes"]
        rechunked = []
        buf, cur_len = [], 0
        for item in all_body:
            txt = item[1] if isinstance(item, tuple) else item
            if buf and cur_len + len(txt) > page_size:
                rechunked.append({"body": buf, "notes": []})
                buf, cur_len = [], 0
            buf.append(item)
            cur_len += len(txt) + 1
        if buf:
            rechunked.append({"body": buf, "notes": []})
        if all_notes and rechunked:
            rechunked[-1]["notes"] = all_notes
        pages = rechunked

    for pg in pages:
        body_lines = []
        titles_here = []
        for item in pg["body"]:
            if isinstance(item, tuple):
                lvl, txt = item
                titles_here.append((lvl, txt))
                body_lines.append(txt)
            else:
                body_lines.append(item)
        text_body = "\r".join(body_lines)
        text_foot = "\r".join(pg["notes"])
        if not text_body.strip() and not text_foot.strip():
            continue
        idx = book.add_page(text_body, text_foot, None, len(book.pages) + 1)
        for lvl, txt in titles_here:
            book.titles.append({"page": idx, "level": lvl, "text": txt})
            pos = book.pages[idx]["body"].find(txt)
            if pos >= 0:
                b = book.pages[idx]["body"]
                book.pages[idx]["body"] = b[:pos] + title_span(len(book.titles), txt) + b[pos + len(txt):]

    log(f"Word (.docx) — عدد الصفحات: {len(book.pages)}، عدد العناوين: {len(book.titles)}")
    return book




# ---------------------------------------------------------------------------
# جسر Lucene: عملية جافا مستمرة (shamela_indexer.jar) ببروتوكول JSON-Lines
# يستعمل java.exe ومكتبات Lucene المرفقة مع الشاملة نفسها على جهاز المستخدم؛
# لا تُضمَّن أي مكتبة من مكتبات الشاملة في هذه الأداة ولا في ملفها التنفيذي.
# ---------------------------------------------------------------------------

def _os_is_64bit():
    arch = (os.environ.get("PROCESSOR_ARCHITEW6432") or platform.machine() or "").upper()
    return arch in ("AMD64", "X86_64", "ARM64", "IA64")


def _find_java_exe(home):
    """java.exe داخل مجلد الشاملة: 64-بت بذاكرة 2g على نظام 64-بت، وإلا 32-بت بذاكرة 768m.
    يعيد (مسار java.exe، حد الذاكرة) أو (None, None)."""
    tries = []
    if _os_is_64bit():
        tries.append((os.path.join(home, "app", "win", "64", "jre", "*", "bin", "java.exe"), "-Xmx2g"))
    tries.append((os.path.join(home, "app", "win", "32", "jre", "*", "bin", "java.exe"), "-Xmx768m"))
    if not _os_is_64bit():
        tries.append((os.path.join(home, "app", "win", "64", "jre", "*", "bin", "java.exe"), "-Xmx768m"))
    for pattern, xmx in tries:
        found = sorted(glob.glob(pattern), reverse=True)
        if found:
            return found[0], xmx
    return None, None


def _lucene_jars(home):
    jar_dirs = sorted((d for d in glob.glob(os.path.join(home, "app", "lucene", "*"))
                       if glob.glob(os.path.join(d, "lucene-core-*.jar"))), reverse=True)
    if not jar_dirs:
        raise RuntimeError("لم يُعثر على مكتبات Lucene في app/lucene داخل مجلد الشاملة")
    return sorted(glob.glob(os.path.join(jar_dirs[0], "*.jar")))


def _indexer_jar_path():
    if getattr(sys, "frozen", False):
        return os.path.join(getattr(sys, "_MEIPASS", SCRIPT_DIR), "shamela_indexer.jar")
    return os.path.join(SCRIPT_DIR, "shamela_indexer.jar")


class JavaLuceneBridge:
    """عملية جافا واحدة مشتركة لكل مجلد شاملة: فهرسة وحذف وقراءة وثائق وآيات،
    بطلبات JSON سطراً سطراً عبر stdin/stdout بترميز UTF-8. مخزن الجذور (جدول
    roots في database/service/S2.db بترميز cp1256) يقرؤه بايثون ويمرره للجسر
    عند البدء، والجذور الجديدة التي يحسبها محلل الخليل تعود مع كل commit
    وclose ليحفظها بايثون في S2.db — كما كانت تفعل نسخة JPype تماماً."""

    _shared = {}
    _shared_lock = threading.Lock()

    @classmethod
    def get(cls, home, log=print):
        key = os.path.normcase(os.path.abspath(home))
        with cls._shared_lock:
            bridge = cls._shared.get(key)
            if bridge is None:
                bridge = cls(home, log)
                cls._shared[key] = bridge
            return bridge

    @classmethod
    def close_shared(cls, home=None):
        """يغلق جسر مجلد شاملة بعينه (أو كل الجسور) حتى لا تبقى ملفات القاعدة محجوبة."""
        with cls._shared_lock:
            if home is None:
                bridges = list(cls._shared.values())
            else:
                bridge = cls._shared.get(os.path.normcase(os.path.abspath(home)))
                bridges = [bridge] if bridge is not None else []
        for bridge in bridges:
            try:
                bridge.close()
            except Exception:
                pass

    def __init__(self, home, log=print):
        self.home = home
        self.log = log
        self._proc = None
        self._out_q = None
        self._lock = threading.Lock()
        self._stderr_tail = collections.deque(maxlen=60)
        atexit.register(self._close_quiet)

    # --- بدء العملية ---
    def _spawn(self, cmd):
        proc = subprocess.Popen(
            cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        out_q = queue.Queue()
        self._proc, self._out_q = proc, out_q
        threading.Thread(target=self._pump_stdout, args=(proc, out_q), daemon=True).start()
        threading.Thread(target=self._pump_stderr, args=(proc,), daemon=True).start()

    def _pump_stdout(self, proc, out_q):
        try:
            for raw in proc.stdout:
                out_q.put(raw)
        except Exception:
            pass
        out_q.put(None)

    def _pump_stderr(self, proc):
        try:
            for raw in proc.stderr:
                self._stderr_tail.append(raw.decode("utf-8", "replace").rstrip())
        except Exception:
            pass

    def _kill(self):
        proc, self._proc = self._proc, None
        if proc is not None:
            try:
                proc.kill()
            except Exception:
                pass

    def _stderr_text(self):
        return "\n".join(list(self._stderr_tail)[-8:])

    def _spawn_and_ping(self):
        """يشغّل عملية الجافا ويتحقق منها بـ ping، مع إعادة المحاولة بلا وحدة
        المتجهات إن رفضتها نسخة جافا قديمة. يعيد رد ping."""
        java, xmx = _find_java_exe(self.home)
        if not java:
            raise RuntimeError("لم يُعثر على java.exe داخل مجلد الشاملة (app/win)؛ "
                               "تأكد أن مجلد الشاملة 4 المختار صحيح وكامل")
        jar = _indexer_jar_path()
        if not os.path.isfile(jar):
            raise RuntimeError(f"لم يُعثر على جسر الفهرسة shamela_indexer.jar في: {jar}")
        classpath = os.pathsep.join([jar] + _lucene_jars(self.home))
        last_error = None
        for vector in (True, False):
            cmd = [java, xmx]
            if vector:
                cmd.append("--add-modules=jdk.incubator.vector")
            cmd += ["-Dfile.encoding=UTF-8", "-cp", classpath, "tool.ShamelaIndexer"]
            try:
                self._spawn(cmd)
                return self._request({"cmd": "ping"})
            except Exception as e:
                last_error = e
                self._kill()
        raise RuntimeError(f"تعذر تشغيل جسر الفهرسة بجافا الشاملة: {last_error}")

    def _start(self):
        self._spawn_and_ping()
        try:
            roots_file = self._write_roots_file()
            try:
                self._request({"cmd": "init", "home": self.home, "roots_file": roots_file})
            finally:
                try:
                    os.remove(roots_file)
                except OSError:
                    pass
        except BaseException:
            self._kill()
            raise

    def _ensure_started(self):
        if self._proc is None:
            self._start()
        elif self._proc.poll() is not None:
            # ماتت العملية دون إغلاق نظيف: لا إعادة تشغيل صامتة في منتصف عملية
            # (قد تضيع وثائق فهرسة غير محفوظة)؛ العملية التالية تبدأ من جديد.
            self._proc = None
            raise RuntimeError("توقفت عملية جافا للفهرسة فجأة. آخر رسائلها:\n" + self._stderr_text())

    def _request(self, payload):
        out_q = self._out_q
        line = json.dumps(payload, ensure_ascii=False).encode("utf-8") + b"\n"
        try:
            self._proc.stdin.write(line)
            self._proc.stdin.flush()
        except (BrokenPipeError, OSError) as e:
            raise RuntimeError(f"تعذر إرسال طلب إلى جسر الفهرسة: {e}")
        while True:
            try:
                raw = out_q.get(timeout=1.0)
                break
            except queue.Empty:
                if self._proc.poll() is not None:
                    raise RuntimeError("توقفت عملية جافا للفهرسة أثناء العمل. آخر رسائلها:\n"
                                       + self._stderr_text())
        if raw is None:
            raise RuntimeError("أغلقت عملية جافا للفهرسة الاتصال. آخر رسائلها:\n" + self._stderr_text())
        resp = json.loads(raw.decode("utf-8"))
        if not resp.get("ok"):
            raise RuntimeError(resp.get("error") or "خطأ غير معروف من جسر الفهرسة")
        return resp

    def _call(self, payload):
        with self._lock:
            self._ensure_started()
            return self._request(payload)

    # --- مخزن الجذور S2.db ---
    def _s2_path(self):
        return os.path.join(self.home, "database", "service", "S2.db")

    def _write_roots_file(self):
        roots = {}
        db = sqlite3.connect(self._s2_path())
        try:
            db.execute("PRAGMA journal_mode = WAL;")
            db.execute("CREATE TABLE IF NOT EXISTS roots (token BLOB, root BLOB);")
            db.execute("CREATE INDEX IF NOT EXISTS token_idx ON roots(token);")
            db.commit()
            skipped = 0
            for token_b, root_b in db.execute("SELECT token, root FROM roots"):
                try:
                    token = token_b.decode("cp1256") if isinstance(token_b, (bytes, bytearray)) else str(token_b)
                    root = root_b.decode("cp1256") if isinstance(root_b, (bytes, bytearray)) else root_b
                except (UnicodeDecodeError, AttributeError):
                    skipped += 1
                    continue
                if token not in roots:  # أول صف يفوز، كما في SELECT ... fetchone في الأصل
                    roots[token] = root
            if skipped:
                self.log(f"تنبيه: تُرك {skipped} جذراً في S2.db لتعذر فك ترميزه")
        finally:
            db.close()
        fd, path = tempfile.mkstemp(prefix="shamela_roots_", suffix=".json")
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            json.dump({"roots": roots}, fh, ensure_ascii=False)
        return path

    def _save_new_roots(self, new_roots):
        if not new_roots:
            return
        rows = []
        for token, root in new_roots:
            try:
                rows.append((token.encode("cp1256"),
                             root.encode("cp1256") if root else None))
            except (UnicodeEncodeError, AttributeError):
                continue
        if not rows:
            return
        db = sqlite3.connect(self._s2_path())
        try:
            db.executemany("INSERT INTO roots (token, root) VALUES (?, ?);", rows)
            db.commit()
        finally:
            db.close()

    # --- العمليات ---
    def ping(self):
        """فحص الجسر وحده (ping) دون init ودون مساس بقاعدة الشاملة — للاختبار الذاتي."""
        with self._lock:
            if self._proc is not None and self._proc.poll() is None:
                return self._request({"cmd": "ping"})
            self._proc = None
            try:
                return self._spawn_and_ping()
            finally:
                self._close_locked()

    def index_book(self, payload):
        self._call(payload)

    def set_fast_roots(self, enabled):
        self._call({"cmd": "set_options", "skip_alkhalil": bool(enabled)})

    def delete_book(self, book_id, delete_author_id=None):
        self._call({"cmd": "delete_book", "book_id": book_id, "delete_author_id": delete_author_id})

    def delete_books(self, book_ids, author_ids=None):
        self._call({"cmd": "delete_books",
                    "book_ids": [int(x) for x in book_ids],
                    "author_ids": [int(x) for x in (author_ids or [])]})

    def clone_book(self, src_book_id, dst_book_id, book_date, author_id, book_name, author_name, title_parents):
        return self._call({
            "cmd": "clone_book",
            "src_book_id": int(src_book_id),
            "dst_book_id": int(dst_book_id),
            "book_date": int(book_date),
            "author_id": int(author_id),
            "book_name": str(book_name),
            "author_name": str(author_name or ""),
            "title_parents": title_parents or {},
        })

    def export_custom_store(self, out_dir, book_ids, author_ids=None):
        return self._call({
            "cmd": "export_custom_store",
            "out_dir": str(out_dir),
            "book_ids": [int(x) for x in book_ids],
            "author_ids": [int(x) for x in (author_ids or [])],
        })

    def update_custom_store(self, vault_store_dir,
                            delete_page_book_ids=None, export_page_book_ids=None,
                            delete_meta_book_ids=None, export_meta_book_ids=None,
                            delete_author_ids=None, export_author_ids=None):
        return self._call({
            "cmd": "update_custom_store",
            "vault_store_dir": str(vault_store_dir),
            "delete_page_book_ids": [int(x) for x in (delete_page_book_ids or [])],
            "export_page_book_ids": [int(x) for x in (export_page_book_ids or [])],
            "delete_meta_book_ids": [int(x) for x in (delete_meta_book_ids or [])],
            "export_meta_book_ids": [int(x) for x in (export_meta_book_ids or [])],
            "delete_author_ids": [int(x) for x in (delete_author_ids or [])],
            "export_author_ids": [int(x) for x in (export_author_ids or [])],
        })

    def merge_custom_store(self, src_dir, book_ids, author_ids=None):
        return self._call({
            "cmd": "merge_custom_store",
            "src_dir": str(src_dir),
            "book_ids": [int(x) for x in book_ids],
            "author_ids": [int(x) for x in (author_ids or [])],
        })

    def commit_all(self):
        resp = self._call({"cmd": "commit"})
        self._save_new_roots(resp.get("new_roots") or [])

    def rollback_all(self):
        try:
            self._call({"cmd": "rollback"})
        except Exception:
            pass

    def read_doc(self, store, doc_id, fields, reopen=False):
        resp = self._call({"cmd": "read_doc", "store": store, "doc_id": str(doc_id),
                           "fields": list(fields), "reopen": bool(reopen)})
        doc = resp.get("doc")
        if doc is None:
            return None
        return {f: (doc.get(f) if doc.get(f) is not None else "") for f in fields}

    def read_aya(self):
        resp = self._call({"cmd": "read_aya"})
        path = resp.get("file")
        try:
            with open(path, encoding="utf-8") as fh:
                data = json.load(fh)
        finally:
            try:
                os.remove(path)
            except OSError:
                pass
        return [(int(gid), body) for gid, body in data.get("verses", [])]

    def close(self):
        with self._lock:
            self._close_locked()

    def _close_locked(self):
        proc, out_q = self._proc, self._out_q
        self._proc = None
        if proc is None:
            return
        new_roots = []
        try:
            if proc.poll() is None:
                proc.stdin.write(json.dumps({"cmd": "close"}).encode("utf-8") + b"\n")
                proc.stdin.flush()
                try:
                    raw = out_q.get(timeout=30)
                    if raw:
                        new_roots = json.loads(raw.decode("utf-8")).get("new_roots") or []
                except Exception:
                    pass
                try:
                    proc.wait(timeout=30)
                except Exception:
                    proc.kill()
        except Exception:
            try:
                proc.kill()
            except Exception:
                pass
        self._save_new_roots(new_roots)

    def _close_quiet(self):
        try:
            self.close()
        except Exception:
            pass


# ---------------------------------------------------------------------------
# قاعدة الشاملة
# ---------------------------------------------------------------------------

BOOK_SCHEMA = """
CREATE TABLE page (id INTEGER PRIMARY KEY, part TEXT, page INTEGER, number INTEGER, services TEXT);
CREATE TABLE title (id INTEGER PRIMARY KEY, page INTEGER, parent INTEGER);
CREATE INDEX part on page (part);
CREATE INDEX page_id on page (page);
CREATE INDEX number on page (number);
CREATE INDEX parent on title (parent);
CREATE INDEX correspond on title (page);
"""


def digits_only(text):
    return re.sub(r"\D+", " ", text or "").strip()


class Shamela:
    def __init__(self, home=None, log=print):
        home = home or HOME
        self.home = home
        self.log = log
        self.master_path = os.path.join(home, "database", "master.db")
        if not os.path.isfile(self.master_path):
            raise RuntimeError(f"لم يُعثر على {self.master_path}")
        self.db = sqlite3.connect(self.master_path)
        self.db.row_factory = sqlite3.Row
        self._lucene = None

    def lucene(self):
        if self._lucene is None:
            self.log("تشغيل محرك Lucene ...")
            self._lucene = JavaLuceneBridge.get(self.home, self.log)
        return self._lucene

    def close(self):
        """إغلاق كاتبات الفهرسة وقاعدة master.db مرة واحدة في نهاية العملية الجماعية
        (تبقى مفتوحة ومشتركة بين كتب العملية الواحدة توفيراً لكلفة فتحها وإغلاقها
        لكل كتاب)، حتى لا يحجب مقبض مفتوح الاستعادة الفورية بـ robocopy."""
        if self._lucene is not None:
            try:
                self._lucene.close()
            except Exception:
                pass
            self._lucene = None
        try:
            self.db.close()
        except Exception:
            pass

    def book_path(self, book_id):
        return os.path.join(self.home, "database", "book", str(book_id % 1000).zfill(3), f"{book_id}.db")

    # --- استعلامات ---
    def categories(self):
        return [(r[0], r[1]) for r in self.db.execute("SELECT category_id, category_name FROM category ORDER BY category_order")]

    def authors(self):
        return [(r[0], r[1], r[2]) for r in self.db.execute("SELECT author_id, author_name, death_number FROM author ORDER BY author_name")]

    def find_author(self, name):
        name = re.sub(r"\s+", " ", name or "").strip()
        if not name:
            return None
        row = self.db.execute("SELECT author_id FROM author WHERE author_name = ?", (name,)).fetchone()
        if row:
            return row[0]
        key = strip_tashkeel(name)
        cache = getattr(self, "_author_key_cache", None)
        if cache is None:
            cache = {}
            for aid, aname in self.db.execute("SELECT author_id, author_name FROM author"):
                cache.setdefault(strip_tashkeel(aname or ""), aid)
            self._author_key_cache = cache
        return cache.get(key)

    def custom_books(self):
        return [dict(r) for r in self.db.execute(
            "SELECT b.book_id, b.book_name, a.author_name FROM book b LEFT JOIN author a ON a.author_id = b.main_author "
            "WHERE b.book_id >= ? ORDER BY b.book_id", (CUSTOM_ID_START,))]

    def next_id(self, table, column):
        value = self.db.execute(f"SELECT MAX({column}) FROM {table}").fetchone()[0] or 0
        return max(value + 1, CUSTOM_ID_START)

    def backup_master(self):
        stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
        target = os.path.join(self.home, "database", f"master.db.bak_{stamp}")
        self.db.commit()
        shutil.copy2(self.master_path, target)
        self.log(f"نسخة احتياطية: {target}")

    def check_closed(self):
        if is_shamela_running(self.home):
            raise RuntimeError("برنامج الشاملة يعمل الآن. أغلقه أولاً ثم أعد المحاولة.")

    # --- الإضافة ---
    def add_book(self, book, category_id, author_id=None, book_id=None, progress=None, backup=True,
                 allow_duplicate=False, commit_lucene=True, check_closed=True, is_new=True):
        if check_closed:
            self.check_closed()
        book.name = sanitize_fs_name(book.name)
        if not book.pages:
            raise RuntimeError("الكتاب لا يحتوي على صفحات")
        if book_id is None and not allow_duplicate:
            key = _norm_key(book.name or "")
            for r in self.db.execute("SELECT book_id, book_name FROM book WHERE COALESCE(major_ondisk, 0) > 0"):
                if _norm_key(r[1] or "") == key:
                    raise RuntimeError(
                        f"منع التكرار: الكتاب «{book.name}» موجود أصلاً في الشاملة برقم {r[0]} — لم يضف")
        if not self.db.execute("SELECT 1 FROM category WHERE category_id = ?", (category_id,)).fetchone():
            raise RuntimeError(f"القسم {category_id} غير موجود")
        book_id = book_id or self.next_id("book", "book_id")
        if self.db.execute("SELECT 1 FROM book WHERE book_id = ?", (book_id,)).fetchone():
            raise RuntimeError(f"رقم الكتاب {book_id} مستعمل")
        book_path = self.book_path(book_id)
        if os.path.exists(book_path):
            if book_id >= CUSTOM_ID_START:
                # ملف يتيم من حذف غير مكتمل أو استعادة سابقة (غير مسجّل في master.db)
                os.remove(book_path)
            else:
                raise RuntimeError(f"الملف موجود مسبقاً: {book_path}")

        new_author = False
        if author_id:
            row = self.db.execute("SELECT author_name, death_number FROM author WHERE author_id = ?", (author_id,)).fetchone()
            if not row:
                raise RuntimeError(f"المؤلف {author_id} غير موجود")
            author_name, death = row[0], row[1]
        else:
            author_name = sanitize_fs_name(strip_tashkeel(book.author_name or "")) or "مؤلف غير معروف"
            author_id = self.find_author(author_name)
            if author_id:
                death = self.db.execute("SELECT death_number FROM author WHERE author_id = ?", (author_id,)).fetchone()[0]
            else:
                new_author = True
                author_id = self.next_id("author", "author_id")
                death = book.death or 99999
        book_date = death if death else 99999

        if backup:
            self.backup_master()
        lucene = self.lucene()
        self.log(f"رقم الكتاب الجديد: {book_id} — المؤلف: {author_name} ({author_id})")
        try:
            self._write_book_db(book_path, book)
            biblio = book.bibliography or f"الكتاب: {book.name}\rالمؤلف: {author_name}"
            book_meta = {
                "book_doc": True,
                "book_name": book.name,
                "author_name": author_name,
                "bibliography": biblio,
                "bibliography_digits": digits_only(biblio),
            }
            new_author_meta = (
                {"author_id": author_id, "name": author_name, "death": death or 99999,
                 "bio": book.author_bio or "",
                 "bio_digits": digits_only(book.author_bio) if book.author_bio else ""}
                if new_author else None
            )
            self._index_pages(lucene, book, book_id, book_date, author_id, progress,
                              is_new=is_new, book_meta=book_meta, new_author_meta=new_author_meta)
            if commit_lucene:
                self.log("حفظ الفهارس ...")
                lucene.commit_all()
        except BaseException:
            if commit_lucene:
                lucene.rollback_all()
            else:
                try:
                    lucene.delete_book(book_id, author_id if new_author else None)
                except Exception:
                    pass
            if os.path.exists(book_path):
                os.remove(book_path)
            raise

        cur = self.db.cursor()
        try:
            cur.execute("BEGIN")
            if new_author:
                cur.execute("INSERT INTO author (author_id, author_name, death_number, death_text, alpha) VALUES (?, ?, ?, ?, ?)",
                            (author_id, author_name, death, "" if death == 99999 else str(death), 1))
                self._realpha_authors(cur, death)
            meta = {"date": hijri_today(), "custom": True}
            cur.execute("""INSERT INTO book (book_id, book_name, book_category, book_type, book_date, authors, main_author,
                           printed, group_id, hidden, major_online, minor_online, major_ondisk, minor_ondisk,
                           pdf_links, pdf_ondisk, pdf_online, cover_ondisk, cover_online, meta_data, parent, alpha,
                           group_order, book_up)
                           VALUES (?, ?, ?, 1, ?, ?, ?, ?, NULL, 0, 1, 0, 1, 0, NULL, NULL, NULL, NULL, NULL, ?, NULL, 1, NULL, NULL)""",
                        (book_id, book.name, category_id, book_date, str(author_id), author_id, book.printed,
                         json.dumps(meta, ensure_ascii=False)))
            cur.execute("INSERT INTO author_book (author_id, book_id) VALUES (?, ?)", (author_id, book_id))
            self._realpha_books(cur, book_date, author_id)
            self.db.commit()
        except BaseException:
            self.db.rollback()
            raise
        self.log(f"لقد أضيف «{book.name}» برقم {book_id}: {len(book.pages)} صفحة، {len(book.titles)} عنواناً.")
        return book_id

    def _realpha_authors(self, cur, death):
        rows = cur.execute("SELECT author_id, author_name FROM author WHERE death_number = ?", (death,)).fetchall()
        for i, row in enumerate(sorted(rows, key=lambda r: r[1] or ""), 1):
            cur.execute("UPDATE author SET alpha = ? WHERE author_id = ?", (i, row[0]))

    def _realpha_books(self, cur, book_date, author_id):
        rows = cur.execute("SELECT book_id, book_name FROM book WHERE book_date = ? AND main_author = ?", (book_date, author_id)).fetchall()
        for i, row in enumerate(sorted(rows, key=lambda r: r[1] or ""), 1):
            cur.execute("UPDATE book SET alpha = ? WHERE book_id = ?", (i, row[0]))

    @staticmethod
    def title_parents(titles):
        parents, stack = [], []  # stack: [(level, title_id)]
        for i, t in enumerate(titles, 1):
            level = t.get("level") or 1
            while stack and stack[-1][0] >= level:
                stack.pop()
            parents.append(stack[-1][1] if stack else 0)
            stack.append((level, i))
        return parents

    def _write_book_db(self, path, book):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        con = sqlite3.connect(path)
        try:
            con.execute("PRAGMA synchronous = OFF")
            con.execute("PRAGMA journal_mode = MEMORY")
            con.executescript(BOOK_SCHEMA)
            parts, fixed = fill_null_parts([p["part"] for p in book.pages])
            if fixed:
                print(f"أُسنِد جزء لـ {fixed} صفحة بلا جزء (وإلا لم يظهر PDF الكتاب متعدد الأجزاء)")
            con.executemany("INSERT INTO page (id, part, page, number, services) VALUES (?, ?, ?, ?, NULL)",
                            [(i, parts[i - 1], p["page"], p["number"]) for i, p in enumerate(book.pages, 1)])
            parents = self.title_parents(book.titles)
            con.executemany("INSERT INTO title (id, page, parent) VALUES (?, ?, ?)",
                            [(i, t["page"] + 1, parents[i - 1]) for i, t in enumerate(book.titles, 1)])
            con.commit()
        finally:
            con.close()

    @staticmethod
    def _index_payload(book_id, book_date, author_id, pages=None, titles=None,
                       book_doc=False, book_name=None, author_name=None,
                       bibliography=None, bibliography_digits="", new_author=None, is_new=False):
        return {"cmd": "index_book", "book_id": book_id, "book_date": book_date,
                "author_id": author_id, "author_name": author_name, "book_name": book_name,
                "bibliography": bibliography, "bibliography_digits": bibliography_digits,
                "book_doc": book_doc, "pages": pages or [], "titles": titles or [],
                "new_author": new_author, "is_new": bool(is_new)}

    def _index_pages(self, L, book, book_id, book_date, author_id, progress, is_new=False,
                     book_meta=None, new_author_meta=None):
        total = len(book.pages) + len(book.titles)
        chunk = []
        n_pages = len(book.pages)
        parents = self.title_parents(book.titles)
        titles = [{"i": i, "text": t["text"], "parent": parents[i - 1]}
                  for i, t in enumerate(book.titles, 1)]
        sent_meta = False
        first_titles = titles[:1000]
        rest_titles = titles[1000:]
        for i, page in enumerate(book.pages, 1):
            if page["body"] or page["foot"]:
                chunk.append({"i": i, "body": page["body"], "foot": page["foot"]})
            if i % 1000 == 0 and i < n_pages:
                if chunk:
                    L.index_book(self._index_payload(book_id, book_date, author_id, pages=chunk, is_new=is_new))
                    chunk = []
                if progress:
                    progress(i, total)
        if chunk or first_titles or book_meta or new_author_meta:
            payload = self._index_payload(
                book_id, book_date, author_id,
                pages=chunk,
                titles=first_titles,
                book_doc=bool(book_meta),
                book_name=book_meta["book_name"] if book_meta else None,
                author_name=book_meta["author_name"] if book_meta else None,
                bibliography=book_meta["bibliography"] if book_meta else None,
                bibliography_digits=book_meta["bibliography_digits"] if book_meta else "",
                new_author=new_author_meta,
                is_new=is_new,
            )
            L.index_book(payload)
            sent_meta = True
        for start in range(0, len(rest_titles), 1000):
            L.index_book(self._index_payload(book_id, book_date, author_id,
                                             titles=rest_titles[start:start + 1000], is_new=is_new))
        if not sent_meta and (book_meta or new_author_meta):
            L.index_book(self._index_payload(
                book_id, book_date, author_id,
                book_doc=bool(book_meta),
                book_name=book_meta["book_name"] if book_meta else None,
                author_name=book_meta["author_name"] if book_meta else None,
                bibliography=book_meta["bibliography"] if book_meta else None,
                bibliography_digits=book_meta["bibliography_digits"] if book_meta else "",
                new_author=new_author_meta,
                is_new=is_new,
            ))
        if progress:
            progress(total, total)

    def _index_book(self, L, book, book_id, book_date, author_id, author_name):
        biblio = book.bibliography or f"الكتاب: {book.name}\rالمؤلف: {author_name}"
        L.index_book(self._index_payload(book_id, book_date, author_id, book_doc=True,
                                         book_name=book.name, author_name=author_name,
                                         bibliography=biblio,
                                         bibliography_digits=digits_only(biblio)))

    def _index_author(self, L, author_id, name, death, bio):
        L.index_book(self._index_payload(
            None, None, None,
            new_author={"author_id": author_id, "name": name, "death": death or 99999,
                        "bio": bio or "", "bio_digits": digits_only(bio) if bio else ""}))

    def clone_official_book(self, src_book_id, new_name, category_id, pdf_source=None, link_mode="auto", backup=True):
        """يستنسخ كتاباً رسمياً من الشاملة 4 طبق الأصل ككتاب مضاف (1000001+) باسم جديد (مثل «معتمد»)
        دون المساس بالكتاب الرسمي أو بنسخة الشاملة الرسمية."""
        self.check_closed()
        src_book_id = int(src_book_id)
        if src_book_id >= CUSTOM_ID_START:
            raise RuntimeError("هذا الكتاب مضاف مسبقاً؛ اختر كتاباً رسمياً رقمه أقل من 1000001.")
        old_rf = self.db.row_factory
        self.db.row_factory = sqlite3.Row
        try:
            row = self.db.execute("SELECT * FROM book WHERE book_id = ?", (src_book_id,)).fetchone()
        finally:
            self.db.row_factory = old_rf
        if not row:
            raise RuntimeError(f"لم يُعثر على الكتاب الرسمي رقم {src_book_id}.")
        row = dict(row)
        src_book_db = self.book_path(src_book_id)
        if not os.path.isfile(src_book_db):
            raise RuntimeError(f"ملف نص الكتاب الرسمي غير محمّل على القرص: {src_book_db}")
        new_name = sanitize_fs_name((new_name or "").strip())
        if not new_name:
            raise RuntimeError("اكتب اسماً جديداً للكتاب.")
        new_key = _norm_key(new_name)
        for (ex_name,) in self.db.execute("SELECT book_name FROM book WHERE COALESCE(major_ondisk, 0) > 0"):
            if _norm_key(ex_name) == new_key:
                raise RuntimeError(f"يوجد كتاب مثبّت بنفس الاسم «{new_name}» بالفعل.")

        dst_id = self.next_id("book", "book_id")
        dst_book_db = self.book_path(dst_id)
        if os.path.exists(dst_book_db):
            if dst_id >= CUSTOM_ID_START:
                os.remove(dst_book_db)
            else:
                raise RuntimeError(f"الملف موجود مسبقاً: {dst_book_db}")

        bcon = sqlite3.connect(src_book_db)
        try:
            title_parents = {str(r[0]): int(r[1] or 0) for r in bcon.execute("SELECT id, parent FROM title").fetchall()}
        finally:
            bcon.close()

        os.makedirs(os.path.dirname(dst_book_db), exist_ok=True)
        shutil.copy2(src_book_db, dst_book_db)
        dcon = sqlite3.connect(dst_book_db)
        try:
            dcon.execute("UPDATE page SET services = NULL")
            dcon.commit()
        finally:
            dcon.close()

        main_author = int(row.get("main_author") or 0)
        book_date = int(row.get("book_date") or 99999)
        arow = self.db.execute("SELECT author_name FROM author WHERE author_id = ?", (main_author,)).fetchone() if main_author else None
        author_name = arow[0] if arow else ""

        L = self.lucene()
        try:
            idx_res = L.clone_book(src_book_id, dst_id, book_date, main_author, new_name, author_name, title_parents)
            L.commit_all()
        except BaseException:
            L.rollback_all()
            if os.path.exists(dst_book_db):
                try:
                    os.remove(dst_book_db)
                except OSError:
                    pass
            raise

        if backup:
            self.backup_master()
        cols = [r[1] for r in self.db.execute("PRAGMA table_info(book)").fetchall()]
        vals = dict(row)
        vals.update({
            "book_id": dst_id,
            "book_name": new_name,
            "book_category": int(category_id),
            "group_id": dst_id,
            "hidden": 0,
            "major_online": 0,
            "minor_online": 0,
            "major_ondisk": 1,
            "minor_ondisk": 0,
            "pdf_links": None,
            "pdf_ondisk": None,
            "pdf_online": 0,
            "cover_ondisk": None,
            "cover_online": None,
            "parent": None,
            "group_order": None,
            "book_up": None,
        })
        used_cols = [c for c in cols if c in vals]
        cur = self.db.cursor()
        cur.execute("BEGIN")
        cur.execute(
            f"INSERT INTO book ({', '.join(used_cols)}) VALUES ({', '.join('?' for _ in used_cols)})",
            [vals[c] for c in used_cols],
        )
        for (aid,) in self.db.execute("SELECT author_id FROM author_book WHERE book_id = ?", (src_book_id,)).fetchall():
            cur.execute("INSERT OR IGNORE INTO author_book (author_id, book_id) VALUES (?, ?)", (aid, dst_id))
        for (aid,) in self.db.execute("SELECT author_id FROM coauthor_book WHERE book_id = ?", (src_book_id,)).fetchall():
            cur.execute("INSERT OR IGNORE INTO coauthor_book (author_id, book_id) VALUES (?, ?)", (aid, dst_id))
        self.db.commit()

        pdf_files = []
        pdf_parts = None
        official_cover = 1
        off_meta = {}
        if row.get("pdf_links"):
            try:
                off_meta = json.loads(row["pdf_links"])
                official_cover = int(off_meta.get("cover") or 1)
            except Exception:
                off_meta = {}

        pdf_source = (pdf_source or "").strip()
        if pdf_source:
            if os.path.isfile(pdf_source):
                pdf_files = [pdf_source]
                pdf_parts = None
            elif os.path.isdir(pdf_source):
                off_files = off_meta.get("files") or []
                mapped_files, mapped_parts = [], []
                ok_official = bool(off_files)
                for entry in off_files:
                    raw_part = None
                    if "|" in entry:
                        fn_part, raw_part = entry.rsplit("|", 1)
                        raw_part = raw_part.strip()
                    else:
                        fn_part = entry
                    base_fn = os.path.basename(fn_part.replace("\\", "/"))
                    cand = os.path.join(pdf_source, base_fn)
                    if not os.path.isfile(cand):
                        ok_official = False
                        break
                    mapped_files.append(cand)
                    if raw_part is not None and not raw_part.startswith("#"):
                        mapped_parts.append(raw_part)
                if ok_official and mapped_files:
                    pdf_files = mapped_files
                    if len(mapped_parts) == len(mapped_files) and len(mapped_files) > 1:
                        pdf_parts = mapped_parts
                else:
                    pdf_files = sorted(
                        [os.path.join(pdf_source, fn) for fn in os.listdir(pdf_source) if fn.lower().endswith(".pdf")],
                        key=_natsort_key,
                    )
            if pdf_files:
                link_book_pdfs(
                    self, dst_id, pdf_files, cover=official_cover,
                    log=self.log, link_mode=link_mode, backup=False, parts=pdf_parts,
                )
                complete_part_links(self, dst_id, log=self.log)

        record_source(self.home, dst_id, {
            "kind": "official_clone",
            "official_book_id": src_book_id,
            "pdf_paths": pdf_files,
        })
        update_snapshot_rows(home=self.home, log=self.log)
        self.log(f"اعتُمد الكتاب «{new_name}» برقم {dst_id} استنساخاً من الرسمي {src_book_id}: "
                 f"{idx_res.get('pages', 0)} صفحة، {idx_res.get('titles', 0)} عنواناً، {len(pdf_files)} ملف PDF.")
        return {
            "book_id": dst_id,
            "pages": int(idx_res.get("pages", 0)),
            "titles": int(idx_res.get("titles", 0)),
            "pdfs": len(pdf_files),
        }

    def rename_custom_books(self, renames, backup=True, allow_same_norm_key=False, quiet_log=False, progress=None):
        """يُغيّر أسماء كتب مضافة (1000001+) بأمان تام في 4 مواضع معاً:
        1) قاعدة master.db  2) فهرسا البحث s_book وbook  3) اسم مجلد الـ PDF  4) لقطة الاستعادة."""
        self.check_closed()
        if not renames:
            return {"renamed": [], "pdf_dirs_renamed": 0}
        existing_rows = {} if allow_same_norm_key else {
            _norm_key(n): bid
            for bid, n in self.db.execute("SELECT book_id, book_name FROM book WHERE COALESCE(major_ondisk, 0) > 0").fetchall()
        }
        planned = []
        taken_keys = {}
        for bid, raw_new in renames:
            bid = int(bid)
            if bid < CUSTOM_ID_START:
                raise RuntimeError("إعادة التسمية متاحة للكتب المضافة فقط (1000001 فما فوق).")
            row = self.db.execute(
                "SELECT book_name, book_date, main_author FROM book WHERE book_id = ?", (bid,)
            ).fetchone()
            if not row:
                continue
            old_name, book_date, main_author = row
            new_name = sanitize_fs_name((raw_new or "").strip())
            if not new_name:
                raise RuntimeError("الاسم الجديد لا يمكن أن يكون فارغاً.")
            if new_name == old_name:
                continue
            if not allow_same_norm_key:
                nk = _norm_key(new_name)
                ex_bid = existing_rows.get(nk)
                if (ex_bid is not None and ex_bid != bid) or (nk in taken_keys and taken_keys[nk] != bid):
                    raise RuntimeError(f"يوجد كتاب مثبّت بنفس الاسم «{new_name}» بالفعل — اختر اسماً مميّزاً.")
                taken_keys[nk] = bid
            planned.append((bid, old_name, new_name, int(book_date or 99999), int(main_author or 0)))

        if not planned:
            return {"renamed": [], "pdf_dirs_renamed": 0}
        if backup:
            self.backup_master()

        L = self.lucene()
        renamed = []
        pdf_dirs_renamed = 0
        total_p = len(planned)
        try:
            for idx_p, (bid, old_name, new_name, book_date, main_author) in enumerate(planned, 1):
                arow = self.db.execute(
                    "SELECT author_name, death_number FROM author WHERE author_id = ?", (main_author,)
                ).fetchone() if main_author else None
                author_name = arow[0] if arow else ""
                death = arow[1] if arow else None
                doc = L.read_doc("book", str(bid), ["body_store"])
                biblio = (doc.get("body_store") if doc else None) or f"الكتاب: {new_name}\rالمؤلف: {author_name}"
                L.index_book(self._index_payload(
                    bid, book_date, main_author, book_doc=True,
                    book_name=new_name, author_name=author_name,
                    bibliography=biblio, bibliography_digits=digits_only(biblio),
                ))
                renamed.append((bid, old_name, new_name, author_name, death))
                if progress and (idx_p == total_p or idx_p % 50 == 0):
                    progress(int(60 * idx_p / max(1, total_p)), 100, 0, new_name)
            L.commit_all()
        except BaseException:
            L.rollback_all()
            raise

        cur = self.db.cursor()
        cur.execute("BEGIN")
        for bid, _old_name, new_name, _author_name, _death in renamed:
            cur.execute("UPDATE book SET book_name = ? WHERE book_id = ?", (new_name, bid))
        self.db.commit()

        for idx_p, (bid, old_name, new_name, author_name, death) in enumerate(renamed, 1):
            af = pdf_author_folder(author_name, death)
            old_vars = _folder_name_variants(old_name)
            new_vars = _folder_name_variants(new_name)
            for idx_v, ov in enumerate(old_vars):
                nv = new_vars[idx_v] if idx_v < len(new_vars) else new_vars[0]
                old_dir = os.path.join(self.home, "pdf", *af, ov)
                new_dir = os.path.join(self.home, "pdf", *af, nv)
                if not os.path.isdir(old_dir) or os.path.normcase(os.path.abspath(old_dir)) == os.path.normcase(os.path.abspath(new_dir)):
                    continue
                try:
                    if not os.path.exists(new_dir):
                        os.rename(old_dir, new_dir)
                    else:
                        for fn in os.listdir(old_dir):
                            src_f = os.path.join(old_dir, fn)
                            dst_f = os.path.join(new_dir, fn)
                            if not os.path.exists(dst_f):
                                shutil.move(src_f, dst_f)
                        try:
                            if not os.listdir(old_dir):
                                os.rmdir(old_dir)
                        except OSError:
                            pass
                    pdf_dirs_renamed += 1
                except OSError as e:
                    self.log(f"تنبيه: تعذر إعادة تسمية مجلد المصوَّر للكتاب «{new_name}»: {e}")
            if not quiet_log:
                self.log(f"تغيير اسم الكتاب {bid}: «{old_name}» ← «{new_name}»")
            if progress and (idx_p == total_p or idx_p % 100 == 0):
                progress(60 + int(38 * idx_p / max(1, total_p)), 100, 0, new_name)

        if quiet_log:
            self.log(f"تم تعديل أسماء {len(renamed)} كتاباً مضافاً (ومجلدات مصوَّراتها: {pdf_dirs_renamed}).")
        if progress:
            progress(100, 100, 0, "اكتمل")
        update_snapshot_rows(home=self.home, log=self.log)
        return {"renamed": [(b, o, n) for b, o, n, _, _ in renamed], "pdf_dirs_renamed": pdf_dirs_renamed}

    # --- الحذف ---
    def delete_book(self, book_id, backup=True):
        self.check_closed()
        book_id = int(book_id)
        if book_id < CUSTOM_ID_START:
            raise RuntimeError("هذه الأداة تحذف فقط الكتب التي أضافتها (رقم 1000001 فما فوق)")
        row = self.db.execute("SELECT main_author FROM book WHERE book_id = ?", (book_id,)).fetchone()
        if not row:
            raise RuntimeError(f"الكتاب {book_id} غير موجود")
        author_id = row[0]
        if backup:
            self.backup_master()
        L = self.lucene()
        try:
            others = self.db.execute("SELECT COUNT(*) FROM author_book WHERE author_id = ? AND book_id <> ?", (author_id, book_id)).fetchone()[0]
            drop_author = author_id >= CUSTOM_ID_START and others == 0
            L.delete_book(book_id, author_id if drop_author else None)
            L.commit_all()
        except BaseException:
            L.rollback_all()
            raise
        cur = self.db.cursor()
        cur.execute("BEGIN")
        cur.execute("DELETE FROM book WHERE book_id = ?", (book_id,))
        cur.execute("DELETE FROM author_book WHERE book_id = ?", (book_id,))
        cur.execute("DELETE FROM coauthor_book WHERE book_id = ?", (book_id,))
        if drop_author:
            cur.execute("DELETE FROM author WHERE author_id = ?", (author_id,))
        self.db.commit()
        path = self.book_path(book_id)
        if os.path.exists(path):
            os.remove(path)
        self.log(f"حُذف الكتاب {book_id}.")

    @staticmethod
    def _remove_book_pdf_dirs(home, book_rows):
        """يحذف مجلدات مصوَّرات الكتب المحددة فقط داخل <home>\\pdf بأمان تام."""
        pdf_root = os.path.normcase(os.path.abspath(os.path.join(home, "pdf")))
        if not os.path.isdir(pdf_root):
            return 0
        removed = 0
        author_dirs = set()
        for _bid, bname, aname, death in book_rows:
            if not bname:
                continue
            af = pdf_author_folder(aname or "", death)
            parent_dir = os.path.join(home, "pdf", *af)
            for variant in _folder_name_variants(bname):
                target = os.path.abspath(os.path.join(parent_dir, variant))
                norm_target = os.path.normcase(target)
                if norm_target.startswith(pdf_root + os.sep) and os.path.isdir(target):
                    shutil.rmtree(target, ignore_errors=True)
                    removed += 1
                    author_dirs.add(parent_dir)
        # تنظيف مجلدات المؤلفين الفارغة فقط داخل pdf/
        for ad in sorted(author_dirs, key=len, reverse=True):
            cur = os.path.abspath(ad)
            while os.path.normcase(cur).startswith(pdf_root + os.sep):
                try:
                    if os.path.isdir(cur) and not os.listdir(cur):
                        os.rmdir(cur)
                        cur = os.path.dirname(cur)
                    else:
                        break
                except OSError:
                    break
        return removed

    @staticmethod
    def _prune_sources_file(home, removed_ids):
        path = os.path.join(home, SOURCES_NAME)
        if not os.path.isfile(path):
            return
        removed = {int(x) for x in removed_ids}
        kept = []
        with open(path, encoding="utf-8") as fh:
            for line in fh:
                s = line.strip()
                if not s:
                    continue
                try:
                    d = json.loads(s)
                    if int(d.get("book_id", -1)) in removed:
                        continue
                except Exception:
                    pass
                kept.append(s)
        if kept:
            with open(path, "w", encoding="utf-8") as fh:
                fh.write("\n".join(kept) + "\n")
        else:
            try:
                os.remove(path)
            except OSError:
                pass

    def delete_books_batch(self, book_ids, backup=True, delete_pdfs=False, progress=None):
        """حذف جماعي فائق السرعة: دفعة Lucene واحدة + معاملة SQLite واحدة."""
        self.check_closed()
        req_ids = sorted({int(x) for x in book_ids})
        if not req_ids:
            return {"deleted": 0, "authors": 0, "pdf_dirs": 0}
        if any(bid < CUSTOM_ID_START for bid in req_ids):
            raise RuntimeError("هذه الأداة تحذف فقط الكتب التي أضافتها (رقم 1000001 فما فوق)")
        ph = ",".join("?" for _ in req_ids)
        rows = self.db.execute(
            f"""SELECT b.book_id, b.book_name, b.main_author, a.author_name, a.death_number
                FROM book b LEFT JOIN author a ON a.author_id = b.main_author
                WHERE b.book_id IN ({ph})""",
            req_ids,
        ).fetchall()
        if not rows:
            return {"deleted": 0, "authors": 0, "pdf_dirs": 0}
        existing_ids = [r[0] for r in rows]
        id_set = set(existing_ids)
        cand_authors = sorted({r[2] for r in rows if r[2] and r[2] >= CUSTOM_ID_START})
        drop_authors = []
        if cand_authors:
            aph = ",".join("?" for _ in cand_authors)
            still_used = {
                r[0] for r in self.db.execute(
                    f"SELECT DISTINCT author_id FROM author_book WHERE author_id IN ({aph}) AND book_id NOT IN ({ph})",
                    cand_authors + existing_ids,
                ).fetchall()
            }
            drop_authors = [aid for aid in cand_authors if aid not in still_used]
        if backup:
            self.backup_master()
        if progress:
            progress(1, 4, f"جاري حذف {len(existing_ids)} كتاباً من فهارس البحث دفعة واحدة...")
        L = self.lucene()
        try:
            L.delete_books(existing_ids, drop_authors)
            L.commit_all()
        except BaseException:
            L.rollback_all()
            raise
        if progress:
            progress(2, 4, "جاري تحديث قاعدة البيانات...")
        cur = self.db.cursor()
        try:
            cur.execute("BEGIN")
            cur.execute(f"DELETE FROM book WHERE book_id IN ({ph})", existing_ids)
            cur.execute(f"DELETE FROM author_book WHERE book_id IN ({ph})", existing_ids)
            cur.execute(f"DELETE FROM coauthor_book WHERE book_id IN ({ph})", existing_ids)
            if drop_authors:
                dph = ",".join("?" for _ in drop_authors)
                cur.execute(f"DELETE FROM author WHERE author_id IN ({dph})", drop_authors)
            self.db.commit()
        except BaseException:
            self.db.rollback()
            raise
        if progress:
            progress(3, 4, "جاري حذف ملفات الكتب...")
        touched_dirs = set()
        for bid in existing_ids:
            p = self.book_path(bid)
            if os.path.exists(p):
                try:
                    os.remove(p)
                    touched_dirs.add(os.path.dirname(p))
                except OSError:
                    pass
        for d in touched_dirs:
            try:
                if os.path.isdir(d) and not os.listdir(d):
                    os.rmdir(d)
            except OSError:
                pass
        removed_pdfs = 0
        if delete_pdfs:
            removed_pdfs = self._remove_book_pdf_dirs(
                self.home, [(r[0], r[1], r[3], r[4]) for r in rows]
            )
        self._prune_sources_file(self.home, id_set)
        if progress:
            progress(4, 4, f"تم حذف {len(existing_ids)} كتاباً بنجاح.")
        self.log(f"حُذف {len(existing_ids)} كتاباً دفعة واحدة (ومؤلفون يتامى: {len(drop_authors)}، مجلدات PDF: {removed_pdfs}).")
        return {"deleted": len(existing_ids), "authors": len(drop_authors), "pdf_dirs": removed_pdfs}

    def reset_all_custom(self, backup=True, delete_pdfs=True, progress=None):
        """إرجاع الشاملة الجديدة كما كانت تماماً: يحذف كل الكتب والمؤلفين والأقسام المضافة (1000001+)
        في دفعة واحدة سريعة دون لمس الكتب الرسمية أو ملاحظات المستخدم database\\user أو الشاملة القديمة."""
        self.check_closed()
        rows = self.db.execute(
            """SELECT b.book_id, b.book_name, a.author_name, a.death_number
               FROM book b LEFT JOIN author a ON a.author_id = b.main_author
               WHERE b.book_id >= ?""",
            (CUSTOM_ID_START,),
        ).fetchall()
        book_ids = [r[0] for r in rows]
        author_ids = [r[0] for r in self.db.execute(
            "SELECT author_id FROM author WHERE author_id >= ?", (CUSTOM_ID_START,)).fetchall()]
        cat_ids = [r[0] for r in self.db.execute(
            "SELECT category_id FROM category WHERE category_id >= ?", (CUSTOM_ID_START,)).fetchall()]
        orphan_dbs = []
        book_root = os.path.join(self.home, "database", "book")
        if os.path.isdir(book_root):
            for entry in os.scandir(book_root):
                if not entry.is_dir():
                    continue
                for f in os.scandir(entry.path):
                    if f.is_file() and f.name.lower().endswith(".db"):
                        stem = os.path.splitext(f.name)[0]
                        if stem.isdigit() and int(stem) >= CUSTOM_ID_START:
                            orphan_dbs.append(f.path)
        if not book_ids and not author_ids and not cat_ids and not orphan_dbs:
            return {"books": 0, "authors": 0, "categories": 0, "pdf_dirs": 0, "orphan_dbs": 0}
        if backup:
            self.backup_master()
        if progress:
            progress(1, 4, f"جاري حذف {len(book_ids)} كتاباً مضافاً من فهارس Lucene دفعة واحدة...")
        if book_ids or author_ids:
            L = self.lucene()
            try:
                L.delete_books(book_ids, author_ids)
                L.commit_all()
            except BaseException:
                L.rollback_all()
                raise
        if progress:
            progress(2, 4, "جاري تنظيف قاعدة البيانات master.db...")
        cur = self.db.cursor()
        try:
            cur.execute("BEGIN")
            cur.execute("DELETE FROM author_book WHERE book_id >= ?", (CUSTOM_ID_START,))
            cur.execute("DELETE FROM coauthor_book WHERE book_id >= ?", (CUSTOM_ID_START,))
            cur.execute("DELETE FROM book WHERE book_id >= ?", (CUSTOM_ID_START,))
            cur.execute("DELETE FROM author WHERE author_id >= ?", (CUSTOM_ID_START,))
            cur.execute("DELETE FROM category WHERE category_id >= ?", (CUSTOM_ID_START,))
            self.db.commit()
        except BaseException:
            self.db.rollback()
            raise
        if progress:
            progress(3, 4, "جاري حذف ملفات الكتب والمصوَّرات المضافة...")
        touched_dirs = set()
        all_db_paths = {os.path.normcase(os.path.abspath(self.book_path(bid))): self.book_path(bid) for bid in book_ids}
        for op in orphan_dbs:
            all_db_paths.setdefault(os.path.normcase(os.path.abspath(op)), op)
        removed_orphans = 0
        book_id_set = set(book_ids)
        for p in all_db_paths.values():
            if os.path.exists(p):
                try:
                    stem = os.path.splitext(os.path.basename(p))[0]
                    is_orphan = stem.isdigit() and int(stem) >= CUSTOM_ID_START and int(stem) not in book_id_set
                    os.remove(p)
                    touched_dirs.add(os.path.dirname(p))
                    if is_orphan:
                        removed_orphans += 1
                except OSError:
                    pass
        for d in touched_dirs:
            try:
                if os.path.isdir(d) and not os.listdir(d):
                    os.rmdir(d)
            except OSError:
                pass
        removed_pdfs = self._remove_book_pdf_dirs(self.home, rows) if delete_pdfs and rows else 0
        src_path = os.path.join(self.home, SOURCES_NAME)
        if os.path.isfile(src_path):
            try:
                os.remove(src_path)
            except OSError:
                pass
        if progress:
            progress(4, 4, "اكتمل إرجاع الشاملة كما كانت.")
        self.log(f"إرجاع الشاملة كما كانت: حُذف {len(book_ids)} كتاباً، و{len(author_ids)} مؤلفاً، و{len(cat_ids)} قسماً مضافاً، و{removed_pdfs} مجلد PDF، و{removed_orphans} ملف كتاب يتيم.")
        return {"books": len(book_ids), "authors": len(author_ids), "categories": len(cat_ids), "pdf_dirs": removed_pdfs, "orphan_dbs": removed_orphans}


    # --- فحص ربط PDF (تشخيص) ---
    def pdf_rows(self, limit=20):
        """كتب لها قيم في حقول PDF، لتعلم صيغة الربط التي يستعملها البرنامج نفسه."""
        out = []
        try:
            rows = self.db.execute(
                "SELECT * FROM book WHERE pdf_links IS NOT NULL OR pdf_ondisk IS NOT NULL "
                "OR pdf_online IS NOT NULL LIMIT ?", (limit,))
            for r in rows:
                out.append({k: r[k] for k in r.keys()})
        except Exception as e:
            self.log(f"تعذر فحص حقول PDF: {e}")
        return out


SETTINGS_PATH = os.path.join(LOGS_DIR, "add_book_settings.json")


def load_settings():
    for path in (SETTINGS_PATH, _LEGACY_SETTINGS_PATH):
        try:
            with open(path, encoding="utf-8") as fh:
                return json.load(fh)
        except Exception:
            continue
    return {}


def save_settings(data):
    try:
        os.makedirs(LOGS_DIR, exist_ok=True)
        with open(SETTINGS_PATH, "w", encoding="utf-8") as fh:
            json.dump(data, fh, ensure_ascii=False)
    except Exception:
        pass


def _norm_dir(p):
    return os.path.normcase(os.path.normpath(p or "")).rstrip("\\/")


def remap_old_path(path):
    """مسار محفوظ في سجل المصادر أو اللقطة (على الجهاز الذي أُضيف فيه الكتاب). إن لم يوجد كما هو،
    يُبدَّل أوله بمسار الشاملة القديمة (أو مجلد مصوَّراتها) المختار في «المسارات» على هذا الجهاز."""
    if not path or os.path.exists(path):
        return path
    s = load_settings()
    pairs = [(s.get("recorded_old_pdf_root"), s.get("old_pdf_root")), (s.get("recorded_old_root"), s.get("old_root"))]
    np_ = os.path.normpath(path)
    for rec, cur in pairs:
        if not rec or not cur:
            continue
        rec_n = _norm_dir(rec)
        if os.path.normcase(np_).startswith(rec_n + os.sep):
            cand = os.path.join(os.path.normpath(cur), np_[len(rec_n) + 1:])
            if os.path.exists(cand):
                return cand
    return path


def check_paths(s=None):
    """المسارات المحفوظة التي لا توجد على هذا الجهاز (لفتح نافذة «المسارات» آلياً)."""
    s = s or load_settings()
    bad = []
    if s.get("shamela_home") and not os.path.isfile(os.path.join(s["shamela_home"], "database", "master.db")):
        bad.append("مجلد الشاملة 4")
    if s.get("old_root") and not os.path.isfile(os.path.join(s["old_root"], "Files", "main.mdb")):
        bad.append("مجلد الشاملة القديمة")
    if s.get("old_pdf_root") and not os.path.isdir(s["old_pdf_root"]):
        bad.append("مجلد مصوَّرات الشاملة القديمة")
    return bad


_TASHKEEL = dict.fromkeys(
    list(range(0x064B, 0x0660)) + [0x0670, 0x0640] + list(range(0x06D6, 0x06EE)))


def strip_tashkeel(s):
    """تجريد الاسم من الحركات والتشكيل: رسم الشاملة نفسها لأسماء مؤلفيها
    (أسماؤها مجردة)، وبه تُبنى مجلدات PDF؛ فالاسم المشكَّل لا تجده الشاملة."""
    s = (s or "").translate(_TASHKEEL)
    return re.sub(r"\s+", " ", s).strip()


def _folder_name_variants(book_name):
    """صور اسم مجلد الكتاب الواحد: الاسم كما هو، ثم استبدال الشرطة المائلة
    (كعلامة (ج/ص) في أسماء القديمة) بشرطة أو مسافة أو حذف — فمجلد الشاملة
    اسم واحد لا يتجزأ، والشرطة في الاسم تشطره مجلدين متداخلين فلا تجده."""
    name = (book_name or "").strip()
    variants = [name]
    if "/" in name or "\\" in name:
        variants.append(re.sub(r"[/\\]+", "-", name))
        variants.append(re.sub(r"\s+", " ", re.sub(r"[/\\]+", " ", name)).strip())
        variants.append(re.sub(r"[/\\]+", "", name))
    seen, out = set(), []
    for v in variants:
        if v and v not in seen:
            seen.add(v)
            out.append(v)
    return out


_FS_CHAR_MAP = {":": "-", "?": "؟", "*": "-", '"': "'", "<": "(", ">": ")", "|": "-"}


def sanitize_fs_name(name):
    """اسم كتاب أو مؤلف يصير اسم مجلد PDF: شرطة مائلة فيه تكسر المجلد ورابطه في خادم
    الشاملة فلا يظهر الكتاب مصوَّراً، وكذلك الرموز الممنوعة في ويندوز (: ? * " < > |)
    والنقطة أو المسافة في آخر الاسم؛ تُستبدل بما يقاربها، ولا يُمس غيرها."""
    s = (name or "").replace("/", "-").replace("\\", "-")
    s = re.sub(r"\s*:(?=\s|$)", "", s)  # «ط: دار» ← «ط دار»؛ والنقطتان بين رقمين تصير شرطة
    for a, b in _FS_CHAR_MAP.items():
        s = s.replace(a, b)
    return re.sub(r"\s+", " ", s).strip().rstrip(". ").strip()


def sanitize_pdf_filename(name):
    """اسم ملف PDF داخل مجلد الكتاب: يزيد على sanitize_fs_name حذف # (تقطع رابط الخادم
    وتلتبس بلواحق الشاملة |#)، ويبقي الامتداد."""
    base, ext = os.path.splitext(name or "")
    base = sanitize_fs_name(base.replace("#", "_")).strip("_ ") or "file"
    return base + (ext or ".pdf")


def clean_old_author(seg):
    """ينظف اسم المؤلف المأخوذ من سطر «المؤلف:» في بطاقة القديمة: يستخرج «(ت: 382ه)»
    ونحوه سنةَ وفاة ويحذفه، ويرفض ما ليس اسم مؤلف كـ«المحقق: ...». يعيد (الاسم، الوفاة، تنبيه)."""
    s, death, warn = (seg or "").strip(), None, None
    m = (re.search(r"\(\s*(?:ت|المتوفى)\s*:?\s*(\d+)[^)]*\)", s)
         or re.search(r"\(\s*(\d{2,4})\s*هـ?\s*\)", s))
    if m:
        death = to_int(m.group(1))
        s = (s[:m.start()] + " " + s[m.end():]).strip()
    s = re.sub(r"\s+", " ", s).strip(" .،,-")
    if re.match(r"^(المحقق|المحققون|تحقيق|حققه|المترجم|ترجمة|جمع|جمعه|إعداد|اعداد|دراسة)\s*:", s):
        warn = f"سطر المؤلف في البطاقة ليس اسم مؤلف: «{s}»"
        s = ""
    return s, death, warn


def _norm_key(s):
    """مفتاح مطابقة متسامح لأسماء الكتب والمجلدات والملفات."""
    s = str(s or "")
    s = re.sub(r"[ً-ٰٟـ]", "", s)
    s = s.translate(str.maketrans("أإآٱ", "اااا")).replace("ى", "ي").replace("ة", "ه").replace("ؤ", "و").replace("ئ", "ي")
    return re.sub(r"[^0-9a-zA-Zء-ي]+", "", s).lower()


_TOKEN_STOP = {"في", "من", "علي", "الي", "عن", "ان", "ط", "ن", "معتمد", "كتاب", "دار", "شرح"}


def _tokens(s):
    s = re.sub(r"[ً-ٰٟـ]", "", str(s or ""))
    s = s.translate(str.maketrans("أإآٱ", "اااا")).replace("ى", "ي").replace("ة", "ه").replace("ؤ", "و").replace("ئ", "ي")
    out = []
    for w in re.split(r"[^0-9a-zA-Zء-ي]+", s.lower()):
        if len(w) < 2:
            continue
        if w.startswith("ال") and len(w) - 2 >= 2:
            w = w[2:]
        elif w[0] in "لبكو" and len(w) - 1 >= 3:
            w = w[1:]
        if len(w) >= 2 and w not in _TOKEN_STOP:
            out.append(w)
    return out


def build_old_pdf_index(root, log=print):
    """فهرس لمجلد PDF مكتبة قديمة: كل مجلد فيه PDF بمساره وكلماته المميزة وملفاته."""
    index = {"entries": [], "dirs": {}, "files": {}}
    count = 0
    for r, _dirs, names in os.walk(root):
        pdfs = sorted(os.path.join(r, n) for n in names if n.lower().endswith(".pdf"))
        if not pdfs:
            continue
        rel = os.path.relpath(r, root)
        index["entries"].append({"dir": r, "rel": rel, "pdfs": pdfs, "tokens": set(_tokens(rel))})
        index["dirs"].setdefault(_norm_key(os.path.basename(r)), []).extend(pdfs)
        for p in pdfs:
            index["files"].setdefault(_norm_key(os.path.splitext(os.path.basename(p))[0]), []).append(p)
            count += 1
    log(f"فهرسة مجلد PDF القديم: {count} ملف في {root}")
    return index


def _token_match(t, cand_tokens):
    return any(t == c or (len(t) >= 4 and (c.startswith(t) or t.startswith(c))) for c in cand_tokens)


def find_old_pdfs(index, book_name, author_name="", min_score=0.5):
    """كل ملفات PDF الكتاب من مجلد القديمة (واحد أو مجلدات)، أو قائمة فارغة.
    المطابقة بكلمات اسم الكتاب المميزة داخل مسار المجلد، فتنجح حتى لو اختلف
    اسم الكتاب المسجل عن اسم مجلده (مثل «صحيح (الصحيح) لمسلم (ن) (معتمد)»)."""
    entries = index.get("entries") or []
    book_tokens = set(_tokens(book_name))
    if not book_tokens or not entries:
        return []
    author_tokens = set(_tokens(author_name))
    best, best_rank = None, None
    ambiguous = False
    for e in entries:
        matched = {t for t in book_tokens if _token_match(t, e["tokens"])}
        if not matched:
            continue
        score = len(matched) / len(book_tokens)
        if score < min_score:
            continue
        author_hit = 1 if author_tokens and any(_token_match(t, e["tokens"]) for t in author_tokens) else 0
        rank = (score, author_hit, len(e["rel"]))
        if best_rank is None or rank > best_rank:
            best, best_rank, ambiguous = e, rank, False
        elif rank == best_rank and e is not best:
            ambiguous = True
    if best is None or ambiguous:
        return []
    return list(best["pdfs"])


def find_old_pdf(index, book_name, author_name=""):
    pdfs = find_old_pdfs(index, book_name, author_name)
    return pdfs[0] if len(pdfs) == 1 else None


def pdf_author_folder(author_name, death):
    """مجلد المؤلف في مكتبة PDF كما في الشاملة: «0256 البخاري». والمؤلف بلا وفاة (99999،
    رقم المعاصرين) في «0000 المعاصرون/<المؤلف>» كما في كتب الشاملة الرسمية (كتاب 20)،
    والمؤلف «مجهولون» في «0000 المجهولون» مباشرة بلا مجلد مؤلف (كتاب 1080)."""
    name = re.sub(r"\s+", " ", author_name or "").strip() or "مؤلف غير معروف"
    if death and int(death) != 99999:
        return [f"{int(death):04d} {name}"]
    if name in ("مجهولون", "مجهول"):
        return ["0000 المجهولون"]
    return ["0000 المعاصرون", name]


def _natsort_key(p):
    return [int(t) if t.isdigit() else t.lower() for t in re.split(r"(\d+)", os.path.basename(p))]


def scan_pdf_folder(folder):
    """ملفات PDF مجلد كتاب مرتبة طبيعياً (00، 01، ... 09، 10):
    إن توزعت على مجلدات فرعية اختار أكثرها ملفات (وهو مجلد الطبعة عادة)."""
    by_dir = {}
    for r, _dirs, names in os.walk(folder):
        pdfs = [os.path.join(r, n) for n in names if n.lower().endswith(".pdf")]
        if pdfs:
            by_dir[r] = pdfs
    if not by_dir:
        return []
    best = max(by_dir.values(), key=len)
    return sorted(best, key=_natsort_key)


def find_official_pdf_dir(home, book_name, author_name, death):
    """يبحث عن مجلد مصوَّرات كتاب رسمي في الشاملة الحالية أو في الشاملة الشقيقة
    (مثل D:\\libraries\\shamela4) للقراءة فقط دون تعديلها."""
    if not book_name:
        return ""
    af = pdf_author_folder(author_name or "", death)
    variants = _folder_name_variants(book_name)
    roots = [home]
    parent = os.path.dirname(os.path.abspath(home))
    if os.path.isdir(parent):
        try:
            for d in sorted(os.listdir(parent)):
                full = os.path.join(parent, d)
                if os.path.isdir(full) and os.path.normcase(full) != os.path.normcase(os.path.abspath(home)):
                    roots.append(full)
        except OSError:
            pass
    for rt in roots:
        for v in variants:
            cand = os.path.join(rt, "pdf", *af, v)
            if os.path.isdir(cand):
                try:
                    if any(fn.lower().endswith(".pdf") for fn in os.listdir(cand)):
                        return cand
                except OSError:
                    pass
    return ""


def _place_one(src, dest_dir, link_mode, log, dest_name=None):
    """يضع ملفاً واحداً في مجلد وجهته: ربطاً صلباً إن أمكن، وإلا نسخاً. يعيد (المسار, الطريقة).
    لا يكتب في المصدر ولا يحذفه أبداً؛ الحذف (عند الاستبدال) في مجلد الوجهة فقط."""
    os.makedirs(dest_dir, exist_ok=True)
    dest = os.path.join(dest_dir, dest_name or os.path.basename(src))
    if os.path.normcase(os.path.abspath(src)) == os.path.normcase(os.path.abspath(dest)):
        return dest, "الملف في مكانه أصلاً"
    if os.path.exists(dest):
        try:
            if os.path.samefile(src, dest):
                return dest, "ربط صلب دون نسخ"
        except OSError:
            pass
        os.remove(dest)
    if link_mode in ("auto", "link"):
        try:
            os.link(src, dest)
            return dest, "ربط صلب دون نسخ"
        except OSError as e:
            if link_mode == "link":
                raise RuntimeError(f"تعذر الربط الصلب (يلزم أن يكون الملف والشاملة على نفس القرص): {e}")
            log(f"تعذر الربط الصلب ({e})؛ سيُنسخ الملف بدلاً منه")
    shutil.copy2(src, dest)
    return dest, "نسخ"


COVER_PARTS = ("", "الغلاف", "غلاف")


def _plan_pdf_entries(pdf_paths, parts, log=print):
    """يرتب ملفات الكتاب ويسمّي مداخلها في pdf_links. بلا أجزاء: ترتيب طبيعي بالاسم كما
    كان. مع الأجزاء (من جدول 0pdf في القديمة): الغلاف أولاً بلاحقة فارغة «اسم|»، ثم كل
    ملف بلاحقة جزئه «اسم|1» كما تكتبها الشاملة في كتبها الرسمية، فلا يتوقف الربط على
    ترتيب أسماء الملفات ولا على تتابع أرقام الأجزاء. يعيد [(المصدر، اسم الوجهة، المدخل)]."""
    if parts is None:
        pairs = [(None, p) for p in sorted(pdf_paths, key=_natsort_key)]
    else:
        pairs, seen = [], {}
        for part, p in zip(parts, pdf_paths):
            part = (str(part).strip() if part is not None else "")
            key = os.path.normcase(os.path.abspath(p))
            if key in seen:
                log(f"تنبيه: الملف {os.path.basename(p)} مسجل لأكثر من جزء ({seen[key]}، {part})؛ "
                    f"رُبط بالجزء الأول فقط — راجع هذا الكتاب")
                continue
            seen[key] = part
            pairs.append((part, p))
        pairs.sort(key=lambda x: (0 if x[0] in COVER_PARTS else 1, _part_key(x[0]), _natsort_key(x[1])))
    out, used = [], {}
    for part, p in pairs:
        name = sanitize_pdf_filename(os.path.basename(p))
        low = name.lower()
        if low in used and used[low] != os.path.normcase(os.path.abspath(p)):
            name = sanitize_pdf_filename(f"{part or 'cover'}_{os.path.basename(p)}")
            low = name.lower()
        used[low] = os.path.normcase(os.path.abspath(p))
        if parts is None or len(pairs) == 1:
            entry = name
        else:
            entry = f"{name}|" if part in COVER_PARTS else f"{name}|{part}"
        out.append((p, name, entry))
    return out


def _resolve_old_pdf_path(raw_path, old_root, old_pdf_root=None):
    """يحلّ مسار PDF القادم من جدول 0pdf في الشاملة القديمة، سواء كان نسبياً (rel:...)
    أو مساراً كاملاً مطلقاً (مثل D:\\libraries\\...) خارج مجلد القديمة."""
    rel = (raw_path or "").strip()
    if not rel:
        return ""
    if rel.lower().startswith("rel:"):
        rel = rel[4:].lstrip("\\/")
        parts_rel = [x for x in rel.replace("\\", "/").split("/") if x]
        full = os.path.join(old_root, *parts_rel) if parts_rel else old_root
        if not os.path.exists(full) and old_pdf_root and len(parts_rel) > 1:
            alt = os.path.join(old_pdf_root, *parts_rel[1:])
            if os.path.exists(alt):
                full = alt
        return full
    norm = os.path.normpath(rel)
    if os.path.isabs(norm) or (len(norm) >= 2 and norm[1] == ":"):
        if os.path.exists(norm):
            return norm
        parts_rel = [x for x in norm.replace("\\", "/").split("/") if x and not x.endswith(":")]
        if old_pdf_root and len(parts_rel) > 1:
            for k in range(len(parts_rel) - 1):
                if parts_rel[k].lower() in ("pdf_alukah", "pdf"):
                    alt = os.path.join(old_pdf_root, *parts_rel[k + 1:])
                    if os.path.exists(alt):
                        return alt
        return norm
    parts_rel = [x for x in rel.replace("\\", "/").split("/") if x]
    full = os.path.join(old_root, *parts_rel) if parts_rel else old_root
    if not os.path.exists(full) and old_pdf_root and len(parts_rel) > 1:
        alt = os.path.join(old_pdf_root, *parts_rel[1:])
        if os.path.exists(alt):
            full = alt
    return full


def link_book_pdfs(shamela, book_id, pdf_paths, cover=1, log=print, link_mode="auto", backup=True, parts=None, check_closed=True, clean_stale=False):
    """يربط كتاباً بملف PDF واحد أو بعدة ملفات (مجلدات)، بصيغة البرنامج نفسها:
    توضع الملفات في pdf/<مجلد المؤلف>/<اسم الكتاب>/ ويكتب pdf_links (وفي تعدد الملفات
    root وقائمة الأسماء) و pdf_ondisk و cover_ondisk. parts (اختياري، بموازاة pdf_paths):
    جزء كل ملف، فتكتب اللواحق صريحة (انظر _plan_pdf_entries). الملفات المصدر تُقرأ فقط."""
    if check_closed:
        shamela.check_closed()
    if parts is not None and len(parts) != len(pdf_paths):
        raise RuntimeError("عدد الأجزاء لا يطابق عدد ملفات PDF")
    entries = _plan_pdf_entries(pdf_paths, parts, log)
    paths = [e[0] for e in entries]
    if not paths:
        raise RuntimeError("لا ملفات PDF للربط")
    for p in paths:
        if not os.path.isfile(p):
            raise RuntimeError(f"ملف PDF غير موجود: {p}")
    row = shamela.db.execute("SELECT book_name, main_author FROM book WHERE book_id = ?", (book_id,)).fetchone()
    if not row:
        raise RuntimeError(f"الكتاب {book_id} غير موجود في الشاملة")
    book_name, author_id = row[0], row[1]
    arow = (shamela.db.execute("SELECT author_name, death_number FROM author WHERE author_id = ?",
                               (author_id,)).fetchone() if author_id else None)
    author_name = arow[0] if arow else ""
    death = arow[1] if arow else None
    dest_dir = os.path.join(shamela.home, "pdf", *pdf_author_folder(author_name, death), book_name)
    total, modes = 0, set()
    keep_names = {dname.lower() for _, dname, _ in entries}
    src_abs = {os.path.normcase(os.path.abspath(p)) for p in paths}
    for p, dname, _entry in entries:
        dest, mode = _place_one(p, dest_dir, link_mode, log, dname)
        total += os.path.getsize(dest)
        modes.add(mode)
    if clean_stale and os.path.isdir(dest_dir):
        for fn in os.listdir(dest_dir):
            if fn.lower().endswith(".pdf") and fn.lower() not in keep_names:
                fp = os.path.join(dest_dir, fn)
                if os.path.normcase(os.path.abspath(fp)) not in src_abs:
                    try:
                        os.remove(fp)
                    except OSError:
                        pass
    if len(dest_dir) > 240:
        log(f"تنبيه: مسار مجلد PDF طويل ({len(dest_dir)} حرفاً) وقد يتعذر على ويندوز أو الشاملة: {dest_dir}")
    for variant in _folder_name_variants(book_name)[1:]:
        vdir = os.path.join(shamela.home, "pdf", *pdf_author_folder(author_name, death), variant)
        if os.path.abspath(vdir) != os.path.abspath(dest_dir):
            for p, dname, _entry in entries:
                _place_one(p, vdir, link_mode, log, dname)
            if clean_stale and os.path.isdir(vdir):
                for fn in os.listdir(vdir):
                    if fn.lower().endswith(".pdf") and fn.lower() not in keep_names:
                        fp = os.path.join(vdir, fn)
                        if os.path.normcase(os.path.abspath(fp)) not in src_abs:
                            try:
                                os.remove(fp)
                            except OSError:
                                pass
    cover = int(cover) if cover else 1
    names = [e[2] for e in entries]
    if len(paths) == 1:
        links = {"files": [f"/{book_id}/{names[0]}"], "cover": cover, "size": total}
    else:
        links = {"cover": cover, "root": f"/{book_id}/", "files": names, "size": total}
    if backup:
        shamela.backup_master()
    shamela.db.execute(
        "UPDATE book SET pdf_links = ?, pdf_ondisk = 1, pdf_online = 0, cover_ondisk = ?, "
        "cover_online = NULL, printed = 1 WHERE book_id = ?",
        (json.dumps(links, ensure_ascii=False), cover, book_id))
    shamela.db.commit()
    log(f"ربط {len(paths)} ملف PDF بـ«{book_name}» ({'، '.join(sorted(modes))}): {dest_dir}")
    return dest_dir


def link_book_pdf(shamela, book_id, pdf_path, cover=1, log=print, link_mode="auto", backup=True):
    return link_book_pdfs(shamela, book_id, [pdf_path], cover, log, link_mode, backup)


# ---------------------------------------------------------------------------
# إكمال ربط الأجزاء: الشاملة لا تُظهر المصوَّر أصلاً إذا كان في النص جزء ليس له ملف
# ---------------------------------------------------------------------------

def _blank_pdf_bytes():
    """ملف PDF صحيح من صفحة واحدة فارغة (A4)، علامةً على جزء لا مصوَّر له في القديمة."""
    objs = [b"<< /Type /Catalog /Pages 2 0 R >>",
            b"<< /Type /Pages /Kids [3 0 R] /Count 1 >>",
            b"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 595 842] /Resources << >> /Contents 4 0 R >>",
            b"<< /Length 0 >>\nstream\n\nendstream"]
    out, offs = bytearray(b"%PDF-1.4\n"), []
    for i, o in enumerate(objs, 1):
        offs.append(len(out))
        out += f"{i} 0 obj\n".encode() + o + b"\nendobj\n"
    xref = len(out)
    out += f"xref\n0 {len(objs) + 1}\n0000000000 65535 f \n".encode()
    for o in offs:
        out += f"{o:010d} 00000 n \n".encode()
    out += f"trailer\n<< /Size {len(objs) + 1} /Root 1 0 R >>\nstartxref\n{xref}\n%%EOF\n".encode()
    return bytes(out)


_RANGE_RE = re.compile(r"(?<!\d)(\d{1,3})((?:\s*-\s*\d{1,3})+)(?!\d)")


def file_part_range(name):
    """الأجزاء التي يدل اسم الملف على أنه يجمعها: «01-7.pdf» ← 1..7، «sunkh1-3» ← 1..3،
    «01-02-03_147321» ← 1..3. ولا شيء لاسم بلا مدى. الأرقام الطويلة (كرقم الكتاب 147321) لا تُعد."""
    stem = os.path.splitext(os.path.basename(name or ""))[0]
    out = set()
    for m in _RANGE_RE.finditer(stem):
        nums = [int(m.group(1))] + [int(x) for x in re.findall(r"\d{1,3}", m.group(2))]
        a, b = nums[0], nums[-1]
        if a < b and b - a <= 60:
            out.update(str(k) for k in range(a, b + 1))
    return out


def _unlinked_part_file(source_pdf_paths, part, linked_names):
    """ملف PDF في مجلد الكتاب بالقديمة لم يربطه جدولها، ويبدأ اسمه برقم الجزء (01 …، 1_ …)،
    وليس ملف مقدمة (ينتهي بـ p). يعيد مساره أو None."""
    if not str(part).isdigit():
        return None
    dirs = {os.path.dirname(p) for p in source_pdf_paths if p}
    pat = re.compile(r"^0*" + str(int(part)) + r"(?!\d)")
    for d in sorted(dirs):
        if not os.path.isdir(d):
            continue
        for n in sorted(os.listdir(d)):
            stem, ext = os.path.splitext(n)
            if ext.lower() != ".pdf" or n.lower() in linked_names:
                continue
            if pat.match(stem.strip()) and not re.search(r"[pP]$", stem) and (not file_part_range(n) or str(int(part)) in file_part_range(n)):
                return os.path.join(d, n)
    return None


def repair_duplicate_pdf_entries(shamela, book_id, log=print):
    """يصلح مداخل pdf_links المكررة بلا لاحقات أجزاء (مثل ["merged_1-2.pdf", "merged_1-2.pdf"])
    بإعادة إضافة لاحقات الأجزاء الصريحة (|1، |2...) وفق ترتيب الأجزاء الفعلي في قاعدة الكتاب.
    يعيد عدد المداخل التي أُصلحت."""
    bid = int(book_id)
    row = shamela.db.execute(
        "SELECT book_name, pdf_links FROM book WHERE book_id = ?", (bid,)
    ).fetchone()
    if not row or not row[1]:
        return 0
    book_name = row[0]
    try:
        links = json.loads(row[1])
    except Exception:
        return 0
    files = [str(f) for f in (links.get("files") or [])]
    no_pipe = [f for f in files if "|" not in f]
    if len(no_pipe) == len(set(no_pipe)):
        return 0
    bp = shamela.book_path(bid)
    if not os.path.isfile(bp):
        return 0
    con = sqlite3.connect(f"file:{bp}?mode=ro", uri=True)
    try:
        db_parts = [
            str(r[0]).strip()
            for r in con.execute(
                "SELECT part FROM page WHERE part IS NOT NULL AND TRIM(CAST(part AS TEXT)) != '' "
                "GROUP BY part ORDER BY MIN(id)"
            ).fetchall()
        ]
    finally:
        con.close()
    if not db_parts:
        return 0

    repaired = 0
    if len(files) == len(db_parts):
        new_files = []
        for entry, pt in zip(files, db_parts):
            if "|" not in entry:
                new_files.append(f"{entry}|{pt}")
                repaired += 1
            else:
                new_files.append(entry)
    else:
        used_parts = set()
        for entry in files:
            if "|" in entry:
                suf = entry.split("|", 1)[1].strip()
                if suf:
                    used_parts.add(suf)
        available = [pt for pt in db_parts if pt not in used_parts]
        dup_names = {fn for fn in no_pipe if no_pipe.count(fn) > 1}
        new_files = []
        for entry in files:
            if "|" not in entry and entry in dup_names and available:
                rng = file_part_range(entry)
                chosen = None
                if rng:
                    for pt in available:
                        if pt in rng:
                            chosen = pt
                            break
                if chosen is None:
                    chosen = available[0]
                available.remove(chosen)
                used_parts.add(chosen)
                new_files.append(f"{entry}|{chosen}")
                repaired += 1
            else:
                new_files.append(entry)

    if repaired == 0:
        return 0
    links["files"] = new_files
    if "root" not in links:
        links["root"] = f"/{bid}/"
    shamela.db.execute(
        "UPDATE book SET pdf_links = ? WHERE book_id = ?",
        (json.dumps(links, ensure_ascii=False), bid),
    )
    shamela.db.commit()
    log(f"أُصلحت لواحق أجزاء المصوَّر المدمج لـ«{book_name}» ({bid})")
    return repaired


def complete_part_links(shamela, book_id, log=print):
    """لكتاب ربط ملفاته بلواحق الأجزاء (root و«اسم|جزء»): كل جزء في النص ليس له ملف يُعطى ملفاً،
    وإلا لم تُظهر الشاملة المصوَّر للكتاب كله:
    - جزء باسم (المقدمة ونحوها) ← ملف أول جزء مرقّم، باسم ثان على القرص (ربط صلب، بلا مساحة).
    - جزء مرقّم لا ملف له في القديمة ← صفحة فارغة (no_pdf_part_N.pdf) علامة أنه بلا مصوَّر.
    يعيد عدد الأجزاء التي أكملت."""
    row = shamela.db.execute("SELECT book_name, main_author, pdf_links FROM book WHERE book_id = ?",
                             (book_id,)).fetchone()
    if not row or not row[2]:
        return 0
    links = json.loads(row[2])
    files = links.get("files") or []
    if "root" not in links or not files or any("|" not in str(f) for f in files):
        return 0  # ملف واحد، أو ربط بالترتيب بلا لواحق: لا يمس
    entries = [str(f).split("|", 1) for f in files]
    blank_prefix = "no_pdf_part_"
    covered = {suf for n, suf in entries if suf and not n.startswith(blank_prefix)}
    numeric = sorted([(suf, n) for n, suf in entries if suf.isdigit()], key=lambda x: _part_key(x[0]))
    bp = shamela.book_path(book_id)
    if not os.path.isfile(bp):
        return 0
    con = sqlite3.connect(bp)
    try:
        text_parts = {str(r[0]).strip() for r in con.execute("SELECT DISTINCT part FROM page")
                      if r[0] not in (None, "")}
    finally:
        con.close()
    missing = sorted(text_parts - covered, key=_part_key)
    if not missing:
        return 0
    # ملف مسجل في القديمة لأكثر من جزء (مجلد يجمع جزأين): يُربط به كل أجزائه لا أولها وحده
    srcs = getattr(shamela, "_sources_cache", None)
    if srcs is None:
        srcs = shamela._sources_cache = load_sources(shamela.home)
    shared = {}
    for pt, path in (srcs.get(book_id) or {}).get("pdf_parts") or []:
        pt = str(pt or "").strip()
        if pt:
            shared.setdefault(pt, sanitize_pdf_filename(os.path.basename(path)))
    a = shamela.db.execute("SELECT author_name, death_number FROM author WHERE author_id = ?", (row[1],)).fetchone()
    folder = os.path.join(shamela.home, "pdf", *pdf_author_folder(a[0] if a else "", a[1] if a else None), row[0])
    os.makedirs(folder, exist_ok=True)
    added_named, added_num, notes = [], [], []
    src_paths = [remap_old_path(path) for _pt, path in (srcs.get(book_id) or {}).get("pdf_parts") or []]
    linked_lower = {os.path.basename(p).lower() for p in src_paths}
    real_names = [n for n, _s in entries if not n.startswith(blank_prefix)]
    for p in missing:
        base = shared.get(p)
        if not base:  # ملف يجمع عدة أجزاء باسمه (01-7.pdf) ويشمل هذا الجزء
            base = next((n for n in real_names if p in file_part_range(n)), None)
        if not base:  # ملف في مجلد الكتاب بالقديمة لم يربطه جدولها، يبدأ برقم الجزء
            extra = _unlinked_part_file(src_paths, p, linked_lower)
            if extra:
                name = sanitize_pdf_filename(os.path.basename(extra))
                dst = os.path.join(folder, name)
                if not os.path.exists(dst):
                    try:
                        os.link(extra, dst)
                    except OSError:
                        shutil.copy2(extra, dst)
                added_named.append(f"{name}|{p}")
                notes.append(f"«{p}» ← ملف غير مربوط في القديمة {name}")
                continue
        if base and os.path.isfile(os.path.join(folder, base)) and base not in {n for n, _s in entries}:
            base = None  # الملف ليس من ملفات هذا الكتاب المربوطة
        if base:
            stem, ext = os.path.splitext(base)
            new = sanitize_pdf_filename(f"{stem}_p{p}{ext or '.pdf'}")
            src, dst = os.path.join(folder, base), os.path.join(folder, new)
            if os.path.isfile(src):
                if not os.path.exists(dst):
                    try:
                        os.link(src, dst)
                    except OSError:
                        shutil.copy2(src, dst)
                added_named.append(f"{new}|{p}")
                notes.append(f"«{p}» ← الملف المشترك {base}")
                continue
        if not p.isdigit() and numeric:
            base = numeric[0][1]
            stem, ext = os.path.splitext(base)
            new = sanitize_pdf_filename(f"{stem}_{p}{ext or '.pdf'}")
            src, dst = os.path.join(folder, base), os.path.join(folder, new)
            if not os.path.isfile(src):
                continue
            if not os.path.exists(dst):
                try:
                    os.link(src, dst)
                except OSError:
                    shutil.copy2(src, dst)
            added_named.append(f"{new}|{p}")
            notes.append(f"«{p}» ← ملف الجزء {numeric[0][0]}")
        else:
            if any(n.startswith(blank_prefix) and suf == p for n, suf in entries):
                continue  # له صفحة فارغة من قبل ولا ملف حقيقي له
            new = sanitize_pdf_filename(f"no_pdf_part_{p}.pdf")
            dst = os.path.join(folder, new)
            if not os.path.exists(dst):
                with open(dst, "wb") as fh:
                    fh.write(_blank_pdf_bytes())
            added_num.append(f"{new}|{p}")
            notes.append(f"«{p}» ← صفحة فارغة (لا مصوَّر له في القديمة)")
    if not added_named and not added_num:
        return 0
    redone = {e.split("|", 1)[1] for e in added_named + added_num}
    files = [f for f in files if not (str(f).startswith(blank_prefix) and str(f).split("|", 1)[1] in redone)]
    covers = [f for f in files if str(f).endswith("|")]
    rest = [f for f in files if not str(f).endswith("|")]
    new_files = covers + added_named + sorted(rest + added_num, key=lambda f: _part_key(str(f).split("|", 1)[1]))
    links["files"] = new_files
    links["size"] = sum(os.path.getsize(os.path.join(folder, str(f).split("|", 1)[0]))
                        for f in new_files if os.path.isfile(os.path.join(folder, str(f).split("|", 1)[0])))
    shamela.db.execute("UPDATE book SET pdf_links = ? WHERE book_id = ?",
                       (json.dumps(links, ensure_ascii=False), book_id))
    shamela.db.commit()
    log(f"إكمال أجزاء المصوَّر «{row[0]}»: " + "، ".join(notes))
    return len(added_named) + len(added_num)


def audit_custom_pdfs(shamela, log=print, fix=True):
    """فحص شامل لمصوَّر كل كتاب مضاف، وإصلاح ما يمكن إصلاحه آلياً، وكتابة تقرير بالباقي:
    - ملف ناقص من مجلد الكتاب ← يعاد ربطه من مصدره في القديمة.
    - جزء في النص بلا ملف ← ملف مشترك / ملف يجمع أجزاء باسمه / ملف غير مربوط / صفحة فارغة.
    - ملف ليس PDF أو مقطوع، ومسار أطول من حد ويندوز ← يُذكر في التقرير.
    التقرير: pdf_audit_report.txt بجوار الأداة."""
    shamela.check_closed()
    if fix:
        shamela.backup_master()
    sources = load_sources(shamela.home)
    shamela._sources_cache = sources
    report = collections.defaultdict(list)
    stats = collections.Counter()
    for b in shamela.custom_books():
        bid = b["book_id"]
        row = dict(shamela.db.execute("SELECT * FROM book WHERE book_id = ?", (bid,)).fetchone())
        if not row.get("pdf_links"):
            continue
        stats["books"] += 1
        entry = {"row": row, "source": sources.get(bid)}
        a = shamela.db.execute("SELECT author_name, death_number FROM author WHERE author_id = ?",
                               (row["main_author"],)).fetchone()
        folder = os.path.join(shamela.home, "pdf", *pdf_author_folder(a[0] if a else "", a[1] if a else None),
                              row["book_name"])
        if len(folder) > 240:
            report["مسار مجلد المصوَّر طويل (قد لا يعرضه ويندوز أو الشاملة)"].append(f"{bid} {row['book_name']}")
        links = json.loads(row["pdf_links"])
        names = [os.path.basename(str(f).split("|", 1)[0]) for f in links.get("files") or []]
        missing = [n for n in names if not os.path.isfile(os.path.join(folder, n))]
        if missing:
            if fix:
                res = _ensure_custom_pdf(shamela, entry, log)
                stats["relinked" if "أعيد" in res else "still_missing"] += 1
                if "مفقود" in res:
                    report["ملفات مصوَّر مفقودة ولا مصدر لها في القديمة"].append(f"{bid} {row['book_name']}: {', '.join(missing[:4])}")
            else:
                report["ملفات مصوَّر مفقودة"].append(f"{bid} {row['book_name']}: {', '.join(missing[:4])}")
        if fix:
            n_dup = repair_duplicate_pdf_entries(shamela, bid, log)
            if n_dup:
                stats["parts_fixed"] += n_dup
            n = complete_part_links(shamela, bid, log)
            if n:
                stats["parts_fixed"] += n
        row2 = shamela.db.execute("SELECT pdf_links FROM book WHERE book_id = ?", (bid,)).fetchone()[0]
        for f in json.loads(row2).get("files") or []:
            name, _, suf = str(f).partition("|")
            path = os.path.join(folder, os.path.basename(name))
            if name.startswith("no_pdf_part_"):
                report["أجزاء بلا مصوَّر في القديمة (صفحة فارغة)"].append(f"{bid} {row['book_name']}: الجزء {suf}")
                continue
            if not os.path.isfile(path):
                continue
            sz = os.path.getsize(path)
            with open(path, "rb") as fh:
                head = fh.read(1024)
                fh.seek(max(0, sz - 4096))
                tail = fh.read()
            if b"%PDF" not in head:
                report["ملف ليس PDF"].append(f"{bid} {row['book_name']}: {name}")
            elif b"%%EOF" not in tail:
                report["ملف PDF مقطوع (ناقص من آخره)"].append(f"{bid} {row['book_name']}: {name}")
    os.makedirs(LOGS_DIR, exist_ok=True)
    path = os.path.join(LOGS_DIR, "pdf_audit_report.txt")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(f"فحص مصوَّر الكتب المضافة — {datetime.datetime.now():%Y-%m-%d %H:%M}\n")
        fh.write(f"كتب لها مصوَّر: {stats['books']}، أعيد ربط ملفاتها: {stats['relinked']}، "
                 f"أجزاء أُكملت: {stats['parts_fixed']}\n")
        for k, v in report.items():
            fh.write(f"\n=== {k} ({len(v)}) ===\n" + "\n".join("  " + x for x in v) + "\n")
    log(f"فحص المصوَّر: {stats['books']} كتاب؛ أعيد ربط {stats['relinked']}، أُكمل {stats['parts_fixed']} جزء؛ "
        f"التقرير: {path}")
    return dict(stats), path


def _strip_book_prefix(name):
    """يزيل البادئة التمييزية (مثل ◆ أو (حم) ) للمقارنة الدقيقة بين أسماء الكتب عبر الشاملات."""
    s = (name or "").strip()
    s = re.sub(r"^(?:◆\s*)+", "", s).strip()
    s = re.sub(r"^\([^)]{1,12}\)\s*", "", s).strip()
    return s


def sync_old_pdfs(shamela, old_root=None, log=print, cancel_event=None, progress=None):
    """يمسح جدول 0pdf في الشاملة القديمة ويربط أي مصوَّرات جديدة أُضيفت لكتب موجودة هنا
    (أو أجزاء إضافية أُضيفت لكتاب مربوط مسبقاً)، ثم يحدّث سجل المصادر ولقطة الاستعادة.
    يتحقق من تطابق مصدر الشاملة واسم الكتاب لتجنّب خلط أرقام الكتب بين شاملتين مختلفتين."""
    shamela.check_closed()
    s = load_settings()
    old_root = _resolve_old_root(old_root or s.get("old_root"))
    cur_old_root_norm = os.path.normcase(os.path.abspath(old_root)) if old_root else ""
    old_pdf_root = s.get("old_pdf_root") or (os.path.join(old_root, "pdf_Alukah") if old_root else "")
    spec_path = os.path.join(old_root or "", "Files", "special.mdb")
    if not os.path.isfile(spec_path):
        raise RuntimeError(f"لم يُعثر على قاعدة روابط القديمة: {spec_path}")

    old_names = {}
    main_path = os.path.join(old_root or "", "Files", "main.mdb")
    if os.path.isfile(main_path):
        try:
            main_db = _old_access(main_path)
            try:
                for r in _table_rows(main_db, "0bok"):
                    bkid = r.get("bkid")
                    nm = (r.get("bk") or "").strip()
                    if bkid is not None and nm:
                        old_names[bkid] = sanitize_fs_name(nm)
            finally:
                _close_db(main_db)
        except Exception as e:
            log(f"تنبيه: تعذر قراءة أسماء القديمة للتحقق ({e})")

    spec_db = _old_access(spec_path)
    pdf_old = {}
    try:
        for r in _table_rows(spec_db, "0pdf"):
            full = _resolve_old_pdf_path(r.get("PdfPath"), old_root, old_pdf_root)
            if full and os.path.isfile(full):
                pt = str(r.get("Part")).strip() if r.get("Part") not in (None, "") else ""
                pdf_old.setdefault(r.get("BkId"), []).append((pt, full))
    finally:
        _close_db(spec_db)

    for bkid in pdf_old:
        pdf_old[bkid].sort(key=lambda x: (_part_key(x[0]), _natsort_key(x[1])))

    sources = load_sources(shamela.home)
    shamela._sources_cache = sources
    rows = shamela.db.execute(
        "SELECT book_id, book_name, pdf_links FROM book WHERE book_id >= ? ORDER BY book_id",
        (CUSTOM_ID_START,),
    ).fetchall()

    added_new, updated_parts = [], []
    skipped_diff_source = 0
    skipped_name_mismatch = 0
    cancelled = False
    backed_up = False
    total_rows = len(rows)
    for idx_r, (bid, bname, pdf_links_raw) in enumerate(rows, 1):
        if cancel_event and cancel_event.is_set():
            cancelled = True
            log("تم إيقاف تحديث المصوَّرات بناءً على طلبك — ما رُبط قبل الإيقاف محفوظ.")
            break
        if progress and (idx_r == 1 or idx_r % 25 == 0 or idx_r == total_rows):
            progress(idx_r, total_rows, bname)
        src = sources.get(bid)
        if not src or not src.get("old_bkid"):
            continue
        if src.get("old_root") and cur_old_root_norm:
            if os.path.normcase(os.path.abspath(src["old_root"])) != cur_old_root_norm:
                skipped_diff_source += 1
                continue
        old_pairs = pdf_old.get(src["old_bkid"])
        if not old_pairs:
            continue
        if src["old_bkid"] in old_names:
            b_base = _strip_book_prefix(bname)
            o_base = _strip_book_prefix(old_names[src["old_bkid"]])
            if _norm_key(b_base) != _norm_key(o_base) and not (set(_tokens(b_base)) & set(_tokens(o_base))):
                skipped_name_mismatch += 1
                continue
        cur_sig = sorted(
            [(str(pt).strip() if pt is not None else "", os.path.normcase(os.path.abspath(remap_old_path(p))))
             for pt, p in (src.get("pdf_parts") or []) if p],
            key=lambda x: (_part_key(x[0]), _natsort_key(x[1])),
        )
        new_sig = sorted(
            [(str(pt).strip() if pt is not None else "", os.path.normcase(os.path.abspath(p)))
             for pt, p in old_pairs if p],
            key=lambda x: (_part_key(x[0]), _natsort_key(x[1])),
        )
        pdf_changed = (cur_sig != new_sig)
        if not pdf_links_raw or pdf_changed:
            if not backed_up:
                shamela.backup_master()
                backed_up = True
            cover = (json.loads(pdf_links_raw).get("cover") or 1) if pdf_links_raw else 1
            link_book_pdfs(
                shamela,
                bid,
                [p for _, p in old_pairs],
                cover,
                log=log,
                link_mode="auto",
                backup=False,
                parts=[pt for pt, _ in old_pairs] if len(old_pairs) > 1 else None,
                clean_stale=bool(pdf_links_raw),
            )
            updated_src = dict(src)
            updated_src["pdf_parts"] = [[pt, p] for pt, p in old_pairs]
            if cur_old_root_norm:
                updated_src["old_root"] = cur_old_root_norm
            updated_src.pop("book_id", None)
            record_source(shamela.home, bid, updated_src)
            sources[bid] = dict(updated_src, book_id=bid)
            shamela._sources_cache = sources
            complete_part_links(shamela, bid, log=log)
            if not pdf_links_raw:
                added_new.append(bname)
            else:
                updated_parts.append(bname)

    if not cancelled and cancel_event and cancel_event.is_set():
        cancelled = True
        log("تم إيقاف تحديث المصوَّرات بناءً على طلبك — ما رُبط قبل الإيقاف محفوظ.")

    if skipped_diff_source or skipped_name_mismatch:
        log(f"حماية منع الخلط: تُخطّي {skipped_diff_source} كتاباً من شاملة قديمة أخرى، "
            f"و{skipped_name_mismatch} كتاباً بسبب اختلاف الاسم رغم تشابه الرقم.")
    if added_new or updated_parts:
        update_snapshot_rows(home=shamela.home, log=log)
        if added_new:
            log(f"رُبطت مصوَّرات جديدة لـ {len(added_new)} كتاب: " + "، ".join(added_new))
        if updated_parts:
            log(f"حُدّثت/بُدّلت مصوَّرات {len(updated_parts)} كتاب: " + "، ".join(updated_parts))
    elif not cancelled:
        log("لا توجد مصوَّرات جديدة أو معدَّلة للمزامنة — كل الكتب المضافة محدثة بالفعل.")
    return {"new": added_new, "updated": updated_parts, "cancelled": cancelled}


def scan_old_name_changes(shamela, old_root=None):
    """يقارن أسماء الكتب المضافة في الشاملة الجديدة (المربوطة بأصلها في القديمة عبر old_bkid)
    بأسمائها الحالية في جدول 0bok بالشاملة القديمة (قراءة فقط).
    يعيد قائمة [(book_id, cur_name, new_name, old_bkid)]."""
    s = load_settings()
    old_root = _resolve_old_root(old_root or s.get("old_root"))
    cur_old_root_norm = os.path.normcase(os.path.abspath(old_root)) if old_root else ""
    main_path = os.path.join(old_root or "", "Files", "main.mdb")
    if not os.path.isfile(main_path):
        raise RuntimeError(f"لم يُعثر على قاعدة كتالوج القديمة: {main_path}")
    main_db = _old_access(main_path)
    old_names = {}
    try:
        for r in _table_rows(main_db, "0bok"):
            bkid = r.get("bkid")
            nm = (r.get("bk") or "").strip()
            if bkid is not None and nm:
                old_names[bkid] = sanitize_fs_name(nm)
    finally:
        _close_db(main_db)

    sources = load_sources(shamela.home)
    rows = shamela.db.execute(
        "SELECT book_id, book_name FROM book WHERE book_id >= ? ORDER BY book_id",
        (CUSTOM_ID_START,),
    ).fetchall()
    changes = []
    for bid, cur_name in rows:
        src = sources.get(bid)
        if not src or not src.get("old_bkid"):
            continue
        if src.get("old_root") and cur_old_root_norm:
            if os.path.normcase(os.path.abspath(src["old_root"])) != cur_old_root_norm:
                continue
        old_bkid = src["old_bkid"]
        new_name = old_names.get(old_bkid)
        if not new_name:
            continue
        cur_txt = (cur_name or "").strip()
        m_pfx = re.match(r"^((?:◆\s*)+|\([^)]{1,12}\)\s*)", cur_txt)
        kept_prefix = m_pfx.group(1).strip() if m_pfx else ""
        cur_base = _strip_book_prefix(cur_txt)
        new_base = _strip_book_prefix(new_name)
        if cur_base == new_base:
            continue
        # تجاهل لاحقة منع التصادم التلقائية (ق<old_bkid>) إن كان الاسم مطابقاً عداها
        if cur_base == sanitize_fs_name(f"{new_base} (ق{old_bkid})"):
            continue
        # حماية منع الخلط بين الشاملات: لا نقترح تغييراً إن لم يشترك الاسمان في أي كلمة دالة
        if not (set(_tokens(cur_base)) & set(_tokens(new_base))):
            continue
        target_name = f"{kept_prefix} {new_base}" if kept_prefix else new_base
        changes.append((bid, cur_name, target_name, old_bkid))
    return changes


def repair_custom_part_links(shamela, log=print):
    """يمر على كل الكتب المضافة ويكمل ربط الأجزاء التي ليس لها ملف (انظر complete_part_links)."""
    shamela.check_closed()
    shamela.backup_master()
    books = parts = 0
    for b in shamela.custom_books():
        n = complete_part_links(shamela, b["book_id"], log)
        if n:
            books, parts = books + 1, parts + n
    log(f"إكمال أجزاء المصوَّر: {books} كتاب، {parts} جزء")
    return {"books": books, "parts": parts}


def fill_null_parts(parts):
    """في الكتاب متعدد الأجزاء: الشاملة تربط ملفات PDF بالأجزاء، وصفحة بلا جزء
    (NULL، كبطاقة الكتاب من القديمة) بين أجزاء مرقمة تُسقط المصوَّر كله، لأن
    الرسميين لا يتركون صفحة بلا جزء إلا إذا كان لها ملف بلاحقة |0.
    تُعطى كل صفحة بلا جزء الجزءَ الذي بعدها (أو الذي قبلها في آخر الكتاب).
    الكتاب الذي كل صفحاته بلا جزء (مجلد واحد) يُترك كما هو. يعيد (الأجزاء، عدد ما عُدّل)."""
    empty = lambda v: v is None or str(v).strip() == ""
    if all(empty(v) for v in parts):
        return list(parts), 0
    out, fixed, nxt = list(parts), 0, None
    for i in range(len(out) - 1, -1, -1):
        if empty(out[i]):
            if nxt is not None:
                out[i], fixed = nxt, fixed + 1
        else:
            nxt = out[i]
    prev = None
    for i in range(len(out)):
        if empty(out[i]):
            out[i], fixed = prev, fixed + 1
        else:
            prev = out[i]
    return out, fixed


def repair_custom_null_parts(shamela, log=print):
    """يفحص قواعد الكتب المضافة (من CUSTOM_ID_START) ويسند جزءاً لكل صفحة بلا جزء
    في الكتب متعددة الأجزاء، بنسخة احتياطية من كل قاعدة تُعدَّل."""
    shamela.check_closed()
    ids = [r[0] for r in shamela.db.execute(
        "SELECT book_id FROM book WHERE book_id >= ? ORDER BY book_id", (CUSTOM_ID_START,)).fetchall()]
    stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
    books = pages = 0
    for bid in ids:
        path = shamela.book_path(bid)
        if not os.path.exists(path):
            continue
        con = sqlite3.connect(path)
        try:
            rows = con.execute("SELECT id, part FROM page ORDER BY id").fetchall()
            parts, fixed = fill_null_parts([r[1] for r in rows])
            if not fixed:
                continue
            con.close()
            shutil.copy2(path, f"{path}.bak_parts_{stamp}")
            con = sqlite3.connect(path)
            con.executemany("UPDATE page SET part = ? WHERE id = ?",
                            [(parts[i], r[0]) for i, r in enumerate(rows) if parts[i] != r[1]])
            con.commit()
            books, pages = books + 1, pages + fixed
            log(f"كتاب {bid}: أُسند جزء لـ {fixed} صفحة بلا جزء")
        finally:
            con.close()
    log(f"إصلاح الصفحات بلا جزء: {books} كتاب، {pages} صفحة")
    return {"books": books, "pages": pages}


def _relink_preserving_entries(shamela, book_id, data, src_dir, log=lambda *a: None):
    """يعيد كتابة تسجيل ربط PDF دون إفساده: إن كانت المداخل تحمل لاحقات أجزاء
    (مثل merged_1-2.pdf|1 وmerged_1-2.pdf|2 للملف المدمج الواحد) حُفظت حرفياً
    كما هي، لأن إعادة الربط من أسماء الملفات المجردة تسقط اللاحقات وتكرر
    الملف الواحد فلا تعرض الشاملة المصوَّر. وبلا لاحقات يُعاد الربط كالمعتاد."""
    entries = [str(f) for f in (data.get("files") or [])]
    basenames = [os.path.basename(e.split("|", 1)[0]) for e in entries]
    if not basenames:
        return False
    if not any("|" in e for e in entries):
        files = [os.path.join(src_dir, b) for b in basenames]
        link_book_pdfs(shamela, book_id, files, data.get("cover") or 1,
                       log=lambda *a: None, backup=False)
        return True
    seen = set()
    total_sz = 0
    for b in basenames:
        key = b.lower()
        if key in seen:
            continue
        seen.add(key)
        fp = os.path.join(src_dir, b)
        if os.path.isfile(fp):
            total_sz += os.path.getsize(fp)
    pl = dict(data)
    pl["files"] = entries
    pl["size"] = total_sz
    if "root" not in pl:
        pl["root"] = f"/{int(book_id)}/"
    if "cover" not in pl:
        pl["cover"] = 1
    shamela.db.execute(
        "UPDATE book SET pdf_links = ?, pdf_ondisk = 1, pdf_online = 0, "
        "cover_ondisk = ?, printed = 1 WHERE book_id = ?",
        (json.dumps(pl, ensure_ascii=False), pl.get("cover") or 1, int(book_id)),
    )
    shamela.db.commit()
    return True


def repair_custom_pdf_links(shamela, log=print):
    """إصلاح ربط PDF للكتب المضافة: أسماء المؤلفين الجدد جاءت من بطاقات
    القديمة مُشكَّلة بالحركات، والشاملة تبني مجلد PDF من اسم مؤلفها المجرّد
    فلا تجد الملفات. يجرّد أسماء المؤلفين في القاعدة وينقل مجلدات الكتب
    المربوطة إلى الاسم المجرّد. نقل مجلدات وتعديل أسماء فقط، بنسخة احتياطية."""
    shamela.check_closed()
    rows = shamela.db.execute(
        "SELECT b.book_id, b.book_name, b.main_author, a.author_name, a.death_number "
        "FROM book b JOIN author a ON a.author_id = b.main_author "
        "WHERE b.book_id >= ? AND b.pdf_links IS NOT NULL ORDER BY b.book_id",
        (CUSTOM_ID_START,)).fetchall()
    if not rows:
        log("لا كتب مضافة مربوطة بـ PDF")
        return {"books": 0, "moved": 0, "renamed_authors": 0}
    shamela.backup_master()
    moved = renamed = 0
    done_authors = {}
    for book_id, book_name, author_id, author_name, death in rows:
        if author_id not in done_authors:
            new_name = strip_tashkeel(author_name)
            done_authors[author_id] = (author_name, new_name)
            if new_name != author_name:
                shamela.db.execute("UPDATE author SET author_name = ? WHERE author_id = ?",
                                   (new_name, author_id))
                renamed += 1
                log(f"تجريد اسم المؤلف: «{author_name}» ← «{new_name}»")
        old_name, new_name = done_authors[author_id]
        if new_name == old_name:
            continue
        old_dir = os.path.join(shamela.home, "pdf", *pdf_author_folder(old_name, death), book_name)
        new_dir = os.path.join(shamela.home, "pdf", *pdf_author_folder(new_name, death), book_name)
        if os.path.isdir(old_dir) and not os.path.exists(new_dir):
            os.makedirs(os.path.dirname(new_dir), exist_ok=True)
            shutil.move(old_dir, new_dir)
            moved += 1
            log(f"نقل مجلد PDF «{book_name}» إلى مجلد المؤلف المجرّد")
            parent = os.path.dirname(old_dir)
            if os.path.isdir(parent) and parent != os.path.join(shamela.home, "pdf") and not os.listdir(parent):
                os.rmdir(parent)
    shamela.db.commit()
    # طور ثان: أسماء فيها شرطة مائلة (ج/ص) شطرت مجلد الكتاب مجلدين متداخلين
    # فلم تجده الشاملة؛ تُنسخ الملفات (ربطاً صلباً) إلى كل صورة محتملة للاسم.
    mirrored = 0
    for book_id, book_name, author_id, author_name, death in rows:
        variants = _folder_name_variants(book_name)
        if len(variants) < 2:
            continue
        cur_name = done_authors.get(author_id, (author_name, author_name))[1]
        base = os.path.join(shamela.home, "pdf", *pdf_author_folder(cur_name, death))
        try:
            data = json.loads(shamela.db.execute(
                "SELECT pdf_links FROM book WHERE book_id = ?", (book_id,)).fetchone()[0] or "{}")
            basenames = [os.path.basename(str(f).split("|")[0]) for f in data.get("files", [])]
        except Exception:
            basenames = []
        if not basenames:
            continue
        src_dir = None
        for cand in [os.path.join(base, v) for v in variants] + [os.path.join(base, book_name)]:
            if os.path.isdir(cand) and all(os.path.isfile(os.path.join(cand, b)) for b in basenames):
                src_dir = cand
                break
        if not src_dir:
            log(f"تعذر العثور على ملفات «{book_name}» في أي صورة لمجلده")
            continue
        for v in variants:
            vdir = os.path.join(base, v)
            if os.path.abspath(vdir) == os.path.abspath(src_dir):
                continue
            os.makedirs(vdir, exist_ok=True)
            for b in basenames:
                dst = os.path.join(vdir, b)
                if not os.path.exists(dst):
                    try:
                        os.link(os.path.join(src_dir, b), dst)
                    except OSError:
                        shutil.copy2(os.path.join(src_dir, b), dst)
            mirrored += 1
        log(f"عُكست ملفات «{book_name}» إلى {len(variants)} صورة لاسم مجلده (فيه شرطة مائلة)")
    # طور ثالث: إعادة كتابة تسجيل الربط نفسه لكل كتاب من ملفاته الموجودة،
    # فالشاملة لا تعيد النظر في كتاب لم يتغير تسجيله منذ أول فحص فاشل.
    relinked = 0
    for book_id, book_name, author_id, author_name, death in rows:
        try:
            cur_name = done_authors.get(author_id, (author_name, author_name))[1]
            base = os.path.join(shamela.home, "pdf", *pdf_author_folder(cur_name, death))
            data = json.loads(shamela.db.execute(
                "SELECT pdf_links FROM book WHERE book_id = ?", (book_id,)).fetchone()[0] or "{}")
            basenames = [os.path.basename(str(f).split("|")[0]) for f in data.get("files", [])]
            if not basenames:
                continue
            src_dir = None
            for cand in [os.path.join(base, v) for v in _folder_name_variants(book_name)] + [os.path.join(base, book_name)]:
                if os.path.isdir(cand) and all(os.path.isfile(os.path.join(cand, b)) for b in basenames):
                    src_dir = cand
                    break
            if not src_dir:
                continue
            _relink_preserving_entries(shamela, book_id, data, src_dir)
            relinked += 1
            log(f"أعيدت كتابة تسجيل ربط «{book_name}»")
        except Exception as e:
            log(f"تعذرت إعادة ربط «{book_name}»: {e}")
    # طور رابع: اسم كتاب فيه شرطة مائلة (مثل «(ج/ص)») يكسر رابط الـ PDF في
    # خادم الشاملة فلا يظهر للكتاب مصوَّر أصلاً، وإن كانت ملفاته وتسجيله
    # سليمين. يُعاد تسمية الكتاب بشرطة عادية وتُنقل ملفاته ويُعاد ربطه.
    renamed_books = 0
    for book_id, book_name, author_id, author_name, death in rows:
        if "/" not in book_name and "\\" not in book_name:
            continue
        new_book_name = sanitize_fs_name(book_name)
        if new_book_name == book_name:
            continue
        cur_author = done_authors.get(author_id, (author_name, author_name))[1]
        base = os.path.join(shamela.home, "pdf", *pdf_author_folder(cur_author, death))
        try:
            data = json.loads(shamela.db.execute(
                "SELECT pdf_links FROM book WHERE book_id = ?", (book_id,)).fetchone()[0] or "{}")
            basenames = [os.path.basename(str(f).split("|")[0]) for f in data.get("files", [])]
        except Exception:
            basenames = []
        src_dir = None
        for cand in [os.path.join(base, v) for v in _folder_name_variants(book_name)] + [os.path.join(base, book_name)]:
            if os.path.isdir(cand) and basenames and all(os.path.isfile(os.path.join(cand, b)) for b in basenames):
                src_dir = cand
                break
        dst_dir = os.path.join(base, new_book_name)
        if src_dir and os.path.abspath(src_dir) != os.path.abspath(dst_dir):
            os.makedirs(dst_dir, exist_ok=True)
            for b in basenames:
                dst = os.path.join(dst_dir, b)
                if not os.path.exists(dst):
                    try:
                        os.link(os.path.join(src_dir, b), dst)
                    except OSError:
                        shutil.copy2(os.path.join(src_dir, b), dst)
        shamela.db.execute("UPDATE book SET book_name = ? WHERE book_id = ?",
                           (new_book_name, book_id))
        shamela.db.commit()
        renamed_books += 1
        log(f"أعيدت تسمية الكتاب: «{book_name}» ← «{new_book_name}» (شرطة مائلة في الاسم)")
        if basenames and os.path.isdir(dst_dir) and all(
                os.path.isfile(os.path.join(dst_dir, b)) for b in basenames):
            _relink_preserving_entries(shamela, book_id, data, dst_dir)
            log(f"أعيد ربط PDF «{new_book_name}» من مجلده الجديد")
    log(f"انتهى الإصلاح: {len(rows)} كتاب مربوط، جُرّد {renamed} اسم مؤلف، نُقل {moved} مجلد كتاب، عُكس {mirrored} مجلد لصور الاسم، أعيد تسجيل {relinked} ربط، أعيدت تسمية {renamed_books} كتاب")
    return {"books": len(rows), "moved": moved, "renamed_authors": renamed,
            "mirrored": mirrored, "relinked": relinked, "renamed_books": renamed_books}


def make_pdf_report(home=None, log=print):
    """يكتب تقريراً عن صيغة ربط PDF في كتب الشاملة الرسمية، ليتعلم منها الربط الصحيح:
    صيغة pdf_links، وأماكن ملفات PDF الفعلية على القرص، وأي إعداد يحدد مجلدها."""
    home = home or HOME
    import glob as _glob
    lines = []
    db = Shamela(home, log=log)
    rows = db.pdf_rows()
    lines.append(f"عدد الكتب التي لها قيم PDF ظاهرة في master.db: {len(rows)} (بحد أقصى 20)")
    wanted_names = []
    for r in rows:
        lines.append("-" * 60)
        for k in sorted(r.keys()):
            lines.append(f"{k} = {r[k]!r}")
        links = r.get("pdf_links")
        if links:
            try:
                data = json.loads(links)
                for f in data.get("files", [])[:2]:
                    name = os.path.basename(str(f).split("|")[0])
                    if name:
                        wanted_names.append(name)
            except Exception:
                pass
    lines.append("=" * 60)
    lines.append("الكتب المضافة بهذه الأداة وحالة ربطها (فحص مخصص):")
    try:
        crows = db.db.execute(
            "SELECT b.*, a.author_name AS author_name, a.death_number AS death_number "
            "FROM book b LEFT JOIN author a ON a.author_id = b.main_author "
            "WHERE b.book_id >= ? ORDER BY b.book_id", (CUSTOM_ID_START,)).fetchall()
        arows = {r[0]: dict(r) for r in db.db.execute(
            "SELECT * FROM author WHERE author_id IN "
            "(SELECT main_author FROM book WHERE book_id >= ?)", (CUSTOM_ID_START,))}
    except Exception as e:
        crows = []
        arows = {}
        lines.append(f"  (تعذر جلب الكتب المضافة: {e})")
    for r in crows:
        r = dict(r)
        lines.append("-" * 60)
        for k in sorted(r.keys()):
            lines.append(f"book.{k} = {r.get(k)!r}")
        arow = arows.get(r.get("main_author")) or {}
        for k in sorted(arow.keys()):
            lines.append(f"author.{k} = {arow.get(k)!r}")
        expect = os.path.join(home, "pdf", *pdf_author_folder(r.get("author_name") or "", r.get("death_number")), r.get("book_name") or "")
        lines.append(f"المجلد المتوقع للملفات: {expect}")
        if os.path.isdir(expect):
            lines.append(f"  موجود، ملفاته: {sorted(os.listdir(expect))}")
        else:
            lines.append("  المجلد غير موجود على القرص!")
        links = r.get("pdf_links")
        if links:
            try:
                data = json.loads(links)
                for f in data.get("files", []):
                    name = os.path.basename(str(f).split("|")[0])
                    if name:
                        wanted_names.append(name)
            except Exception:
                pass
    lines.append("=" * 60)
    lines.append("أماكن ملفات PDF المرتبطة فعلياً على القرص (بحث بالاسم داخل مجلد الشاملة كله):")
    found_at = []
    if wanted_names:
        wanted = set(wanted_names)
        for root_dir, dirs, names in os.walk(home):
            dirs[:] = [d for d in dirs if d not in ("store",)]
            for n in names:
                if n in wanted:
                    found_at.append(os.path.join(root_dir, n))
            if len(found_at) > 120:
                break
    for f in found_at[:120]:
        lines.append("  " + f)
    if not found_at:
        lines.append("  (لم يعثر على أي منها داخل مجلد الشاملة)")
    lines.append("=" * 60)
    lines.append("مجلدات database الفرعية:")
    base = os.path.join(home, "database")
    try:
        for name in sorted(os.listdir(base)):
            lines.append("  " + name)
    except Exception as e:
        lines.append(f"  (تعذر: {e})")
    lines.append("=" * 60)
    lines.append("أسطر فيها pdf من ملفات إعدادات البرنامج (app و database/service):")
    cfg_hits = []
    for pat in (os.path.join(home, "app", "**", "*.properties"), os.path.join(home, "app", "**", "*.json"),
                os.path.join(home, "app", "**", "*.xml"), os.path.join(base, "service", "*")):
        for fp in _glob.glob(pat, recursive=True)[:80]:
            if not os.path.isfile(fp) or os.path.getsize(fp) > 2_000_000:
                continue
            try:
                with open(fp, encoding="utf-8", errors="replace") as fh:
                    for line in fh:
                        if "pdf" in line.lower():
                            cfg_hits.append(f"{fp}: {line.strip()[:200]}")
            except Exception:
                pass
    for h in cfg_hits[:40]:
        lines.append("  " + h)
    if not cfg_hits:
        lines.append("  (لا شيء)")
    lines.append("=" * 60)
    lines.append("مجلدات/ملفات فيها pdf داخل مجلد الشاملة:")
    found = []
    for pat in (os.path.join(base, "pdf"), os.path.join(base, "pdf", "*"),
                os.path.join(home, "pdf"), os.path.join(home, "pdf", "*")):
        found += _glob.glob(pat)
    sample_ids = [str(r["book_id"]) for r in rows[:5] if "book_id" in r]
    for bid in sample_ids:
        found += _glob.glob(os.path.join(home, "**", f"*{bid}*.pdf"), recursive=True)[:5]
    for f in found[:60]:
        lines.append("  " + f)
    if not found:
        lines.append("  (لا شيء ظاهر بالفحص السريع)")
    os.makedirs(LOGS_DIR, exist_ok=True)
    target = os.path.join(LOGS_DIR, "pdf_report.txt")
    with open(target, "w", encoding="utf-8-sig", newline="\r\n") as fh:
        fh.write("\n".join(lines) + "\n")
    log(f"كتب تقرير ربط PDF في: {target}")
    db.close()
    return target


def load_book(path, fmt=None, **opts):
    fmt = (fmt or os.path.splitext(path)[1].lstrip(".")).lower()
    log = opts.get("log", print)
    convert = opts.get("convert_notes", True)
    if fmt == "bok":
        return read_bok(path, convert_notes=convert, log=log)
    if fmt == "txt":
        return read_txt(path, page_regex=opts.get("page_regex", DEFAULT_TXT_PAGE_REGEX),
                        page_size=opts.get("page_size", DEFAULT_PAGE_SIZE),
                        auto_titles=opts.get("auto_titles", False), convert_notes=convert, log=log)
    if fmt == "epub":
        return read_epub(path, page_size=opts.get("page_size", DEFAULT_PAGE_SIZE), convert_notes=convert,
                         heading_styles=opts.get("heading_styles"), quran_opts=opts.get("quran_opts"), log=log)
    if fmt == "pdf":
        return read_pdf(path, rtl=opts.get("pdf_rtl", "auto"), convert_notes=convert, log=log)
    if fmt == "docx":
        return read_docx(path, page_size=opts.get("page_size", DEFAULT_PAGE_SIZE), convert_notes=convert, log=log)
    if fmt == "doc":
        raise RuntimeError("صيغة .doc القديمة غير مدعومة مباشرةً؛ افتح الملف في Word واحفظه بصيغة .docx ثم أضفه.")
    raise RuntimeError(f"صيغة غير مدعومة: {fmt}")


SUPPORTED_BOOK_EXTS = (".bok", ".txt", ".epub", ".pdf", ".docx")


def expand_book_paths(paths, recursive=True, log=print):
    """يحول قائمة ملفات/مجلدات إلى قائمة ملفات كتب مرتبة بلا تكرار."""
    files, seen = [], set()
    for raw in paths or []:
        if os.path.isdir(raw):
            found = []
            if recursive:
                for root_dir, dirs, names in os.walk(raw):
                    dirs.sort()
                    for name in sorted(names):
                        if name.lower().endswith(SUPPORTED_BOOK_EXTS):
                            found.append(os.path.join(root_dir, name))
            else:
                for name in sorted(os.listdir(raw)):
                    full = os.path.join(raw, name)
                    if os.path.isfile(full) and name.lower().endswith(SUPPORTED_BOOK_EXTS):
                        found.append(full)
            if not found:
                log(f"تنبيه: لا ملفات كتب مدعومة داخل المجلد: {raw}")
            candidates = found
        else:
            candidates = [raw]
        for p in candidates:
            key = os.path.normcase(os.path.abspath(p))
            if key not in seen:
                seen.add(key)
                files.append(p)
    return files


def run_add_batch(args):
    """إضافة ملف واحد أو دفعة كاملة. يعيد (الناجحة, الفاشلة)."""
    paths = expand_book_paths(args.file, recursive=getattr(args, "recursive", True))
    if not paths:
        raise RuntimeError("لا ملفات لإضافتها")
    if len(paths) > 1 and (getattr(args, "name", None) or getattr(args, "book_id", None)):
        raise RuntimeError("خيارا --name و --book-id يخصان كتاباً واحداً؛ لا تستعملهما مع دفعة")
    shamela = None if args.dry_run else Shamela(args.home)
    old_index = None
    if getattr(args, "auto_pdf", False) and getattr(args, "old_pdf_root", None) and not args.dry_run:
        old_index = build_old_pdf_index(args.old_pdf_root)
    ok, bad = [], []
    for i, path in enumerate(paths, 1):
        print(f"\n=== [{i}/{len(paths)}] {path}")
        try:
            book = load_book(path, args.format, page_regex=args.page_regex, page_size=args.page_size,
                             auto_titles=args.auto_titles, convert_notes=not args.no_footnote_convert,
                             heading_styles=args.heading_styles, pdf_rtl=args.pdf_rtl,
                             quran_opts={"lookup": not args.no_quran, "partial": args.quran_partial,
                                         "docx": args.quran_docx, "home": args.home})
            if args.name:
                book.name = args.name
            if args.author:
                book.author_name = args.author
            if args.death:
                book.death = args.death
            if args.printed:
                book.printed = 1
            if args.dry_run:
                print("الاسم:", book.name, "| المؤلف:", book.author_name, "| الوفاة:", book.death,
                      "| الصفحات:", len(book.pages), "| العناوين:", len(book.titles))
                for t in book.titles[:15]:
                    print("  " * (t["level"] - 1) + "• " + t["text"], f"(ص {t['page'] + 1})")
                if book.pages:
                    print("--- الصفحة الأولى ---\n" + book.pages[0]["body"][:600].replace("\r", "\n"))
                ok.append((path, None))
                continue
            book_id = shamela.add_book(book, args.category, args.author_id, args.book_id,
                                       progress=lambda a, b: print(f"\r{a}/{b}", end="\n" if a >= b else "", flush=True))
            if getattr(args, "pdf", None):
                if len(paths) > 1:
                    raise RuntimeError("--pdf يعمل مع كتاب واحد فقط؛ للربط الجماعي استعمل الواجهة")
                link_book_pdf(shamela, book_id, args.pdf, getattr(args, "pdf_cover", 1),
                              link_mode=getattr(args, "link_mode", "auto"))
            elif old_index is not None:
                found = find_old_pdfs(old_index, book.name, book.author_name)
                if found:
                    link_book_pdfs(shamela, book_id, found, getattr(args, "pdf_cover", 1),
                                   link_mode=getattr(args, "link_mode", "auto"))
                else:
                    print(f"لم يعثر على PDF لـ«{book.name}» في مجلد القديمة")
            ok.append((path, book_id))
        except Exception as e:
            bad.append((path, str(e)))
            print(f"فشل هذا الكتاب ولن تتوقف الدفعة: {e}")
    if len(paths) > 1 or bad:
        print(f"\n=== ملخص الدفعة: نجح {len(ok)} من {len(paths)} ===")
        for p, bid in ok:
            print(f"  نجح: {p}" + (f"  [رقم {bid}]" if bid else ""))
        for p, err in bad:
            print(f"  فشل: {p} — {err}")
    if len(paths) == 1 and bad:
        raise RuntimeError(bad[0][1])
    return ok, bad


# ---------------------------------------------------------------------------
# النسخ الاحتياطي للكتب المضافة واستعادتها (حماية من تحديثات الشاملة)
# ---------------------------------------------------------------------------


class _StoreReader:
    """قراءة وثائق مخزنة من فهارس Lucene بمعرفها مباشرة (لاستخراج نصوص الكتب المضافة)،
    عبر جسر الجافا المشترك. أول قراءة من كل فهرس تعيد فتح قارئه في الجسر حتى لا
    يقرأ لقطة قديمة من عملية سابقة في نفس الجلسة."""

    def __init__(self, home):
        self.home = home
        self._bridge = JavaLuceneBridge.get(home)
        self._opened = set()

    def doc(self, store, doc_id, fields):
        reopen = store not in self._opened
        self._opened.add(store)
        return self._bridge.read_doc(store, doc_id, fields, reopen=reopen)

    def close(self):
        pass  # الجسر مشترك؛ يُغلق مع Shamela.close أو عند خروج العملية


# ---------------------------------------------------------------------------
# سجل الكتب المضافة: حماية خفيفة من تحديثات الشاملة
# ---------------------------------------------------------------------------
# custom_sources.jsonl: مصدر كل كتاب أضافه الاستيراد من القديمة (رقمه في القديمة وملفات PDF
#   بأجزائها)، يُكتب سطراً سطراً أثناء الاستيراد.
# custom_backup/: لقطة من صفوف الكتب المضافة ومؤلفيها في master.db، ونسخ من قواعد الكتب
#   (صغيرة)، ونص الكتب التي ليس لها مصدر في القديمة فقط. ملفات PDF لا تُنسخ (حجمها ضخم):
#   تبقى في مجلدها، وإن ضاعت أعيد ربطها من مصدرها في القديمة.

SOURCES_NAME = "custom_sources.jsonl"
SNAPSHOT_DIR = "custom_backup"


# ---------------------------------------------------------------------------
# نسخة آمنة خارج مجلد الشاملة: لو مُسح مجلد الشاملة كله بقيت هذه
# ---------------------------------------------------------------------------
SAFE_FILES = [f"KhadimAlShamela_v{APP_VERSION}.exe", "KhadimAlShamela.exe", f"ShamelaBooksTool_v{APP_VERSION}.exe", "ShamelaBooksTool.exe", "add_book.py", "run_add_book.bat", "استعادة بعد التحديث.bat", "فحص وإصلاح المصور.bat",
              "حفظ نسخة سريعة لقاعدة الشاملة.bat", "استعادة فورية لقاعدة الشاملة.bat",
              "تحديث المصورات من القديمة.bat",
              "add_book_settings.json", "requirements.txt", "setup.bat", "تعليمات.txt", "custom_sources.jsonl"]
SAFE_DIRS = ["custom_backup"]
SAFE_README = """نسخة آمنة لكتب الشاملة 4 المضافة (تُحدَّث تلقائياً بعد كل استيراد وكل لقطة)

بعد تحديث عادي للشاملة (مجلد الشاملة {home} باقٍ):
  1. أغلق برنامج الشاملة.
  2. افتح المجلد {home}
  3. انقر نقراً مزدوجاً على الملف «استعادة بعد التحديث.bat»
  4. في النافذة السوداء اضغط أي زر، وانتظر حتى تظهر «انتهت الاستعادة»، ثم افتح الشاملة.
  (طريقة أخرى: انقر على run_add_book.bat ثم «نسخ احتياطي / استعادة»
   ثم «بعد تحديث الشاملة: أعد الكتب المضافة كما كانت»)

إن مُسح مجلد الشاملة كله:
  1. ثبّت الشاملة 4 من جديد في {home} وافتحها مرة ثم أغلقها.
  2. انسخ كل ما في هذا المجلد إلى {home} (الملفات والمجلدات كما هي).
  3. شغّل setup.bat مرة إن لم تكن مكتبات بايثون مثبتة.
  4. أغلق الشاملة، ثم انقر نقراً مزدوجاً على «استعادة بعد التحديث.bat» كما في الخطوات السابقة.

ما تعيده الاستعادة: كل الكتب المضافة بأرقامها نفسها، ومؤلفيها، وربط مصوَّرها
(مع إصلاحات الأجزاء والمجلدات المشتركة والصفحات الفارغة). الكتاب السليم لا يُمس.

محتويات هذا المجلد — لا تحذف شيئاً منه:
  - custom_backup (مجلد)      : لقطة الكتب المضافة (أرقامها، مؤلفوها، ربط مصوَّرها، قواعدها)؛ منها تتم الاستعادة.
  - custom_sources.jsonl      : مصدر كل كتاب مضاف في الشاملة القديمة وملفات مصوَّره بأجزائها.
  - ShamelaBooksTool.exe      : الأداة نفسها (النسخة العامة).
  - add_book.py               : أداة الإضافة والربط والاستعادة.
  - run_add_book.bat          : يشغّل الأداة.
  - استعادة بعد التحديث.bat   : ينفذ الاستعادة بنقرة.
  - فحص وإصلاح المصور.bat     : إن ظهر كتاب مضاف مصوَّره لا يفتح أو ناقص: يفحص كل الكتب ويصلح ما يمكن ويكتب تقريراً.
  - add_book_settings.json    : إعدادات الأداة.
  - setup.bat و requirements.txt : تثبيت مكتبات بايثون للأداة.
  - تعليمات.txt               : تعليمات الأداة.
  - هذا الملف                 : خطوات الاستعادة.
هذا المجلد يتجدد تلقائياً من {home} بعد كل استيراد وكل لقطة.

للنقل إلى جهاز آخر: انظر قسم «النقل إلى جهاز آخر» في تعليمات.txt (نافذة «المسارات» في الأداة).

ما تحتاجه الاستعادة:
  - مجلد الشاملة القديمة {old_root} في مكانه (منه تُعاد النصوص والمصوَّرات).
  - هذا المجلد أو ما نُسخ منه: custom_backup و custom_sources.jsonl.
  - للاحتياط من تلف القرص: انسخ هذا المجلد من وقت لآخر إلى قرص آخر أو Google Drive.
"""


def _beside_home(home, suffix):
    """مجلد بجوار مجلد الشاملة 4: <الأب>/<اسم مجلد الشاملة><لاحقة>."""
    home = home or HOME
    parent = os.path.dirname(os.path.normpath(home)) or home
    name = os.path.basename(os.path.normpath(home)) or "shamela4"
    return os.path.join(parent, f"{name}{suffix}")


def safe_copy_dir(home=None):
    """مكان النسخة الآمنة: المختار في «المسارات»، وإلا داخل مجلد بيانات الأداة المرتب."""
    return load_settings().get("safe_copy_dir") or DEFAULT_SAFE_DIR


def mirror_safe_copy(home, log=print):
    """ينسخ ما تحتاجه الاستعادة (اللقطة، وسجل المصادر، والنسخ المصدَّرة، والأداة) إلى المجلد الآمن."""
    dest = safe_copy_dir(home)
    if os.path.normcase(os.path.abspath(dest)) == os.path.normcase(os.path.abspath(home)):
        return None
    os.makedirs(dest, exist_ok=True)
    for f in SAFE_FILES:
        src = os.path.join(home, f)
        if os.path.isfile(src):
            shutil.copy2(src, os.path.join(dest, f))
    for d in SAFE_DIRS:
        src = os.path.join(home, d)
        if not os.path.isdir(src):
            continue
        tmp, final = os.path.join(dest, d + ".new"), os.path.join(dest, d)
        if os.path.isdir(tmp):
            shutil.rmtree(tmp)
        shutil.copytree(src, tmp)
        if os.path.isdir(final):
            shutil.rmtree(final)
        os.rename(tmp, final)
    with open(os.path.join(dest, "اقرأني - الاستعادة.txt"), "w", encoding="utf-8") as fh:
        fh.write(SAFE_README.replace("{home}", home).replace(
            "{old_root}", load_settings().get("old_root") or "مجلد الشاملة القديمة"))
    log(f"النسخة الآمنة حُدّثت في {dest}")
    return dest


def _safe_alt(path, home):
    """مسار بديل في النسخة الآمنة لملف كان داخل مجلد الشاملة ثم ضاع."""
    try:
        rel = os.path.relpath(path, home)
    except ValueError:
        return None
    if rel.startswith(".."):
        return None
    alt = os.path.join(safe_copy_dir(home), rel)
    return alt if os.path.exists(alt) else None


def vault_dir_path(home=None):
    """مسار خزنة الكتب المضافة فقط (للاستعادة الفورية مع الحفاظ على التحديثات الرسمية)."""
    d = load_settings().get("vault_dir")
    if d:
        return d
    return DEFAULT_VAULT_DIR


def mark_vault_dirty(reason="", home=None):
    """يسجّل وجود إضافات أو تعديلات بعد آخر حفظ للخزنة لتذكير المستخدم بأخذ نسخة احتياطية."""
    try:
        s = load_settings()
        s["vault_dirty"] = True
        s["vault_dirty_reason"] = str(reason or "")
        s["vault_dirty_at"] = datetime.datetime.now().strftime("%Y-%m-%d %H:%M")
        save_settings(s)
    except Exception:
        pass


def clear_vault_dirty():
    """يمسح علامة التعديلات غير المحفوظة بعد حفظ الخزنة الفورية بنجاح."""
    try:
        s = load_settings()
        s["vault_dirty"] = False
        s["vault_dirty_reason"] = ""
        s["vault_dirty_at"] = ""
        save_settings(s)
    except Exception:
        pass


def get_vault_dirty():
    """يعيد (dirty_bool, reason, when)."""
    try:
        s = load_settings()
        return bool(s.get("vault_dirty")), str(s.get("vault_dirty_reason") or ""), str(s.get("vault_dirty_at") or "")
    except Exception:
        return False, "", ""


def _count_book_parts(home, book_id):
    """يعيد عدد الأجزاء المختلفة المسجّلة في قاعدة الكتاب الصغيرة."""
    bid = int(book_id)
    bp = os.path.join(home, "database", "book", f"{bid % 1000:03d}", f"{bid}.db")
    if not os.path.isfile(bp):
        return 0
    con = None
    try:
        con = sqlite3.connect(f"file:{bp}?mode=ro", uri=True)
        row = con.execute(
            "SELECT COUNT(DISTINCT TRIM(CAST(part AS TEXT))) FROM page "
            "WHERE part IS NOT NULL AND TRIM(CAST(part AS TEXT)) != ''"
        ).fetchone()
        return int(row[0] or 0) if row else 0
    except Exception:
        return 0
    finally:
        if con is not None:
            try:
                con.close()
            except Exception:
                pass


def _dir_size_bytes(path):
    total = 0
    stack = [path]
    while stack:
        cur = stack.pop()
        try:
            with os.scandir(cur) as it:
                for entry in it:
                    try:
                        if entry.is_dir(follow_symlinks=False):
                            stack.append(entry.path)
                        elif entry.is_file(follow_symlinks=False):
                            total += entry.stat(follow_symlinks=False).st_size
                    except OSError:
                        pass
        except OSError:
            pass
    return total


def _format_size_ar(nbytes):
    if not nbytes or nbytes <= 0:
        return "0 ميجا"
    mb = nbytes / (1024.0 * 1024.0)
    if mb >= 1024.0:
        return f"{mb / 1024.0:.2f} جيجا"
    if mb >= 10.0:
        return f"{mb:.0f} ميجا"
    return f"{mb:.1f} ميجا"


def _guard_vault_dir(dst, log=print):
    norm_dst = os.path.normcase(os.path.abspath(dst))
    norm_script = os.path.normcase(os.path.abspath(SCRIPT_DIR))
    _cur_exe = os.path.basename(sys.executable) if getattr(sys, "frozen", False) else "KhadimAlShamela.exe"
    if (norm_dst == norm_script
            or os.path.isfile(os.path.join(dst, _cur_exe))
            or os.path.isfile(os.path.join(dst, "KhadimAlShamela.exe"))
            or bool(glob.glob(os.path.join(dst, "KhadimAlShamela*.exe")))
            or os.path.isfile(os.path.join(dst, "ShamelaBooksTool.exe"))
            or bool(glob.glob(os.path.join(dst, "ShamelaBooksTool*.exe")))
            or os.path.isfile(os.path.join(dst, "add_book_universal.py"))):
        safe_sub = os.path.join(dst, "النسخة_الفورية_للكتب_المضافة")
        log(f"تنبيه أمان: لحماية ملفات البرنامج، ستُحفظ النسخة داخل المجلد الفرعي: {safe_sub}")
        return safe_sub
    return dst


def custom_vault_info(vault_dir=None, home=None):
    """يعيد معلومات خزنة الكتب المضافة فقط (manifest.json + store + books)."""
    home = home or HOME
    path = vault_dir or vault_dir_path(home)
    man_path = os.path.join(path, "manifest.json")
    store_dir = os.path.join(path, "store")
    exists = os.path.isfile(man_path) and os.path.isdir(store_dir)
    info = {
        "path": path,
        "exists": False,
        "created_at": None,
        "book_count": None,
        "author_count": None,
        "category_count": None,
        "size_bytes": 0,
        "size_text": "",
        "lucene": None,
        "codec": None,
    }
    if not exists:
        return info
    try:
        with open(man_path, encoding="utf-8") as fh:
            man = json.load(fh)
        info["exists"] = True
        info["created_at"] = man.get("created_at")
        info["book_count"] = man.get("book_count", len(man.get("books") or []))
        info["author_count"] = man.get("author_count", len(man.get("authors") or []))
        info["category_count"] = man.get("category_count", len(man.get("categories") or []))
        info["lucene"] = man.get("lucene")
        info["codec"] = man.get("codec")
        sz = _dir_size_bytes(path)
        info["size_bytes"] = sz
        info["size_text"] = _format_size_ar(sz)
    except Exception:
        info["exists"] = False
    return info


def _swap_dir_atomic(src_new, dst):
    old = dst + ".old"
    if os.path.isdir(old):
        shutil.rmtree(old)
    if os.path.isdir(dst):
        os.rename(dst, old)
    os.rename(src_new, dst)
    if os.path.isdir(old):
        shutil.rmtree(old, ignore_errors=True)


VAULT_INCREMENTAL_MAX_BOOKS = 200


def _db_file_sig(path):
    try:
        st = os.stat(path)
        return [int(st.st_size), int(st.st_mtime)]
    except OSError:
        return None


def _book_lucene_meta_sig(row):
    skip = {"pdf_links", "pdf_meta", "pdf_ondisk", "pdf_online"}
    return tuple(sorted((k, row.get(k)) for k in row.keys() if k not in skip))


def _author_lucene_sig(row):
    return tuple(sorted((k, row.get(k)) for k in row.keys()))


def _dir_size_bytes(path):
    total = 0
    try:
        for r, _ds, fs in os.walk(path):
            for fn in fs:
                try:
                    total += os.path.getsize(os.path.join(r, fn))
                except OSError:
                    pass
    except OSError:
        pass
    return total


def _fmt_size_ar(nbytes):
    if nbytes >= 1024 ** 3:
        return f"{nbytes / (1024 ** 3):.2f} جيجا"
    return f"{nbytes / (1024 ** 2):.0f} ميجا"


def _fmt_elapsed_ar(sec):
    sec = max(0, int(sec))
    if sec >= 60:
        return f"{sec // 60} د {sec % 60} ث"
    return f"{sec} ث"


def _start_vault_heartbeat(watch_dir, start_t, progress=None, log=None,
                           start_pct=6, max_pct=63, est_bytes=0, mode_label="استخراج الفهارس"):
    """خيط مراقبة حيّ يحدّث شريط التقدم والسجل كل ثانيتين أثناء عمل محرك Lucene
    حتى يرى المستخدم الحجم المكتوب والمرحلة الحالية والزمن المنقضي مباشرةً."""
    stop_ev = threading.Event()
    stage_order = (
        ("s_author", "فهرس أسماء المؤلفين"),
        ("author", "بطاقات المؤلفين"),
        ("s_book", "فهرس أسماء الكتب"),
        ("book", "بطاقات الكتب"),
        ("title", "فهرس العناوين"),
        ("page", "فهرس الصفحات"),
    )

    def _run():
        last_log_t = start_t
        ticks = 0
        while not stop_ev.wait(2.0):
            ticks += 1
            elapsed = time.monotonic() - start_t
            written = _dir_size_bytes(watch_dir)
            stage_ar = mode_label
            for folder, lbl in stage_order:
                if os.path.isdir(os.path.join(watch_dir, folder)):
                    stage_ar = lbl
                    break
            span = max(1, max_pct - start_pct)
            if est_bytes > 0 and written > 0:
                ratio = min(0.95, written / float(est_bytes))
                # مزيج لطيف يضمن استمرار الحركة أثناء دمج المقاطع حتى بعد استقرار الحجم مؤقتاً
                time_hint = min(0.97, ticks / max(1.0, ticks + 40.0))
                pct = start_pct + int(span * max(ratio * 0.9, time_hint * 0.85))
            else:
                pct = start_pct + int(span * min(0.9, ticks / max(1.0, ticks + 20.0)))
            pct = max(start_pct, min(max_pct, pct))
            size_txt = _fmt_size_ar(written)
            time_txt = _fmt_elapsed_ar(elapsed)
            if progress:
                progress(pct, 100, int(elapsed), f"{stage_ar} — {size_txt} ({time_txt})")
            if log and (time.monotonic() - last_log_t >= 30.0):
                last_log_t = time.monotonic()
                log(f"الحفظ يعمل بنشاط: {stage_ar} — كُتب {size_txt} (مضى {time_txt}) ...")

    t = threading.Thread(target=_run, name="vault-heartbeat", daemon=True)
    t.start()

    def _stop():
        stop_ev.set()
        t.join(timeout=1.0)

    return _stop


def save_custom_vault(home=None, vault_dir=None, log=print, progress=None, cancel_event=None, force_full=False):
    """يحفظ الكتب المضافة وحدها فقط (1000001+) في خزنة مستقلة صغيرة الحجم.
    يدعم الحفظ الذكي التفاضلي فوق آخر نسخة محفوظة:
    - fast_meta: إذا تغيّرت روابط المصوَّرات أو التصنيفات فقط (ثوانٍ معدودة دون لمس الفهرس).
    - incremental: إذا أُضيف أو عُدِّل أو حُذف عدد محدود من الكتب/المؤلفين (يحدّث التغيير فقط فوق الفهرس).
    - full: لأول حفظ أو عند تغيّر عدد كبير من الكتب (>200) أو عند تعذّر التحديث التفاضلي."""
    home = home or HOME
    JavaLuceneBridge.close_shared(home)
    if is_shamela_running(home):
        raise RuntimeError("برنامج الشاملة يعمل الآن، أغلقه أولاً قبل الحفظ.")
    db_path = os.path.join(home, "database", "master.db")
    if not os.path.isfile(db_path):
        raise RuntimeError(f"قاعدة بيانات الشاملة غير موجودة في: {db_path}")
    dst = _guard_vault_dir(vault_dir or vault_dir_path(home), log=log)
    if os.path.normcase(os.path.abspath(dst)) == os.path.normcase(os.path.abspath(os.path.join(home, "database"))):
        raise RuntimeError("مجلد الحفظ يطابق مجلد القاعدة نفسه؛ اختر مساراً مختلفاً.")

    con = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    con.row_factory = sqlite3.Row
    try:
        total_books_all = int(con.execute("SELECT COUNT(*) FROM book").fetchone()[0] or 0)
        books = [dict(r) for r in con.execute(
            "SELECT * FROM book WHERE book_id >= ? ORDER BY book_id", (CUSTOM_ID_START,)
        ).fetchall()]
        authors = [dict(r) for r in con.execute(
            "SELECT * FROM author WHERE author_id >= ? ORDER BY author_id", (CUSTOM_ID_START,)
        ).fetchall()]
        categories = [dict(r) for r in con.execute(
            "SELECT * FROM category WHERE category_id >= ? OR category_id = ? ORDER BY category_id",
            (CUSTOM_CAT_START, ADDED_BOOKS_CAT),
        ).fetchall()]
        book_ids = [int(r["book_id"]) for r in books]
        author_ids = [int(r["author_id"]) for r in authors]
        ab_rows = []
        cab_rows = []
        if book_ids:
            for chunk_start in range(0, len(book_ids), 500):
                chunk = book_ids[chunk_start:chunk_start + 500]
                q = ",".join("?" * len(chunk))
                ab_rows.extend(
                    dict(r) for r in con.execute(f"SELECT * FROM author_book WHERE book_id IN ({q})", chunk).fetchall()
                )
                try:
                    cab_rows.extend(
                        dict(r) for r in con.execute(f"SELECT * FROM coauthor_book WHERE book_id IN ({q})", chunk).fetchall()
                    )
                except sqlite3.OperationalError:
                    pass
    finally:
        con.close()

    if not books:
        raise RuntimeError("لا توجد كتب مضافة (1000001+) لحفظها.")

    os.makedirs(dst, exist_ok=True)
    man_path = os.path.join(dst, "manifest.json")
    man_new = os.path.join(dst, "manifest.json.new")
    vault_store = os.path.join(dst, "store")
    vault_books = os.path.join(dst, "books")
    sources = load_sources(home)
    book_id_set = set(book_ids)
    cur_db_sigs = {}
    for bid in book_ids:
        sub = f"{bid % 1000:03d}"
        sig = _db_file_sig(os.path.join(home, "database", "book", sub, f"{bid}.db"))
        if sig is not None:
            cur_db_sigs[str(bid)] = sig

    def _build_manifest(lucene_ver, codec_name, store_counts, copied_dbs, save_mode):
        return {
            "version": 2,
            "created_at": datetime.datetime.now().strftime("%Y-%m-%d %H:%M"),
            "save_mode": save_mode,
            "lucene": lucene_ver,
            "codec": codec_name,
            "book_count": len(books),
            "author_count": len(authors),
            "category_count": len(categories),
            "copied_dbs": copied_dbs,
            "store_counts": store_counts,
            "db_sigs": cur_db_sigs,
            "books": books,
            "authors": authors,
            "categories": categories,
            "author_book": ab_rows,
            "coauthor_book": cab_rows,
            "sources": {str(k): v for k, v in sources.items() if int(k) in book_id_set},
        }

    start = time.monotonic()
    save_mode = "full"

    # محاولة الحفظ الذكي (fast_meta أو incremental) فوق آخر نسخة محفوظة إن وجدت
    prev_man = None
    if (not force_full
            and os.path.isfile(man_path)
            and os.path.isdir(os.path.join(vault_store, "page"))
            and os.path.isdir(vault_books)):
        try:
            with open(man_path, "r", encoding="utf-8") as fh:
                cand = json.load(fh)
            if isinstance(cand, dict) and isinstance(cand.get("books"), list) and isinstance(cand.get("authors"), list):
                prev_man = cand
        except Exception as ex:
            log(f"تنبيه: تعذر قراءة بيانات النسخة السابقة ({ex})؛ سيُجرى حفظ كامل.")

    if prev_man is not None:
        cur_books_by_id = {int(r["book_id"]): r for r in books}
        prev_books_by_id = {int(r["book_id"]): r for r in prev_man.get("books", []) if "book_id" in r}
        cur_authors_by_id = {int(r["author_id"]): r for r in authors}
        prev_authors_by_id = {int(r["author_id"]): r for r in prev_man.get("authors", []) if "author_id" in r}
        prev_db_sigs = prev_man.get("db_sigs") or {}

        cur_ids = set(cur_books_by_id.keys())
        prev_ids = set(prev_books_by_id.keys())
        added_book_ids = sorted(cur_ids - prev_ids)
        removed_book_ids = sorted(prev_ids - cur_ids)
        changed_db_book_ids = []
        changed_meta_book_ids = []
        for bid in sorted(cur_ids & prev_ids):
            sub = f"{bid % 1000:03d}"
            prev_sig = prev_db_sigs.get(str(bid))
            if prev_sig is None:
                prev_sig = _db_file_sig(os.path.join(vault_books, sub, f"{bid}.db"))
            cur_book = cur_books_by_id[bid]
            prev_book = prev_books_by_id[bid]
            if (cur_db_sigs.get(str(bid)) != prev_sig
                    or prev_book.get("book_date") != cur_book.get("book_date")
                    or prev_book.get("main_author") != cur_book.get("main_author")):
                changed_db_book_ids.append(bid)
            elif _book_lucene_meta_sig(prev_book) != _book_lucene_meta_sig(cur_book):
                changed_meta_book_ids.append(bid)

        changed_author_ids = sorted(
            aid for aid in cur_authors_by_id
            if aid not in prev_authors_by_id
            or _author_lucene_sig(prev_authors_by_id[aid]) != _author_lucene_sig(cur_authors_by_id[aid])
        )
        removed_author_ids = sorted(set(prev_authors_by_id.keys()) - set(cur_authors_by_id.keys()))

        no_lucene_diff = (
            not added_book_ids
            and not removed_book_ids
            and not changed_db_book_ids
            and not changed_meta_book_ids
            and not changed_author_ids
            and not removed_author_ids
        )
        if no_lucene_diff:
            save_mode = "fast_meta"
            log("لا توجد كتب جديدة أو معدَّلة النص — تحديث فوري لروابط المصوَّرات والبيانات فقط ...")
            if progress:
                progress(30, 100, 0, "تحديث بيانات وروابط المصوَّرات ...")
            if os.path.isfile(man_new):
                os.remove(man_new)
            manifest = _build_manifest(
                prev_man.get("lucene"),
                prev_man.get("codec"),
                prev_man.get("store_counts") or {},
                len(cur_db_sigs),
                save_mode,
            )
            with open(man_new, "w", encoding="utf-8") as fh:
                json.dump(manifest, fh, ensure_ascii=False)
            os.replace(man_new, man_path)
        elif (len(added_book_ids) + len(changed_db_book_ids) <= VAULT_INCREMENTAL_MAX_BOOKS
              and len(removed_book_ids) <= VAULT_INCREMENTAL_MAX_BOOKS):
            try:
                save_mode = "incremental"
                del_page_ids = sorted(set(removed_book_ids + changed_db_book_ids))
                exp_page_ids = sorted(set(added_book_ids + changed_db_book_ids))
                del_meta_ids = sorted(set(removed_book_ids + changed_db_book_ids + changed_meta_book_ids))
                exp_meta_ids = sorted(set(added_book_ids + changed_db_book_ids + changed_meta_book_ids))
                del_auth_ids = sorted(set(removed_author_ids + changed_author_ids))
                exp_auth_ids = list(changed_author_ids)
                log(
                    f"حفظ ذكي للتغييرات فقط فوق النسخة السابقة: "
                    f"+{len(added_book_ids)} كتاب جديد، "
                    f"~{len(changed_db_book_ids)} نص معدَّل، "
                    f"~{len(changed_meta_book_ids)} عنوان/بطاقة معدَّلة، "
                    f"-{len(removed_book_ids)} محذوف، "
                    f"ومؤلفون (+/~{len(changed_author_ids)}، -{len(removed_author_ids)}) ..."
                )
                if progress:
                    progress(10, 100, 0, "تحديث فهرس النسخة المحفوظة بالتغييرات فقط ...")
                if cancel_event and cancel_event.is_set():
                    raise OperationCancelled("تم إيقاف عملية الحفظ بناءً على طلبك.")
                bridge = JavaLuceneBridge(home)
                stop_hb = _start_vault_heartbeat(
                    vault_store, start, progress=progress, log=log,
                    start_pct=12, max_pct=68, est_bytes=0, mode_label="تحديث الفهرس",
                )
                try:
                    upd = bridge.update_custom_store(
                        vault_store,
                        delete_page_book_ids=del_page_ids,
                        export_page_book_ids=exp_page_ids,
                        delete_meta_book_ids=del_meta_ids,
                        export_meta_book_ids=exp_meta_ids,
                        delete_author_ids=del_auth_ids,
                        export_author_ids=exp_auth_ids,
                    )
                finally:
                    stop_hb()
                    bridge.close()
                if cancel_event and cancel_event.is_set():
                    raise OperationCancelled("تم إيقاف عملية الحفظ بناءً على طلبك.")
                if progress:
                    progress(70, 100, int(time.monotonic() - start), "نسخ قواعد الكتب الجديدة/المعدَّلة ...")

                for idx, bid in enumerate(exp_page_ids, 1):
                    if cancel_event and cancel_event.is_set():
                        raise OperationCancelled("تم إيقاف عملية الحفظ بناءً على طلبك.")
                    sub = f"{bid % 1000:03d}"
                    src_db = os.path.join(home, "database", "book", sub, f"{bid}.db")
                    if os.path.isfile(src_db):
                        dst_sub = os.path.join(vault_books, sub)
                        os.makedirs(dst_sub, exist_ok=True)
                        dst_db = os.path.join(dst_sub, f"{bid}.db")
                        tmp_db = dst_db + ".tmp"
                        shutil.copy2(src_db, tmp_db)
                        os.replace(tmp_db, dst_db)
                    if progress and (idx == len(exp_page_ids) or idx % 20 == 0):
                        pct = 70 + int(20 * idx / max(1, len(exp_page_ids)))
                        progress(pct, 100, int(time.monotonic() - start), f"{bid}.db")

                for bid in removed_book_ids:
                    sub = f"{bid % 1000:03d}"
                    old_db = os.path.join(vault_books, sub, f"{bid}.db")
                    if os.path.isfile(old_db):
                        try:
                            os.remove(old_db)
                        except OSError:
                            pass

                if os.path.isfile(man_new):
                    os.remove(man_new)
                manifest = _build_manifest(
                    upd.get("lucene") or prev_man.get("lucene"),
                    upd.get("codec") or prev_man.get("codec"),
                    upd.get("counts") or {},
                    len(cur_db_sigs),
                    save_mode,
                )
                with open(man_new, "w", encoding="utf-8") as fh:
                    json.dump(manifest, fh, ensure_ascii=False)
                os.replace(man_new, man_path)
            except OperationCancelled:
                if os.path.isfile(man_new):
                    try:
                        os.remove(man_new)
                    except OSError:
                        pass
                raise
            except Exception as inc_ex:
                log(f"تنبيه: تعذر الحفظ التفاضلي ({inc_ex})؛ سيُنتقل إلى الحفظ الكامل لضمان السلامة.")
                save_mode = "full"
        else:
            log(
                f"عدد التغييرات كبير ({len(added_book_ids) + len(changed_db_book_ids)} كتاباً مضافاً/معدَّلاً، "
                f"{len(removed_book_ids)} محذوفاً)؛ سيُجرى حفظ كامل لضمان السرعة والأمان."
            )
            save_mode = "full"

    if save_mode == "full":
        store_new = os.path.join(dst, "store.new")
        books_new = os.path.join(dst, "books.new")
        for p in (store_new, books_new):
            if os.path.isdir(p):
                shutil.rmtree(p)
        if os.path.isfile(man_new):
            os.remove(man_new)
        os.makedirs(books_new, exist_ok=True)
        try:
            log(f"جاري استخراج فهارس الكتب المضافة فقط ({len(books)} كتاباً، {len(authors)} مؤلفاً) ...")
            if progress:
                progress(5, 100, 0, "استخراج فهارس Lucene للكتب المضافة ...")
            src_page_bytes = _dir_size_bytes(os.path.join(home, "database", "store", "page"))
            est_vault_bytes = (
                int(src_page_bytes * (len(books) / float(max(1, total_books_all))))
                if src_page_bytes > 0 and total_books_all > 0
                else 5 * (1024 ** 3)
            )
            bridge = JavaLuceneBridge(home)
            stop_hb = _start_vault_heartbeat(
                store_new, start, progress=progress, log=log,
                start_pct=6, max_pct=63, est_bytes=est_vault_bytes, mode_label="استخراج الفهارس",
            )
            try:
                exp = bridge.export_custom_store(store_new, book_ids, author_ids)
            finally:
                stop_hb()
                bridge.close()
            if cancel_event and cancel_event.is_set():
                raise OperationCancelled("تم إيقاف عملية الحفظ بناءً على طلبك.")
            if progress:
                progress(65, 100, int(time.monotonic() - start), "نسخ قواعد الكتب الصغيرة ...")
            counts = exp.get("counts") or {}
            log(
                f"استُخرجت فهارس الكتب المضافة فقط: "
                f"{counts.get('page', 0)} صفحة، {counts.get('title', 0)} عنواناً، "
                f"{counts.get('book', 0)} بطاقة كتاب، {counts.get('author', 0)} مؤلفاً."
            )

            copied_dbs = 0
            for idx, bid in enumerate(book_ids, 1):
                if cancel_event and cancel_event.is_set():
                    raise OperationCancelled("تم إيقاف عملية الحفظ بناءً على طلبك.")
                sub = f"{bid % 1000:03d}"
                src_db = os.path.join(home, "database", "book", sub, f"{bid}.db")
                if os.path.isfile(src_db):
                    dst_sub = os.path.join(books_new, sub)
                    os.makedirs(dst_sub, exist_ok=True)
                    shutil.copy2(src_db, os.path.join(dst_sub, f"{bid}.db"))
                    copied_dbs += 1
                if progress and (idx == len(book_ids) or idx % 100 == 0):
                    pct = 65 + int(30 * idx / max(1, len(book_ids)))
                    progress(pct, 100, int(time.monotonic() - start), f"{bid}.db")

            manifest = _build_manifest(
                exp.get("lucene"),
                exp.get("codec"),
                counts,
                copied_dbs,
                "full",
            )
            with open(man_new, "w", encoding="utf-8") as fh:
                json.dump(manifest, fh, ensure_ascii=False)

            _swap_dir_atomic(store_new, vault_store)
            _swap_dir_atomic(books_new, vault_books)
            os.replace(man_new, man_path)
        except Exception:
            for p in (store_new, books_new):
                if os.path.isdir(p):
                    shutil.rmtree(p, ignore_errors=True)
            if os.path.isfile(man_new):
                try:
                    os.remove(man_new)
                except OSError:
                    pass
            raise

    try:
        if os.path.isfile(os.path.join(home, SNAPSHOT_DIR, "registry.json")):
            update_snapshot_rows(home, log=log)
    except Exception as ex:
        log(f"تنبيه: تعذر تحديث لقطة الاحتياط القديمة: {ex}")

    elapsed = round(time.monotonic() - start, 1)
    if progress:
        progress(100, 100, int(elapsed), "اكتمل")
    clear_vault_dirty()
    info = custom_vault_info(dst, home=home)
    info["save_mode"] = save_mode
    info["elapsed_sec"] = elapsed
    mode_ar = {
        "fast_meta": "تحديث فوري للروابط والبيانات",
        "incremental": "حفظ ذكي للتغييرات فقط",
        "full": "حفظ كامل",
    }.get(save_mode, save_mode)
    log(
        f"تم حفظ كتبك المضافة بنجاح [{mode_ar} — {elapsed} ث] في: {dst} "
        f"({info['book_count']} كتاباً — الحجم: {info['size_text']})."
    )
    return info


def _upsert_rows_safe(conn, table, rows, mode="REPLACE"):
    if not rows:
        return 0
    existing_cols = {r[1] for r in conn.execute(f"PRAGMA table_info({table})").fetchall()}
    if not existing_cols:
        return 0
    n = 0
    for row in rows:
        cols = [c for c in row.keys() if c in existing_cols]
        if not cols:
            continue
        sql = f"INSERT OR {mode} INTO {table} ({','.join(cols)}) VALUES ({','.join('?' * len(cols))})"
        conn.execute(sql, [row[c] for c in cols])
        n += 1
    return n


def restore_custom_vault(home=None, vault_dir=None, log=print, progress=None, cancel_event=None):
    """يستعيد الكتب المضافة فقط في ثوانٍ عبر دمج Lucene المباشر (addIndexes)
    مع الحفاظ التام على الكتب والتحديثات الرسمية للشاملة الجديدة.
    إن رفض جيل مستقبلي من Lucene الدمج المباشر ينتقل آلياً لإعادة الفهرسة عبر restore_after_update."""
    home = home or HOME
    JavaLuceneBridge.close_shared(home)
    if is_shamela_running(home):
        raise RuntimeError("برنامج الشاملة يعمل الآن، أغلقه أولاً قبل الاستعادة.")
    src = vault_dir or vault_dir_path(home)
    man_path = os.path.join(src, "manifest.json")
    store_src = os.path.join(src, "store")
    books_src = os.path.join(src, "books")
    if not os.path.isfile(man_path) or not os.path.isdir(store_src):
        raise RuntimeError(
            f"لا توجد نسخة صالحة للكتب المضافة في:\n{src}\n"
            "اضغط «حفظ كتبك المضافة الآن» أولاً."
        )
    with open(man_path, encoding="utf-8") as fh:
        man = json.load(fh)
    books = man.get("books") or []
    authors = man.get("authors") or []
    categories = man.get("categories") or []
    ab_rows = man.get("author_book") or []
    cab_rows = man.get("coauthor_book") or []
    sources = man.get("sources") or {}
    if not books:
        raise RuntimeError("ملف manifest.json في الخزنة فارغ ولا يحتوي على كتب.")

    book_ids = [int(r["book_id"]) for r in books]
    author_ids = [int(r["author_id"]) for r in authors]
    start = time.monotonic()

    sh = Shamela(home, log=log)
    try:
        sh.check_closed()
        sh.backup_master()
        log(
            f"جاري استعادة {len(books)} كتاباً مضافاً من: {src} "
            "(مع إبقاء كل الكتب والتحديثات الرسمية كما هي) ..."
        )
        if progress:
            progress(2, 100, 0, "استعادة بيانات master.db للكتب المضافة ...")

        _upsert_rows_safe(sh.db, "category", categories, mode="IGNORE")
        _upsert_rows_safe(sh.db, "author", authors, mode="REPLACE")
        # الحفاظ على روابط المصوَّرات المدمجة الأحدث (merged_*) الموجودة فعلياً على القرص إن كانت الخزنة أقدم منها
        cur_merged_links = {}
        try:
            for cid, cpl in sh.db.execute(
                "SELECT book_id, pdf_links FROM book WHERE book_id >= ? AND pdf_links LIKE '%merged_%'",
                (CUSTOM_ID_START,),
            ).fetchall():
                cur_merged_links[int(cid)] = cpl
        except Exception:
            pass
        if cur_merged_links:
            patched_books = []
            kept_merged = 0
            for row in books:
                r_copy = dict(row)
                bid_i = int(r_copy["book_id"])
                cpl = cur_merged_links.get(bid_i)
                if cpl and "merged_" not in str(r_copy.get("pdf_links") or ""):
                    try:
                        pl_obj = json.loads(cpl)
                        names = [os.path.basename(str(f).split("|")[0]) for f in (pl_obj.get("files") or [])]
                        arow = sh.db.execute(
                            "SELECT author_name, death_number FROM author WHERE author_id = ?",
                            (r_copy.get("main_author"),),
                        ).fetchone()
                        folder = os.path.join(
                            home, "pdf",
                            *pdf_author_folder(arow[0] if arow else "", arow[1] if arow else None),
                            r_copy["book_name"],
                        )
                        if names and all(os.path.isfile(os.path.join(folder, n)) for n in set(names)):
                            r_copy["pdf_links"] = cpl
                            kept_merged += 1
                    except Exception:
                        pass
                patched_books.append(r_copy)
            books = patched_books
            if kept_merged:
                log(f"تم الحفاظ على مصوَّرات {kept_merged} كتب مدمجة أحدث موجودة على القرص.")
        _upsert_rows_safe(sh.db, "book", books, mode="REPLACE")
        for chunk_start in range(0, len(book_ids), 500):
            chunk = book_ids[chunk_start:chunk_start + 500]
            q = ",".join("?" * len(chunk))
            sh.db.execute(f"DELETE FROM author_book WHERE book_id IN ({q})", chunk)
            try:
                sh.db.execute(f"DELETE FROM coauthor_book WHERE book_id IN ({q})", chunk)
            except sqlite3.OperationalError:
                pass
        _upsert_rows_safe(sh.db, "author_book", ab_rows, mode="IGNORE")
        _upsert_rows_safe(sh.db, "coauthor_book", cab_rows, mode="IGNORE")
        sh.db.commit()
        if cur_merged_links:
            for bid_m in sorted(cur_merged_links):
                try:
                    repair_duplicate_pdf_entries(sh, bid_m, log=log)
                except Exception:
                    pass
        _clear_custom_catalog_deletions(sh, log=log)

        # استعادة ملفات قواعد الكتب الصغيرة (<id>.db): 5% -> 40%
        restored_dbs = 0
        for idx, bid in enumerate(book_ids, 1):
            if cancel_event and cancel_event.is_set():
                raise OperationCancelled("تم إيقاف الاستعادة بناءً على طلبك.")
            sub = f"{bid % 1000:03d}"
            db_src = os.path.join(books_src, sub, f"{bid}.db")
            if os.path.isfile(db_src):
                db_dst_dir = os.path.join(home, "database", "book", sub)
                os.makedirs(db_dst_dir, exist_ok=True)
                shutil.copy2(db_src, os.path.join(db_dst_dir, f"{bid}.db"))
                restored_dbs += 1
            if progress and (idx == len(books) or idx % 100 == 0):
                pct = 5 + int(35 * idx / max(1, len(books)))
                progress(pct, 100, int(time.monotonic() - start), f"{bid}.db")

        # محاولة الدمج الفوري المباشر عبر Lucene addIndexes: 40% -> 92%
        mode = "fast_merge"
        merge_counts = {}
        try:
            if progress:
                progress(42, 100, int(time.monotonic() - start), "دمج فهارس Lucene مباشرة في الشاملة ...")
            log("جاري دمج فهارس الكتب المضافة مباشرة في الشاملة (addIndexes) ...")
            bridge = JavaLuceneBridge(home)
            try:
                resp = bridge.merge_custom_store(store_src, book_ids, author_ids)
                merge_counts = resp.get("counts") or {}
            finally:
                bridge.close()
            if progress:
                progress(92, 100, int(time.monotonic() - start), "التحقق من روابط المصوَّرات ...")
            log(
                f"نجح الدمج المباشر: "
                f"{merge_counts.get('page', 0)} صفحة، {merge_counts.get('title', 0)} عنواناً، "
                f"{merge_counts.get('book', 0)} بطاقة كتاب، {merge_counts.get('author', 0)} مؤلفاً."
            )
        except Exception as merge_err:
            mode = "fallback_reindex"
            log(f"تنبيه: تعذر الدمج المباشر لفهارس Lucene (ربما تغيّر جيل المحرك): {merge_err}")
            log("جاري التحويل التلقائي إلى إعادة الفهرسة الآمنة من اللقطة (restore_after_update) ...")
            JavaLuceneBridge.close_shared(home)
            restore_after_update(sh, old_root=load_settings().get("old_root"), log=log, cancel_event=cancel_event)

        # التأكد من ربط المصوَّرات الناقصة فقط إن كان لها مصدر محفوظ: 92% -> 99%
        pdf_relinked = 0
        if sources:
            existing_sources = load_sources(home)
            src_path = os.path.join(home, SOURCES_NAME)
            appended = False
            for k, v in sources.items():
                ik = int(k)
                if ik not in existing_sources:
                    with open(src_path, "a", encoding="utf-8") as fh:
                        fh.write(json.dumps(dict(v, book_id=ik), ensure_ascii=False) + "\n")
                    appended = True
            if appended:
                log("أُعيد تسجيل مصادر الكتب المضافة المفقودة.")
            for p_idx, row in enumerate(books, 1):
                if cancel_event and cancel_event.is_set():
                    raise OperationCancelled("تم إيقاف الاستعادة بناءً على طلبك.")
                if not row.get("pdf_links"):
                    continue
                bid = int(row["book_id"])
                entry = {"row": row, "source": sources.get(str(bid)) or existing_sources.get(bid)}
                res_pdf = _ensure_custom_pdf(sh, entry, log)
                if res_pdf == "أعيد ربط PDF من القديمة":
                    pdf_relinked += 1
                if progress and p_idx % 250 == 0:
                    pct = 92 + int(7 * p_idx / max(1, len(books)))
                    progress(pct, 100, int(time.monotonic() - start), row.get("book_name") or "")
    finally:
        sh.close()

    if progress:
        progress(100, 100, int(time.monotonic() - start), "اكتمل")
    log(
        f"اكتملت استعادة {len(books)} كتاباً مضافاً "
        f"({'دمج فوري' if mode == 'fast_merge' else 'إعادة فهرسة تلقائية'}) "
        f"في {int(time.monotonic() - start)} ثانية، مع الحفاظ التام على التحديثات الرسمية."
    )
    return {
        "mode": mode,
        "book_count": len(books),
        "author_count": len(authors),
        "category_count": len(categories),
        "restored_dbs": restored_dbs,
        "pdf_relinked": pdf_relinked,
        "vault": src,
        "counts": merge_counts,
    }


def tag_custom_books_prefix(home=None, prefix="◆ ", remove=False, log=print, progress=None):
    """يضع علامة تمييز (افتراضياً: ◆ ) في أول أسماء جميع الكتب المضافة (1000001+)
    أو يزيلها منها، مع تحديث فهرس البحث وأسماء مجلدات المصوَّرات تلقائياً."""
    home = home or HOME
    mark = (prefix or "◆ ").strip() or "◆"
    full_prefix = f"{mark} "
    sh = Shamela(home=home, log=log)
    try:
        sh.check_closed()
        rows = sh.db.execute(
            "SELECT book_id, book_name FROM book WHERE book_id >= ? ORDER BY book_id",
            (CUSTOM_ID_START,),
        ).fetchall()
        pairs = []
        for bid, raw_name in rows:
            name = (raw_name or "").strip()
            if not name:
                continue
            if remove:
                cleaned = re.sub(rf"^(?:{re.escape(mark)}\s*)+", "", name).strip()
                if cleaned and cleaned != name:
                    pairs.append((bid, cleaned))
            else:
                if not name.startswith(full_prefix):
                    base = re.sub(rf"^(?:{re.escape(mark)}\s*)+", "", name).strip()
                    if base:
                        pairs.append((bid, full_prefix + base))
        if not pairs:
            msg = "لا توجد كتب تحمل العلامة لإزالتها." if remove else "جميع الكتب المضافة تحمل العلامة بالفعل."
            log(msg)
            if progress:
                progress(100, 100, 0, "اكتمل")
            return {"total_custom": len(rows), "renamed_count": 0, "pdf_dirs_renamed": 0}
        action_ar = f"إزالة العلامة «{mark}»" if remove else f"وضع العلامة «{mark}»"
        log(f"جاري {action_ar} على {len(pairs)} كتاباً مضافاً (مع تحديث الفهرس ومجلدات المصوَّرات) ...")
        res = sh.rename_custom_books(
            pairs, backup=True, allow_same_norm_key=True, quiet_log=True, progress=progress
        )
        return {
            "total_custom": len(rows),
            "renamed_count": len(res["renamed"]),
            "pdf_dirs_renamed": res["pdf_dirs_renamed"],
        }
    finally:
        sh.close()


def default_online_shamela_home(home=None):
    """مسار نسخة الشاملة الرسمية المتصلة بالإنترنت (للقراءة فقط)."""
    home = os.path.normcase(os.path.abspath(home or HOME))
    saved = (load_settings().get("online_shamela_home") or "").strip()
    if saved and os.path.isfile(os.path.join(saved, "database", "master.db")):
        if os.path.normcase(os.path.abspath(saved)) != home:
            return saved
    cand = r"D:\libraries\shamela4"
    if os.path.isfile(os.path.join(cand, "database", "master.db")):
        if os.path.normcase(os.path.abspath(cand)) != home:
            return cand
    return ""


def _official_books_sig(db_path):
    con = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    try:
        row = con.execute(
            "SELECT COUNT(*), COALESCE(MAX(book_id), 0), "
            "COALESCE(SUM(COALESCE(major_ondisk, 0) * 1000 + COALESCE(minor_ondisk, 0)), 0) "
            "FROM book WHERE book_id < ?",
            (CUSTOM_ID_START,),
        ).fetchone()
        return tuple(int(x or 0) for x in row)
    finally:
        con.close()


def _hardlink_official_pdfs(online_home, home, log=print, progress=None, cancel_event=None):
    src_root = os.path.join(online_home, "pdf")
    dst_root = os.path.join(home, "pdf")
    stats = {"hardlinked": 0, "already_linked": 0, "copied": 0, "skipped_existing": 0}
    if not os.path.isdir(src_root):
        return stats
    all_pdfs = []
    for r, _dirs, files in os.walk(src_root):
        for fn in files:
            if fn.lower().endswith(".pdf"):
                all_pdfs.append(os.path.join(r, fn))
    total = len(all_pdfs)
    for idx, src in enumerate(all_pdfs, 1):
        if cancel_event and cancel_event.is_set():
            raise OperationCancelled("تم إيقاف المزامنة بناءً على طلبك.")
        rel = os.path.relpath(src, src_root)
        dst = os.path.join(dst_root, rel)
        if os.path.exists(dst):
            try:
                if os.path.samefile(src, dst):
                    stats["already_linked"] += 1
                else:
                    stats["skipped_existing"] += 1
            except OSError:
                stats["skipped_existing"] += 1
        else:
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            try:
                os.link(src, dst)
                stats["hardlinked"] += 1
            except OSError:
                shutil.copy2(src, dst)
                stats["copied"] += 1
        if progress and (idx == total or idx % 200 == 0):
            pct = 10 + int(70 * idx / max(1, total))
            progress(pct, 100, 0, os.path.basename(src))
    log(
        f"ربط المصوَّرات الرسمية: +{stats['hardlinked']} ربط صلب جديد (0 بايت)، "
        f"{stats['already_linked']} مرتبط سابقاً، {stats['copied']} نسخ، {stats['skipped_existing']} متخطّى لوجود ملف مختلف."
    )
    return stats


def _sync_official_pdf_metadata(online_home, home, log=print, do_backup=True):
    src_db = os.path.join(online_home, "database", "master.db")
    dst_db = os.path.join(home, "database", "master.db")
    scon = sqlite3.connect(f"file:{src_db}?mode=ro", uri=True)
    try:
        src_rows = scon.execute(
            "SELECT book_id, pdf_links, pdf_ondisk, pdf_online, cover_ondisk, cover_online "
            "FROM book WHERE book_id < ? AND COALESCE(pdf_ondisk, 0) = 1",
            (CUSTOM_ID_START,),
        ).fetchall()
    finally:
        scon.close()
    if not src_rows:
        return 0
    if do_backup:
        stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
        bak_path = os.path.join(home, "database", f"master.db.bak_{stamp}")
        shutil.copy2(dst_db, bak_path)
        log(f"نسخة احتياطية: {bak_path}")
    dcon = sqlite3.connect(dst_db)
    updated = 0
    try:
        cur_map = {
            int(r[0]): (r[1], r[2], r[3], r[4], r[5])
            for r in dcon.execute(
                "SELECT book_id, pdf_links, pdf_ondisk, pdf_online, cover_ondisk, cover_online "
                "FROM book WHERE book_id < ?",
                (CUSTOM_ID_START,),
            ).fetchall()
        }
        cur = dcon.cursor()
        cur.execute("BEGIN")
        for bid, pdf_links, pdf_ondisk, pdf_online, cover_ondisk, cover_online in src_rows:
            ibid = int(bid)
            if ibid not in cur_map:
                continue
            if cur_map[ibid] != (pdf_links, pdf_ondisk, pdf_online, cover_ondisk, cover_online):
                cur.execute(
                    "UPDATE book SET pdf_links=?, pdf_ondisk=?, pdf_online=?, cover_ondisk=?, cover_online=? "
                    "WHERE book_id=?",
                    (pdf_links, pdf_ondisk, pdf_online, cover_ondisk, cover_online, ibid),
                )
                updated += 1
        dcon.commit()
    finally:
        dcon.close()
    log(f"تم تفعيل روابط المصوَّرات الرسمية لـ {updated} كتاباً في قاعدة البيانات.")
    return updated


def _hardlink_official_book_dbs(online_home, home, log=print, cancel_event=None):
    src_root = os.path.join(online_home, "database", "book")
    dst_root = os.path.join(home, "database", "book")
    linked = 0
    if not os.path.isdir(src_root):
        return 0
    for r, _dirs, files in os.walk(src_root):
        if cancel_event and cancel_event.is_set():
            raise OperationCancelled("تم إيقاف المزامنة بناءً على طلبك.")
        rel_dir = os.path.relpath(r, src_root)
        for fn in files:
            if not fn.lower().endswith(".db"):
                continue
            stem = os.path.splitext(fn)[0]
            if not stem.isdigit() or int(stem) >= CUSTOM_ID_START:
                continue
            src = os.path.join(r, fn)
            dst_dir = os.path.join(dst_root, rel_dir)
            os.makedirs(dst_dir, exist_ok=True)
            dst = os.path.join(dst_dir, fn)
            if os.path.exists(dst):
                try:
                    if os.path.samefile(src, dst):
                        continue
                except OSError:
                    pass
                os.remove(dst)
            try:
                os.link(src, dst)
            except OSError:
                shutil.copy2(src, dst)
            linked += 1
    log(f"ربط قواعد الكتب الرسمية: {linked} ملفاً محدثاً (ربط صلب دون مساحة مكررة).")
    return linked


def sync_from_online_shamela(home=None, online_home=None, log=print, progress=None, cancel_event=None, force_full=False):
    """يُحدّث نسخة الشاملة العملية (home) من النسخة الرسمية المتصلة بالإنترنت (online_home)
    دون المساس بـ online_home مطلقاً:
    - pdf_only: إذا تطابقت الكتب الرسمية، يربط الـ PDF الرسمي بالربط الصلب (0 بايت) ويُفعّل pdf_ondisk.
    - full_sync: إذا نزلت كتب رسمية جديدة في online_home، يؤمّن الكتب المضافة في الخزنة أولاً،
      ثم ينقل القاعدة الرسمية الجديدة ويربط المصوَّرات والكتب الرسمية بالربط الصلب، ويعيد دمج كتبك المضافة."""
    home = home or HOME
    online_home = online_home or default_online_shamela_home(home)
    if not online_home or not os.path.isfile(os.path.join(online_home, "database", "master.db")):
        raise RuntimeError("مسار الشاملة الرسمية المتصلة بالإنترنت غير صحيح أو غير موجود.")
    if os.path.normcase(os.path.abspath(online_home)) == os.path.normcase(os.path.abspath(home)):
        raise RuntimeError("مسار الشاملة المتصلة هو نفس مسار الشاملة العملية؛ اختر مجلدين مختلفين.")
    if is_shamela_running(home):
        raise RuntimeError("برنامج الشاملة العملية يعمل الآن، أغلقه أولاً قبل التحديث.")

    start = time.monotonic()
    JavaLuceneBridge.close_shared(home)
    src_sig = _official_books_sig(os.path.join(online_home, "database", "master.db"))
    dst_sig = _official_books_sig(os.path.join(home, "database", "master.db"))
    log(f"مقارنة الكتب الرسمية — المتصلة: {src_sig[0]} كتاباً، العملية: {dst_sig[0]} كتاباً.")

    if src_sig == dst_sig and not force_full:
        if progress:
            progress(5, 100, 0, "تحديث المصوَّرات الرسمية بالربط الصلب ...")
        pdf_stats = _hardlink_official_pdfs(online_home, home, log=log, progress=progress, cancel_event=cancel_event)
        if progress:
            progress(85, 100, int(time.monotonic() - start), "تفعيل روابط المصوَّرات في القاعدة ...")
        updated_books = _sync_official_pdf_metadata(online_home, home, log=log, do_backup=True)
        elapsed = round(time.monotonic() - start, 1)
        if progress:
            progress(100, 100, int(elapsed), "اكتمل")
        return {
            "mode": "pdf_only",
            "official_books": src_sig[0],
            "updated_books": updated_books,
            "elapsed_sec": elapsed,
            **pdf_stats,
        }

    # full_sync: نزلت كتب رسمية جديدة في online_home
    log("اكتُشفت كتب أو إصدارات رسمية جديدة في الشاملة المتصلة — بدء المزامنة الكاملة الآمنة ...")
    vinfo = custom_vault_info(vault_dir_path(home), home=home)
    if (not vinfo.get("exists")) or get_vault_dirty()[0]:
        log("تأمين كتبك المضافة في الخزنة أولاً قبل التحديث ...")
        save_custom_vault(home, log=log, cancel_event=cancel_event)

    JavaLuceneBridge.close_shared(home)
    stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
    dst_db_dir = os.path.join(home, "database")
    src_db_dir = os.path.join(online_home, "database")
    bak_master = os.path.join(dst_db_dir, f"master.db.bak_{stamp}")
    if os.path.isfile(os.path.join(dst_db_dir, "master.db")):
        shutil.copy2(os.path.join(dst_db_dir, "master.db"), bak_master)
        log(f"نسخة احتياطية: {bak_master}")

    if progress:
        progress(10, 100, int(time.monotonic() - start), "نسخ الفهرس الرسمي المحدَّث ...")
    for fname in ("master.db", "cover.db", "book_versions.jsonl"):
        sf = os.path.join(src_db_dir, fname)
        df = os.path.join(dst_db_dir, fname)
        if os.path.isfile(sf):
            shutil.copy2(sf, df + ".sync_tmp")
            os.replace(df + ".sync_tmp", df)

    for dname in ("service", "store"):
        sd = os.path.join(src_db_dir, dname)
        dd = os.path.join(dst_db_dir, dname)
        if os.path.isdir(sd):
            tmp_d = dd + ".sync_new"
            if os.path.isdir(tmp_d):
                shutil.rmtree(tmp_d)
            shutil.copytree(sd, tmp_d)
            _swap_dir_atomic(tmp_d, dd)

    if progress:
        progress(45, 100, int(time.monotonic() - start), "ربط قواعد الكتب الرسمية (0 بايت) ...")
    linked_dbs = _hardlink_official_book_dbs(online_home, home, log=log, cancel_event=cancel_event)

    if progress:
        progress(60, 100, int(time.monotonic() - start), "ربط المصوَّرات الرسمية (0 بايت) ...")
    pdf_stats = _hardlink_official_pdfs(online_home, home, log=log, progress=None, cancel_event=cancel_event)

    if progress:
        progress(75, 100, int(time.monotonic() - start), "إعادة دمج كتبك المضافة في ثوانٍ ...")
    rest = restore_custom_vault(home, log=log, cancel_event=cancel_event)
    elapsed = round(time.monotonic() - start, 1)
    if progress:
        progress(100, 100, int(elapsed), "اكتمل")
    return {
        "mode": "full_sync",
        "official_books": src_sig[0],
        "linked_dbs": linked_dbs,
        "restored_custom": rest.get("book_count", 0),
        "elapsed_sec": elapsed,
        **pdf_stats,
    }


def _map_pdf_parts_for_book(files, db_parts):
    """يربط كل جزء في db_parts باسم ملفه في قائمة pdf_links['files'] وفق قواعد الشاملة 4."""
    explicit = {}
    implicit = []
    for entry in files:
        s = str(entry)
        if "|" in s:
            fn, pt = s.split("|", 1)
            fn = os.path.basename(fn)
            pt = pt.strip()
            if pt:
                explicit[pt] = fn
            else:
                implicit.append(fn)
        else:
            implicit.append(os.path.basename(s))
    res = {}
    for pt in db_parts:
        if pt in explicit:
            res[pt] = explicit[pt]
    unmapped = [pt for pt in db_parts if pt not in res]
    if unmapped and implicit:
        imp_avail = [f for f in implicit if not f.lower().startswith("no_pdf_part_")]
        for pt in unmapped:
            if pt.isdigit():
                n = int(pt)
                for fn in imp_avail:
                    base = os.path.splitext(fn)[0]
                    if base.isdigit() and int(base) == n:
                        res[pt] = fn
                        break
        still = [pt for pt in unmapped if pt not in res]
        if still:
            used = set(res.values())
            rem = [f for f in imp_avail if f not in used and os.path.splitext(f)[0] not in ("0", "00")]
            for pt, fn in zip(still, rem):
                res[pt] = fn
    return res


def _is_shared_or_dummy_pdf(fn):
    low = fn.lower()
    if low.startswith("no_pdf_part_"):
        return True
    if re.search(r"_p\d+\.pdf$", low):
        return True
    return False


def _sanitize_merged_pdf_name(first_pt, last_pt):
    def _clean(s):
        return re.sub(r"[^\w\u0600-\u06FF\-]+", "_", str(s).strip()).strip("_") or "p"
    return f"merged_{_clean(first_pt)}-{_clean(last_pt)}.pdf"


def scan_continuous_pdf_books(home=None, book_ids=None):
    """فحص سريع (SQLite فقط بلا فتح PDF) لاكتشاف الكتب المضافة ذات الترقيم المسلسل عبر ملفات PDF منفصلة."""
    home = home or HOME
    db_path = os.path.join(home, "database", "master.db")
    if not os.path.isfile(db_path):
        return []
    book_root = os.path.join(home, "database", "book")
    pdf_root = os.path.join(home, "pdf")
    candidates = []
    con = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    try:
        if book_ids:
            ids = [int(x) for x in book_ids]
            marks = ",".join("?" * len(ids))
            rows = con.execute(
                "SELECT book_id, book_name, main_author, pdf_links FROM book "
                f"WHERE book_id IN ({marks}) AND pdf_links IS NOT NULL ORDER BY book_id",
                ids,
            ).fetchall()
        else:
            rows = con.execute(
                "SELECT book_id, book_name, main_author, pdf_links FROM book "
                "WHERE book_id >= ? AND pdf_links IS NOT NULL ORDER BY book_id",
                (CUSTOM_ID_START,),
            ).fetchall()
        author_cache = {}
        for bid, bname, aid, pl_str in rows:
            try:
                pl = json.loads(pl_str)
            except Exception:
                continue
            files = pl.get("files") or []
            if len(files) < 2:
                continue
            # حماية: لا تُدمج مرة ثانية كتب سبق دمج مصوّراتها
            if any(os.path.basename(str(f).split("|", 1)[0]).lower().startswith("merged_") for f in files):
                continue
            sub = f"{bid % 1000:03d}"
            bp = os.path.join(book_root, sub, f"{bid}.db")
            if not os.path.isfile(bp):
                continue
            bcon = None
            try:
                bcon = sqlite3.connect(f"file:{bp}?mode=ro", uri=True)
                parts = bcon.execute(
                    "SELECT part, MIN(page), MAX(page), COUNT(*) FROM page GROUP BY part ORDER BY MIN(id)"
                ).fetchall()
            except Exception:
                continue
            finally:
                if bcon is not None:
                    try:
                        bcon.close()
                    except Exception:
                        pass
            if len(parts) < 2:
                continue
            if not any((p[1] or 0) > 50 for p in parts[1:]):
                continue
            if aid not in author_cache:
                arow = con.execute(
                    "SELECT author_name, death_number FROM author WHERE author_id = ?", (aid,)
                ).fetchone()
                author_cache[aid] = arow or ("", None)
            aname, death = author_cache[aid]
            bdir = os.path.join(pdf_root, *pdf_author_folder(aname, death), bname)
            if not os.path.isdir(bdir):
                continue
            db_parts = [str(p[0]) for p in parts]
            pmap = _map_pdf_parts_for_book(files, db_parts)
            chains = []
            cur = []
            for pt, mn, mx, cnt in parts:
                pt_s = str(pt)
                fn = pmap.get(pt_s)
                if not fn or _is_shared_or_dummy_pdf(fn) or not os.path.isfile(os.path.join(bdir, fn)):
                    if len(cur) >= 2:
                        chains.append(cur)
                    cur = []
                    continue
                if not cur:
                    cur = [(pt_s, fn, mn or 0, mx or 0)]
                else:
                    prev_pt, prev_fn, prev_mn, prev_mx = cur[-1]
                    if (fn != prev_fn
                            and (mn or 0) > 50
                            and (prev_mx - 100) <= (mn or 0) <= (prev_mx + 120)):
                        cur.append((pt_s, fn, mn or 0, mx or 0))
                    else:
                        if len(cur) >= 2:
                            chains.append(cur)
                        cur = [(pt_s, fn, mn or 0, mx or 0)]
            if len(cur) >= 2:
                chains.append(cur)
            if chains:
                candidates.append({
                    "book_id": bid,
                    "book_name": bname,
                    "author_id": aid,
                    "pdf_dir": bdir,
                    "pdf_links": pl,
                    "parts": parts,
                    "pmap": pmap,
                    "chains": chains,
                })
    finally:
        con.close()
    return candidates


def fix_continuous_pdf_books(home=None, book_ids=None, log=print, progress=None, cancel_event=None):
    """يدمج ملفات الأجزاء المتسلسلة الترقيم في ملف PDF واحد داخل مجلد pdf للشاملة 4 فقط
    ويحدّث pdf_links بالصيغة الرسمية (merged_1-2.pdf|1, merged_1-2.pdf|2) دون لمس القديمة ولا ترقيم المطبوع."""
    from pypdf import PdfReader, PdfWriter

    home = home or HOME
    if is_shamela_running(home):
        raise RuntimeError("برنامج الشاملة يعمل الآن، أغلقه أولاً قبل إصلاح المصوَّرات.")
    candidates = scan_continuous_pdf_books(home, book_ids=book_ids)
    stats = {"scanned": len(candidates), "fixed": 0, "skipped": 0, "failed": 0, "merged_chains": 0, "added_bytes": 0}

    sh = Shamela(home, log=log)
    backup_done = False
    dup_fixed_books = 0
    try:
        sh.check_closed()
        # إصلاح أي مداخل مصوَّرات مدمجة فقدت لواحق أجزائها (مثل |1 و |2)
        dup_sql = "SELECT book_id, pdf_links FROM book WHERE book_id >= ? AND pdf_links LIKE '%merged_%'"
        dup_params = [CUSTOM_ID_START]
        for bid_d, pl_d in sh.db.execute(dup_sql, dup_params).fetchall():
            if book_ids is not None and int(bid_d) not in {int(x) for x in book_ids}:
                continue
            try:
                files_d = [str(f) for f in (json.loads(pl_d).get("files") or [])]
                no_pipe_d = [f for f in files_d if "|" not in f]
                if len(no_pipe_d) != len(set(no_pipe_d)):
                    if not backup_done:
                        sh.backup_master()
                        backup_done = True
                    if repair_duplicate_pdf_entries(sh, bid_d, log=log):
                        dup_fixed_books += 1
                        stats["fixed"] += 1
            except Exception:
                pass

        if not candidates:
            if not dup_fixed_books:
                log("لا توجد كتب مضافة ذات ترقيم مسلسل تحتاج إلى دمج مصوَّرات.")
            return stats
        for idx, cand in enumerate(candidates, 1):
            if cancel_event and cancel_event.is_set():
                raise OperationCancelled("تم إيقاف عملية إصلاح المصوَّرات بناءً على طلبك.")
            bid = cand["book_id"]
            bname = cand["book_name"]
            bdir = cand["pdf_dir"]
            pl = dict(cand["pdf_links"])
            old_files = list(pl.get("files") or [])
            if progress:
                progress(idx - 1, len(candidates), bname)
            try:
                page_counts = {}
                for ch in cand["chains"]:
                    for _pt, fn, _mn, _mx in ch:
                        if fn not in page_counts:
                            fp = os.path.join(bdir, fn)
                            try:
                                page_counts[fn] = len(PdfReader(fp, strict=False).pages)
                            except Exception:
                                page_counts[fn] = -1

                confirmed_chains = []
                for ch in cand["chains"]:
                    sub = [ch[0]]
                    for item in ch[1:]:
                        _pt, fn, _mn, mx = item
                        pc = page_counts.get(fn, -1)
                        if pc > 0 and mx > pc:
                            sub.append(item)
                        else:
                            if len(sub) >= 2:
                                confirmed_chains.append(sub)
                            sub = [item]
                    if len(sub) >= 2:
                        confirmed_chains.append(sub)

                if not confirmed_chains:
                    stats["skipped"] += 1
                    continue

                if not backup_done:
                    sh.backup_master()
                    backup_done = True

                replaced_to_chain = {}
                chain_out_name = {}
                used_out_names = {os.path.basename(str(e).split("|", 1)[0]).lower() for e in old_files}
                merged_outputs_created = []

                for c_idx, ch in enumerate(confirmed_chains):
                    first_pt = ch[0][0]
                    last_pt = ch[-1][0]
                    base_name = _sanitize_merged_pdf_name(first_pt, last_pt)
                    out_name = base_name
                    stem, ext = os.path.splitext(base_name)
                    suffix = 2
                    while out_name.lower() in used_out_names:
                        out_name = f"{stem}_{suffix}{ext}"
                        suffix += 1
                    used_out_names.add(out_name.lower())

                    out_path = os.path.join(bdir, out_name)
                    tmp_path = out_path + ".tmp"
                    if os.path.isfile(tmp_path):
                        try:
                            os.remove(tmp_path)
                        except OSError:
                            pass
                    writer = PdfWriter()
                    try:
                        for _pt, fn, _mn, _mx in ch:
                            fp = os.path.join(bdir, fn)
                            if hasattr(writer, "append"):
                                writer.append(fp)
                            else:
                                rdr = PdfReader(fp, strict=False)
                                for pg in rdr.pages:
                                    writer.add_page(pg)
                        with open(tmp_path, "wb") as out_fh:
                            writer.write(out_fh)
                    finally:
                        try:
                            writer.close()
                        except Exception:
                            pass
                    os.replace(tmp_path, out_path)
                    merged_outputs_created.append(out_path)
                    stats["added_bytes"] += os.path.getsize(out_path)
                    stats["merged_chains"] += 1
                    chain_out_name[c_idx] = out_name
                    for _pt, fn, _mn, _mx in ch:
                        replaced_to_chain[fn] = c_idx

                new_files = []
                emitted_chains = set()
                for entry in old_files:
                    fn = os.path.basename(str(entry).split("|", 1)[0])
                    if fn in replaced_to_chain:
                        c_idx = replaced_to_chain[fn]
                        if c_idx not in emitted_chains:
                            emitted_chains.add(c_idx)
                            out_name = chain_out_name[c_idx]
                            for pt, _ofn, _mn, _mx in confirmed_chains[c_idx]:
                                new_files.append(f"{out_name}|{pt}")
                    else:
                        new_files.append(entry)

                # حساب الحجم الجديد من الملفات الفريدة المشار إليها
                seen_sz = set()
                total_sz = 0
                for entry in new_files:
                    fn = os.path.basename(str(entry).split("|", 1)[0])
                    key = fn.lower()
                    if key in seen_sz:
                        continue
                    seen_sz.add(key)
                    fp = os.path.join(bdir, fn)
                    if os.path.isfile(fp):
                        total_sz += os.path.getsize(fp)

                pl["files"] = new_files
                pl["size"] = total_sz
                if "root" not in pl:
                    pl["root"] = f"/{bid}/"
                sh.db.execute(
                    "UPDATE book SET pdf_links = ? WHERE book_id = ?",
                    (json.dumps(pl, ensure_ascii=False), bid),
                )
                sh.db.commit()

                # تنظيف الملفات القديمة داخل مجلد الشاملة 4 فقط إن كانت روابط صلبة (st_nlink > 1)
                still_used = {os.path.basename(str(e).split("|", 1)[0]).lower() for e in new_files}
                for old_fn in replaced_to_chain.keys():
                    if old_fn.lower() in still_used:
                        continue
                    old_fp = os.path.join(bdir, old_fn)
                    if os.path.isfile(old_fp):
                        try:
                            if os.stat(old_fp).st_nlink > 1:
                                os.remove(old_fp)
                        except OSError:
                            pass

                chain_desc = "، ".join(
                    f"{chain_out_name[i]} ({'، '.join(pt for pt, *_ in ch)})"
                    for i, ch in enumerate(confirmed_chains)
                )
                log(f"تم دمج مصوَّر «{bname}» ({bid}): {chain_desc}")
                stats["fixed"] += 1
            except OperationCancelled:
                raise
            except Exception as ex:
                stats["failed"] += 1
                log(f"فشل إصلاح مصوَّر «{bname}» ({bid}): {ex}")
        if progress:
            progress(len(candidates), len(candidates), "اكتمل")
    finally:
        sh.close()

    if stats["fixed"] > 0:
        try:
            if os.path.isfile(os.path.join(home, SNAPSHOT_DIR, "registry.json")):
                update_snapshot_rows(home, log=log)
        except Exception as ex:
            log(f"تنبيه: تعذر تحديث لقطة الاحتياط: {ex}")
    log(
        f"انتهى إصلاح المصوَّرات المسلسلة: تم إصلاح {stats['fixed']} كتاباً "
        f"({stats['merged_chains']} ملفاً مدمجاً، الحجم: {_format_size_ar(stats['added_bytes'])})، "
        f"تخطّي: {stats['skipped']}، فشل: {stats['failed']}."
    )
    return stats


def get_book_pdf_files_info(home, book_id):
    """يعيد تفاصيل ملفات PDF المرتبطة بكتاب مع عدد صفحات كل ملف ونقاط بداية الأجزاء المقترحة."""
    from pypdf import PdfReader

    home = home or HOME
    bid = int(book_id)
    db_path = os.path.join(home, "database", "master.db")
    if not os.path.isfile(db_path):
        raise RuntimeError(f"قاعدة بيانات الشاملة غير موجودة في: {db_path}")
    con = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    try:
        row = con.execute(
            "SELECT book_name, main_author, pdf_links FROM book WHERE book_id = ?", (bid,)
        ).fetchone()
        if not row:
            raise RuntimeError(f"الكتاب رقم {bid} غير موجود في قاعدة البيانات.")
        bname, aid, pl_str = row
        arow = con.execute(
            "SELECT author_name, death_number FROM author WHERE author_id = ?", (aid,)
        ).fetchone() if aid else None
    finally:
        con.close()

    aname = arow[0] if arow else ""
    death = arow[1] if arow else None
    bdir = os.path.join(home, "pdf", *pdf_author_folder(aname, death), bname)
    pl = {}
    if pl_str:
        try:
            pl = json.loads(pl_str)
        except Exception:
            pl = {}
    raw_files = list(pl.get("files") or [])

    part_ranges = {}
    db_parts = []
    sub = f"{bid % 1000:03d}"
    bp = os.path.join(home, "database", "book", sub, f"{bid}.db")
    if os.path.isfile(bp):
        bcon = None
        try:
            bcon = sqlite3.connect(f"file:{bp}?mode=ro", uri=True)
            for pt, mn, mx in bcon.execute(
                "SELECT part, MIN(page), MAX(page) FROM page GROUP BY part ORDER BY MIN(id)"
            ).fetchall():
                pts = str(pt)
                db_parts.append(pts)
                part_ranges[pts] = (mn, mx)
        finally:
            if bcon is not None:
                try:
                    bcon.close()
                except Exception:
                    pass

    pmap = _map_pdf_parts_for_book(raw_files, db_parts) if db_parts else {}
    file_order = []
    file_parts = {}
    # أولا: التقاط التعيين الصريح مثل merged_1-2.pdf|1 و merged_1-2.pdf|2 مع الحفاظ على الترتيب
    for entry in raw_files:
        s = str(entry)
        if "|" in s:
            fn, pt = s.split("|", 1)
            fn = os.path.basename(fn)
            pt = pt.strip()
        else:
            fn = os.path.basename(s)
            pt = ""
        if not fn:
            continue
        if fn not in file_parts:
            file_order.append(fn)
            file_parts[fn] = []
        if pt and pt not in file_parts[fn]:
            file_parts[fn].append(pt)
    # ثانيا: إكمال الأجزاء المربوطة ضمنيا عبر _map_pdf_parts_for_book
    for pt in db_parts:
        fn = pmap.get(pt)
        if fn and fn in file_parts and pt not in file_parts[fn]:
            file_parts[fn].append(pt)

    files_info = []
    for fn in file_order:
        fp = os.path.join(bdir, fn)
        exists = os.path.isfile(fp)
        pages = 0
        if exists:
            try:
                pages = len(PdfReader(fp, strict=False).pages)
            except Exception:
                pages = 0
        pts = file_parts.get(fn) or []
        first_label = f"1 — بداية الملف (الجزء {pts[0]})" if pts else "1 — بداية الملف"
        sugs = [(1, first_label)]
        if len(pts) >= 2 and pages > 0:
            for k in range(1, len(pts)):
                prev_pt = pts[k - 1]
                cur_pt = pts[k]
                prev_rng = part_ranges.get(prev_pt)
                if prev_rng and prev_rng[1]:
                    prev_max = int(prev_rng[1])
                    cand = prev_max + 1
                    if 1 < cand <= pages:
                        sugs.append((cand, f"{cand} — بداية الجزء {cur_pt} تقريباً (بعد ص {prev_max} من الجزء {prev_pt})"))
        files_info.append({
            "name": fn,
            "path": fp,
            "exists": exists,
            "pages": pages,
            "parts": pts,
            "split_suggestions": sugs,
        })

    return {
        "book_id": bid,
        "book_name": bname,
        "pdf_dir": bdir,
        "files": files_info,
    }


def pages_ar(n):
    """عدد الصفحات بصياغة عربية صحيحة: صفحة واحدة، صفحتان، ٣-١٠ صفحات، ثم صفحة."""
    n = abs(int(n))
    if n == 1:
        return "صفحة واحدة"
    if n == 2:
        return "صفحتان"
    if 3 <= n <= 10:
        return f"{n} صفحات"
    return f"{n} صفحة"


def _shift_history_path():
    return os.path.join(LOGS_DIR, "shift_history.json")


def load_shift_history():
    try:
        with open(_shift_history_path(), encoding="utf-8") as fh:
            data = json.load(fh)
        return data if isinstance(data, list) else []
    except Exception:
        return []


def record_shift_history(entry):
    try:
        hist = load_shift_history()
        hist.append(entry)
        os.makedirs(LOGS_DIR, exist_ok=True)
        with open(_shift_history_path(), "w", encoding="utf-8") as fh:
            json.dump(hist, fh, ensure_ascii=False, indent=1)
    except Exception:
        pass


def shift_book_pdf_pages(home, book_id, pdf_filename, delta, start_page=1, log=print):
    """يعدّل عدد صفحات ملف PDF داخل مجلد الشاملة 4 فقط (بإدراج صفحات بيضاء إن كان delta>0
    أو حذف صفحات زائدة إن كان delta<0) ابتداءً من start_page، عبر استبدال ذرّي يحمي الروابط الصلبة في القديمة."""
    from pypdf import PdfReader, PdfWriter

    home = home or HOME
    if is_shamela_running(home):
        raise RuntimeError("برنامج الشاملة يعمل الآن، أغلقه أولاً قبل ضبط المصوَّر.")
    bid = int(book_id)
    delta = int(delta)
    start_page = int(start_page)
    if delta == 0:
        raise RuntimeError("عدد الصفحات يجب أن يكون أكبر من صفر.")
    if start_page < 1:
        raise RuntimeError("رقم صفحة البداية يجب أن يكون 1 على الأقل.")

    sh = Shamela(home, log=log)
    try:
        sh.check_closed()
        row = sh.db.execute(
            "SELECT book_name, main_author, pdf_links FROM book WHERE book_id = ?", (bid,)
        ).fetchone()
        if not row:
            raise RuntimeError(f"الكتاب رقم {bid} غير موجود في قاعدة البيانات.")
        bname, aid, pl_str = row
        arow = sh.db.execute(
            "SELECT author_name, death_number FROM author WHERE author_id = ?", (aid,)
        ).fetchone() if aid else None
        aname = arow[0] if arow else ""
        death = arow[1] if arow else None
        bdir = os.path.join(home, "pdf", *pdf_author_folder(aname, death), bname)
        safe_name = os.path.basename(str(pdf_filename).strip())
        target_fp = os.path.join(bdir, safe_name)

        pdf_root_norm = os.path.normcase(os.path.abspath(os.path.join(home, "pdf"))).rstrip("\\/") + os.sep
        target_norm = os.path.normcase(os.path.abspath(target_fp))
        if not target_norm.startswith(pdf_root_norm):
            raise RuntimeError("مسار الملف المستهدف خارج مجلد pdf للشاملة 4.")
        if not os.path.isfile(target_fp):
            raise RuntimeError(f"ملف PDF غير موجود في مجلد الشاملة:\n{target_fp}")

        reader = PdfReader(target_fp, strict=False)
        old_n = len(reader.pages)
        if old_n <= 0:
            raise RuntimeError("ملف PDF فارغ أو تعذرت قراءته.")
        if not (1 <= start_page <= old_n):
            raise RuntimeError(f"رقم صفحة البداية ({start_page}) خارج نطاق صفحات الملف (1–{old_n}).")

        split_idx = start_page - 1
        writer = PdfWriter()
        if delta > 0:
            for i in range(split_idx):
                writer.add_page(reader.pages[i])
            try:
                mb = reader.pages[split_idx].mediabox
                w = float(mb.width)
                h = float(mb.height)
            except Exception:
                w, h = 595.0, 842.0
            for _ in range(delta):
                writer.add_blank_page(width=w, height=h)
            for i in range(split_idx, old_n):
                writer.add_page(reader.pages[i])
        else:
            remove_n = abs(delta)
            if split_idx + remove_n >= old_n:
                raise RuntimeError(
                    f"لا يمكن حذف {pages_ar(remove_n)} ابتداءً من الصفحة {start_page} "
                    f"لأن الملف يحتوي على {pages_ar(old_n)} فقط."
                )
            for i in range(split_idx):
                writer.add_page(reader.pages[i])
            for i in range(split_idx + remove_n, old_n):
                writer.add_page(reader.pages[i])

        tmp_fp = target_fp + ".shift.tmp"
        if os.path.isfile(tmp_fp):
            try:
                os.remove(tmp_fp)
            except OSError:
                pass
        try:
            with open(tmp_fp, "wb") as out_fh:
                writer.write(out_fh)
        finally:
            try:
                writer.close()
            except Exception:
                pass
        # نسخة احتياطية قبل أي ضبط، حتى يمكن الرجوع إن أُخطئ في العدد أو الاتجاه
        stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
        backup_fp = target_fp + f".bak_before_shift_{stamp}"
        suffix = 2
        while os.path.exists(backup_fp):
            backup_fp = target_fp + f".bak_before_shift_{stamp}_{suffix}"
            suffix += 1
        shutil.copy2(target_fp, backup_fp)
        # os.replace ينشئ عقدة ملف جديدة على NTFS فلا تتأثر ملفات الشاملة القديمة المرتبطة برابط صلب
        os.replace(tmp_fp, target_fp)

        new_n = old_n + delta
        if pl_str:
            try:
                pl = json.loads(pl_str)
                seen_sz = set()
                total_sz = 0
                for entry in pl.get("files") or []:
                    fn = os.path.basename(str(entry).split("|", 1)[0])
                    key = fn.lower()
                    if key in seen_sz:
                        continue
                    seen_sz.add(key)
                    fp = os.path.join(bdir, fn)
                    if os.path.isfile(fp):
                        total_sz += os.path.getsize(fp)
                pl["size"] = total_sz
                sh.db.execute(
                    "UPDATE book SET pdf_links = ? WHERE book_id = ?",
                    (json.dumps(pl, ensure_ascii=False), bid),
                )
                sh.db.commit()
            except Exception:
                pass
    finally:
        sh.close()

    record_shift_history({
        "when": datetime.datetime.now().isoformat(timespec="seconds"),
        "book_id": bid,
        "book_name": bname,
        "file": safe_name,
        "delta": delta,
        "start_page": start_page,
        "old_pages": old_n,
        "new_pages": new_n,
        "backup": backup_fp,
    })
    action_ar = f"إضافة {pages_ar(delta)} بيضاء" if delta > 0 else f"حذف {pages_ar(delta)}"
    log(
        f"تم ضبط إزاحة مصوَّر «{bname}» — {safe_name}: {action_ar} "
        f"ابتداءً من الصفحة {start_page} ({old_n} ← {new_n})."
    )
    return {
        "path": target_fp,
        "old_pages": old_n,
        "new_pages": new_n,
        "delta": delta,
        "start_page": start_page,
    }


def mirror_dir(home=None):
    """مسار مجلد النسخة المرآة السريعة لقاعدة الشاملة: المختار في «المسارات»،
    وإلا داخل مجلد بيانات الأداة المرتب."""
    d = load_settings().get("mirror_dir")
    if d:
        return d
    return DEFAULT_MIRROR_DIR


def mirror_backup_info(dest=None, home=None):
    """يعيد معلومات النسخة المرآة السريعة (وجودها وتاريخها وعدد الكتب المضافة)."""
    home = home or HOME
    path = dest or mirror_dir(home)
    db_path = os.path.join(path, "master.db")
    store_dir = os.path.join(path, "store")
    exists = os.path.isfile(db_path) and os.path.isdir(store_dir)
    mtime = None
    custom_count = None
    if exists:
        try:
            mtime = datetime.datetime.fromtimestamp(os.path.getmtime(db_path)).strftime("%Y-%m-%d %H:%M")
        except Exception:
            mtime = None
        conn = None
        try:
            conn = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
            custom_count = conn.execute(
                "SELECT COUNT(*) FROM book WHERE book_id >= ?", (CUSTOM_ID_START,)
            ).fetchone()[0]
        except Exception:
            custom_count = None
        finally:
            if conn is not None:
                try:
                    conn.close()
                except Exception:
                    pass
    return {"path": path, "exists": exists, "mtime": mtime, "custom_count": custom_count}


def _count_mirror_files(src):
    """عدّ سريع لعدد الملفات المتوقعة في قاعدة الشاملة (مع استثناء user و master.db.bak_*)."""
    total = 0
    stack = [src]
    while stack:
        cur = stack.pop()
        try:
            with os.scandir(cur) as it:
                for entry in it:
                    name_low = entry.name.lower()
                    if entry.is_dir(follow_symlinks=False):
                        if cur == src and name_low == "user":
                            continue
                        stack.append(entry.path)
                    elif entry.is_file(follow_symlinks=False):
                        if cur == src and name_low.startswith("master.db.bak_"):
                            continue
                        total += 1
        except OSError:
            pass
    return total


def _run_robocopy(src, dst, log=print, progress=None, cancel_event=None, proc_hook=None):
    """ينفّذ robocopy /MIR مع بث حي للنسبة والوقت وإمكانية الإيقاف الآمن، واستثناء مجلد user."""
    total_files = _count_mirror_files(src) if progress else 0
    cmd = [
        "robocopy", src, dst, "/MIR", "/XD", "user", "/XF", "master.db.bak_*",
        "/MT:4", "/R:2", "/W:3", "/NP", "/NDL", "/NC", "/NS", "/NJH", "/NJS",
    ]
    start = time.monotonic()
    last_emit = 0.0
    copied = 0
    last_file = ""
    tail = collections.deque(maxlen=8)
    proc = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
        creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
    )
    if proc_hook:
        proc_hook(proc)
    cancelled = False
    try:
        for raw in proc.stdout:
            if cancel_event and cancel_event.is_set():
                cancelled = True
                try:
                    proc.terminate()
                except Exception:
                    pass
                break
            line = (raw or "").strip()
            if not line:
                continue
            tail.append(line)
            copied += 1
            last_file = os.path.basename(line)
            now = time.monotonic()
            if progress and (now - last_emit >= 0.35):
                last_emit = now
                progress(copied, total_files, int(now - start), last_file)
    finally:
        if proc.stdout:
            try:
                proc.stdout.close()
            except Exception:
                pass
        if cancelled:
            try:
                proc.wait(timeout=3)
            except Exception:
                try:
                    proc.kill()
                except Exception:
                    pass
            if proc_hook:
                proc_hook(None)
            raise OperationCancelled("تم إيقاف عملية النسخ بناءً على طلبك.")
        rc = proc.wait()
        if proc_hook:
            proc_hook(None)
    if cancel_event and cancel_event.is_set():
        raise OperationCancelled("تم إيقاف عملية النسخ بناءً على طلبك.")
    if progress:
        done_n = total_files if total_files else copied
        progress(done_n, total_files or done_n, int(time.monotonic() - start), last_file)
    if rc >= 8:
        err_tail = "\n".join(tail)
        raise RuntimeError(
            f"فشل النسخ السريع (robocopy رمز {rc})" + (f":\n{err_tail}" if err_tail else "")
        )
    return rc


def save_fast_mirror(home=None, dest=None, log=print, progress=None, cancel_event=None, proc_hook=None):
    """يحفظ نسخة مرآة سريعة كاملة لقاعدة الشاملة (مع استثناء مجلد user وحماية مجلد البرنامج)."""
    home = home or HOME
    JavaLuceneBridge.close_shared(home)  # لا مقبض مفتوح يحجب robocopy
    if is_shamela_running(home):
        raise RuntimeError("برنامج الشاملة يعمل الآن، أغلقه أولاً قبل حفظ النسخة السريعة.")
    src = os.path.join(home, "database")
    dst = dest or mirror_dir(home)
    if not os.path.isfile(os.path.join(src, "master.db")):
        raise RuntimeError(f"قاعدة بيانات الشاملة غير موجودة في: {src}")
    # حماية صارمة: لا تسمح لـ robocopy /MIR بمسح مجلد البرنامج نفسه أو اختلاط الملفات به
    norm_dst = os.path.normcase(os.path.abspath(dst))
    norm_script = os.path.normcase(os.path.abspath(SCRIPT_DIR))
    _cur_exe = os.path.basename(sys.executable) if getattr(sys, "frozen", False) else "ShamelaBooksTool.exe"
    if (norm_dst == norm_script
            or os.path.isfile(os.path.join(dst, _cur_exe))
            or os.path.isfile(os.path.join(dst, "KhadimAlShamela.exe"))
            or bool(glob.glob(os.path.join(dst, "KhadimAlShamela*.exe")))
            or os.path.isfile(os.path.join(dst, "ShamelaBooksTool.exe"))
            or bool(glob.glob(os.path.join(dst, "ShamelaBooksTool*.exe")))
            or os.path.isfile(os.path.join(dst, "add_book_universal.py"))):
        safe_sub = os.path.join(dst, "النسخة_السريعة_للقاعدة")
        log(f"تنبيه أمان: لحماية ملفات البرنامج، ستُحفظ النسخة السريعة داخل المجلد الفرعي: {safe_sub}")
        dst = safe_sub
    if os.path.normcase(os.path.abspath(dst)) == os.path.normcase(os.path.abspath(src)):
        raise RuntimeError("مجلد النسخة المرآة يطابق مجلد القاعدة نفسه؛ اختر مساراً مختلفاً.")
    first_time = not os.path.isfile(os.path.join(dst, "master.db"))
    os.makedirs(dst, exist_ok=True)
    log(f"جاري حفظ النسخة السريعة من {src} إلى {dst} ...")
    if first_time:
        log("ملاحظة: أول نسخة كاملة قد تستغرق بضع دقائق على الأقراص العادية؛ أما التحديثات اللاحقة فتستغرق ثوانٍ فقط.")
    _run_robocopy(src, dst, log=log, progress=progress, cancel_event=cancel_event, proc_hook=proc_hook)
    info = mirror_backup_info(dst, home=home)
    cnt = info.get("custom_count")
    cnt_txt = f" ({cnt} كتاباً مضافاً)" if cnt is not None else ""
    log(f"تم حفظ النسخة السريعة بنجاح في: {dst}{cnt_txt}")
    return info


def restore_fast_mirror(home=None, src=None, log=print, progress=None, cancel_event=None, proc_hook=None):
    """يستعيد قاعدة الشاملة فوراً من النسخة المرآة مع الحفاظ على مجلد user."""
    home = home or HOME
    JavaLuceneBridge.close_shared(home)  # لا مقبض مفتوح يحجب robocopy
    if is_shamela_running(home):
        raise RuntimeError("برنامج الشاملة يعمل الآن، أغلقه أولاً قبل الاستعادة الفورية.")
    mirror = src or mirror_dir(home)
    dst = os.path.join(home, "database")
    if not os.path.isfile(os.path.join(mirror, "master.db")) or not os.path.isdir(os.path.join(mirror, "store")):
        raise RuntimeError(
            f"لا توجد نسخة مرآة صالحة في:\n{mirror}\n"
            "اضغط «حفظ نسخة سريعة للقاعدة» أولاً لإنشائها."
        )
    if os.path.normcase(os.path.abspath(mirror)) == os.path.normcase(os.path.abspath(dst)):
        raise RuntimeError("مجلد النسخة المرآة يطابق مجلد القاعدة نفسه.")
    log(f"جاري الاستعادة الفورية من {mirror} إلى {dst} (مع حفظ مجلد user) ...")
    _run_robocopy(mirror, dst, log=log, progress=progress, cancel_event=cancel_event, proc_hook=proc_hook)
    info = mirror_backup_info(dst, home=home)
    cnt = info.get("custom_count")
    cnt_txt = f" ({cnt} كتاباً مضافاً)" if cnt is not None else ""
    log(f"تمت الاستعادة الفورية لقاعدة الشاملة بنجاح{cnt_txt}.")
    return info


# ---------------------------------------------------------------------------
# الأقسام المضافة: أقسام جديدة تظهر في الشاملة 4، تُنقل إليها الكتب المضافة
# ---------------------------------------------------------------------------
CUSTOM_CAT_START = 1000001  # أرقام الأقسام المضافة؛ بعيدة عن أرقام أقسام الشاملة الرسمية
ADDED_BOOKS_CAT = 42        # القسم «#» الذي وُضعت فيه الكتب المضافة أول مرة (لا كتب رسمية فيه)


def is_editable_category(cat_id):
    return cat_id is not None and (int(cat_id) >= CUSTOM_CAT_START or int(cat_id) == ADDED_BOOKS_CAT)


def custom_categories(shamela):
    """الأقسام التي تعدّلها الأداة، مع عدد كتب كل قسم: [(رقم، اسم، عدد)]."""
    rows = shamela.db.execute("SELECT category_id, category_name FROM category WHERE category_id >= ? OR category_id = ? "
                              "ORDER BY category_id", (CUSTOM_CAT_START, ADDED_BOOKS_CAT)).fetchall()
    return [(r[0], r[1], shamela.db.execute("SELECT COUNT(*) FROM book WHERE book_category = ?", (r[0],)).fetchone()[0])
            for r in rows]


def add_custom_category(shamela, name, log=print):
    shamela.check_closed()
    name = re.sub(r"\s+", " ", name or "").strip()
    if not name:
        raise RuntimeError("اكتب اسم القسم")
    if shamela.db.execute("SELECT 1 FROM category WHERE category_name = ?", (name,)).fetchone():
        raise RuntimeError(f"يوجد قسم بالاسم «{name}»")
    mx = shamela.db.execute("SELECT MAX(category_id) FROM category WHERE category_id >= ?", (CUSTOM_CAT_START,)).fetchone()[0]
    cid = (mx + 1) if mx else CUSTOM_CAT_START
    shamela.backup_master()
    shamela.db.execute("INSERT INTO category (category_id, category_name, category_order) VALUES (?, ?, ?)",
                       (cid, name, 41 + cid - CUSTOM_CAT_START))
    shamela.db.commit()
    log(f"أُنشئ القسم «{name}» برقم {cid}")
    return cid


OLD_CAT_SUFFIX = " (القديمة)"


def ensure_old_category(shamela, old_cat_name, fallback_cat_id, log=print):
    """يعيد رقم القسم المقابل لقسم الشاملة القديمة (ينشئه كقسم مضاف إن لم يوجد)."""
    name = re.sub(r"\s+", " ", old_cat_name or "").strip()
    if not name:
        return fallback_cat_id
    full_name = f"{name}{OLD_CAT_SUFFIX}"
    row = shamela.db.execute("SELECT category_id FROM category WHERE category_name = ?", (full_name,)).fetchone()
    if row:
        return row[0]
    mx = shamela.db.execute("SELECT MAX(category_id) FROM category WHERE category_id >= ?", (CUSTOM_CAT_START,)).fetchone()[0]
    cid = (mx + 1) if mx else CUSTOM_CAT_START
    shamela.db.execute("INSERT INTO category (category_id, category_name, category_order) VALUES (?, ?, ?)",
                       (cid, full_name, 41 + cid - CUSTOM_CAT_START))
    shamela.db.commit()
    log(f"أُنشئ القسم «{full_name}» برقم {cid}")
    return cid


def rename_custom_category(shamela, cat_id, name, log=print):
    shamela.check_closed()
    if not is_editable_category(cat_id):
        raise RuntimeError("لا تُعدَّل أقسام الشاملة الرسمية")
    name = re.sub(r"\s+", " ", name or "").strip()
    if not name:
        raise RuntimeError("اكتب اسم القسم")
    shamela.backup_master()
    shamela.db.execute("UPDATE category SET category_name = ? WHERE category_id = ?", (name, cat_id))
    shamela.db.commit()
    log(f"أُعيدت تسمية القسم {cat_id} إلى «{name}»")


def delete_custom_category(shamela, cat_id, log=print):
    shamela.check_closed()
    if not is_editable_category(cat_id) or int(cat_id) == ADDED_BOOKS_CAT:
        raise RuntimeError("لا يُحذف هذا القسم")
    n = shamela.db.execute("SELECT COUNT(*) FROM book WHERE book_category = ?", (cat_id,)).fetchone()[0]
    if n:
        raise RuntimeError(f"في القسم {n} كتاب؛ انقلها إلى قسم آخر أولاً")
    shamela.backup_master()
    shamela.db.execute("DELETE FROM category WHERE category_id = ?", (cat_id,))
    shamela.db.commit()
    log(f"حُذف القسم {cat_id}")


def move_books_to_category(shamela, book_ids, cat_id, log=print):
    """ينقل كتباً مضافة (لا رسمية) إلى قسم. يعيد عدد ما نُقل."""
    shamela.check_closed()
    if not shamela.db.execute("SELECT 1 FROM category WHERE category_id = ?", (cat_id,)).fetchone():
        raise RuntimeError(f"القسم {cat_id} غير موجود")
    ids = [int(b) for b in book_ids if int(b) >= CUSTOM_ID_START]
    if not ids:
        return 0
    shamela.backup_master()
    shamela.db.executemany("UPDATE book SET book_category = ? WHERE book_id = ?", [(cat_id, b) for b in ids])
    shamela.db.commit()
    log(f"نُقل {len(ids)} كتاب إلى القسم {cat_id}")
    return len(ids)


def _ensure_custom_categories(shamela, cats, log=print):
    """بعد تحديث: يعيد الأقسام المضافة المحفوظة في اللقطة إن ضاعت."""
    n = 0
    for c in cats or []:
        if not shamela.db.execute("SELECT 1 FROM category WHERE category_id = ?", (c["category_id"],)).fetchone():
            shamela.db.execute("INSERT INTO category (category_id, category_name, category_order) VALUES (?, ?, ?)",
                               (c["category_id"], c["category_name"], c["category_order"]))
            n += 1
    if n:
        shamela.db.commit()
        log(f"أعيد {n} قسم مضاف")
    return n


def record_source(home, book_id, source):
    with open(os.path.join(home, SOURCES_NAME), "a", encoding="utf-8") as fh:
        fh.write(json.dumps(dict(source, book_id=book_id), ensure_ascii=False) + "\n")


def load_sources(home):
    out = {}
    path = os.path.join(home, SOURCES_NAME)
    if os.path.isfile(path):
        with open(path, encoding="utf-8") as fh:
            for line in fh:
                line = line.strip()
                if line:
                    try:
                        d = json.loads(line)
                        out[int(d["book_id"])] = d
                    except Exception:
                        pass
    return out


def _book_text_from_store(reader, shamela, bid):
    """نص كتاب مضاف كاملاً من فهارس الشاملة (للكتب التي ليس لها مصدر في القديمة)."""
    con = sqlite3.connect(shamela.book_path(bid))
    try:
        pages_meta = con.execute("SELECT id, part, page, number FROM page ORDER BY id").fetchall()
        titles_meta = con.execute("SELECT id, page, parent FROM title ORDER BY id").fetchall()
    finally:
        con.close()
    pages = []
    for pid, part, pno, num in pages_meta:
        d = reader.doc("page", f"{bid}-{pid}", ("body", "foot")) or {}
        pages.append({"body": d.get("body", ""), "foot": d.get("foot", ""), "part": part, "page": pno, "number": num})
    levels, titles = {}, []
    for tid, tpage, parent in titles_meta:
        level = (levels.get(parent, 0) + 1) if parent else 1
        levels[tid] = level
        d = reader.doc("title", f"{bid}-{tid}", ("body",)) or {}
        titles.append({"page": (tpage or 1) - 1, "level": level, "text": d.get("body", "")})
    bib = reader.doc("book", str(bid), ("body_store",)) or {}
    return {"pages": pages, "titles": titles, "bibliography": bib.get("body_store", "")}


def snapshot_custom_books(shamela, dest_dir=None, log=None):
    """يحفظ لقطة الكتب المضافة في custom_backup (وتنتقل اللقطة السابقة إلى custom_backup.prev).
    سريعة: لا نسخ لملفات PDF، ولا نسخ لنص كتاب يمكن إعادة قراءته من القديمة."""
    log = log or shamela.log
    home = shamela.home
    dest_dir = dest_dir or os.path.join(home, SNAPSHOT_DIR)
    tmp = dest_dir + ".new"
    if os.path.isdir(tmp):
        shutil.rmtree(tmp)
    os.makedirs(os.path.join(tmp, "books"))
    sources = load_sources(home)
    books, reader, texts = [], None, 0
    try:
        for b in shamela.custom_books():
            bid = b["book_id"]
            row = dict(shamela.db.execute("SELECT * FROM book WHERE book_id = ?", (bid,)).fetchone())
            aids = [r[0] for r in shamela.db.execute("SELECT author_id FROM author_book WHERE book_id = ?", (bid,))]
            if row.get("main_author") and row["main_author"] not in aids:
                aids.insert(0, row["main_author"])
            authors = [dict(r) for r in shamela.db.execute(
                f"SELECT * FROM author WHERE author_id IN ({','.join('?' * len(aids))})", aids)] if aids else []
            co = [r[0] for r in shamela.db.execute("SELECT author_id FROM coauthor_book WHERE book_id = ?", (bid,))]
            entry = {"row": row, "authors": authors, "author_book": aids, "coauthor_book": co,
                     "source": sources.get(bid)}
            bp = shamela.book_path(bid)
            if os.path.isfile(bp):
                shutil.copy2(bp, os.path.join(tmp, "books", f"{bid}.db"))
                if not entry["source"]:
                    if reader is None:
                        reader = _StoreReader(home)
                    os.makedirs(os.path.join(tmp, "texts"), exist_ok=True)
                    with open(os.path.join(tmp, "texts", f"{bid}.json"), "w", encoding="utf-8") as fh:
                        json.dump(_book_text_from_store(reader, shamela, bid), fh, ensure_ascii=False)
                    texts += 1
            books.append(entry)
    finally:
        if reader:
            reader.close()
    with open(os.path.join(tmp, "registry.json"), "w", encoding="utf-8") as fh:
        cats = [dict(zip(("category_id", "category_name", "category_order"), r)) for r in shamela.db.execute(
            "SELECT category_id, category_name, category_order FROM category WHERE category_id >= ? OR category_id = ?",
            (CUSTOM_CAT_START, ADDED_BOOKS_CAT))]
        json.dump({"created": datetime.datetime.now().isoformat(timespec="seconds"), "books": books, "categories": cats},
                  fh, ensure_ascii=False)
    if os.path.isdir(dest_dir):
        prev = dest_dir + ".prev"
        if os.path.isdir(prev):
            shutil.rmtree(prev)
        os.rename(dest_dir, prev)
    os.rename(tmp, dest_dir)
    log(f"لقطة الكتب المضافة: {len(books)} كتاب ({texts} منها بنصه الكامل لأنه ليس من القديمة) في {dest_dir}")
    try:
        mirror_safe_copy(home, log)
    except Exception as e:
        log(f"تنبيه: تعذر تحديث النسخة الآمنة في {safe_copy_dir(home)}: {e}")
    return len(books)


def update_snapshot_rows(home=None, log=print):
    """تحديث سريع للقطة الاستعادة بعد تغيير الأقسام أو نقل الكتب: صفوف الكتب والأقسام فقط
    (بلا نسخ قواعد الكتب ولا قراءة النصوص)، ثم نسخ ملف اللقطة إلى النسخة الآمنة."""
    home = home or HOME
    path = os.path.join(home, SNAPSHOT_DIR, "registry.json")
    if not os.path.isfile(path):
        return snapshot_custom_books(Shamela(home), log=log)
    with open(path, encoding="utf-8") as fh:
        reg = json.load(fh)
    db = sqlite3.connect(os.path.join(home, "database", "master.db"))
    db.row_factory = sqlite3.Row
    try:
        for e in reg.get("books", []):
            r = db.execute("SELECT * FROM book WHERE book_id = ?", (e["row"]["book_id"],)).fetchone()
            if r:
                e["row"] = dict(r)
        reg["categories"] = [dict(r) for r in db.execute(
            "SELECT category_id, category_name, category_order FROM category WHERE category_id >= ? OR category_id = ?",
            (CUSTOM_CAT_START, ADDED_BOOKS_CAT))]
    finally:
        db.close()
    tmp = path + ".new"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(reg, fh, ensure_ascii=False)
    os.replace(tmp, path)
    dest = safe_copy_dir(home)
    if dest and os.path.isdir(os.path.join(dest, SNAPSHOT_DIR)):
        shutil.copy2(path, os.path.join(dest, SNAPSHOT_DIR, "registry.json"))
    log("حُفظت الأقسام وانتماء الكتب في لقطة الاستعادة والنسخة الآمنة")


def _ensure_custom_pdf(shamela, entry, log):
    """يتحقق أن ملفات PDF الكتاب في مجلده كما تطلبها pdf_links؛ وإن نقصت أعاد ربطها من مصدرها."""
    row = entry["row"]
    if not row.get("pdf_links"):
        return "بلا PDF"
    links = json.loads(row["pdf_links"])
    names = [os.path.basename(str(f).split("|")[0]) for f in links.get("files") or []]
    arow = shamela.db.execute("SELECT author_name, death_number FROM author WHERE author_id = ?",
                              (row["main_author"],)).fetchone()
    folder = os.path.join(shamela.home, "pdf", *pdf_author_folder(arow[0] if arow else "", arow[1] if arow else None),
                          row["book_name"])
    if names and all(os.path.isfile(os.path.join(folder, n)) for n in names):
        return "PDF في مكانه"
    src = (entry.get("source") or {}).get("pdf_parts")
    if src:
        pairs = [(pt, remap_old_path(p)) for pt, p in src]
        pairs = [(pt, p) for pt, p in pairs if os.path.isfile(p)]
        if pairs:
            link_book_pdfs(shamela, row["book_id"], [p for _pt, p in pairs], links.get("cover") or 1, log=log,
                           backup=False, parts=[pt for pt, _p in pairs] if len(pairs) > 1 else None)
            complete_part_links(shamela, row["book_id"], log)
            return "أعيد ربط PDF من القديمة"
    log(f"تنبيه «{row['book_name']}»: ملفات PDF غير موجودة في {folder} ولا مصدر لها؛ اربطها يدوياً")
    return "PDF مفقود"


def _clear_custom_catalog_deletions(shamela, log=print):
    """يمسح سجلات الكتب المضافة من جدول catalog_deletions حتى لا تعيد الشاملة حذفها عند فتحها."""
    try:
        cur = shamela.db.execute("DELETE FROM catalog_deletions WHERE book_id >= ?", (CUSTOM_ID_START,))
        if cur.rowcount and cur.rowcount > 0:
            shamela.db.commit()
            log(f"تم تنظيف {cur.rowcount} كتاباً مضافاً من قائمة الحذف المعلقة (catalog_deletions)")
    except sqlite3.OperationalError:
        pass


def restore_after_update(shamela, backup_dir=None, old_root=None, log=None, cancel_event=None):
    """يعيد الكتب المضافة بعد تحديث للشاملة، بأرقامها نفسها (فتبقى تعليقاتك وآخر ما قرأت):
    - صف الكتاب موجود ونصه وقاعدته موجودان ← يتحقق من PDF فقط.
    - الصف مفقود والقاعدة والنص باقيان ← يعيد الصفوف من اللقطة (سريع).
    - النص أو القاعدة مفقودان ← يعيد إضافة الكتاب كاملاً بنفس رقمه: من القديمة إن كان منها،
      وإلا من نصه المحفوظ في اللقطة.
    آمنة للتكرار. الشاملة مغلقة."""
    log = log or shamela.log
    shamela.check_closed()
    backup_dir = backup_dir or os.path.join(shamela.home, SNAPSHOT_DIR)
    if not os.path.isfile(os.path.join(backup_dir, "registry.json")):
        alt = os.path.join(safe_copy_dir(shamela.home), SNAPSHOT_DIR)
        if os.path.isfile(os.path.join(alt, "registry.json")):
            log(f"لا لقطة في مجلد الشاملة؛ تُستعمل النسخة الآمنة {alt}")
            backup_dir = alt
    if not os.path.isfile(os.path.join(shamela.home, SOURCES_NAME)):
        alt = os.path.join(safe_copy_dir(shamela.home), SOURCES_NAME)
        if os.path.isfile(alt):
            shutil.copy2(alt, os.path.join(shamela.home, SOURCES_NAME))
            log("أعيد سجل المصادر من النسخة الآمنة")
    with open(os.path.join(backup_dir, "registry.json"), encoding="utf-8") as fh:
        reg = json.load(fh)
    old_root = old_root or load_settings().get("old_root")
    _ensure_custom_categories(shamela, reg.get("categories"), log)
    shamela.backup_master()
    _clear_custom_catalog_deletions(shamela, log)
    reader = _StoreReader(shamela.home)
    stats = collections.Counter()
    old_cache = {}
    entries = sorted(
        reg["books"],
        key=lambda e: (
            (e.get("source") or {}).get("archive") or 0,
            (e.get("source") or {}).get("old_bkid") or 0,
            e["row"]["book_id"],
        ),
    )
    LUCENE_COMMIT_BATCH = 500
    pending_lucene = 0
    try:
        for e in entries:
            if cancel_event and cancel_event.is_set():
                raise OperationCancelled("تم إيقاف الاستعادة بناءً على طلبك.")
            row = e["row"]
            bid = row["book_id"]
            name = row["book_name"]
            try:
                has_row = shamela.db.execute("SELECT 1 FROM book WHERE book_id = ?", (bid,)).fetchone() is not None
                has_db = os.path.isfile(shamela.book_path(bid))
                has_text = reader.doc("book", str(bid), ("id",)) is not None
                saved_db = os.path.join(backup_dir, "books", f"{bid}.db")
                if has_text and not has_db and os.path.isfile(saved_db):
                    os.makedirs(os.path.dirname(shamela.book_path(bid)), exist_ok=True)
                    shutil.copy2(saved_db, shamela.book_path(bid))  # النص في الفهارس باقٍ، والقاعدة وحدها ضاعت
                    has_db = True
                if has_db and has_text:
                    if not has_row:
                        _reinsert_rows(shamela, e)
                        stats["rows"] += 1
                        log(f"أعيد تسجيل «{name}» برقمه {bid}")
                    else:
                        stats["ok"] += 1
                    log(f"«{name}»: {_ensure_custom_pdf(shamela, e, log)}")
                    continue
                # إعادة إضافة كاملة بنفس الرقم
                book = _rebuild_book(e, backup_dir, old_root, old_cache, log)
                if book is None:
                    stats["fail"] += 1
                    log(f"فشل «{name}»: لا نص محفوظ ولا مصدر في القديمة")
                    continue
                if has_row:
                    shamela.db.execute("DELETE FROM book WHERE book_id = ?", (bid,))
                    shamela.db.execute("DELETE FROM author_book WHERE book_id = ?", (bid,))
                    shamela.db.execute("DELETE FROM coauthor_book WHERE book_id = ?", (bid,))
                    shamela.db.commit()
                if has_db:
                    os.remove(shamela.book_path(bid))
                aid = _ensure_author(shamela, e, commit_lucene=False)
                shamela.add_book(book, row["book_category"], aid, bid, backup=False,
                                 commit_lucene=False, check_closed=False, is_new=False)
                pending_lucene += 1
                _apply_saved_row(shamela, row)
                log(f"أعيدت إضافة «{name}» برقمه {bid}؛ {_ensure_custom_pdf(shamela, e, log)}")
                stats["readded"] += 1
                if pending_lucene >= LUCENE_COMMIT_BATCH and shamela._lucene is not None:
                    log(f"حفظ دفعة الفهارس ({stats['readded']} كتاباً أعيدت إضافتها حتى الآن) ...")
                    shamela._lucene.commit_all()
                    pending_lucene = 0
            except Exception as ex:
                stats["fail"] += 1
                log(f"فشل «{name}»: {ex}")
    finally:
        if pending_lucene > 0 and shamela._lucene is not None:
            log("حفظ دفعة الفهارس الأخيرة ...")
            shamela._lucene.commit_all()
        reader.close()
    _clear_custom_catalog_deletions(shamela, log)
    shamela.close()
    log(f"الاستعادة بعد التحديث: سليم {stats['ok']}، أعيد تسجيله {stats['rows']}، "
        f"أعيدت إضافته {stats['readded']}، فشل {stats['fail']} (من {len(reg['books'])})")
    return dict(stats)


def _ensure_author(shamela, e, commit_lucene=True):
    """المؤلف الرئيس للكتاب: موجود بنفس رقمه واسمه ← هو؛ وإلا يُنشأ بنفس رقمه واسمه ووفاته."""
    row = e["row"]
    aid = row["main_author"]
    saved = next((a for a in e["authors"] if a["author_id"] == aid), None)
    cur = shamela.db.execute("SELECT author_name FROM author WHERE author_id = ?", (aid,)).fetchone()
    if cur:
        return aid
    if not saved:
        raise RuntimeError(f"المؤلف {aid} غير محفوظ في اللقطة")
    cols = list(saved.keys())
    shamela.db.execute(f"INSERT INTO author ({','.join(cols)}) VALUES ({','.join('?' * len(cols))})",
                       [saved[c] for c in cols])
    shamela.db.commit()
    try:  # وثيقة المؤلف في فهرس المؤلفين، ليظهر في البحث عن المؤلفين
        lucene = shamela.lucene()
        shamela._index_author(lucene, aid, saved["author_name"], saved.get("death_number") or 99999, "")
        if commit_lucene:
            lucene.commit_all()
    except Exception as ex:
        shamela.log(f"تنبيه: تعذرت فهرسة المؤلف {aid}: {ex}")
    if hasattr(shamela, "_official_author_idx"):
        del shamela._official_author_idx
    return aid


def _reinsert_rows(shamela, e):
    for a in e["authors"]:
        if not shamela.db.execute("SELECT 1 FROM author WHERE author_id = ?", (a["author_id"],)).fetchone():
            cols = list(a.keys())
            shamela.db.execute(f"INSERT INTO author ({','.join(cols)}) VALUES ({','.join('?' * len(cols))})",
                               [a[c] for c in cols])
    row = e["row"]
    cols = list(row.keys())
    shamela.db.execute(f"INSERT INTO book ({','.join(cols)}) VALUES ({','.join('?' * len(cols))})",
                       [row[c] for c in cols])
    for aid in e.get("author_book") or []:
        shamela.db.execute("INSERT INTO author_book (author_id, book_id) VALUES (?, ?)", (aid, row["book_id"]))
    for aid in e.get("coauthor_book") or []:
        shamela.db.execute("INSERT INTO coauthor_book (author_id, book_id) VALUES (?, ?)", (aid, row["book_id"]))
    shamela.db.commit()


def _apply_saved_row(shamela, row):
    """بعد إعادة الإضافة: يعيد حقول الصف المحفوظة كما كانت (اسم، قسم، ربط PDF، ترتيب، بيانات)."""
    keep = [c for c in row.keys() if c not in ("book_id",)]
    shamela.db.execute(f"UPDATE book SET {', '.join(f'{c} = ?' for c in keep)} WHERE book_id = ?",
                       [row[c] for c in keep] + [row["book_id"]])
    shamela.db.commit()


def _rebuild_book(e, backup_dir, old_root, old_cache, log):
    row = e["row"]
    bid = row["book_id"]
    tpath = os.path.join(backup_dir, "texts", f"{bid}.json")
    book = BookData()
    book.name = row["book_name"]
    book.printed = row.get("printed") or 2
    if os.path.isfile(tpath):
        with open(tpath, encoding="utf-8") as fh:
            t = json.load(fh)
        book.pages, book.titles, book.bibliography = t["pages"], t["titles"], t.get("bibliography") or ""
        return book
    src = e.get("source") or {}
    ov = src.get("override")
    if ov and not os.path.isfile(ov):
        ov = _safe_alt(ov, HOME) or _safe_alt(ov, SCRIPT_DIR) or ov
    if ov and os.path.isfile(ov):
        db = _old_access(ov)
        tables = [t for t in db.catalog if not t.startswith("MSys")]
        old = load_old_content(db, tables, src["old_bkid"] if f"b{src['old_bkid']}" in tables else None, log=log)
        book.pages, book.titles = old.pages, old.titles
        book.bibliography = src.get("bibliography") or ""
        return book
    if src.get("old_bkid") and old_root:
        if src.get("archive"):
            source = os.path.join(old_root, "Books", "Archive", f"{src['archive']}.mdb")
            bk_id = src["old_bkid"]
        else:
            source = os.path.join(old_root, "Books", str(src["old_bkid"] % 10), f"{src['old_bkid']}.mdb")
            bk_id = None
        if source not in old_cache:
            old_cache.clear()
            if src.get("reader") == "jet":
                db = JetDB(source)
                old_cache[source] = (db, db.catalog)
            else:
                db = _old_access(source)
                old_cache[source] = (db, [t for t in db.catalog if not t.startswith("MSys")])
        db, tables = old_cache[source]
        old, _r = load_old_content_any(db, tables, bk_id, source, log=log)
        book.pages, book.titles = old.pages, old.titles
        book.bibliography = src.get("bibliography") or ""
        return book
    return None


def export_custom_books(shamela, dest_dir):
    """يحفظ كل كتاب مضاف بهذه الأداة بنصه الكامل وبياناته في backup.json،
    مع نسخة من ملف قاعدة الكتاب ومن master.db كما هو وقت النسخ."""
    log = shamela.log
    books = shamela.custom_books()
    if not books:
        log("لا كتب مضافة بهذه الأداة لنسخها احتياطياً")
        return 0
    os.makedirs(os.path.join(dest_dir, "books"), exist_ok=True)
    reader = _StoreReader(shamela.home)
    entries = []
    try:
        for b in books:
            bid = b["book_id"]
            row = dict(shamela.db.execute("SELECT * FROM book WHERE book_id = ?", (bid,)).fetchone())
            pages_meta, titles_meta = [], []
            bp = shamela.book_path(bid)
            if os.path.isfile(bp):
                con = sqlite3.connect(bp)
                try:
                    pages_meta = con.execute("SELECT id, part, page, number FROM page ORDER BY id").fetchall()
                    titles_meta = con.execute("SELECT id, page, parent FROM title ORDER BY id").fetchall()
                finally:
                    con.close()
                shutil.copy2(bp, os.path.join(dest_dir, "books", f"{bid}.db"))
            pages = []
            for pid, part, pno, num in pages_meta:
                d = reader.doc("page", f"{bid}-{pid}", ("body", "foot")) or {}
                pages.append({"body": d.get("body", ""), "foot": d.get("foot", ""),
                              "part": part, "page": pno, "number": num})
            levels, titles = {}, []
            for tid, tpage, parent in titles_meta:
                level = (levels.get(parent, 0) + 1) if parent else 1
                levels[tid] = level
                d = reader.doc("title", f"{bid}-{tid}", ("body",)) or {}
                titles.append({"page": (tpage or 1) - 1, "level": level, "text": d.get("body", "")})
            bib = reader.doc("book", str(bid), ("body_store",)) or {}
            pdf_files, pdf_cover = [], None
            if row.get("pdf_links"):
                try:
                    links_data = json.loads(row["pdf_links"])
                    pdf_cover = links_data.get("cover")
                    arow2 = (shamela.db.execute("SELECT death_number FROM author WHERE author_id = ?",
                                                (row.get("main_author"),)).fetchone()
                             if row.get("main_author") else None)
                    src_dir = os.path.join(shamela.home, "pdf",
                                           *pdf_author_folder(b["author_name"], arow2[0] if arow2 else None),
                                           row.get("book_name") or "")
                    for f in links_data.get("files") or []:
                        base = os.path.basename(str(f).split("|")[0])
                        src_pdf = os.path.join(src_dir, base)
                        if base and os.path.isfile(src_pdf):
                            os.makedirs(os.path.join(dest_dir, "books_pdf", str(bid)), exist_ok=True)
                            shutil.copy2(src_pdf, os.path.join(dest_dir, "books_pdf", str(bid), base))
                            pdf_files.append(base)
                except Exception as e:
                    log(f"تنبيه: تعذر نسخ PDF «{row.get('book_name')}»: {e}")
            pdf_file = pdf_files[0] if pdf_files else None
            entries.append({"book_id": bid, "name": row.get("book_name"), "category": row.get("book_category"),
                            "printed": row.get("printed"),
                            "author_name": b["author_name"] or "",
                            "death": arow2[0] if row.get("pdf_links") and arow2 else None, "author_bio": "",
                            "bibliography": bib.get("body_store", ""), "pages": pages, "titles": titles,
                            "pdf_file": pdf_file, "pdf_cover": pdf_cover, "pdf_files": pdf_files})
            log(f"نسخ احتياطي: {row.get('book_name')} ({len(pages)} صفحة، {len(titles)} عنواناً)")
    finally:
        reader.close()
    shutil.copy2(shamela.master_path, os.path.join(dest_dir, "master.db"))
    with open(os.path.join(dest_dir, "backup.json"), "w", encoding="utf-8") as fh:
        json.dump({"created": datetime.datetime.now().isoformat(timespec="seconds"), "books": entries},
                  fh, ensure_ascii=False)
    log(f"اكتمل النسخ الاحتياطي: {len(entries)} كتاب في {dest_dir}")
    return len(entries)


def restore_custom_books(shamela, backup_dir):
    """يعيد تسجيل كتب النسخة الاحتياطية في الشاملة الحالية بنفس أرقامها وأقسامها.
    كتاب موجود أصلاً يتخطى، فالاستعادة آمنة للتكرار."""
    log = shamela.log
    with open(os.path.join(backup_dir, "backup.json"), encoding="utf-8") as fh:
        data = json.load(fh)
    cats = {c[0] for c in shamela.categories()}
    shamela.backup_master()
    ok = skip = fail = 0
    for e in data.get("books", []):
        bid = e["book_id"]
        if shamela.db.execute("SELECT 1 FROM book WHERE book_id = ?", (bid,)).fetchone():
            log(f"موجود أصلاً، تخطي: {e['name']}")
            skip += 1
            continue
        if e["category"] not in cats:
            log(f"فشل «{e['name']}»: قسمه ({e['category']}) غير موجود في الشاملة الحالية")
            fail += 1
            continue
        book = BookData()
        book.name = e["name"]
        book.author_name = e["author_name"] or ""
        book.author_bio = e.get("author_bio") or ""
        book.death = e.get("death") if e.get("death") not in (None, 99999) else None
        book.bibliography = e.get("bibliography") or ""
        book.printed = e.get("printed") or 2
        book.pages = e["pages"]
        book.titles = e["titles"]
        bp = shamela.book_path(bid)
        if os.path.exists(bp):
            os.remove(bp)  # ملف يتيم بلا سجل في الفهرس؛ ستعيد الإضافة كتابته من النسخة
        try:
            shamela.add_book(book, e["category"], None, bid, backup=False)
            names = e.get("pdf_files") or ([e["pdf_file"]] if e.get("pdf_file") else [])
            if names:
                paths = []
                for nm in names:
                    p1 = os.path.join(backup_dir, "books_pdf", str(bid), nm)
                    p2 = os.path.join(backup_dir, "books_pdf", nm)
                    if os.path.isfile(p1):
                        paths.append(p1)
                    elif os.path.isfile(p2):
                        paths.append(p2)
                if paths:
                    link_book_pdfs(shamela, bid, paths, e.get("pdf_cover") or 1, log=log)
            ok += 1
        except Exception as ex:
            log(f"فشل «{e['name']}»: {ex}")
            fail += 1
    log(f"الاستعادة: أعيد {ok} كتاب، تخطي {skip} (موجود أصلاً)، فشل {fail}")
    shamela.close()
    return ok, skip, fail


def read_bok_main(path):
    """بيانات كتاب bok الخفيفة (الاسم والمؤلف والوفاة) من جدول Main فقط، لفحص سريع."""
    try:
        from access_parser import AccessParser
    except ImportError:
        raise RuntimeError("مكتبة access-parser غير مثبتة")
    import logging
    logging.getLogger("access_parser").setLevel(logging.CRITICAL)
    db = AccessParser(path)
    tables = [t for t in db.catalog if not t.startswith("MSys")]
    if "Main" not in tables:
        raise RuntimeError("لا جدول Main في ملف bok")
    data = db.parse_table("Main")
    cols = list(data.keys())
    if not cols or not len(data[cols[0]]):
        return {"name": "", "author": "", "death": None}
    row = {c: fix_bok_text(data[c][0]) for c in cols}
    return {"name": (row.get("Bk") or "").strip(), "author": (row.get("Auth") or "").strip(),
            "death": to_int(row.get("HigriD")) or to_int(row.get("AD"))}


def is_mutamad(name):
    """الكتاب المعتمد: في اسمه علامة «(معتمد» بين قوسين، لا كلمة «المعتمد» في عنوانه."""
    return bool(re.search(r"\(\s*معتمد", name or ""))


def _close_db(db):
    if db is not None and hasattr(db, "close"):
        try:
            db.close()
        except Exception:
            pass


_ODBC_LIB = None
_ODBC_ENV = None
_ODBC_ENV_LOCK = threading.Lock()


def _get_odbc_env():
    global _ODBC_ENV
    if _ODBC_ENV is not None and _ODBC_ENV.value:
        return _ODBC_ENV
    with _ODBC_ENV_LOCK:
        if _ODBC_ENV is not None and _ODBC_ENV.value:
            return _ODBC_ENV
        from ctypes import c_void_p, byref
        odbc = _get_odbc()
        henv = c_void_p()
        if odbc.SQLAllocHandle(1, None, byref(henv)) not in (0, 1):
            raise RuntimeError("ODBC SQLAllocHandle ENV failed")
        if odbc.SQLSetEnvAttr(henv, 200, c_void_p(3), 0) not in (0, 1):
            odbc.SQLFreeHandle(1, henv)
            raise RuntimeError("ODBC SQLSetEnvAttr failed")
        _ODBC_ENV = henv
        def _free_env():
            global _ODBC_ENV
            if _ODBC_ENV is not None and _ODBC_ENV.value:
                try:
                    odbc.SQLFreeHandle(1, _ODBC_ENV)
                except Exception:
                    pass
                _ODBC_ENV = None
        atexit.register(_free_env)
        return _ODBC_ENV


def _get_odbc():
    global _ODBC_LIB
    if _ODBC_LIB is not None:
        return _ODBC_LIB
    import ctypes
    from ctypes import c_short, c_long, c_ushort, c_void_p, c_wchar_p, POINTER
    odbc = ctypes.windll.odbc32
    odbc.SQLAllocHandle.argtypes = [c_short, c_void_p, POINTER(c_void_p)]
    odbc.SQLAllocHandle.restype = c_short
    odbc.SQLSetEnvAttr.argtypes = [c_void_p, c_long, c_void_p, c_long]
    odbc.SQLSetEnvAttr.restype = c_short
    odbc.SQLDriverConnectW.argtypes = [c_void_p, c_void_p, c_wchar_p, c_short, c_wchar_p, c_short, POINTER(c_short), c_ushort]
    odbc.SQLDriverConnectW.restype = c_short
    odbc.SQLTablesW.argtypes = [c_void_p, c_wchar_p, c_short, c_wchar_p, c_short, c_wchar_p, c_short, c_wchar_p, c_short]
    odbc.SQLTablesW.restype = c_short
    odbc.SQLExecDirectW.argtypes = [c_void_p, c_wchar_p, c_long]
    odbc.SQLExecDirectW.restype = c_short
    odbc.SQLNumResultCols.argtypes = [c_void_p, POINTER(c_short)]
    odbc.SQLNumResultCols.restype = c_short
    odbc.SQLDescribeColW.argtypes = [c_void_p, c_ushort, c_wchar_p, c_short, POINTER(c_short), POINTER(c_short), POINTER(c_long), POINTER(c_short), POINTER(c_short)]
    odbc.SQLDescribeColW.restype = c_short
    odbc.SQLFetch.argtypes = [c_void_p]
    odbc.SQLFetch.restype = c_short
    odbc.SQLGetData.argtypes = [c_void_p, c_ushort, c_short, c_void_p, c_long, POINTER(c_long)]
    odbc.SQLGetData.restype = c_short
    odbc.SQLFreeHandle.argtypes = [c_short, c_void_p]
    odbc.SQLFreeHandle.restype = c_short
    odbc.SQLDisconnect.argtypes = [c_void_p]
    odbc.SQLDisconnect.restype = c_short
    _ODBC_LIB = odbc
    return odbc


class OdbcMdb:
    """قارئ ملفات Access (.mdb) سريع جداً عبر محرك ويندوز الأصلي odbc32 (للقراءة فقط)."""

    _SQL_HANDLE_ENV, _SQL_HANDLE_DBC, _SQL_HANDLE_STMT = 1, 2, 3
    _SQL_ATTR_ODBC_VERSION, _SQL_OV_ODBC3 = 200, 3
    _SQL_NTS, _SQL_NO_DATA = -3, 100
    _SQL_C_WCHAR, _SQL_C_LONG, _SQL_C_DOUBLE = -8, 4, 8
    _INT_TYPES = {-6, -5, 4, 5}
    _FLT_TYPES = {6, 7, 8}

    def __init__(self, path):
        from ctypes import c_short, c_void_p, create_unicode_buffer, byref
        self.path = path
        self._odbc = _get_odbc()
        self._henv = _get_odbc_env()
        self._hdbc = c_void_p()
        if self._odbc.SQLAllocHandle(self._SQL_HANDLE_DBC, self._henv, byref(self._hdbc)) not in (0, 1):
            self.close()
            raise RuntimeError("ODBC SQLAllocHandle DBC failed")
        connected = False
        out_buf = create_unicode_buffer(1024)
        out_len = c_short()
        for drv in ("Microsoft Access Driver (*.mdb)", "Microsoft Access Driver (*.mdb, *.accdb)"):
            cs = f"Driver={{{drv}}};DBQ={path};ReadOnly=1;"
            rc = self._odbc.SQLDriverConnectW(self._hdbc, None, cs, self._SQL_NTS, out_buf, 1024, byref(out_len), 0)
            if rc in (0, 1):
                connected = True
                break
        if not connected:
            self.close()
            raise RuntimeError("ODBC SQLDriverConnectW failed")
        self.catalog = self._load_catalog()

    def _load_catalog(self):
        from ctypes import c_long, c_void_p, create_unicode_buffer, byref
        hstmt = c_void_p()
        if self._odbc.SQLAllocHandle(self._SQL_HANDLE_STMT, self._hdbc, byref(hstmt)) not in (0, 1):
            raise RuntimeError("ODBC STMT alloc failed")
        names = []
        try:
            rc = self._odbc.SQLTablesW(hstmt, None, 0, None, 0, None, 0, "TABLE", self._SQL_NTS)
            if rc not in (0, 1):
                raise RuntimeError(f"ODBC SQLTablesW failed: {rc}")
            buf = create_unicode_buffer(512)
            ind = c_long()
            while True:
                rc = self._odbc.SQLFetch(hstmt)
                if rc == self._SQL_NO_DATA:
                    break
                if rc not in (0, 1):
                    break
                rc2 = self._odbc.SQLGetData(hstmt, 3, self._SQL_C_WCHAR, buf, 512 * 2, byref(ind))
                if rc2 in (0, 1) and ind.value != -1 and buf.value:
                    if not buf.value.startswith("MSys"):
                        names.append(buf.value)
        finally:
            self._odbc.SQLFreeHandle(self._SQL_HANDLE_STMT, hstmt)
        return names

    def rows(self, name):
        import ctypes
        from ctypes import c_short, c_long, c_double, c_void_p, create_unicode_buffer, byref
        hstmt = c_void_p()
        if self._odbc.SQLAllocHandle(self._SQL_HANDLE_STMT, self._hdbc, byref(hstmt)) not in (0, 1):
            raise RuntimeError("ODBC STMT alloc failed")
        try:
            safe_name = name.replace("]", "]]")
            rc = self._odbc.SQLExecDirectW(hstmt, f"SELECT * FROM [{safe_name}]", self._SQL_NTS)
            if rc not in (0, 1):
                raise RuntimeError(f"ODBC SQLExecDirectW failed for {name}: {rc}")
            ncols = c_short()
            if self._odbc.SQLNumResultCols(hstmt, byref(ncols)) not in (0, 1):
                raise RuntimeError("ODBC SQLNumResultCols failed")
            n = ncols.value
            cols = []
            col_types = []
            name_buf = create_unicode_buffer(256)
            name_len, dtype, dec, nullable = c_short(), c_short(), c_short(), c_short()
            col_size = c_long()
            for idx in range(1, n + 1):
                self._odbc.SQLDescribeColW(hstmt, idx, name_buf, 256, byref(name_len), byref(dtype),
                                           byref(col_size), byref(dec), byref(nullable))
                cols.append(name_buf.value)
                col_types.append(dtype.value)
            wbuf = create_unicode_buffer(65536)
            wbuf_bytes = 65536 * 2
            lval, dval, ind = c_long(), c_double(), c_long()
            out = []
            odbc_fetch = self._odbc.SQLFetch
            odbc_getdata = self._odbc.SQLGetData
            while True:
                rc = odbc_fetch(hstmt)
                if rc == self._SQL_NO_DATA:
                    break
                if rc not in (0, 1):
                    raise RuntimeError(f"ODBC SQLFetch failed: {rc}")
                row = {}
                for i in range(n):
                    dt = col_types[i]
                    col_idx = i + 1
                    if dt in self._INT_TYPES:
                        odbc_getdata(hstmt, col_idx, self._SQL_C_LONG, byref(lval), 4, byref(ind))
                        row[cols[i]] = None if ind.value == -1 else lval.value
                    elif dt in self._FLT_TYPES:
                        odbc_getdata(hstmt, col_idx, self._SQL_C_DOUBLE, byref(dval), 8, byref(ind))
                        row[cols[i]] = None if ind.value == -1 else dval.value
                    else:
                        rc2 = odbc_getdata(hstmt, col_idx, self._SQL_C_WCHAR, wbuf, wbuf_bytes, byref(ind))
                        if ind.value == -1 or rc2 not in (0, 1):
                            row[cols[i]] = None
                        elif rc2 == 0:
                            row[cols[i]] = wbuf.value
                        else:
                            chunks = [wbuf.value]
                            while rc2 == 1:
                                rc2 = odbc_getdata(hstmt, col_idx, self._SQL_C_WCHAR, wbuf, wbuf_bytes, byref(ind))
                                if ind.value == -1 or rc2 not in (0, 1):
                                    break
                                chunks.append(wbuf.value)
                            row[cols[i]] = "".join(chunks)
                out.append(row)
            return out
        finally:
            self._odbc.SQLFreeHandle(self._SQL_HANDLE_STMT, hstmt)

    def close(self):
        if self._hdbc and self._hdbc.value:
            try:
                self._odbc.SQLDisconnect(self._hdbc)
            except Exception:
                pass
            try:
                self._odbc.SQLFreeHandle(self._SQL_HANDLE_DBC, self._hdbc)
            except Exception:
                pass
            self._hdbc = None

    def __del__(self):
        self.close()


def _old_access(path):
    if os.name == "nt":
        try:
            return OdbcMdb(path)
        except Exception:
            pass
    from access_parser import AccessParser
    import logging
    logging.getLogger("access_parser").setLevel(logging.CRITICAL)
    return AccessParser(path)


# ---------------------------------------------------------------------------
# قراءة بديلة بمحرك Jet المدمج في ويندوز (32-بت عبر PowerShell) لملفات لا تقرؤها access_parser
# ---------------------------------------------------------------------------
JET_PS = r'''param([string]$mdb, [string]$out, [string]$tables = "", [switch]$list)
$ErrorActionPreference = "Stop"
$con = New-Object System.Data.OleDb.OleDbConnection("Provider=Microsoft.Jet.OLEDB.4.0;Data Source=$mdb;Mode=Read;")
$con.Open()
try {
  $names = @()
  $schema = $con.GetSchema("Tables")
  foreach ($r in $schema.Rows) { if ($r.TABLE_TYPE -eq "TABLE") { $names += [string]$r.TABLE_NAME } }
  if ($list) {
    [System.IO.File]::WriteAllText($out, ($names | ConvertTo-Json -Compress), (New-Object System.Text.UTF8Encoding($false)))
    return
  }
  $want = @()
  foreach ($t in $tables.Split(",")) { if ($names -contains $t) { $want += $t } }
  $result = [ordered]@{}
  foreach ($t in $want) {
    $cmd = $con.CreateCommand(); $cmd.CommandText = "SELECT * FROM [" + $t + "]"
    $rd = $cmd.ExecuteReader(); $rows = New-Object System.Collections.ArrayList
    while ($rd.Read()) {
      $o = [ordered]@{}
      for ($i = 0; $i -lt $rd.FieldCount; $i++) {
        $v = $rd.GetValue($i)
        if ($v -is [System.DBNull] -or $v -is [byte[]]) { $v = $null } elseif ($v -is [datetime]) { $v = $v.ToString("s") }
        $o[$rd.GetName($i)] = $v
      }
      [void]$rows.Add($o)
    }
    $rd.Close(); $result[$t] = $rows
  }
  [System.IO.File]::WriteAllText($out, ($result | ConvertTo-Json -Depth 4 -Compress), (New-Object System.Text.UTF8Encoding($false)))
} finally { $con.Close() }
'''


class JetDB:
    """قاعدة Access تُقرأ بمحرك Jet في ويندوز (للقراءة فقط)، بواجهة تكفي load_old_content."""

    def __init__(self, path):
        self.path = path
        self._rows = {}
        self.catalog = self._run(list_only=True)

    def _run(self, list_only=False, tables=()):
        import tempfile
        ps = os.path.join(os.environ.get("SystemRoot", r"C:\Windows"), "SysWOW64", "WindowsPowerShell", "v1.0", "powershell.exe")
        if not os.path.isfile(ps):
            raise RuntimeError("لا يوجد PowerShell 32-بت (ويندوز فقط)")
        with tempfile.TemporaryDirectory() as td:
            script, out = os.path.join(td, "jet.ps1"), os.path.join(td, "out.json")
            with open(script, "w", encoding="utf-8-sig") as fh:
                fh.write(JET_PS)
            cmd = [ps, "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", script, "-mdb", self.path, "-out", out]
            cmd += ["-list"] if list_only else ["-tables", ",".join(tables)]
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=900,
                               creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
            if r.returncode != 0 or not os.path.isfile(out):
                raise RuntimeError(f"تعذرت القراءة بمحرك Jet: {(r.stderr or r.stdout or '').strip()[:300]}")
            with open(out, encoding="utf-8-sig") as fh:
                data = json.load(fh)
        if list_only:
            return [data] if isinstance(data, str) else list(data or [])
        return data

    def rows(self, name):
        if name not in self._rows:
            data = self._run(tables=[name]).get(name) or []
            self._rows[name] = [data] if isinstance(data, dict) else list(data)
        return self._rows[name]


def load_old_content_any(db, tables, bk_id, source, log=print):
    """يقرأ كتاباً من القديمة بـ access_parser، فإن فشل أو لم يجد جدوله أعاد القراءة بمحرك Jet.
    يعيد (الكتاب، القارئ المستعمل)."""
    try:
        return load_old_content(db, tables, bk_id, log=log), "access_parser"
    except Exception as e:
        first = e
    if sys.platform != "win32":
        raise first
    log(f"تعذرت القراءة المعتادة ({first})؛ إعادة القراءة بمحرك Jet في ويندوز ...")
    jdb = JetDB(source)
    return load_old_content(jdb, jdb.catalog, bk_id, log=log), "jet"


def _table_rows(db, name):
    if isinstance(db, (JetDB, OdbcMdb)):  # نص ODBC/Jet سليم الترميز: لا يحتاج fix_bok_text
        return db.rows(name) if isinstance(db, OdbcMdb) else [dict(r) for r in db.rows(name)]
    data = db.parse_table(name)
    cols = list(data.keys())
    count = len(data[cols[0]]) if cols else 0
    return [{c: fix_bok_text(data[c][i]) for c in cols} for i in range(count)]


def _part_key(part):
    s = str(part or "").strip()
    return (0, int(s)) if s.isdigit() else (1, s)


def _resolve_old_root(old_root):
    """يعيد مجلد الشاملة القديمة الذي يحتوي Files\\main.mdb (يبحث بمستوى فرعي واحد إن لزم)."""
    if not old_root:
        return ""
    if os.path.isfile(os.path.join(old_root, "Files", "main.mdb")):
        return old_root
    try:
        for entry in sorted(os.listdir(old_root)):
            sub = os.path.join(old_root, entry)
            if os.path.isdir(sub) and os.path.isfile(os.path.join(sub, "Files", "main.mdb")):
                return sub
    except OSError:
        pass
    return old_root


def list_old_categories(old_root):
    """قراءة سريعة جداً (<0.5 ث) لأسماء أقسام الشاملة القديمة من جدول 0cat فقط دون مسح جدول الكتب."""
    resolved = _resolve_old_root(old_root)
    main_path = os.path.join(resolved, "Files", "main.mdb")
    if not os.path.isfile(main_path):
        raise RuntimeError(f"لم يُعثر على Files\\main.mdb داخل:\n{old_root}")
    main_db = _old_access(main_path)
    cat_order, cat_names = [], {}
    try:
        for r in _table_rows(main_db, "0cat"):
            cid = r.get("id")
            if cid is None:
                continue
            name = (r.get("name") or "").strip()
            if not name:
                continue
            cat_order.append((to_int(r.get("catord")) or 0, cid))
            cat_names[cid] = name
    finally:
        _close_db(main_db)
    cat_order.sort()
    return [(cid, cat_names[cid]) for _ord, cid in cat_order]


def build_old_plan(old_root, mutamad_only=False, log=print, include_no_pdf=False):
    """خطة الاستيراد من كتالوج الشاملة القديمة نفسه: بيانات الكتب من
    Files/main.mdb (جدول 0bok) والمؤلفين من Files/special.mdb (جدول Auth)،
    وروابط PDF الدقيقة من جدول 0pdf — بلا تخمين بالأسماء."""
    old_root = _resolve_old_root(old_root)
    pdf_root = load_settings().get("old_pdf_root")
    main_db = _old_access(os.path.join(old_root, "Files", "main.mdb"))
    old_cats = {}
    catalog = {}
    try:
        try:
            for r in _table_rows(main_db, "0cat"):
                if r.get("id") is not None:
                    old_cats[r.get("id")] = (r.get("name") or "").strip()
        except Exception:
            pass
        for r in _table_rows(main_db, "0bok"):
            catalog[r.get("bkid")] = r
    finally:
        _close_db(main_db)
    spec_db = _old_access(os.path.join(old_root, "Files", "special.mdb"))
    authors = {}
    links = {}
    try:
        for r in _table_rows(spec_db, "Auth"):
            authors[r.get("authid")] = r
        for r in _table_rows(spec_db, "0pdf"):
            links.setdefault(r.get("BkId"), []).append((r.get("Part"), r.get("PdfPath")))
    finally:
        _close_db(spec_db)
    log(f"كتالوج القديمة: {len(catalog)} كتاب، منها {len(links)} مربوط بمصوَّر")
    items = []
    if include_no_pdf:  # والكتب التي ليس لها مصوَّر في القديمة: تستورد نصاً فقط
        for bkid in catalog:
            links.setdefault(bkid, [])
    for bkid, parts in links.items():
        row = catalog.get(bkid)
        if not row:
            continue
        name = (row.get("bk") or "").strip()
        if not name:
            continue
        if mutamad_only and not is_mutamad(name):
            continue
        # الاسم الكامل والوفاة من بطاقة الكتاب نفسها (سطر «المؤلف:»)؛ جدول Auth
        # في special أسماء مختصرة مرمزة لا تصلح أسماء مؤلفين.
        betaka = normalize_newlines(row.get("betaka") or "").strip()
        author = (row.get("auth") or "").strip()
        death = None
        mm = re.search(r"المؤلف:\s*([^\r\n]+)", betaka)
        author_warn = None
        if mm:
            seg = mm.group(1).strip()
            dm = re.search(r"\(المتوفى:\s*(\d+)", seg)
            if dm:
                death = to_int(dm.group(1))
                seg = seg[:dm.start()].strip()
            seg, d2, author_warn = clean_old_author(seg)
            death = death or d2
            if seg:
                author = seg
        if not author:
            au = authors.get(row.get("authno")) or {}
            if au.get("auth"):
                author = re.sub(r"\s+\d+$", "", au["auth"].strip())
        author, d3, w3 = clean_old_author(author)
        death = death or d3
        author_warn = author_warn or w3
        au_row = authors.get(row.get("authno")) or {}
        short_author = re.sub(r"\s+\d+$", "", (au_row.get("auth") or "").strip())
        auth_death = to_int(au_row.get("AD"))
        if not death and auth_death and auth_death != 99999:
            death = auth_death  # البطاقة بلا وفاة وجدول مؤلفي القديمة فيه وفاته
        paths, pdf_parts = [], []
        for _part, p in sorted(parts, key=lambda x: _part_key(x[0])):
            full = _resolve_old_pdf_path(p, old_root, pdf_root)
            paths.append(full)
            pdf_parts.append((str(_part).strip() if _part is not None else "", full))
        items.append({
            "bkid": bkid, "name": sanitize_fs_name(name), "author": author, "death": death,
            "bibliography": betaka, "author_warn": author_warn,
            "short_author": short_author, "auth_death": auth_death,
            "old_cat_id": row.get("cat"), "old_cat_name": old_cats.get(row.get("cat"), ""),
            "archive": to_int(row.get("Archive")) or 0, "pdf_paths": paths, "pdf_parts": pdf_parts,
        })
    items.sort(key=lambda it: it["bkid"])
    return items


def load_old_content(db, tables, bk_id, log=print):
    """يبني كتاباً من جداول محتوى مثبتة: b<id>/t<id> داخل ملفات الأرشيف،
    أو book/title في ملفات Books المفردة (bk_id=None)."""
    if bk_id:
        pages_table = f"b{bk_id}"
        titles_table = f"t{bk_id}"
    else:
        pages_table, titles_table = "book", "title"
    if pages_table not in tables:
        raise RuntimeError(f"لا جدول نصوص {pages_table}")
    book = BookData()
    rows = sorted(({str(k).lower(): v for k, v in r.items()} for r in _table_rows(db, pages_table)), key=lambda r: r.get("id") or 0)
    page_index = {}
    for row in rows:
        body, foot = split_foot(row.get("nass") or "")
        part = row.get("part")
        part = str(part).strip() if part not in (None, "") else None
        idx = book.add_page(body, foot, part, to_int(row.get("page")), to_int(row.get("hno")))
        page_index[row.get("id")] = idx
    if titles_table in tables:
        trows = [{str(k).lower(): v for k, v in r.items()} for r in _table_rows(db, titles_table)]
        trows.sort(key=lambda r: (r.get("id") or 0, r.get("sub") or 0))
        sorted_ids = sorted(k for k in page_index if k is not None)
        for row in trows:
            t = re.sub(r"\s+", " ", normalize_newlines(row.get("tit") or "")).strip()
            if not t:
                continue
            pid = row.get("id")
            if pid not in page_index:
                later = [p for p in sorted_ids if p >= (pid or 0)]
                if not later:
                    continue
                pid = later[0]
            book.titles.append({"page": page_index[pid], "level": row.get("lvl") or 1, "text": t})
        wrap_titles_in_text(book)
    log(f"عدد الصفحات: {len(book.pages)}، عدد العناوين: {len(book.titles)}")
    return book




def _author_key(name):
    return re.sub(r"\s+", " ", strip_tashkeel(name or "")).strip()


def match_official_author(shamela, names, death):
    """يطابق مؤلف كتاب من القديمة بمؤلف رسمي في الشاملة (رقمه دون CUSTOM_ID_START).
    names: أسماء المؤلف المتاحة (اسم البطاقة أولاً لأنه مؤلف الكتاب نفسه، ثم المختصر
    من جدول Auth)، ويُجرَّب مع كل اسم فيه فاصلة مقلوبُه.
    القاعدة: اسم مطابق (بلا تشكيل) ووفاة مطابقة ← هو. أو اسم مطابق لمؤلف رسمي واحد
    والقديمة لا تعرف وفاته (معاصر) ← هو. ولا مطابقة بالوفاة وحدها أبداً (تخطئ كثيراً).
    يعيد (author_id، وصف المطابقة) أو (None، None)."""
    idx = getattr(shamela, "_official_author_idx", None)
    if idx is None:
        idx = {}
        for aid, aname, d in shamela.db.execute(
                "SELECT author_id, author_name, death_number FROM author WHERE author_id < ?", (CUSTOM_ID_START,)):
            idx.setdefault(_author_key(aname), []).append((aid, d))
        shamela._official_author_idx = idx
    death = to_int(death) or 99999
    variants = []
    for name in names:
        variants.append(name)
        if "،" in name:  # «الذهبي، شمس الدين» في القديمة = «شمس الدين الذهبي» في الشاملة
            head, _, tail = name.partition("،")
            variants.append(f"{tail.strip()} {head.strip()}")
    for name in variants:
        cands = idx.get(_author_key(name)) or []
        same = [c for c in cands if (to_int(c[1]) or 99999) == death]
        if len(same) == 1:
            return same[0][0], f"«{name}» ({death})"
        if len(cands) == 1 and death == 99999:
            return cands[0][0], f"«{name}» (معاصر في القديمة، {cands[0][1]} في الشاملة)"
    return None, None


def _collect_fp_segment(get_text_fn, indices, min_page_chars=30, limit=250):
    parts = []
    total = 0
    for idx in indices:
        norm = _norm_key(get_text_fn(idx) or "")
        if len(norm) < min_page_chars:
            continue
        parts.append(norm)
        total += len(norm)
        if total >= limit:
            break
    return "".join(parts)[:limit]


def _compute_content_fp(n, get_text_fn):
    """بصمة نصية ثلاثية (بداية + وسط + نهاية) لتمييز نفس الطبعة بدقة وإن اختلف الاسم،
    دون الخلط مع الطبعات الأخرى المختلفة."""
    if n <= 0:
        return None
    s1 = _collect_fp_segment(get_text_fn, range(0, min(n, 10)), 30, 250)
    if len(s1) < 120:
        return None
    mid = n // 2
    s2 = _collect_fp_segment(get_text_fn, range(mid, min(n, mid + 4)), 15, 250)
    end_start = max(0, n - 2)
    s3 = _collect_fp_segment(get_text_fn, range(end_start, max(-1, end_start - 4), -1), 15, 250)
    return hashlib.sha1(f"{s1}|{s2}|{s3}".encode("utf-8")).hexdigest()[:16]


def _content_fingerprint_from_book(book):
    pages = book.pages or []
    return _compute_content_fp(len(pages), lambda i: (pages[i].get("body") or ""))


class ContentFingerprintIndex:
    """فهرس كسول للبصمات النصية للكتب المثبّتة في الشاملة 4:
    يفلتر أولاً بعدد الصفحات (±5 صفحات) ثم يحسب البصمة من Lucene عند الحاجة فقط مع ذاكرة مؤقتة دائمة."""

    def __init__(self, shamela, log=print, cancel_event=None, cache_path=None):
        self.shamela = shamela
        self.log = log
        self.cache_path = cache_path or os.path.join(LOGS_DIR, "content_fp_cache.json")
        self.cache = {}
        self._dirty = False
        self.by_count = {}
        self.fp_to_name = {}

        if os.path.isfile(self.cache_path):
            try:
                with open(self.cache_path, "r", encoding="utf-8") as fh:
                    raw = json.load(fh)
                if isinstance(raw, dict):
                    self.cache = raw
            except Exception:
                self.cache = {}

        rows = shamela.db.execute(
            "SELECT book_id, book_name FROM book WHERE COALESCE(major_ondisk, 0) > 0"
        ).fetchall()
        for bid, bname in rows:
            if cancel_event and cancel_event.is_set():
                raise OperationCancelled("تم إيقاف فحص البصمات بناءً على طلبك.")
            ibid = int(bid)
            sub = f"{ibid % 1000:03d}"
            db_path = os.path.join(shamela.home, "database", "book", sub, f"{ibid}.db")
            if not os.path.isfile(db_path):
                continue
            try:
                st = os.stat(db_path)
                sig = [int(st.st_size), int(st.st_mtime)]
            except OSError:
                continue
            key = str(ibid)
            entry = self.cache.get(key)
            if (isinstance(entry, list) and len(entry) >= 4
                    and entry[0] == sig[0] and entry[1] == sig[1]):
                page_count = int(entry[2] or 0)
                fp = entry[3]
            else:
                try:
                    con = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
                    try:
                        page_count = int(con.execute("SELECT COUNT(*) FROM page").fetchone()[0] or 0)
                    finally:
                        con.close()
                except Exception:
                    continue
                fp = None
                self.cache[key] = [sig[0], sig[1], page_count, fp]
                self._dirty = True
            if page_count > 0:
                self.by_count.setdefault(page_count, []).append((ibid, bname, db_path))
            if fp:
                self.fp_to_name.setdefault(fp, bname)

        self.log(f"تفعيل كشف التكرار النصي (بعدد الصفحات + بصمة المحتوى): {len(rows)} كتاباً مثبّتاً جاهزاً للمقارنة.")

    def find_duplicate(self, book):
        fp = _content_fingerprint_from_book(book)
        if not fp:
            return None, None
        if fp in self.fp_to_name:
            return fp, self.fp_to_name[fp]
        n = len(book.pages or [])
        if n <= 0:
            return fp, None
        L = None
        for cnt in range(max(1, n - 5), n + 6):
            for bid, bname, db_path in self.by_count.get(cnt, ()):
                entry = self.cache.get(str(bid))
                if isinstance(entry, list) and len(entry) >= 4 and entry[3] is not None:
                    continue
                try:
                    con = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
                    try:
                        page_ids = [r[0] for r in con.execute("SELECT id FROM page ORDER BY id").fetchall()]
                    finally:
                        con.close()
                except Exception:
                    continue
                if not page_ids:
                    if isinstance(entry, list) and len(entry) >= 4:
                        entry[3] = ""
                        self._dirty = True
                    continue
                if L is None:
                    L = self.shamela.lucene()
                text_cache = {}

                def _get_text(i, _bid=bid, _pids=page_ids, _L=L, _tc=text_cache):
                    if i not in _tc:
                        doc = _L.read_doc("page", f"{_bid}-{_pids[i]}", ["body"])
                        _tc[i] = (doc.get("body") if doc else "") or ""
                    return _tc[i]

                cand_fp = _compute_content_fp(len(page_ids), _get_text)
                if isinstance(entry, list) and len(entry) >= 4:
                    entry[3] = cand_fp if cand_fp else ""
                    self._dirty = True
                if cand_fp:
                    self.fp_to_name.setdefault(cand_fp, bname)
                    if cand_fp == fp:
                        return fp, bname
        return fp, None

    def register_added(self, fp, name):
        if fp:
            self.fp_to_name[fp] = name

    def save_cache(self):
        if not self._dirty:
            return
        try:
            os.makedirs(os.path.dirname(self.cache_path), exist_ok=True)
            tmp = self.cache_path + ".tmp"
            with open(tmp, "w", encoding="utf-8") as fh:
                json.dump(self.cache, fh, ensure_ascii=False)
            os.replace(tmp, self.cache_path)
            self._dirty = False
        except OSError:
            pass


def mega_import(shamela, old_root, category_id, limit=None, link_mode="auto",
                mutamad_only=False, log=print, only=None, include_no_pdf=False, overrides=None,
                use_old_categories=True, only_cats=None, skip_pdf=False, progress=None,
                cancel_event=None, skip_content_dup=False, name_prefix=""):
    """الاستيراد الجماعي من الشاملة القديمة بكتالوجها وروابطها المسجلة:
    كل كتاب مربوط في القديمة يضاف بنصه من ملفه أو أرشيفه، ويربط بنفس ملفات
    PDF التي تربطه القديمة بها. الموجود في الجديدة يتخطى، فهو آمن للتكرار
    بعد أي تحديث. نسخة احتياطية واحدة في البداية فقط."""
    shamela.check_closed()
    old_root = _resolve_old_root(old_root)
    if progress:
        progress(0, 100, "قراءة فهرس الشاملة القديمة...")
    if skip_pdf:
        include_no_pdf = True
    plan = build_old_plan(old_root, mutamad_only=mutamad_only, log=log, include_no_pdf=include_no_pdf)
    if only_cats:
        only_cats_set = set(only_cats)
        plan = [it for it in plan if it.get("old_cat_id") in only_cats_set]
        log(f"مقصور على {len(only_cats_set)} قسم من القديمة — المطابق: {len(plan)} كتاب")
    if only:
        only = {int(x) for x in only}
        plan = [it for it in plan if it["bkid"] in only]
        log(f"مقصور على كتب القديمة: {sorted(only)} — وُجد منها {len(plan)}")
    pfx_mark = (name_prefix or "").strip()
    full_prefix = f"{pfx_mark} " if pfx_mark else ""
    existing = set()
    for (r_name,) in shamela.db.execute("SELECT book_name FROM book WHERE COALESCE(major_ondisk, 0) > 0"):
        existing.add(_norm_key(r_name))
        if full_prefix and (r_name or "").startswith(full_prefix):
            existing.add(_norm_key((r_name or "")[len(full_prefix):]))
    if full_prefix:
        log(f"تفعيل وسم الأسماء المضافة ببادئة: «{full_prefix}»")
    added_now = {}  # مفتاح الاسم ← رقم القديمة لما أضيف في هذا التشغيل (لكشف التصادم داخل الدفعة)
    shamela.backup_master()
    stats = {"total": len(plan), "added": 0, "dup": 0, "content_dup": 0, "missing": 0, "failed": 0, "no_pdf": 0, "cancelled": False}
    fp_index = ContentFingerprintIndex(shamela, log=log, cancel_event=cancel_event) if skip_content_dup else None
    log(f"الاستيراد الجماعي من كتالوج القديمة: {len(plan)} كتاب" + (" (نص فقط بدون مصوَّرات)" if skip_pdf else ""))
    plan.sort(key=lambda it: (it["archive"], it["bkid"]))
    existing_init = set(existing)
    LUCENE_COMMIT_BATCH = 500
    pending_lucene = 0
    last_prog = 0.0

    # خط إنتاج متوازٍ (Pipeline): خيط خلفية يقرأ الكتاب التالي من ملفات .mdb أثناء فهرسة جافا للكتاب الحالي
    prefetch_q = queue.Queue(maxsize=2)
    stop_prefetch = threading.Event()

    def _prefetch_worker():
        cur_source, cur_db, cur_tables = None, None, None
        try:
            for i, it in enumerate(plan, 1):
                if stop_prefetch.is_set() or (cancel_event and cancel_event.is_set()):
                    break
                key = _norm_key(it["name"])
                if key in existing_init:
                    prefetch_q.put(("dup", i, it))
                    continue
                if skip_pdf:
                    pairs, present = [], []
                else:
                    pairs = [(pt, p) for pt, p in it.get("pdf_parts") or [(None, p) for p in it["pdf_paths"]]
                             if os.path.isfile(p)]
                    present = [p for _pt, p in pairs]
                    if not present and not include_no_pdf:
                        prefetch_q.put(("missing", i, it))
                        continue
                msgs = []
                try:
                    override = (overrides or {}).get(it["bkid"])
                    if override:
                        source = override
                    elif it["archive"]:
                        source = os.path.join(old_root, "Books", "Archive", f"{it['archive']}.mdb")
                        bk_id = it["bkid"]
                    else:
                        source = os.path.join(old_root, "Books", str(it["bkid"] % 10), f"{it['bkid']}.mdb")
                        bk_id = None
                    if source != cur_source:
                        _close_db(cur_db)
                        cur_db = None
                        try:
                            cur_db = _old_access(source)
                            cur_tables = [t for t in cur_db.catalog if not t.startswith("MSys")]
                        except Exception as e:
                            msgs.append(f"تعذر فتح {source} بالقراءة المعتادة ({e})؛ يُقرأ بمحرك Jet")
                            cur_db = JetDB(source)
                            cur_tables = cur_db.catalog
                        cur_source = source
                    if override:
                        bk_id = it["bkid"] if f"b{it['bkid']}" in cur_tables else None
                    book, reader_used = load_old_content_any(cur_db, cur_tables, bk_id, source, log=msgs.append)
                    prefetch_q.put(("book", i, it, pairs, present, book, reader_used, msgs, None))
                except Exception as e:
                    prefetch_q.put(("error", i, it, None, None, None, None, msgs, e))
        finally:
            _close_db(cur_db)
            while not stop_prefetch.is_set():
                try:
                    prefetch_q.put(None, timeout=0.2)
                    break
                except queue.Full:
                    continue

    prefetch_thread = threading.Thread(target=_prefetch_worker, name="shamela-prefetch", daemon=True)
    prefetch_thread.start()

    try:
        shamela.db.execute("PRAGMA synchronous = NORMAL")
        shamela.db.execute("PRAGMA temp_store = MEMORY")
        shamela.lucene().set_fast_roots(True)
        while True:
            if cancel_event and cancel_event.is_set():
                stats["cancelled"] = True
                log("تم إيقاف الاستيراد بناءً على طلبك — جاري حفظ ما أُضيف بأمان...")
                break
            if limit and stats["added"] >= limit:
                log(f"بلغ الحد الأقصى ({limit})")
                break
            item = prefetch_q.get()
            if item is None:
                break
            kind = item[0]
            if kind == "dup":
                _, i, it = item
                stats["dup"] += 1
                now_p = time.monotonic()
                if progress and (now_p - last_prog >= 0.25 or i == len(plan)):
                    last_prog = now_p
                    progress(i, len(plan), f"تخطي الموجود: {it['name']}")
                continue
            if kind == "missing":
                _, i, it = item
                stats["missing"] += 1
                log(f"تخطي «{it['name']}»: ملفات PDF المسجلة غير موجودة على القرص")
                continue
            _, i, it, pairs, present, book, reader_used, msgs, err = item
            for m in msgs:
                log(m)
            if kind == "error":
                stats["failed"] += 1
                log(f"فشل «{it.get('name')}»: {err}")
                continue
            try:
                key = _norm_key(it["name"])
                if key in added_now and added_now[key] != it["bkid"]:
                    new_name = sanitize_fs_name(f"{it['name']} (ق{it['bkid']})")
                    log(f"تصادم اسم داخل الدفعة: «{it['name']}» أضيف قبلُ من كتاب القديمة {added_now[key]}؛ "
                        f"يضاف هذا باسم «{new_name}»")
                    it["name"], key = new_name, _norm_key(new_name)
                if key in existing:
                    stats["dup"] += 1
                    now_p = time.monotonic()
                    if progress and (now_p - last_prog >= 0.25 or i == len(plan)):
                        last_prog = now_p
                        progress(i, len(plan), f"تخطي الموجود: {it['name']}")
                    continue
                book_fp = None
                if fp_index is not None:
                    book_fp, dup_name = fp_index.find_duplicate(book)
                    if dup_name is not None:
                        stats["dup"] += 1
                        stats["content_dup"] += 1
                        log(f"تخطي مكرر نصياً «{it['name']}» (نفس نص الكتاب الموجود: «{dup_name}»)")
                        now_p = time.monotonic()
                        if progress and (now_p - last_prog >= 0.25 or i == len(plan)):
                            last_prog = now_p
                            progress(i, len(plan), f"تخطي مكرر نصياً: {it['name']}")
                        continue
                if progress:
                    last_prog = time.monotonic()
                    progress(i, len(plan), it["name"])
                if it.get("author_warn"):
                    log(f"تنبيه «{it['name']}»: {it['author_warn']}")
                if not skip_pdf and len(pairs) < len(it["pdf_paths"]) and pairs:
                    log(f"تنبيه «{it['name']}»: {len(it['pdf_paths']) - len(pairs)} من ملفات PDF المسجلة مفقودة")
                log(f"[{i}/{len(plan)}] {it['name']} — " + (f"{len(present)} PDF" if present else "بلا مصوَّر"))
                final_name = (full_prefix + it["name"]) if (full_prefix and not it["name"].startswith(full_prefix)) else it["name"]
                book.name = final_name
                book.author_name = it["author"]
                book.death = it["death"]
                book.bibliography = it["bibliography"]
                book.printed = 1
                file_parts = [pt for pt, _p in pairs]
                if len(pairs) > 1:
                    text_parts = {str(p["part"]).strip() for p in book.pages if p["part"] not in (None, "")}
                    pdf_set = {pt for pt in file_parts if pt not in COVER_PARTS}
                    if text_parts and pdf_set and text_parts != pdf_set:
                        log(f"تنبيه «{it['name']}»: أجزاء النص {sorted(text_parts, key=_part_key)} "
                            f"لا تطابق أجزاء PDF {sorted(pdf_set, key=_part_key)} — راجع المصوَّر")
                names = [n for n in (it.get("author"), it.get("short_author")) if n]
                official_id, how = match_official_author(shamela, names, it.get("death") or it.get("auth_death"))
                if official_id:
                    log(f"المؤلف: مطابق للمؤلف الرسمي {official_id} {how}")
                elif len(book.author_name or "") > 80 and it.get("short_author"):
                    # اسم البطاقة الطويل جداً يطيل مسار مجلد المصوَّر فوق حد ويندوز (260) فلا يُعرض
                    log(f"المؤلف: اسم البطاقة طويل ({len(book.author_name)} حرفاً)؛ استعمل الاسم المختصر «{it['short_author']}»")
                    book.author_name = it["short_author"]
                target_cat = (ensure_old_category(shamela, it.get("old_cat_name"), category_id, log=log)
                              if use_old_categories else category_id)
                bid = shamela.add_book(book, target_cat, official_id, None, backup=False,
                                       allow_duplicate=True, commit_lucene=False, check_closed=False, is_new=True)
                pending_lucene += 1
                if present:
                    link_book_pdfs(shamela, bid, present, 1, log=log, link_mode=link_mode, backup=False,
                                   parts=file_parts if len(pairs) > 1 and all(pt is not None for pt in file_parts) else None,
                                   check_closed=False)
                    complete_part_links(shamela, bid, log)
                else:
                    stats["no_pdf"] += 1
                    if it["pdf_paths"]:
                        log(f"تنبيه «{it['name']}»: أضيف نصاً فقط لأن ملفات PDF المسجلة له مفقودة")
                existing.add(key)
                if final_name != it["name"]:
                    existing.add(_norm_key(final_name))
                added_now[key] = it["bkid"]
                if fp_index is not None and book_fp:
                    fp_index.register_added(book_fp, final_name)
                record_source(shamela.home, bid, {"old_bkid": it["bkid"], "archive": it["archive"],
                                                  "old_root": os.path.normcase(os.path.abspath(old_root)),
                                                  "override": (overrides or {}).get(it["bkid"]),
                                                  "reader": reader_used,
                                                  "bibliography": it["bibliography"],
                                                  "pdf_parts": [[pt, p] for pt, p in pairs]})
                stats["added"] += 1
                if pending_lucene >= LUCENE_COMMIT_BATCH and shamela._lucene is not None:
                    log(f"حفظ دفعة الفهارس ({stats['added']} كتاباً أضيفت حتى الآن) ...")
                    shamela._lucene.commit_all()
                    pending_lucene = 0
            except Exception as e:
                stats["failed"] += 1
                log(f"فشل «{it.get('name')}»: {e}")
    finally:
        if fp_index is not None:
            fp_index.save_cache()
        stop_prefetch.set()
        for _ in range(3):
            try:
                prefetch_q.get_nowait()
            except queue.Empty:
                break
        if shamela._lucene is not None:
            try:
                shamela._lucene.set_fast_roots(False)
            except Exception:
                pass
        try:
            shamela.db.execute("PRAGMA synchronous = FULL")
        except Exception:
            pass
    if pending_lucene > 0 and shamela._lucene is not None:
        log("حفظ دفعة الفهارس الأخيرة ...")
        shamela._lucene.commit_all()
    if stats["added"]:
        try:
            snapshot_custom_books(shamela, log=log)
        except Exception as e:
            log(f"تنبيه: تعذر حفظ لقطة الكتب المضافة: {e} — شغّل أمر backup يدوياً")
    shamela.close()
    log(f"انتهى الاستيراد الجماعي: أضيف وربط {stats['added']}، موجود {stats['dup']}، "
        f"ملفات PDF مفقودة {stats['missing']}، فشل {stats['failed']} (من {stats['total']})"
        + (f"؛ منها {stats['no_pdf']} أضيف نصاً بلا مصوَّر" if include_no_pdf else ""))
    return stats


# ---------------------------------------------------------------------------
# الواجهة الرسومية
# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
# اتجاه العربية في الواجهة: علامة RLM أول كل سطر عربي تجعل اتجاه السطر من اليمين، فلا تختلط
# الأرقام والكلمات الإنجليزية والمسارات بالعربية؛ والمحاذاة يميناً. لا تُمس نصوص الكتب المحررة.
# ---------------------------------------------------------------------------
RLM = "\u200f"
LRE = "\u202a"
RLE = "\u202b"
PDF_BIDI = "\u202c"
_AR_RE = re.compile(r"[\u0600-\u06FF]")
_LTR_RUN_RE = re.compile(r"[A-Za-z](?:[A-Za-z0-9_.:\\/\\-]*[A-Za-z0-9_])?")


def rtl_text(s):
    if not isinstance(s, str) or not _AR_RE.search(s):
        return s
    out = []
    for ln in s.split("\n"):
        if not ln:
            out.append(ln)
        elif ln.startswith(RLE) and ln.endswith(PDF_BIDI):
            out.append(ln)
        else:
            clean = ln.lstrip(RLM)
            clean = _LTR_RUN_RE.sub(lambda m: f"{LRE}{m.group(0)}{PDF_BIDI}", clean)
            out.append(f"{RLE}{clean}{PDF_BIDI}")
    return "\n".join(out)


def _install_rtl():
    import tkinter as tk
    from tkinter import ttk, messagebox
    if getattr(tk, "_shamela_rtl", False):
        return
    tk._shamela_rtl = True
    for cls, justify in ((ttk.Label, True), (tk.Label, True), (ttk.Button, False), (ttk.Checkbutton, False),
                         (ttk.Radiobutton, False), (ttk.LabelFrame, False)):
        orig = cls.__init__

        def init(self, master=None, *a, _o=orig, _j=justify, _c=cls, **kw):
            t = kw.get("text")
            if isinstance(t, str) and _AR_RE.search(t):
                kw["text"] = rtl_text(t)
                if _j:
                    kw.setdefault("justify", "right")
            if _c is ttk.LabelFrame:
                kw.setdefault("labelanchor", "ne")
            _o(self, master, *a, **kw)
        cls.__init__ = init
    orig_cb = ttk.Combobox.__init__

    def cb_init(self, master=None, *a, _o=orig_cb, **kw):
        kw.setdefault("justify", "right")
        _o(self, master, *a, **kw)
    ttk.Combobox.__init__ = cb_init
    orig_lb = tk.Listbox.insert

    def lb_insert(self, index, *elements, _o=orig_lb):
        return _o(self, index, *[rtl_text(e) for e in elements])
    tk.Listbox.insert = lb_insert
    orig_lbi = tk.Listbox.__init__

    def lb_init(self, master=None, *a, _o=orig_lbi, **kw):
        kw.setdefault("justify", "right")
        _o(self, master, *a, **kw)
    tk.Listbox.__init__ = lb_init
    for name in ("showinfo", "showwarning", "showerror", "askyesno", "askokcancel", "askyesnocancel"):
        f = getattr(messagebox, name)

        def wrap(title=None, message=None, *a, _f=f, **kw):
            return _f(title, rtl_text(message), *a, **kw)
        setattr(messagebox, name, wrap)


def make_log_widget(widget):
    """سجل للقراءة فقط: محرّك Tk لا يدعم اتجاه العربية كاملاً، فإذا وُضع فيه مؤشر الكتابة أو حُدّد جزء
    من السطر أعاد رسم أجزائه منفصلة فتتحرك الكلمات. فيُمنع النقر والتحديد داخله، ويُنسخ السجل كله
    بالزر الأيمن («نسخ السجل كله»)."""
    widget.configure(state="disabled", cursor="arrow", takefocus=0, exportselection=False)
    widget.tag_configure("rtl", justify="right")
    for ev in ("<Button-1>", "<B1-Motion>", "<Double-Button-1>", "<Triple-Button-1>", "<Shift-Button-1>",
               "<Control-a>", "<Control-A>"):
        widget.bind(ev, lambda _e: "break")

    def copy_all():
        widget.clipboard_clear()
        txt = widget.get("1.0", "end")
        for ch in (RLM, LRE, RLE, PDF_BIDI):
            txt = txt.replace(ch, "")
        widget.clipboard_append(txt)
    import tkinter as tk
    menu = tk.Menu(widget, tearoff=0)
    menu.add_command(label="نسخ السجل كله", command=copy_all)
    widget.bind("<Button-3>", lambda e: (menu.tk_popup(e.x_root, e.y_root), "break")[1])
    widget._shamela_log = True


def log_insert(widget, msg):
    """إضافة سطر إلى سجل الواجهة باتجاه ومحاذاة صحيحين (السجل للقراءة فقط)."""
    if not getattr(widget, "_shamela_log", False):
        make_log_widget(widget)
    widget.configure(state="normal")
    widget.insert("end", rtl_text(str(msg)) + "\n", "rtl")
    widget.configure(state="disabled")



# ---------------------------------------------------------------------------
# الوضع غير المتصل: التحكم في إنترنت نسخة الشاملة عبر جدار حماية ويندوز
# (قسم اختياري بيد المستخدم وحده، يعمل على نسخة الشاملة التي اختارها فقط)
# ---------------------------------------------------------------------------

def _shamela_exe_paths(home):
    """ملفات shamela.exe داخل مجلد الشاملة المختار فقط:
    الجذر، ومجلدا app/win/64 وapp/win/32 تحت مجلد إصدار واحد."""
    paths = []
    for pat in (os.path.join(home, "shamela.exe"),
                os.path.join(home, "app", "win", "64", "*", "shamela.exe"),
                os.path.join(home, "app", "win", "32", "*", "shamela.exe")):
        paths.extend(sorted(glob.glob(pat)))
    seen, out = set(), []
    for p in paths:
        key = os.path.normcase(os.path.abspath(p))
        if key not in seen:
            seen.add(key)
            out.append(os.path.abspath(p))
    return out


def _firewall_rules(home):
    """[(اسم القاعدة، مسار shamela.exe)] بأسماء فريدة لكل مجلد شاملة مختار:
    ShamelaTool_Block_<أول 8 من sha256 المسار المطبع>_<رقم>."""
    digest = hashlib.sha256(
        os.path.normcase(os.path.abspath(home)).encode("utf-8")).hexdigest()[:8]
    return [(f"ShamelaTool_Block_{digest}_{i}", p)
            for i, p in enumerate(_shamela_exe_paths(home), 1)]


def _firewall_blocked(home):
    """حالة حظر الإنترنت عن هذه النسخة بلا صلاحيات مسؤول (netsh show rule):
    True مغلق كله، False مفتوح كله، None جزئي أو تعذر الفحص أو لا shamela.exe.
    الحكم برمز الخروج ووجود اسم القاعدة في المخرجات، لا بنص موضعي اللغة."""
    rules = _firewall_rules(home)
    if not rules:
        return None
    states = []
    for name, _path in rules:
        try:
            r = subprocess.run(
                ["netsh", "advfirewall", "firewall", "show", "rule", f"name={name}"],
                capture_output=True, text=True, errors="replace", timeout=30,
                creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        except (OSError, subprocess.SubprocessError):
            return None
        states.append(r.returncode == 0 and name in (r.stdout or ""))
    if all(states):
        return True
    if not any(states):
        return False
    return None


def _run_elevated_cmd(lines):
    """يكتب أوامر netsh في ملف .cmd مؤقت فريد الاسم في %TEMP% ويشغله بصلاحيات
    مسؤول (نافذة UAC) عبر ShellExecuteExW وينتظر انتهاءه، ثم يحذف ملف .cmd
    المؤقت الذي أنشأه هو فقط. True إن نُفذ، False إن ألغى المستخدم UAC أو تعذر."""
    if os.name != "nt":
        return False
    fd, path = tempfile.mkstemp(prefix="shamela_fw_", suffix=".cmd")
    try:
        body = "\r\n".join(lines) + "\r\n"
        # cmd.exe يقرأ ملفات .cmd بصفحة OEM لا ANSI فتتلف المسارات العربية بترميز
        # mbcs؛ المعتمد دائماً chcp 65001 مع UTF-8
        data = ("@echo off\r\nchcp 65001 >nul\r\n" + body).encode("utf-8")
        with os.fdopen(fd, "wb") as fh:
            fh.write(data)
        import ctypes
        from ctypes import wintypes

        class SHELLEXECUTEINFOW(ctypes.Structure):
            _fields_ = [("cbSize", wintypes.DWORD), ("fMask", ctypes.c_ulong),
                        ("hwnd", wintypes.HWND), ("lpVerb", wintypes.LPCWSTR),
                        ("lpFile", wintypes.LPCWSTR), ("lpParameters", wintypes.LPCWSTR),
                        ("lpDirectory", wintypes.LPCWSTR), ("nShow", ctypes.c_int),
                        ("hInstApp", wintypes.HINSTANCE), ("lpIDList", ctypes.c_void_p),
                        ("lpClass", wintypes.LPCWSTR), ("hkeyClass", wintypes.HKEY),
                        ("dwHotKey", wintypes.DWORD), ("hIcon", wintypes.HANDLE),
                        ("hProcess", wintypes.HANDLE)]

        shell32 = ctypes.windll.shell32
        kernel32 = ctypes.windll.kernel32
        # تحديد صريح للأنواع حتى لا يُقصّ مقبض العملية hProcess على بايثون 64-بت
        shell32.ShellExecuteExW.argtypes = [ctypes.POINTER(SHELLEXECUTEINFOW)]
        shell32.ShellExecuteExW.restype = wintypes.BOOL
        kernel32.WaitForSingleObject.argtypes = [wintypes.HANDLE, wintypes.DWORD]
        kernel32.WaitForSingleObject.restype = wintypes.DWORD
        kernel32.CloseHandle.argtypes = [wintypes.HANDLE]
        kernel32.CloseHandle.restype = wintypes.BOOL
        sei = SHELLEXECUTEINFOW()
        sei.cbSize = ctypes.sizeof(sei)
        sei.fMask = 0x00000040  # SEE_MASK_NOCLOSEPROCESS
        sei.lpVerb = "runas"
        sei.lpFile = path
        sei.nShow = 0  # SW_HIDE
        if not shell32.ShellExecuteExW(ctypes.byref(sei)):
            return False
        if sei.hProcess:
            kernel32.WaitForSingleObject(sei.hProcess, 60000)
            kernel32.CloseHandle(sei.hProcess)
        return True
    finally:
        try:
            os.remove(path)  # الملف المؤقت الذي أنشأته الأداة نفسها فقط
        except OSError:
            pass


def paths_dialog(parent=None, startup_note="", on_save=None):
    """نافذة «المسارات»: الشاملة القديمة، ومصوَّراتها، والشاملة 4، والنسخة الآمنة، والنسخة المرآة. تُحفظ لهذا الجهاز."""
    import tkinter as tk
    from tkinter import ttk, filedialog, messagebox
    _install_rtl()
    own = parent is None
    win = tk.Tk() if own else tk.Toplevel(parent)
    win.title("خادم الشاملة — إعدادات المسارات")
    win.geometry("720x390")
    s = load_settings()
    if not s.get("old_pdf_root") and s.get("old_root"):
        s["old_pdf_root"] = os.path.join(s["old_root"], "pdf_Alukah")
    fields = [
        ("old_root", "مجلد الشاملة القديمة (فيه Books و Files):", os.path.join("Files", "main.mdb")),
        ("old_pdf_root", "مجلد مصوَّرات الشاملة القديمة (pdf_Alukah):", None),
        ("shamela_home", "مجلد الشاملة 4 (فيه database):", os.path.join("database", "master.db")),
        ("safe_copy_dir", "مكان النسخة الآمنة:", None),
        ("vault_dir", "مجلد حفظ كتبك المضافة (للاستعادة الفورية):", None),
    ]
    defaults = {
        "shamela_home": HOME,
        "safe_copy_dir": safe_copy_dir(HOME),
        "vault_dir": vault_dir_path(HOME),
    }
    vars_ = {}
    frm = ttk.Frame(win, padding=10)
    frm.pack(fill="both", expand=True)
    frm.columnconfigure(0, weight=1)
    if startup_note:
        ttk.Label(frm, text=startup_note, foreground="#a00", justify="right").grid(row=0, column=0, columnspan=3, sticky="e", pady=4)
    for i, (key, label, _check) in enumerate(fields, 1):
        v = tk.StringVar(value=s.get(key) or defaults.get(key, ""))
        vars_[key] = v
        ttk.Label(frm, text=label).grid(row=i * 2 - 1, column=0, columnspan=2, sticky="e", pady=(6, 0))
        ttk.Entry(frm, textvariable=v, justify="left").grid(row=i * 2, column=0, sticky="ew")

        def browse(v=v, label=label, key=key):
            d = filedialog.askdirectory(title=label, initialdir=v.get() or None, parent=win)
            if d:
                d = os.path.normpath(d)
                v.set(d)
                if key == "old_root" and not os.path.isdir(vars_["old_pdf_root"].get()):
                    vars_["old_pdf_root"].set(os.path.join(d, "pdf_Alukah"))
        ttk.Button(frm, text="استعراض...", command=browse).grid(row=i * 2, column=1, padx=4)

    def save():
        problems = []
        for key, label, check in fields:
            val = vars_[key].get().strip()
            if key in ("safe_copy_dir", "vault_dir"):
                continue
            if not val:
                continue
            if check and not os.path.isfile(os.path.join(val, check)):
                problems.append(f"{label} لا يوجد فيه {check}")
            elif not check and not os.path.isdir(val):
                problems.append(f"{label} غير موجود")
        if problems and not messagebox.askyesno("تنبيه", "\n".join(problems) + "\n\nحفظ رغم ذلك؟", parent=win):
            return
        cur = load_settings()
        for key, _l, _c in fields:
            cur[key] = os.path.normpath(vars_[key].get().strip()) if vars_[key].get().strip() else ""
        if not cur.get("safe_copy_dir"):
            cur["safe_copy_dir"] = DEFAULT_SAFE_DIR
        if not cur.get("vault_dir"):
            cur["vault_dir"] = DEFAULT_VAULT_DIR
        cur.setdefault("recorded_old_root", cur.get("old_root"))
        cur.setdefault("recorded_old_pdf_root", cur.get("old_pdf_root"))
        save_settings(cur)
        if cur.get("shamela_home"):
            globals()["HOME"] = cur["shamela_home"]  # يعمل فوراً دون إعادة فتح الأداة
        old_d = _drive_letter(cur.get("old_pdf_root") or cur.get("old_root"))
        new_d = _drive_letter(cur.get("shamela_home"))
        drv_note = ""
        if old_d and new_d and old_d != new_d:
            drv_note = (
                f"\n\nتنبيه: الشاملة القديمة على القرص ({old_d}) والشاملة الجديدة على القرص ({new_d}).\n"
                "يُفضَّل وضعهما على نفس القرص لتوفير المساحة وتسريع ربط المصوَّرات دون نسخ حقيقي."
            )
        messagebox.showinfo("المسارات", "حُفظت المسارات لهذا الجهاز." + drv_note, parent=win)
        win.destroy()
        if on_save:
            on_save()

    ttk.Button(frm, text="حفظ", command=save).grid(row=len(fields) * 2 + 1, column=0, columnspan=2, pady=10)
    if own:
        win.mainloop()
    else:
        win.transient(parent)
        win.grab_set()


def _make_scrollable_frame_cls(tk, ttk):
    class ScrollableFrame(ttk.Frame):
        def __init__(self, master, padding=8, **kw):
            super().__init__(master, **kw)
            self.columnconfigure(0, weight=1)
            self.rowconfigure(0, weight=1)
            self.canvas = tk.Canvas(self, borderwidth=0, highlightthickness=0, background="#f8fbfd")
            self.vbar = ttk.Scrollbar(self, orient="vertical", command=self.canvas.yview)
            self.canvas.configure(yscrollcommand=self.vbar.set)
            self.canvas.grid(row=0, column=0, sticky="nsew")
            self.vbar.grid(row=0, column=1, sticky="ns")
            self.inner = ttk.Frame(self.canvas, padding=padding)
            self.inner.columnconfigure(0, weight=1)
            self._win_id = self.canvas.create_window((0, 0), window=self.inner, anchor="nw")
            self.inner.bind("<Configure>", self._on_inner_configure)
            self.canvas.bind("<Configure>", self._on_canvas_configure)
            self._bind_wheel(self.canvas)
            self._bind_wheel(self.inner)

        def _on_inner_configure(self, _e=None):
            self.canvas.configure(scrollregion=self.canvas.bbox("all"))

        def _on_canvas_configure(self, event):
            self.canvas.itemconfigure(self._win_id, width=event.width)

        def _on_mousewheel(self, event):
            if self.inner.winfo_reqheight() <= self.canvas.winfo_height():
                return
            delta = -1 if event.delta > 0 else 1
            self.canvas.yview_scroll(delta * 2, "units")

        def _bind_wheel(self, widget):
            widget.bind("<Enter>", lambda _e: self.canvas.bind_all("<MouseWheel>", self._on_mousewheel))
            widget.bind("<Leave>", lambda _e: self.canvas.unbind_all("<MouseWheel>"))

    return ScrollableFrame


_WHATSAPP_ICON_B64 = (
    "iVBORw0KGgoAAAANSUhEUgAAABQAAAAUCAYAAACNiR0NAAAB8UlEQVR42mNgIABkVwSKALEDFFsAsQADqQCoiQWIE4D4"
    "vNz6kP8K2yP+K+yI/K+wLeK/3NqQ30Dx3UDsQ6xhKiCDQAaonEn+r3o5DQMrn0r8L785/D9Q3Xog5sFnmIbsqqDnyscT"
    "sBqEjhX3x4AMvY7VUKAgh+zKwOvKJxLBimPu9fy/9f3p/7qnS4gxdD02AxsU90TDFa56d/g/CPz49+u/5fUSvIZCve+D"
    "Ggkrg16rXEiFKwK5EAYWvNmD10BQmIIiCtlAB/mt4RgKT3y5CTbw3Z/PBMMTGvsCMAMLFPfFYCiCeXvZ24MEDQQlKVA6"
    "hYef0uE4DEXFj+eCDXzw8yU4HEPvtv83vlaA3UBgMgP5FGZgieKBGKwK9326BDb045+vcHrqq60YEQVK/MgG+oBswGag"
    "/tVcuKHI4OvfHyiGgnIUKJvCDOSRWx38XfVSKs4wAnl/7btj8Ij68+/vf/dbdWA5UI4C5S70dDhb6UAsUTkEFJaBd1rR"
    "wy8B3UAHXN7GmwaB2RTkOlBaRjewBltM4zUMmE1BeR9UoGDLevtBCpQOxYLTFNj7OMIUlKNA2RSU90EFCjbDeID4NbQ4"
    "SgFiHVCYgiIKFAygJAVyPSjxg3IUKJuC0i6oQMFVbHFgk4Ra5ANKp1ADCqAlNwsDvQAAKL+pXVdeNEQAAAAASUVORK5CYII="
)

_CHK_ON_B64 = (
    "iVBORw0KGgoAAAANSUhEUgAAABAAAAAQCAYAAAAf8/9hAAAA+UlEQVR42mNgoAYQifTgAeLVQPwdiP8TwN+hanmQDVgt"
    "luT/Xyov8r9UfhR+DFQDUgvSg2zAd6I0IxkC0oNsAEFNqmVJ/288e/z/7ZdP//VrMsHeIdoAucLY/4duXv4PAr///vlv"
    "11ZCmgHLju//DwPlq+aCxbAasPLkwf/Hbl8DOxGmuXXTcrjmeYd2wsWxGvDj1y+wwtsvnoINSZrTB3YyCOy+cg7sFbwG"
    "pM6bANdw4dHd/19+fAezrzx5AA5EZG/hDIOCpTP+I4NXnz6geImgASBct24RWDPIBZ49NVgDFt0AjIQUPLn5v2NHGdEJ"
    "ieKkTFlmogQAAOWwotpl/TEKAAAAAElFTkSuQmCC"
)
_CHK_OFF_B64 = (
    "iVBORw0KGgoAAAANSUhEUgAAABAAAAAQCAYAAAAf8/9hAAAAWklEQVR42mNgoAaomb2FB4hXA/F3IP5PAH+HquVBNmD1"
    "9PWH/996/Or/vWdv8GKQGpBakB5kA76DJIgFILUgPcgGgE0nFoDUgvSMGjDsDKA4IVGclCnLTJQAAONJuBu6xESGAAAA"
    "AElFTkSuQmCC"
)

_THEME_CHROME = "#e8eff5"
_THEME_SURFACE = "#f8fbfd"
_THEME_TINT = "#e4eff6"
_THEME_BORDER = "#c2d5e3"
_THEME_ACCENT = "#134e6f"
_THEME_PRIMARY = "#1a6f5a"
_THEME_TEXT = "#1b2a38"
_THEME_MUTED = "#516475"


def _apply_soft_theme(root, tk, ttk):
    style = ttk.Style(root)
    try:
        style.theme_use("clam")
    except Exception:
        pass
    root.configure(background=_THEME_CHROME)
    base_font = ("Tahoma", 11)
    root.option_add("*Font", base_font)
    chk_on = tk.PhotoImage(data=_CHK_ON_B64)
    chk_off = tk.PhotoImage(data=_CHK_OFF_B64)
    root._chk_on = chk_on
    root._chk_off = chk_off
    try:
        style.element_create(
            "ShamelaCheck.indicator", "image", chk_off,
            ("selected", chk_on), ("alternate", chk_on),
            width=20, sticky="w",
        )
    except Exception:
        pass
    style.configure(
        ".",
        background=_THEME_SURFACE,
        foreground=_THEME_TEXT,
        font=base_font,
        troughcolor="#dde8f0",
        bordercolor=_THEME_BORDER,
        focuscolor=_THEME_ACCENT,
    )
    style.configure("Outer.TFrame", background=_THEME_CHROME)
    style.configure("TFrame", background=_THEME_SURFACE)
    style.configure("TLabel", background=_THEME_SURFACE, foreground=_THEME_TEXT, font=base_font)
    style.configure("Muted.TLabel", background=_THEME_SURFACE, foreground=_THEME_MUTED, font=("Tahoma", 10))
    style.configure("TRadiobutton", background=_THEME_SURFACE, foreground=_THEME_TEXT, font=base_font, padding=(4, 3))
    style.map("TRadiobutton", background=[("active", "#eaf3f9")])
    style.configure("TCheckbutton", background=_THEME_SURFACE, foreground=_THEME_TEXT, font=base_font, padding=(4, 2))
    style.map("TCheckbutton", background=[("active", "#eaf3f9")])
    try:
        style.layout("TCheckbutton", [
            ("Checkbutton.padding", {"sticky": "nswe", "children": [
                ("ShamelaCheck.indicator", {"side": "left", "sticky": ""}),
                ("Checkbutton.focus", {"side": "left", "sticky": "w", "children": [
                    ("Checkbutton.label", {"sticky": "nswe"}),
                ]}),
            ]}),
        ])
    except Exception:
        pass
    style.configure(
        "TLabelframe",
        background=_THEME_SURFACE,
        bordercolor=_THEME_BORDER,
        lightcolor=_THEME_SURFACE,
        darkcolor=_THEME_BORDER,
        relief="solid",
        borderwidth=1,
    )
    style.configure(
        "TLabelframe.Label",
        background=_THEME_TINT,
        foreground=_THEME_ACCENT,
        font=("Tahoma", 12, "bold"),
        padding=(10, 3),
    )
    style.configure("TNotebook", background=_THEME_CHROME, borderwidth=0, tabmargins=[4, 4, 4, 0])
    style.configure(
        "TNotebook.Tab",
        background="#dce7f0",
        foreground="#334e63",
        font=("Tahoma", 11, "bold"),
        padding=[14, 7],
        bordercolor=_THEME_BORDER,
    )
    style.map(
        "TNotebook.Tab",
        background=[("selected", _THEME_SURFACE), ("active", "#e7f0f7")],
        foreground=[("selected", _THEME_ACCENT), ("active", _THEME_ACCENT)],
        expand=[("selected", [1, 2, 1, 0])],
    )
    style.configure(
        "TButton",
        background="#ffffff",
        foreground="#1b3142",
        bordercolor="#b5cad9",
        lightcolor="#ffffff",
        darkcolor="#c7d8e4",
        font=("Tahoma", 10, "bold"),
        padding=(12, 5),
    )
    style.map(
        "TButton",
        background=[("active", "#e5f0f7"), ("pressed", "#d4e5f1"), ("disabled", "#eef3f6")],
        foreground=[("disabled", "#8fa0ae")],
    )
    style.configure(
        "Primary.TButton",
        background=_THEME_PRIMARY,
        foreground="#ffffff",
        bordercolor="#145948",
        lightcolor="#22866e",
        darkcolor="#0f4739",
        font=("Tahoma", 11, "bold"),
        padding=(16, 6),
    )
    style.map(
        "Primary.TButton",
        background=[("active", "#145948"), ("pressed", "#0f4739"), ("disabled", "#95bbb0")],
        foreground=[("disabled", "#e8f2ef")],
    )
    style.configure(
        "Danger.TButton",
        background="#fde8e8",
        foreground="#9b1c1c",
        bordercolor="#dc8e8e",
        lightcolor="#fff3f3",
        darkcolor="#cf7676",
        font=("Tahoma", 10, "bold"),
        padding=(12, 6),
    )
    style.map(
        "Danger.TButton",
        background=[("active", "#f8c6c6"), ("pressed", "#f0a4a4"), ("disabled", "#f5eaea")],
        foreground=[("active", "#7a1010"), ("pressed", "#5e0a0a"), ("disabled", "#b89090")],
        bordercolor=[("active", "#c81e1e"), ("pressed", "#9b1c1c")],
    )
    style.configure("TEntry", fieldbackground="#ffffff", foreground=_THEME_TEXT, bordercolor="#b5cad9", padding=4)
    style.configure("TCombobox", fieldbackground="#ffffff", foreground=_THEME_TEXT, bordercolor="#b5cad9", padding=4)
    style.configure("TPanedwindow", background=_THEME_CHROME)
    style.configure("Sash", background=_THEME_CHROME)
    style.configure(
        "Horizontal.TProgressbar",
        background=_THEME_PRIMARY,
        troughcolor="#dde8f0",
        bordercolor=_THEME_BORDER,
        lightcolor="#258a72",
        darkcolor="#145948",
    )
    style.configure(
        "TScrollbar",
        background="#5b8eb8",
        troughcolor="#e1ecf4",
        bordercolor="#46769e",
        lightcolor="#79a8ce",
        darkcolor="#3f6d94",
        arrowcolor="#134e6f",
        width=15,
    )
    style.map(
        "TScrollbar",
        background=[("active", "#3e74a1"), ("pressed", "#2a5980"), ("disabled", "#c8d8e4")],
        arrowcolor=[("active", "#ffffff")],
    )
    style.configure(
        "Treeview",
        background="#ffffff",
        fieldbackground="#ffffff",
        foreground=_THEME_TEXT,
        font=("Tahoma", 10),
        rowheight=26,
        bordercolor=_THEME_BORDER,
    )
    style.map(
        "Treeview",
        background=[("selected", _THEME_PRIMARY)],
        foreground=[("selected", "#ffffff")],
    )
    style.configure(
        "Treeview.Heading",
        background=_THEME_TINT,
        foreground=_THEME_ACCENT,
        font=("Tahoma", 10, "bold"),
        relief="flat",
        padding=(6, 5),
    )
    style.map("Treeview.Heading", background=[("active", "#d4e5f1")])


def _make_rtl_entry_cls(tk, ttk):
    """حقل نصي عربي أصيل (Win32 EDIT باتجاه WS_EX_RTLREADING | WS_EX_RIGHT على ويندوز)
    يمنع تداخل الحروف والأقواس عند الكتابة والتحديد كما يحدث في ttk.Entry.
    يعود تلقائياً إلى ttk.Entry إن لم يكن النظام ويندوز أو تعذّر إنشاء النافذة."""
    if os.name != "nt":
        return lambda master, textvariable=None, **_kw: ttk.Entry(master, textvariable=textvariable, justify="right")

    import ctypes
    from ctypes import wintypes

    user32 = ctypes.windll.user32
    gdi32 = ctypes.windll.gdi32

    user32.CreateWindowExW.argtypes = [
        wintypes.DWORD, wintypes.LPCWSTR, wintypes.LPCWSTR, wintypes.DWORD,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        wintypes.HWND, wintypes.HMENU, wintypes.HINSTANCE, wintypes.LPVOID,
    ]
    user32.CreateWindowExW.restype = wintypes.HWND
    user32.MoveWindow.argtypes = [wintypes.HWND, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, wintypes.BOOL]
    user32.MoveWindow.restype = wintypes.BOOL
    user32.GetWindowTextLengthW.argtypes = [wintypes.HWND]
    user32.GetWindowTextLengthW.restype = ctypes.c_int
    user32.GetWindowTextW.argtypes = [wintypes.HWND, wintypes.LPWSTR, ctypes.c_int]
    user32.GetWindowTextW.restype = ctypes.c_int
    user32.SetWindowTextW.argtypes = [wintypes.HWND, wintypes.LPCWSTR]
    user32.SetWindowTextW.restype = wintypes.BOOL
    user32.SendMessageW.argtypes = [wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM]
    user32.SendMessageW.restype = ctypes.c_long
    user32.SetFocus.argtypes = [wintypes.HWND]
    user32.SetFocus.restype = wintypes.HWND
    user32.GetFocus.argtypes = []
    user32.GetFocus.restype = wintypes.HWND
    user32.GetDC.argtypes = [wintypes.HWND]
    user32.GetDC.restype = wintypes.HDC
    user32.ReleaseDC.argtypes = [wintypes.HWND, wintypes.HDC]
    user32.ReleaseDC.restype = ctypes.c_int
    gdi32.GetDeviceCaps.argtypes = [wintypes.HDC, ctypes.c_int]
    gdi32.GetDeviceCaps.restype = ctypes.c_int
    gdi32.CreateFontW.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        wintypes.DWORD, wintypes.DWORD, wintypes.DWORD, wintypes.DWORD,
        wintypes.DWORD, wintypes.DWORD, wintypes.DWORD, wintypes.DWORD,
        wintypes.LPCWSTR,
    ]
    gdi32.CreateFontW.restype = wintypes.HFONT
    gdi32.DeleteObject.argtypes = [wintypes.HGDIOBJ]
    gdi32.DeleteObject.restype = wintypes.BOOL

    WS_CHILD = 0x40000000
    WS_VISIBLE = 0x10000000
    WS_TABSTOP = 0x00010000
    ES_AUTOHSCROLL = 0x0080
    ES_RIGHT = 0x0002
    WS_EX_RTLREADING = 0x00002000
    WS_EX_RIGHT = 0x00001000
    WM_SETFONT = 0x0030
    LOGPIXELSY = 90

    class RtlEntry(tk.Frame):
        def __init__(self, master, textvariable=None, font_size=11, height=30, **kw):
            kw.setdefault("bg", "#ffffff")
            kw.setdefault("highlightthickness", 1)
            kw.setdefault("highlightbackground", "#b5cad9")
            kw.setdefault("highlightcolor", _THEME_ACCENT)
            kw.setdefault("height", height)
            super().__init__(master, **kw)
            self.pack_propagate(False)
            self.grid_propagate(False)
            self._var = textvariable
            self._syncing = False
            self._destroyed = False
            self._poll_id = None
            self._hfont = None
            self._trace_id = None
            self._hwnd = 0
            try:
                self.update_idletasks()
                parent_hwnd = self.winfo_id()
                self._hwnd = user32.CreateWindowExW(
                    WS_EX_RTLREADING | WS_EX_RIGHT,
                    "EDIT", "",
                    WS_CHILD | WS_VISIBLE | WS_TABSTOP | ES_AUTOHSCROLL | ES_RIGHT,
                    4, 4, max(20, self.winfo_width() - 8), max(16, height - 8),
                    parent_hwnd, None, None, None,
                )
            except Exception:
                self._hwnd = 0
            if not self._hwnd:
                self._fallback = ttk.Entry(self, textvariable=textvariable, justify="right")
                self._fallback.pack(fill="both", expand=True)
                return
            self._fallback = None
            try:
                hdc = user32.GetDC(self._hwnd)
                dpi = gdi32.GetDeviceCaps(hdc, LOGPIXELSY) if hdc else 96
                if hdc:
                    user32.ReleaseDC(self._hwnd, hdc)
                lf_h = -int(round(font_size * (dpi or 96) / 72.0))
                self._hfont = gdi32.CreateFontW(
                    lf_h, 0, 0, 0, 400, 0, 0, 0, 1, 0, 0, 0, 0, "Tahoma"
                )
                if self._hfont:
                    user32.SendMessageW(self._hwnd, WM_SETFONT, self._hfont, 1)
            except Exception:
                pass
            if self._var is not None:
                init_val = self._var.get() or ""
                if init_val:
                    user32.SetWindowTextW(self._hwnd, init_val)
                self._trace_id = self._var.trace_add("write", self._on_var_write)
            self.bind("<Configure>", self._on_cfg)
            self.bind("<Destroy>", self._on_destroy)
            try:
                top = self.winfo_toplevel()
                hwnds = getattr(top, "_rtl_hwnds", None)
                if hwnds is None:
                    hwnds = set()
                    top._rtl_hwnds = hwnds

                    def _release_rtl_focus(event, _top=top, _hwnds=hwnds):
                        w = event.widget
                        if isinstance(w, RtlEntry):
                            return
                        try:
                            cur = user32.GetFocus()
                        except Exception:
                            return
                        if cur and int(cur) in _hwnds:
                            try:
                                user32.SetFocus(_top.winfo_id())
                            except Exception:
                                pass
                            if isinstance(w, (tk.Entry, ttk.Entry, ttk.Spinbox, ttk.Combobox, tk.Text)):
                                try:
                                    w.focus_set()
                                    w.after_idle(lambda _w=w: _w.winfo_exists() and _w.focus_set())
                                except Exception:
                                    pass

                    top.bind("<Button-1>", _release_rtl_focus, add="+")
                hwnds.add(int(self._hwnd))
            except Exception:
                pass
            self._poll()

        def _on_cfg(self, event):
            if self._hwnd and not self._destroyed:
                try:
                    user32.MoveWindow(self._hwnd, 4, 4, max(10, event.width - 8), max(14, event.height - 8), True)
                except Exception:
                    pass

        def get(self):
            if self._fallback is not None:
                return self._fallback.get()
            if not self._hwnd or self._destroyed:
                return self._var.get() if self._var is not None else ""
            n = user32.GetWindowTextLengthW(self._hwnd)
            if n <= 0:
                return ""
            buf = ctypes.create_unicode_buffer(n + 1)
            user32.GetWindowTextW(self._hwnd, buf, n + 1)
            return buf.value

        def set(self, value):
            s = "" if value is None else str(value)
            if self._fallback is not None:
                if self._var is not None:
                    self._var.set(s)
                else:
                    self._fallback.delete(0, "end")
                    self._fallback.insert(0, s)
                return
            if self._hwnd and not self._destroyed and self.get() != s:
                user32.SetWindowTextW(self._hwnd, s)
            if self._var is not None and self._var.get() != s:
                self._syncing = True
                try:
                    self._var.set(s)
                finally:
                    self._syncing = False

        def focus_edit(self):
            if self._fallback is not None:
                self._fallback.focus_set()
                return
            if self._hwnd and not self._destroyed:
                try:
                    user32.SetFocus(self._hwnd)
                except Exception:
                    pass

        def _on_var_write(self, *_a):
            if self._syncing or not self._hwnd or self._destroyed or self._var is None:
                return
            val = self._var.get() or ""
            if self.get() != val:
                user32.SetWindowTextW(self._hwnd, val)

        def _poll(self):
            if self._destroyed or not self._hwnd:
                return
            if self._var is not None:
                try:
                    cur = self.get()
                    if cur != (self._var.get() or ""):
                        self._syncing = True
                        try:
                            self._var.set(cur)
                        finally:
                            self._syncing = False
                except Exception:
                    pass
            try:
                self._poll_id = self.after(100, self._poll)
            except Exception:
                self._poll_id = None

        def _on_destroy(self, event):
            if event.widget is not self or self._destroyed:
                return
            self._destroyed = True
            if self._hwnd:
                try:
                    top = self.winfo_toplevel()
                    hwnds = getattr(top, "_rtl_hwnds", None)
                    if hwnds is not None:
                        hwnds.discard(int(self._hwnd))
                except Exception:
                    pass
            if self._poll_id is not None:
                try:
                    self.after_cancel(self._poll_id)
                except Exception:
                    pass
                self._poll_id = None
            if self._var is not None and self._trace_id is not None:
                try:
                    self._var.trace_remove("write", self._trace_id)
                except Exception:
                    pass
                self._trace_id = None
            if self._hfont:
                try:
                    gdi32.DeleteObject(self._hfont)
                except Exception:
                    pass
                self._hfont = None

    return RtlEntry


def _ask_arabic_string(parent, title, prompt, initialvalue="", RtlEntry=None):
    """مربّع حوار عربي بسيط لإدخال أو إعادة تسمية نص بحقل Win32 RTL سليم."""
    import tkinter as tk
    from tkinter import ttk
    dlg = tk.Toplevel(parent)
    dlg.title(title)
    dlg.geometry("540x155")
    dlg.resizable(True, False)
    dlg.transient(parent)
    dlg.grab_set()
    dlg.configure(background=_THEME_SURFACE)
    body = ttk.Frame(dlg, padding=12)
    body.pack(fill="both", expand=True)
    body.columnconfigure(0, weight=1)
    ttk.Label(body, text=prompt, anchor="e", justify="right").grid(row=0, column=0, sticky="ew", pady=(0, 8))
    v = tk.StringVar(value=initialvalue or "")
    entry = RtlEntry(body, textvariable=v) if RtlEntry is not None else ttk.Entry(body, textvariable=v, justify="right")
    entry.grid(row=1, column=0, sticky="ew", pady=(0, 10))
    result = [None]

    def _ok(_e=None):
        result[0] = entry.get() if hasattr(entry, "get") else v.get()
        dlg.destroy()

    def _cancel(_e=None):
        result[0] = None
        dlg.destroy()

    bar = ttk.Frame(body)
    bar.grid(row=2, column=0, sticky="ew")
    ttk.Button(bar, text="إلغاء", command=_cancel).pack(side="left")
    ttk.Button(bar, text="موافق", style="Primary.TButton", cursor="hand2", command=_ok).pack(side="right")
    dlg.bind("<Return>", _ok)
    dlg.bind("<Escape>", _cancel)
    dlg.protocol("WM_DELETE_WINDOW", _cancel)
    dlg.after(40, lambda: entry.focus_edit() if hasattr(entry, "focus_edit") else entry.focus_set())
    parent.wait_window(dlg)
    return result[0]


def run_gui():
    import tkinter as tk
    from tkinter import ttk, filedialog, messagebox, simpledialog
    _install_rtl()
    ScrollableFrame = _make_scrollable_frame_cls(tk, ttk)
    RtlEntry = _make_rtl_entry_cls(tk, ttk)

    has_settings = os.path.isfile(SETTINGS_PATH) or os.path.isfile(_LEGACY_SETTINGS_PATH)
    home_valid = bool(HOME and os.path.isfile(os.path.join(HOME, "database", "master.db")))
    if not has_settings or not home_valid:
        note = (
            "أول تشغيل للأداة: اختر مجلد الشاملة 4 (ومجلد الشاملة القديمة إن وجد) ثم احفظ."
            if not has_settings else
            "لم يُعثر على مجلد الشاملة 4 المحفوظ — اختره من جديد ثم احفظ."
        )
        paths_dialog(startup_note=note)
    try:
        shamela = Shamela()
    except Exception as e:
        paths_dialog(startup_note=f"لم تُعثر على الشاملة 4 ({e}).\nاختر مجلد الشاملة 4 على هذا الجهاز ثم احفظ.")
        try:
            shamela = Shamela()
        except Exception:
            return
    bad = []  # لا يُعاد فتح نافذة المسارات تلقائياً ما دام مجلد الشاملة 4 سليماً
    categories = shamela.categories()
    try:
        custom_books_count = shamela.db.execute(
            "SELECT COUNT(*) FROM book WHERE book_id >= ?", (CUSTOM_ID_START,)
        ).fetchone()[0]
    except Exception:
        custom_books_count = 0
    shamela.close()

    # تحميل كسول لقائمة المؤلفين (10,000+ مؤلف) — لا يؤخّر فتح النافذة
    authors = []
    author_labels = ["(مؤلف جديد بالاسم المكتوب أدناه)"]
    authors_state = {"loaded": False, "loading": False}

    root = tk.Tk()
    _apply_soft_theme(root, tk, ttk)

    def _bind_arabic_clipboard(r):
        ctx_menu = tk.Menu(r, tearoff=0)

        def _do_select_all(w):
            try:
                if isinstance(w, tk.Text):
                    w.tag_add("sel", "1.0", "end")
                    w.mark_set("insert", "end")
                else:
                    w.selection_range(0, "end")
                    w.icursor("end")
            except Exception:
                pass

        def _on_ctrl_key(event):
            ks = (event.keysym or "").lower()
            if ks in ("v", "c", "x", "a"):
                return None  # يعمل التخطيط الإنجليزي تلقائياً بدون تكرار
            w = event.widget
            if not isinstance(w, (tk.Entry, ttk.Entry, ttk.Combobox, ttk.Spinbox, tk.Text)):
                return None
            kc = getattr(event, "keycode", 0)
            if kc == 86:  # Ctrl+V
                w.event_generate("<<Paste>>")
                return "break"
            if kc == 67:  # Ctrl+C
                w.event_generate("<<Copy>>")
                return "break"
            if kc == 88:  # Ctrl+X
                w.event_generate("<<Cut>>")
                return "break"
            if kc == 65:  # Ctrl+A
                _do_select_all(w)
                return "break"
            return None

        def _show_ctx(event):
            w = event.widget
            try:
                w.focus_set()
            except Exception:
                pass
            ctx_menu.delete(0, "end")
            readonly = False
            try:
                readonly = str(w.cget("state")) == "readonly"
            except Exception:
                pass
            if not readonly:
                ctx_menu.add_command(label="لصق", command=lambda w=w: w.event_generate("<<Paste>>"))
                ctx_menu.add_command(label="قص", command=lambda w=w: w.event_generate("<<Cut>>"))
            ctx_menu.add_command(label="نسخ", command=lambda w=w: w.event_generate("<<Copy>>"))
            ctx_menu.add_separator()
            ctx_menu.add_command(label="تحديد الكل", command=lambda w=w: _do_select_all(w))
            try:
                ctx_menu.tk_popup(event.x_root, event.y_root)
            finally:
                try:
                    ctx_menu.grab_release()
                except Exception:
                    pass

        r.bind_all("<Control-KeyPress>", _on_ctrl_key, add="+")
        for cls in ("TEntry", "Entry", "TCombobox", "TSpinbox", "Text"):
            r.bind_class(cls, "<Button-3>", _show_ctx, add="+")

    _bind_arabic_clipboard(root)

    def _bind_auto_wrap(container, labels, reserve_fn, min_w=160, max_w=500):
        def _on_cfg(event):
            res = reserve_fn() if callable(reserve_fn) else reserve_fn
            w = min(max_w, max(min_w, event.width - res))
            for lbl in labels:
                try:
                    if int(lbl.cget("wraplength") or 0) != w:
                        lbl.configure(wraplength=w)
                except Exception:
                    pass
        container.bind("<Configure>", _on_cfg, add="+")
    root.title(f"خادم الشاملة — إدارة ونقل الكتب والمصوَّرات (الإصدار {APP_VERSION})")
    sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
    win_w = min(940, max(760, sw - 50))
    win_h = min(720, max(560, sh - 70))
    root.geometry(f"{win_w}x{win_h}")
    root.minsize(720, 520)
    font = ("Tahoma", 11)

    state = {"book": None, "busy": False, "task": "", "failed": False, "cancelled": False,
             "batch": [], "files": [], "batch_cats": [], "batch_pdfs": [], "batch_covers": [],
             "shamela_running": False, "mirror_exists": None, "fw_blocked": None,
             "vault_dirty": False, "vault_dirty_reason": "", "session_modified": False,
             "custom_books_count": custom_books_count,
             "cancel_event": None, "active_proc": None, "t_start": 0.0,
             "selected_old_cats": {}, "old_cats_cache": None}
    v_file, v_name, v_author, v_death = tk.StringVar(), tk.StringVar(), tk.StringVar(), tk.StringVar()
    v_cat, v_author_pick = tk.StringVar(), tk.StringVar(value=author_labels[0])
    v_regex, v_size = tk.StringVar(value=DEFAULT_TXT_PAGE_REGEX), tk.StringVar(value=str(DEFAULT_PAGE_SIZE))
    v_pdf, v_cover = tk.StringVar(), tk.StringVar(value="1")
    v_oldpdf = tk.StringVar(value=load_settings().get("old_pdf_root", ""))
    v_autofind, v_nocopy = tk.BooleanVar(value=False), tk.BooleanVar(value=True)
    v_auto, v_notes, v_printed = tk.BooleanVar(value=False), tk.BooleanVar(value=True), tk.BooleanVar(value=False)
    v_status = tk.StringVar()
    v_activity = tk.StringVar(value=rtl_text("جاهز"))

    def ensure_authors_loaded(sync=False):
        if authors_state["loaded"]:
            return
        if sync:
            sh_a = Shamela()
            try:
                rows = sh_a.authors()
            finally:
                sh_a.close()
            authors[:] = rows
            author_labels[:] = ["(مؤلف جديد بالاسم المكتوب أدناه)"] + [
                f"{name} ({'' if d == 99999 else d}) #{aid}" for aid, name, d in rows]
            authors_state["loaded"] = True
            return
        if authors_state["loading"]:
            return
        authors_state["loading"] = True

        def _load():
            try:
                sh_a = Shamela()
                try:
                    rows = sh_a.authors()
                finally:
                    sh_a.close()
                labels = ["(مؤلف جديد بالاسم المكتوب أدناه)"] + [
                    f"{name} ({'' if d == 99999 else d}) #{aid}" for aid, name, d in rows]

                def _apply():
                    authors[:] = rows
                    author_labels[:] = labels
                    authors_state["loaded"] = True
                    authors_state["loading"] = False
                    try:
                        cmb_author["values"] = author_labels
                    except Exception:
                        pass
                root.after(0, _apply)
            except Exception:
                authors_state["loading"] = False

        threading.Thread(target=_load, daemon=True).start()

    outer = ttk.Frame(root, padding=8, style="Outer.TFrame")
    outer.pack(fill="both", expand=True)
    outer.columnconfigure(0, weight=1)
    outer.rowconfigure(1, weight=1)

    def refresh_status():
        running = is_shamela_running(HOME)
        state["shamela_running"] = running
        if running:
            v_status.set(rtl_text("تنبيه: هذه النسخة من الشاملة مفتوحة الآن — أغلقها قبل التعديل"))
            lbl_status.configure(foreground="#aa0000")
        else:
            v_status.set(rtl_text("الشاملة مغلقة وجاهزة للتعديل"))
            lbl_status.configure(foreground="#116611")
        try:
            update_guided_banner()
        except Exception:
            pass

    def ensure_shamela_closed(title="تنبيه", parent=None):
        if not is_shamela_running(HOME):
            return True
        par = parent or root
        if not messagebox.askyesno(
            title,
            "برنامج الشاملة يعمل الآن (أو عالق في الخلفية).\n\n"
            "هل تريد إغلاقه الآن تلقائياً والمتابعة؟\n"
            "(سيُغلق فقط المجلد الحالي دون المساس بأي نسخة أخرى.)",
            parent=par,
        ):
            return False
        res = close_shamela_processes(HOME, log=log)
        refresh_status()
        if res["remaining"] == 0:
            return True
        messagebox.showerror(
            title,
            "تعذّر إغلاق عملية الشاملة العالقة. جرّب إغلاقها من مدير المهام (Task Manager).",
            parent=par,
        )
        return False

    def do_close_shamela_now():
        pids = find_shamela_pids(HOME)
        if not pids:
            refresh_status()
            messagebox.showinfo("إغلاق الشاملة", "الشاملة مغلقة بالفعل ولا توجد أي عملية عالقة في الخلفية.")
            return
        if not messagebox.askyesno(
            "إنهاء الشاملة العالقة",
            f"وُجدت {len(pids)} عملية للشاملة تعمل في الخلفية لهذا المجلد:\n{HOME}\n\n"
            "هل تريد إغلاقها الآن؟",
        ):
            return
        res = close_shamela_processes(HOME, log=log)
        refresh_status()
        if res["remaining"] == 0:
            how = " (إنهاء قسري لأنها كانت عالقة)" if res["forced"] else ""
            messagebox.showinfo("إغلاق الشاملة", f"تم إغلاق {res['closed']} عملية للشاملة بنجاح{how}.")
        else:
            messagebox.showerror("إغلاق الشاملة", f"بقيت {res['remaining']} عملية لم تُغلق.")

    status_bar = tk.Frame(outer, bg=_THEME_TINT, highlightthickness=1, highlightbackground=_THEME_BORDER, padx=10, pady=6)
    status_bar.grid(row=0, column=0, sticky="ew", pady=(0, 6))
    status_bar.columnconfigure(2, weight=1)
    ttk.Button(status_bar, text="تحديث الحالة", command=refresh_status).grid(row=0, column=0, sticky="w", padx=(0, 6))
    ttk.Button(status_bar, text="إنهاء الشاملة العالقة", command=do_close_shamela_now, cursor="hand2").grid(row=0, column=1, sticky="w", padx=(0, 8))
    lbl_status = tk.Label(status_bar, textvariable=v_status, anchor="e", bg=_THEME_TINT, font=("Tahoma", 10, "bold"))
    lbl_status.grid(row=0, column=2, sticky="e", padx=8)
    path_box = tk.Frame(status_bar, bg=_THEME_TINT)
    path_box.grid(row=0, column=3, sticky="e")
    lbl_home_path = tk.Label(path_box, text=HOME, foreground=_THEME_MUTED, bg=_THEME_TINT, justify="left", font=("Tahoma", 9))
    lbl_home_path.pack(side="left", padx=(0, 4))
    tk.Label(path_box, text=rtl_text("المجلد الحالي:"), foreground=_THEME_ACCENT, bg=_THEME_TINT, font=("Tahoma", 9, "bold")).pack(side="left")

    paned = ttk.PanedWindow(outer, orient="vertical")
    paned.grid(row=1, column=0, sticky="nsew")
    nb = ttk.Notebook(paned)

    def log(msg):
        def put():
            log_insert(txt_log, msg)
            txt_log.see("end")
        root.after(0, put)

    def browse():
        paths = filedialog.askopenfilenames(filetypes=[
            ("جميع الكتب المدعومة", "*.bok *.txt *.epub *.pdf *.docx"),
            ("Word (docx)", "*.docx"),
            ("bok", "*.bok"), ("txt", "*.txt"), ("epub", "*.epub"), ("pdf", "*.pdf"),
            ("جميع الملفات", "*.*"),
        ])
        if not paths:
            return
        if len(paths) == 1:
            v_file.set(paths[0])
            if paths[0].lower().endswith(".txt") and not adv_open[0]:
                toggle_adv()
            read_file()
        else:
            read_batch(list(paths))

    def browse_folder():
        folder = filedialog.askdirectory()
        if not folder:
            return
        files = expand_book_paths([folder], log=log)
        if not files:
            messagebox.showwarning("تنبيه", "لا توجد ملفات كتب مدعومة في هذا المجلد")
            return
        read_batch(files)

    def read_batch(paths):
        if not paths or state["busy"]:
            return
        state["batch"] = []
        state["book"] = None
        state["files"] = list(paths)
        v_file.set(f"{len(paths)} ملف مختار (إضافة جماعية)")
        btn_batch_info.configure(state="disabled")

        def work():
            ok, bad = [], []
            for i, path in enumerate(paths, 1):
                log(f"--- قراءة {i}/{len(paths)}: {os.path.basename(path)}")
                try:
                    book = load_book(path, page_regex=v_regex.get(), page_size=int(v_size.get() or DEFAULT_PAGE_SIZE),
                                     auto_titles=v_auto.get(), convert_notes=v_notes.get(), log=log)
                    ok.append((path, book))
                except Exception as e:
                    bad.append((path, str(e)))
                    log(f"خطأ في قراءة {os.path.basename(path)}: {e}")
            state["batch"] = ok
            state["batch_cats"] = [None] * len(ok)
            state["batch_pdfs"] = [None] * len(ok)
            state["batch_covers"] = [1] * len(ok)
            total_pages = sum(len(b.pages) for _, b in ok)
            log(f"جاهز للإضافة الجماعية: {len(ok)} كتاب، {total_pages} صفحة"
                + (f"، تعذرت قراءة {len(bad)} ملف" if bad else ""))

            def fill():
                v_name.set(f"دفعة: {len(ok)} كتاب")
                v_author.set("")
                v_death.set("")
                btn_batch_info.configure(state="normal" if ok else "disabled")
            root.after(0, fill)
        run_thread(work, f"قراءة {len(paths)} ملف")

    def read_file():
        path = v_file.get().strip()
        if not path or state["busy"]:
            return
        state["batch"] = []
        btn_batch_info.configure(state="disabled")

        def work():
            try:
                book = load_book(path, page_regex=v_regex.get(), page_size=int(v_size.get() or DEFAULT_PAGE_SIZE),
                                 auto_titles=v_auto.get(), convert_notes=v_notes.get(), log=log)
            except Exception as e:
                log(f"خطأ في القراءة: {e}")
                state["failed"] = True
                return
            state["book"] = book

            def fill():
                ensure_authors_loaded(sync=True)
                v_name.set(book.name)
                v_author.set(book.author_name)
                v_death.set(str(book.death or ""))
                v_printed.set(book.printed == 1)
                txt_biblio.delete("1.0", "end")
                txt_biblio.insert("1.0", book.bibliography.replace("\r", "\n"))
                existing = None
                sh_auth = Shamela()
                try:
                    existing = sh_auth.find_author(book.author_name)
                finally:
                    sh_auth.close()
                if existing:
                    match = [l for l in author_labels if l.endswith(f"#{existing}")]
                    if match:
                        v_author_pick.set(match[0])
                else:
                    v_author_pick.set(author_labels[0])
            root.after(0, fill)
        run_thread(work, f"قراءة {os.path.basename(path)}")

    def set_progress(a, b, extra=""):
        b_safe = max(int(b), 1)
        a_safe = min(max(int(a), 0), b_safe)
        pct = int((a_safe * 100) / b_safe)
        progress.configure(mode="determinate", maximum=100, value=pct)
        eta_txt = ""
        if a_safe >= 2 and a_safe < b_safe and state.get("t_start"):
            elapsed = max(time.monotonic() - state["t_start"], 0.1)
            eta_sec = (elapsed / a_safe) * (b_safe - a_safe)
            eta_txt = f" | المتبقي: {_format_eta(eta_sec)}"
        suffix = f" — {extra[:36]}" if extra else ""
        v_activity.set(rtl_text(f"جاري ({pct}%): {state['task']} ({a_safe}/{b_safe}){eta_txt}{suffix}"))

    def set_copy_progress(copied, total, elapsed, last_file=""):
        if total and total > 0:
            pct = min(100, int((copied * 100) / total))
            progress.configure(mode="determinate", maximum=100, value=pct)
            eta_txt = ""
            if copied >= 5 and copied < total and elapsed > 0:
                eta_sec = (elapsed / float(copied)) * (total - copied)
                eta_txt = f" | المتبقي: {_format_eta(eta_sec)}"
            short = f" — {last_file[:26]}" if last_file else ""
            v_activity.set(rtl_text(f"جاري ({pct}%): {state['task']} ({copied}/{total} ملف){eta_txt}{short}"))
        else:
            short = f" — {last_file[:26]}" if last_file else ""
            v_activity.set(rtl_text(f"جاري: {state['task']} — تم نسخ {copied} ملف ({elapsed} ث){short}"))

    def request_cancel():
        ev = state.get("cancel_event")
        if ev and not ev.is_set():
            ev.set()
            btn_stop.configure(state="disabled")
            v_activity.set(rtl_text("جاري إيقاف العملية بأمان..."))
            lbl_activity.configure(foreground="#aa5500")
            proc = state.get("active_proc")
            if proc is not None:
                try:
                    proc.terminate()
                except Exception:
                    pass

    def run_thread(fn, label="تنفيذ العملية"):
        if state["busy"]:
            messagebox.showinfo("البرنامج يعمل", f"هناك عملية جارية حالياً ({state.get('task') or 'عملية أخرى'})، انتظر حتى تنتهي.")
            return
        state["busy"] = True
        state["task"] = label
        state["failed"] = False
        state["cancelled"] = False
        state["t_start"] = time.monotonic()
        state["cancel_event"] = threading.Event()
        state["active_proc"] = None
        v_activity.set(rtl_text(f"جاري (0%): {label} ..."))
        lbl_activity.configure(foreground="#0b5394")
        progress.configure(mode="determinate", maximum=100, value=2)
        btn_stop.configure(state="normal")
        root.configure(cursor="watch")
        log_insert(txt_log, f"بدء: {label} ...")
        txt_log.see("end")
        root.update_idletasks()

        def finish_ui():
            btn_stop.configure(state="disabled")
            state["active_proc"] = None
            state["cancel_event"] = None
            root.configure(cursor="")
            if state["cancelled"]:
                progress.configure(mode="determinate", maximum=100, value=0)
                v_activity.set(rtl_text(f"أُوقفت العملية بأمان: {label}"))
                lbl_activity.configure(foreground="#aa5500")
            elif state["failed"]:
                progress.configure(mode="determinate", maximum=100, value=0)
                v_activity.set(rtl_text(f"توقفت العملية بخطأ: {label}"))
                lbl_activity.configure(foreground="#aa0000")
            else:
                progress.configure(mode="determinate", maximum=100, value=100)
                v_activity.set(rtl_text(f"اكتمل (100%): {label}"))
                lbl_activity.configure(foreground="#116611")
            refresh_status()

        def wrapper():
            try:
                fn()
            except OperationCancelled:
                state["cancelled"] = True
            except Exception as exc:
                state["failed"] = True
                log(f"خطأ غير متوقع في «{label}»: {exc}")
            finally:
                state["busy"] = False
                root.after(0, finish_ui)

        threading.Thread(target=wrapper, daemon=True).start()

    def filter_authors(_event=None):
        text = v_author_pick.get().strip()
        if text and text != author_labels[0]:
            cmb_author["values"] = [author_labels[0]] + [l for l in author_labels[1:] if text in l]
        else:
            cmb_author["values"] = author_labels

    def edit_batch_info():
        batch = state.get("batch") or []
        if not batch:
            messagebox.showwarning("تنبيه", "اختر عدة ملفات أو مجلداً كاملاً أولاً، ثم حدد معلومات كل كتاب")
            return
        if len(state["batch_cats"]) != len(batch):
            state["batch_cats"] = [None] * len(batch)
        if len(state["batch_pdfs"]) != len(batch):
            state["batch_pdfs"] = [None] * len(batch)
        if len(state["batch_covers"]) != len(batch):
            state["batch_covers"] = [1] * len(batch)
        cat_names = [c[1] for c in categories]
        win = tk.Toplevel(root)
        win.title("معلومات كل كتاب")
        win.geometry("740x600")
        cur = {"i": None}
        e_name, e_author, e_death, e_cat = tk.StringVar(), tk.StringVar(), tk.StringVar(), tk.StringVar()
        e_pdf, e_cover = tk.StringVar(), tk.StringVar(value="1")
        e_printed = tk.BooleanVar(value=False)
        body = ttk.Frame(win, padding=8)
        body.pack(fill="both", expand=True)
        body.columnconfigure(0, weight=1)
        body.rowconfigure(0, weight=1)
        lst = tk.Listbox(body, justify="right")
        lst.grid(row=0, column=0, sticky="nsew")
        ttk.Label(body, text="الكتب المختارة (اختر كتاباً لتعديل معلوماته):").grid(row=0, column=1, sticky="ne", padx=6)
        for _, b in batch:
            lst.insert("end", b.name)
        form = ttk.Frame(body)
        form.grid(row=1, column=0, columnspan=2, sticky="ew", pady=8)
        form.columnconfigure(0, weight=1)

        def frow(r, label, widget):
            widget.grid(row=r, column=0, sticky="ew", pady=2)
            ttk.Label(form, text=label).grid(row=r, column=1, sticky="e", padx=6)

        frow(0, "اسم الكتاب:", RtlEntry(form, textvariable=e_name))
        frow(1, "المؤلف:", RtlEntry(form, textvariable=e_author))
        frow(2, "سنة الوفاة (هـ):", ttk.Entry(form, textvariable=e_death, justify="right"))
        frow(3, "القسم (لهذا الكتاب):", ttk.Combobox(form, textvariable=e_cat, values=cat_names, state="readonly", justify="right"))
        frow(4, "", ttk.Checkbutton(form, text="موافق للمطبوع", variable=e_printed))

        def pick_pdf():
            p = filedialog.askopenfilename(filetypes=[("PDF", "*.pdf")], parent=win)
            if p:
                e_pdf.set(p)

        pdf_row = ttk.Frame(form)
        pdf_row.grid(row=5, column=0, sticky="ew", pady=2)
        pdf_row.columnconfigure(0, weight=1)
        ttk.Entry(pdf_row, textvariable=e_pdf, justify="left").grid(row=0, column=0, sticky="ew")
        ttk.Button(pdf_row, text="استعراض...", command=pick_pdf).grid(row=0, column=1, padx=4)
        ttk.Label(form, text="ملف PDF للربط (اختياري):").grid(row=5, column=1, sticky="e", padx=6)
        frow(6, "صفحة الغلاف في PDF:", ttk.Entry(form, textvariable=e_cover, justify="center"))
        ttk.Label(form, text="بطاقة الكتاب:").grid(row=7, column=1, sticky="ne", padx=6)
        e_bib = tk.Text(form, height=5, wrap="word")
        e_bib.grid(row=7, column=0, sticky="ew", pady=2)

        def load_current(i):
            cur["i"] = i
            _, book = batch[i]
            e_name.set(book.name)
            e_author.set(book.author_name)
            e_death.set(str(book.death or ""))
            e_printed.set(book.printed == 1)
            e_bib.delete("1.0", "end")
            e_bib.insert("1.0", (book.bibliography or "").replace("\r", "\n"))
            e_pdf.set(state["batch_pdfs"][i] or "")
            e_cover.set(str(state["batch_covers"][i] or 1))
            cid = state["batch_cats"][i]
            if cid:
                match = [name for cid2, name in categories if cid2 == cid]
                e_cat.set(match[0] if match else "")
            else:
                e_cat.set(v_cat.get())

        def save_current():
            i = cur["i"]
            if i is None:
                return
            _, book = batch[i]
            book.name = e_name.get().strip() or book.name
            book.author_name = e_author.get().strip()
            book.death = to_int(e_death.get())
            book.bibliography = e_bib.get("1.0", "end").strip().replace("\n", "\r")
            book.printed = 1 if e_printed.get() else 2
            if e_cat.get():
                state["batch_cats"][i] = categories[cat_names.index(e_cat.get())][0]
            state["batch_pdfs"][i] = e_pdf.get().strip() or None
            state["batch_covers"][i] = to_int(e_cover.get()) or 1
            lst.delete(i)
            lst.insert(i, book.name)
            lst.selection_set(i)
            log(f"حفظت معلومات: {book.name}")

        def apply_cat_all():
            save_current()
            i = cur["i"]
            if i is not None and state["batch_cats"][i]:
                state["batch_cats"] = [state["batch_cats"][i]] * len(batch)
                log("طبق قسم هذا الكتاب على كل كتب الدفعة")

        lst.bind("<<ListboxSelect>>", lambda _e: load_current(lst.curselection()[0]) if lst.curselection() else None)
        btns = ttk.Frame(body)
        btns.grid(row=2, column=0, columnspan=2, sticky="ew")
        ttk.Button(btns, text="حفظ معلومات هذا الكتاب", command=save_current).pack(side="right", padx=4)
        ttk.Button(btns, text="تطبيق قسم هذا الكتاب على الكل", command=apply_cat_all).pack(side="right", padx=4)
        ttk.Button(btns, text="حفظ وإغلاق", command=lambda: (save_current(), win.destroy())).pack(side="right", padx=4)
        ttk.Label(body, text="تنبيه: اضغط «حفظ معلومات هذا الكتاب» بعد تعديل كل كتاب قبل الانتقال لغيره.").grid(
            row=3, column=0, columnspan=2, sticky="e", pady=4)
        lst.selection_set(0)
        load_current(0)

    def save_old_root():
        s = load_settings()
        if v_oldpdf.get().strip():
            s["old_pdf_root"] = v_oldpdf.get().strip()
            save_settings(s)

    def do_add_batch():
        batch = state.get("batch") or []
        if not batch:
            return
        main_cat = categories[[c[1] for c in categories].index(v_cat.get())][0] if v_cat.get() else None
        cats = state.get("batch_cats") or []
        missing = [b.name for i, (_, b) in enumerate(batch)
                   if not ((cats[i] if i < len(cats) else None) or main_cat)]
        if missing:
            messagebox.showwarning("تنبيه", "هذه الكتب بلا قسم، حدد قسمها من «تحديد معلومات كل كتاب» أو اختر قسماً عاماً:\n"
                                   + "\n".join(missing[:10]))
            return
        cat_id = main_cat
        pick = v_author_pick.get()
        author_id = int(pick.rsplit("#", 1)[1]) if "#" in pick and pick != author_labels[0] else None
        total_pages = sum(len(b.pages) for _, b in batch)
        if not messagebox.askyesno("تأكيد الإضافة الجماعية",
                                   f"إضافة {len(batch)} كتاب ({total_pages} صفحة) إلى الشاملة بنفس القسم؟\n"
                                   "يؤخذ اسم ومؤلف كل كتاب من ملفه نفسه، وإن فشل كتاب تستمر الدفعة في الباقي.\n"
                                   "تأكد أن برنامج الشاملة مغلق."):
            return

        def work():
            db = Shamela(log=log)
            db.backup_master()
            batch_index = None
            if v_autofind.get() and v_oldpdf.get().strip():
                save_old_root()
                batch_index = build_old_pdf_index(v_oldpdf.get().strip(), log=log)
            ok, bad, dups = 0, [], []
            for i, (path, book) in enumerate(batch, 1):
                log(f"=== إضافة {i}/{len(batch)}: {book.name}")
                if v_printed.get():
                    book.printed = 1
                book_cat = (cats[i - 1] if i - 1 < len(cats) and cats[i - 1] else None) or cat_id
                try:
                    new_id = db.add_book(book, book_cat, author_id, backup=False,
                                         progress=lambda a, b: root.after(0, lambda a=a, b=b: set_progress(a, b)))
                    pdfs = state.get("batch_pdfs") or []
                    covers = state.get("batch_covers") or []
                    mode = "auto" if v_nocopy.get() else "copy"
                    cover_i = covers[i - 1] if i - 1 < len(covers) else 1
                    if i - 1 < len(pdfs) and pdfs[i - 1]:
                        link_book_pdf(db, new_id, pdfs[i - 1], cover_i, log=log, link_mode=mode)
                    elif batch_index is not None:
                        found = find_old_pdfs(batch_index, book.name, book.author_name)
                        if found:
                            link_book_pdfs(db, new_id, found, cover_i, log=log, link_mode=mode)
                        else:
                            log(f"لم يعثر على PDF لـ«{book.name}» في مجلد القديمة")
                    ok += 1
                except Exception as e:
                    if str(e).startswith("منع التكرار"):
                        dups.append(book.name)
                        log(f"منع التكرار: «{book.name}» موجود أصلاً في الشاملة — تخطي")
                    else:
                        bad.append((book.name, str(e)))
                        log(f"فشل «{book.name}» ولن تتوقف الدفعة: {e}")
            db.close()  # إغلاق كامل: جسر الفهرسة وقاعدة master.db
            state["batch"] = []
            root.after(0, lambda: btn_batch_info.configure(state="disabled"))
            msg = f"انتهت الإضافة الجماعية: نجح {ok} من {len(batch)} كتاب."
            if dups:
                msg += f"\nمنع {len(dups)} كتاب مكرر (موجود أصلاً): " + "، ".join(dups[:10])
            if bad:
                msg += "\n\nالكتب الفاشلة:\n" + "\n".join(f"• {n} — {e}" for n, e in bad)
            root.after(0, lambda: messagebox.showinfo("الإضافة الجماعية", msg))
        run_thread(work, f"إضافة {len(batch)} كتاب إلى الشاملة")

    def do_add():
        if state.get("batch"):
            do_add_batch()
            return
        book = state["book"]
        if not book:
            messagebox.showwarning("تنبيه", "اختر ملفاً أولاً")
            return
        if not v_cat.get():
            messagebox.showwarning("تنبيه", "اختر القسم")
            return
        book.name = v_name.get().strip() or book.name
        book.author_name = v_author.get().strip()
        book.death = to_int(v_death.get())
        book.bibliography = txt_biblio.get("1.0", "end").strip().replace("\n", "\r")
        book.printed = 1 if v_printed.get() else 2
        cat_id = categories[[c[1] for c in categories].index(v_cat.get())][0]
        pick = v_author_pick.get()
        author_id = int(pick.rsplit("#", 1)[1]) if "#" in pick and pick != author_labels[0] else None
        if not messagebox.askyesno("تأكيد", f"إضافة «{book.name}» ({len(book.pages)} صفحة) إلى الشاملة؟\nتأكد أن برنامج الشاملة مغلق."):
            return

        def work():
            try:
                db = Shamela(log=log)
                new_id = db.add_book(book, cat_id, author_id,
                                     progress=lambda a, b: root.after(0, lambda a=a, b=b: set_progress(a, b)))
                mode = "auto" if v_nocopy.get() else "copy"
                if v_pdf.get().strip():
                    link_book_pdf(db, new_id, v_pdf.get().strip(), to_int(v_cover.get()) or 1, log=log, link_mode=mode)
                elif v_autofind.get() and v_oldpdf.get().strip():
                    save_old_root()
                    found = find_old_pdfs(build_old_pdf_index(v_oldpdf.get().strip(), log=log), book.name, book.author_name)
                    if found:
                        link_book_pdfs(db, new_id, found, to_int(v_cover.get()) or 1, log=log, link_mode=mode)
                    else:
                        log(f"لم يعثر على PDF لـ«{book.name}» في مجلد القديمة")
                root.after(0, lambda: notify_modified("إضافة كتاب خارجي"))
                root.after(0, lambda: messagebox.showinfo("تم", "أضيف الكتاب. افتح الشاملة لتجده في قسمه."))
            except Exception as e:
                state["failed"] = True
                log(f"خطأ: {e}")
                root.after(0, lambda: messagebox.showerror("خطأ", str(e)))
            finally:
                try:
                    db.close()
                except Exception:
                    pass
        run_thread(work, f"إضافة «{book.name}»")

    s0 = load_settings()
    mv_root = tk.StringVar(value=s0.get("old_root") or "")
    cat_names0 = [c[1] for c in categories]
    saved_cat = ""
    if s0.get("mega_category_id"):
        m0 = [name for cid, name in categories if cid == s0["mega_category_id"]]
        saved_cat = m0[0] if m0 else ""
    if not saved_cat:
        m42 = [name for cid, name in categories if cid == ADDED_BOOKS_CAT]
        saved_cat = m42[0] if m42 else (cat_names0[0] if cat_names0 else "")
    mv_cat = tk.StringVar(value=saved_cat)
    saved_mode = s0.get("mega_mode")
    if saved_mode not in ("all_with_pdf", "all_no_pdf", "mutamad_all", "mutamad_pdf", "selected_cats"):
        if s0.get("mega_mutamad"):
            saved_mode = "mutamad_pdf"
        else:
            saved_mode = "all_with_pdf"
    mv_mode = tk.StringVar(value=saved_mode)
    mv_cats_with_pdf = tk.BooleanVar(value=s0.get("mega_cats_with_pdf", True))
    mv_old_cats = tk.BooleanVar(value=s0.get("mega_use_old_categories", True))
    mv_skip_content_dup = tk.BooleanVar(value=s0.get("mega_skip_content_dup", False))
    mv_name_prefix = tk.StringVar(value=s0.get("mega_name_prefix", ""))
    v_sel_cats_summary = tk.StringVar(value=rtl_text("لم تُختر أقسام بعد"))
    v_drive_warn = tk.StringVar(value="")
    mega_log_path = os.path.join(LOGS_DIR, "mega_import_log.txt")

    def mlog_put(msg):
        log(msg)
        try:
            os.makedirs(LOGS_DIR, exist_ok=True)
            with open(mega_log_path, "a", encoding="utf-8") as fh:
                fh.write(str(msg) + "\n")
        except Exception:
            pass

    def _mega_mode_params():
        mode = mv_mode.get()
        if mode == "all_with_pdf":
            return {"mutamad_only": False, "include_no_pdf": True, "skip_pdf": False, "only_cats": None}
        if mode == "all_no_pdf":
            return {"mutamad_only": False, "include_no_pdf": True, "skip_pdf": True, "only_cats": None}
        if mode == "mutamad_all":
            return {"mutamad_only": True, "include_no_pdf": True, "skip_pdf": False, "only_cats": None}
        if mode == "mutamad_pdf":
            return {"mutamad_only": True, "include_no_pdf": False, "skip_pdf": False, "only_cats": None}
        # selected_cats
        sel_ids = list(state["selected_old_cats"].keys())
        with_pdf = bool(mv_cats_with_pdf.get())
        return {
            "mutamad_only": False,
            "include_no_pdf": True,
            "skip_pdf": not with_pdf,
            "only_cats": sel_ids,
        }

    def save_mega_settings(cat_id=None):
        s = load_settings()
        s["old_root"] = mv_root.get().strip()
        s["mega_mode"] = mv_mode.get()
        s["mega_mutamad"] = (mv_mode.get() in ("mutamad_all", "mutamad_pdf"))
        s["mega_include_no_pdf"] = (mv_mode.get() in ("all_with_pdf", "all_no_pdf", "mutamad_all"))
        s["mega_cats_with_pdf"] = bool(mv_cats_with_pdf.get())
        s["mega_use_old_categories"] = bool(mv_old_cats.get())
        s["mega_skip_content_dup"] = bool(mv_skip_content_dup.get())
        s["mega_name_prefix"] = mv_name_prefix.get().strip()
        if cat_id:
            s["mega_category_id"] = cat_id
        save_settings(s)

    def _prepare_mega():
        old_r = mv_root.get().strip()
        if not old_r:
            messagebox.showwarning("تنبيه", "اختر مجلد الشاملة القديمة أولاً (اضغط «استعراض...»).")
            return None
        if mv_mode.get() == "selected_cats" and not state["selected_old_cats"]:
            messagebox.showwarning("تنبيه", "اختر قسماً واحداً على الأقل من زر «اختيار الأقسام من الشاملة القديمة...».")
            return None
        cat_id = None
        if mv_cat.get() and mv_cat.get() in [c[1] for c in categories]:
            cat_id = categories[[c[1] for c in categories].index(mv_cat.get())][0]
        elif categories:
            cat_id = categories[0][0]
        if cat_id is None:
            messagebox.showwarning("تنبيه", "لا توجد أقسام متاحة في قاعدة الشاملة.")
            return None
        save_mega_settings(cat_id)
        return cat_id

    def _update_sel_cats_summary():
        sel = state["selected_old_cats"]
        if not sel:
            v_sel_cats_summary.set(rtl_text("لم تُختر أقسام بعد"))
            return
        names = list(sel.values())
        preview = "، ".join(names[:3])
        more = f" (+{len(names) - 3})" if len(names) > 3 else ""
        v_sel_cats_summary.set(rtl_text(f"المختار: {len(names)} قسم — {preview}{more}"))

    def pick_old_categories():
        old_r = mv_root.get().strip()
        if not old_r:
            messagebox.showwarning("تنبيه", "اختر مجلد الشاملة القديمة أولاً.")
            return
        win = tk.Toplevel(root)
        win.title("اختيار أقسام من الشاملة القديمة")
        win.geometry("560x520")
        win.minsize(420, 380)
        win.transient(root)
        win.grab_set()

        top = ttk.Frame(win, padding=(10, 10, 10, 4))
        top.pack(fill="x")
        top.columnconfigure(0, weight=1)
        v_q = tk.StringVar()
        RtlEntry(top, textvariable=v_q).grid(row=0, column=0, sticky="ew")
        ttk.Label(top, text="بحث في الأقسام:").grid(row=0, column=1, padx=(8, 0))

        lbl_info = ttk.Label(win, text="جاري قراءة أقسام الشاملة القديمة ...", anchor="e")
        lbl_info.pack(fill="x", padx=10, pady=(0, 4))

        tf = ttk.Frame(win, padding=(10, 0, 10, 6))
        tf.pack(fill="both", expand=True)
        tf.rowconfigure(0, weight=1)
        tf.columnconfigure(0, weight=1)
        tree = ttk.Treeview(tf, columns=("chk", "name"), show="headings", selectmode="browse")
        tree.heading("chk", text=rtl_text("اختيار"), anchor="center")
        tree.heading("name", text=rtl_text("اسم القسم"), anchor="e")
        tree.column("chk", width=65, anchor="center", stretch=False)
        tree.column("name", width=420, anchor="e", stretch=True)
        vsb = ttk.Scrollbar(tf, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=vsb.set)
        tree.grid(row=0, column=0, sticky="nsew")
        vsb.grid(row=0, column=1, sticky="ns")

        all_cats = []
        chosen = dict(state["selected_old_cats"])

        def refresh_list(*_a):
            q = _norm_key(v_q.get())
            tree.delete(*tree.get_children())
            for cid, name in all_cats:
                if q and q not in _norm_key(name):
                    continue
                mark = "☑" if cid in chosen else "☐"
                tree.insert("", "end", iid=str(cid), values=(mark, rtl_text(name)))
            lbl_info.configure(text=rtl_text(
                f"انقر على أي قسم لتحديده أو إلغائه — المتاح: {len(all_cats)} قسم | المختار: {len(chosen)}"
            ))

        def toggle_iid(iid):
            if not iid:
                return
            cid = int(iid)
            match = next((n for c, n in all_cats if c == cid), None)
            if match is None:
                return
            if cid in chosen:
                chosen.pop(cid, None)
            else:
                chosen[cid] = match
            mark = "☑" if cid in chosen else "☐"
            cur_vals = list(tree.item(iid, "values"))
            cur_vals[0] = mark
            tree.item(iid, values=cur_vals)
            lbl_info.configure(text=rtl_text(
                f"انقر على أي قسم لتحديده أو إلغائه — المتاح: {len(all_cats)} قسم | المختار: {len(chosen)}"
            ))

        tree.bind("<ButtonRelease-1>", lambda e: toggle_iid(tree.identify_row(e.y)))
        tree.bind("<space>", lambda _e: toggle_iid(tree.focus()))
        v_q.trace_add("write", refresh_list)

        opt_row = ttk.Frame(win, padding=(10, 2, 10, 4))
        opt_row.pack(fill="x")
        ttk.Checkbutton(opt_row, text="إضافة المصوَّرات المتوفرة لهذه الأقسام", variable=mv_cats_with_pdf).pack(anchor="e")

        btns = ttk.Frame(win, padding=(10, 4, 10, 10))
        btns.pack(fill="x")

        def sel_all():
            for cid, name in all_cats:
                chosen[cid] = name
            refresh_list()

        def sel_none():
            chosen.clear()
            refresh_list()

        def confirm():
            state["selected_old_cats"] = dict(chosen)
            _update_sel_cats_summary()
            win.destroy()

        ttk.Button(btns, text="موافق", command=confirm).pack(side="right", padx=(6, 0))
        ttk.Button(btns, text="إلغاء", command=win.destroy).pack(side="right", padx=(6, 0))
        ttk.Button(btns, text="تحديد الكل", command=sel_all).pack(side="left", padx=(0, 6))
        ttk.Button(btns, text="إلغاء التحديد", command=sel_none).pack(side="left")

        def load_cats_bg():
            try:
                cached = state.get("old_cats_cache")
                if cached and cached[0] == old_r:
                    rows = cached[1]
                else:
                    rows = list_old_categories(old_r)
                    state["old_cats_cache"] = (old_r, rows)

                def _fill():
                    if not win.winfo_exists():
                        return
                    all_cats[:] = rows
                    refresh_list()
                root.after(0, _fill)
            except Exception as e:
                def _err(e=e):
                    if win.winfo_exists():
                        messagebox.showerror("خطأ", str(e), parent=win)
                        win.destroy()
                root.after(0, _err)

        threading.Thread(target=load_cats_bg, daemon=True).start()

    def do_mega_scan():
        cat_id = _prepare_mega()
        if cat_id is None:
            return
        params = _mega_mode_params()
        mode = mv_mode.get()

        def work():
            sh = None
            try:
                plan = build_old_plan(
                    mv_root.get().strip(),
                    mutamad_only=params["mutamad_only"],
                    log=lambda m: None,
                    include_no_pdf=True if mode != "mutamad_pdf" else False,
                )
                if params["only_cats"]:
                    cset = set(params["only_cats"])
                    plan = [it for it in plan if it.get("old_cat_id") in cset]
                sh = Shamela(log=mlog_put)
                pfx_m = mv_name_prefix.get().strip()
                full_pfx = f"{pfx_m} " if pfx_m else ""
                existing = set()
                for (r0_name,) in sh.db.execute("SELECT book_name FROM book WHERE COALESCE(major_ondisk, 0) > 0"):
                    existing.add(_norm_key(r0_name))
                    if full_pfx and (r0_name or "").startswith(full_pfx):
                        existing.add(_norm_key((r0_name or "")[len(full_pfx):]))
                new_items = [it for it in plan if _norm_key(it["name"]) not in existing]
                with_pdf_new = sum(1 for it in new_items if any(os.path.isfile(p) for p in it["pdf_paths"]))
                no_pdf_new = len(new_items) - with_pdf_new
                mode_labels = {
                    "all_with_pdf": "كل الكتب النصية مع المصوَّرات المتوفرة",
                    "all_no_pdf": "كل الكتب نص فقط (بدون مصوَّرات)",
                    "mutamad_all": "كل الكتب المعتمدة (بالمصوَّرات وبغيرها)",
                    "mutamad_pdf": "الكتب المعتمدة التي لها مصوَّرات فقط",
                    "selected_cats": f"أقسام محددة ({len(params['only_cats'] or [])} قسم)",
                }
                will = len(new_items) if params["include_no_pdf"] else with_pdf_new
                mlog_put("\n".join([
                    "———— نتيجة المعاينة ————",
                    f"الاختيار الحالي: {mode_labels.get(mode, mode)}",
                    f"إجمالي الكتب المطابقة في القديمة: {len(plan)}",
                    f"الكتب الجديدة غير الموجودة في الشاملة 4: {len(new_items)} (منها {with_pdf_new} بمصوَّر، و{no_pdf_new} نص فقط)",
                    f"سيُضاف عند الضغط على «بدء الاستيراد الآن»: {will} كتاباً" + ("" if will else " (لا جديد)"),
                ] + (["ملاحظة: خيار «تجاوز المكرر نصياً» مفعّل — سيُتخطّى أيضاً أي كتاب يطابق نصه كتاباً موجوداً وإن اختلف الاسم."]
                     if mv_skip_content_dup.get() else [])
                  + ([f"ملاحظة: سيُضاف الوسم «{pfx_m} » في أول اسم كل كتاب جديد."]
                     if pfx_m else [])))
            except Exception as e:
                state["failed"] = True
                log(f"خطأ في المعاينة: {e}")
                root.after(0, lambda e=e: messagebox.showerror("معاينة الاستيراد", str(e)))
            finally:
                if sh is not None:
                    sh.close()
        run_thread(work, "معاينة الكتب من الشاملة القديمة")

    def do_mega_start():
        cat_id = _prepare_mega()
        if cat_id is None:
            return
        params = _mega_mode_params()
        drv_msg = ""
        if not params["skip_pdf"]:
            old_d = _drive_letter(load_settings().get("old_pdf_root") or mv_root.get().strip())
            new_d = _drive_letter(HOME)
            if old_d and new_d and old_d != new_d:
                drv_msg = (
                    f"\n\nتنبيه: الشاملة القديمة على القرص ({old_d}) والشاملة الجديدة على القرص ({new_d}).\n"
                    "سيتم نسخ المصوَّرات نسخاً حقيقياً يستهلك مساحة ويأخذ وقتاً أطول.\n"
                    "للتوفير والسرعة: يُفضَّل وضع الشاملتين على نفس القرص."
                )
        if not messagebox.askyesno(
            "تأكيد الاستيراد",
            "بدء الاستيراد الآن؟ تأكد أن الشاملة الجديدة مغلقة.\n"
            "يمكنك الضغط على «إيقاف العملية» في أي لحظة: ما أُضيف يُحفظ بأمان وتكمل لاحقاً." + drv_msg
        ):
            return

        def work():
            sh = None
            try:
                ev = state.get("cancel_event")
                sh = Shamela(log=mlog_put)
                stats = mega_import(
                    sh,
                    mv_root.get().strip(),
                    cat_id,
                    link_mode="auto" if v_nocopy.get() else "copy",
                    mutamad_only=params["mutamad_only"],
                    log=mlog_put,
                    include_no_pdf=params["include_no_pdf"],
                    use_old_categories=bool(mv_old_cats.get()),
                    only_cats=params["only_cats"],
                    skip_pdf=params["skip_pdf"],
                    progress=lambda a, b, nm: root.after(0, lambda a=a, b=b, nm=nm: set_progress(a, b, nm)),
                    cancel_event=ev,
                    skip_content_dup=bool(mv_skip_content_dup.get()),
                    name_prefix=mv_name_prefix.get().strip(),
                )
                if stats.get("cancelled"):
                    state["cancelled"] = True
                root.after(0, refresh_categories)
                if stats["added"] > 0:
                    state["custom_books_count"] += stats["added"]
                    root.after(0, lambda: notify_modified("استيراد كتب من الشاملة القديمة"))
                    root.after(0, update_guided_banner)
                tip = (
                    "\n\nنصيحة اختيارية: يمكنك الآن حفظ «نسخة سريعة للقاعدة» من تبويب الحماية والإنترنت والإدارة لتستعيد كتبك في ثوانٍ لو حذفها تحديث لاحقاً."
                    if stats["added"] > 0 and state.get("mirror_exists") is False else ""
                )
                hdr = "أُوقف الاستيراد بأمان وحُفظ ما أُضيف" if stats.get("cancelled") else "اكتمل الاستيراد الجماعي"
                root.after(0, lambda hdr=hdr, tip=tip: messagebox.showinfo(
                    hdr,
                    f"أُضيف {stats['added']} كتاب.\n"
                    f"تخطي: {stats['dup']} موجود مسبقاً"
                    + (f" (منها {stats['content_dup']} مكرر نصياً باسم مختلف)" if stats.get("content_dup") else "")
                    + f"، {stats['missing']} ملفاته مفقودة.\nفشل: {stats['failed']}"
                    + (f"\nمنها {stats.get('no_pdf', 0)} أُضيف نصاً بلا مصوَّر" if stats.get('no_pdf') else "")
                    + tip))
            except Exception as e:
                state["failed"] = True
                mlog_put(f"خطأ في الاستيراد الجماعي: {e}")
                root.after(0, lambda e=e: messagebox.showerror("الاستيراد الجماعي", str(e)))
            finally:
                if sh is not None:
                    sh.close()
        run_thread(work, "استيراد الكتب من الشاملة القديمة")

    def do_repair_pdf():
        if not messagebox.askyesno("إصلاح ربط PDF للمضافة",
                "يجرّد أسماء مؤلفي الكتب المضافة من التشكيل (كرسم الشاملة) وينقل مجلدات PDF تبعاً لذلك، ويسند جزءاً للصفحات التي بلا جزء في الكتب متعددة الأجزاء، بنسخة احتياطية قبل البدء. متابعة؟"):
            return

        def work():
            sh = None
            try:
                sh = Shamela(log=log)
                stats = repair_custom_pdf_links(sh, log=log)
                parts = repair_custom_null_parts(sh, log=log)
                audit_stats, audit_path = audit_custom_pdfs(sh, log=log)
                snapshot_custom_books(sh, log=log)
                root.after(0, lambda: notify_modified("فحص وإصلاح المصوَّرات"))
                root.after(0, lambda: messagebox.showinfo("إصلاح ربط PDF",
                    f"تم: {stats['books']} كتاب مربوط، جُرّد {stats['renamed_authors']} اسم مؤلف، نُقل {stats['moved']} مجلد،\n"
                    f"وأُسند جزء لـ {parts['pages']} صفحة بلا جزء في {parts['books']} كتاب،\n"
                    f"وأعيد ربط {audit_stats.get('relinked', 0)} كتاب، وأُكمل {audit_stats.get('parts_fixed', 0)} جزء.\n"
                    f"تقرير بما بقي: {audit_path}"))
            except Exception as e:
                state["failed"] = True
                log(f"خطأ في إصلاح ربط PDF: {e}")
                root.after(0, lambda: messagebox.showerror("إصلاح ربط PDF", str(e)))
            finally:
                if sh is not None:
                    sh.close()
        run_thread(work, "فحص وإصلاح كل المصوَّرات")

    def do_sync_old_pdfs():
        def work():
            sh = None
            try:
                ev = state.get("cancel_event")
                sh = Shamela(log=log)
                res = sync_old_pdfs(
                    sh, log=log, cancel_event=ev,
                    progress=lambda a, b, nm: root.after(0, lambda a=a, b=b, nm=nm: set_progress(a, b, nm)),
                )
                was_cancelled = bool(res.get("cancelled") or (ev and ev.is_set()))
                if was_cancelled:
                    state["cancelled"] = True
                n_new, n_upd = len(res["new"]), len(res["updated"])
                if was_cancelled:
                    hdr = "أُوقف تحديث المصوَّرات بأمان"
                    if not n_new and not n_upd:
                        msg = "أُوقفت عملية تحديث المصوَّرات بناءً على طلبك قبل ربط أي مصوَّرات جديدة."
                    else:
                        parts_msg = ["أُوقفت عملية تحديث المصوَّرات بأمان، وحُفظ ما رُبط قبل الإيقاف:"]
                        if n_new:
                            parts_msg.append(f"رُبطت مصوَّرات جديدة لـ {n_new} كتاب:\n• " + "\n• ".join(res["new"][:15]))
                        if n_upd:
                            parts_msg.append(f"حُدّثت/بُدّلت مصوَّرات {n_upd} كتاب:\n• " + "\n• ".join(res["updated"][:15]))
                        msg = "\n\n".join(parts_msg)
                else:
                    hdr = "تحديث مصوَّرات القديمة"
                    if not n_new and not n_upd:
                        msg = "لا توجد مصوَّرات جديدة أو معدَّلة للمزامنة — كل الكتب المضافة محدثة بالفعل."
                    else:
                        parts_msg = []
                        if n_new:
                            parts_msg.append(f"رُبطت مصوَّرات جديدة لـ {n_new} كتاب:\n• " + "\n• ".join(res["new"][:15]))
                        if n_upd:
                            parts_msg.append(f"حُدّثت/بُدّلت مصوَّرات {n_upd} كتاب:\n• " + "\n• ".join(res["updated"][:15]))
                        msg = "\n\n".join(parts_msg)
                if n_new or n_upd:
                    root.after(0, lambda: notify_modified("تحديث مصوَّرات من القديمة"))
                root.after(0, lambda hdr=hdr, msg=msg: messagebox.showinfo(hdr, msg))
            except Exception as e:
                state["failed"] = True
                log(f"خطأ في تحديث مصوَّرات القديمة: {e}")
                root.after(0, lambda: messagebox.showerror("تحديث مصوَّرات القديمة", str(e)))
            finally:
                if sh is not None:
                    try:
                        sh.close()
                    except Exception:
                        pass
        run_thread(work, "تحديث المصوَّرات الجديدة من القديمة")

    def categories_window():
        """الأقسام المضافة: اضغط قسماً فتظهر كتبه وحده؛ وأنشئ وسمِّ واحذف، وانقل الكتب المحددة إلى قسم."""
        if not ensure_shamela_closed("الأقسام"):
            return
        win = tk.Toplevel(root)
        win.title("خادم الشاملة — الأقسام المضافة ونقل الكتب")
        win.geometry("1020x620")
        win.minsize(780, 480)
        sh = Shamela(log=log)
        body = ttk.Frame(win, padding=8)
        body.pack(fill="both", expand=True)
        body.columnconfigure(0, weight=3)
        body.columnconfigure(1, weight=2)
        body.rowconfigure(2, weight=1)
        ALL = None  # عنصر «كل الكتب المضافة» في أول قائمة الأقسام
        changed = [False]

        # ——— يمين: الأقسام (الضغط على قسم يعرض كتبه) ———
        ttk.Label(body, text="الأقسام — اضغط قسماً لتظهر كتبه:").grid(row=0, column=1, sticky="e")
        cat_frame = ttk.Frame(body)
        cat_frame.grid(row=2, column=1, sticky="nsew", padx=(8, 0))
        cat_frame.rowconfigure(0, weight=1)
        cat_frame.columnconfigure(0, weight=1)
        cat_list = ttk.Treeview(cat_frame, columns=("count", "name"), show="headings", selectmode="browse")
        cat_list.heading("count", text=rtl_text("العدد"), anchor="center")
        cat_list.heading("name", text=rtl_text("اسم القسم"), anchor="e")
        cat_list.column("count", width=75, minwidth=55, anchor="center", stretch=False)
        cat_list.column("name", width=230, minwidth=130, anchor="e", stretch=True)
        cat_scroll = ttk.Scrollbar(cat_frame, orient="vertical", command=cat_list.yview)
        cat_list.configure(yscrollcommand=cat_scroll.set)
        cat_list.grid(row=0, column=0, sticky="nsew")
        cat_scroll.grid(row=0, column=1, sticky="ns")
        cats = []

        def load_cats(select="keep"):
            if select == "keep":
                cur = cur_cat_id(); select = cur
            cats[:] = [(ALL, "كل الكتب المضافة", sh.db.execute(
                "SELECT COUNT(*) FROM book WHERE book_id >= ?", (CUSTOM_ID_START,)).fetchone()[0])] + custom_categories(sh)
            cat_list.delete(*cat_list.get_children())
            for i, (cid, name, n) in enumerate(cats):
                cat_list.insert("", "end", iid=str(i), values=(str(n), rtl_text(name)))
            idx = next((i for i, c in enumerate(cats) if c[0] == select), 0)
            iid = str(idx)
            cat_list.selection_set(iid)
            cat_list.focus(iid)
            cat_list.see(iid)
            v_target["values"] = [c[1] for c in cats[1:]]

        def cur_cat():
            sel = cat_list.selection()
            return cats[int(sel[0])] if sel else None

        def cur_cat_id():
            c = cur_cat()
            return c[0] if c else ALL

        def new_cat():
            name = _ask_arabic_string(win, "قسم جديد", "اسم القسم الجديد:", RtlEntry=RtlEntry)
            if name:
                try:
                    cid = add_custom_category(sh, name, log)
                    changed[0] = True
                    load_cats(cid)
                    load_books()
                except Exception as e:
                    messagebox.showerror("خطأ", str(e), parent=win)

        def rename_cat():
            c = cur_cat()
            if not c or c[0] is ALL:
                return
            name = _ask_arabic_string(win, "إعادة تسمية", "الاسم الجديد:", initialvalue=c[1], RtlEntry=RtlEntry)
            if name:
                try:
                    rename_custom_category(sh, c[0], name, log)
                    changed[0] = True
                    load_cats(c[0])
                    load_books()
                except Exception as e:
                    messagebox.showerror("خطأ", str(e), parent=win)

        def delete_cat():
            c = cur_cat()
            if not c or c[0] is ALL or not messagebox.askyesno("حذف قسم", f"حذف القسم «{c[1]}»؟", parent=win):
                return
            try:
                delete_custom_category(sh, c[0], log)
                changed[0] = True
                load_cats(ALL)
                load_books()
            except Exception as e:
                messagebox.showerror("خطأ", str(e), parent=win)

        cbar = ttk.Frame(body)
        cbar.grid(row=3, column=1, sticky="e", pady=6)
        ttk.Button(cbar, text="قسم جديد...", command=new_cat).pack(side="right", padx=3)
        ttk.Button(cbar, text="إعادة تسمية...", command=rename_cat).pack(side="right", padx=3)
        ttk.Button(cbar, text="حذف القسم", command=delete_cat).pack(side="right", padx=3)

        # ——— يسار: كتب القسم المختار ———
        lbl_books = ttk.Label(body, text="")
        lbl_books.grid(row=0, column=0, sticky="e")
        v_q = tk.StringVar()
        qrow = ttk.Frame(body)
        qrow.grid(row=1, column=0, sticky="ew", pady=4)
        qrow.columnconfigure(0, weight=1)
        RtlEntry(qrow, textvariable=v_q).grid(row=0, column=0, sticky="ew")
        ttk.Label(qrow, text="بحث:").grid(row=0, column=1, padx=4)
        bl_frame = ttk.Frame(body)
        bl_frame.grid(row=2, column=0, sticky="nsew")
        bl_frame.rowconfigure(0, weight=1)
        bl_frame.columnconfigure(0, weight=1)
        book_list = ttk.Treeview(bl_frame, columns=("cat", "name"), show="headings", selectmode="extended")
        book_list.heading("cat", text=rtl_text("القسم"), anchor="e")
        book_list.heading("name", text=rtl_text("اسم الكتاب"), anchor="e")
        book_list.column("cat", width=175, minwidth=90, anchor="e", stretch=False)
        book_list.column("name", width=300, minwidth=140, anchor="e", stretch=True)
        bl_scroll = ttk.Scrollbar(bl_frame, orient="vertical", command=book_list.yview)
        book_list.configure(yscrollcommand=bl_scroll.set)
        book_list.grid(row=0, column=0, sticky="nsew")
        bl_scroll.grid(row=0, column=1, sticky="ns")
        books = []

        def load_books(*_a):
            cid = cur_cat_id()
            names = {r[0]: r[1] for r in sh.db.execute("SELECT category_id, category_name FROM category")}
            q = _norm_key(v_q.get())
            sql = "SELECT book_id, book_name, book_category FROM book WHERE book_id >= ?"
            args = [CUSTOM_ID_START]
            if cid is not ALL:
                sql += " AND book_category = ?"
                args.append(cid)
            books[:] = [r for r in sh.db.execute(sql + " ORDER BY book_name", args).fetchall()
                        if not q or q in _norm_key(r[1])]
            book_list.delete(*book_list.get_children())
            for bid, name, cat in books:
                book_list.insert("", "end", iid=str(bid), values=(rtl_text(str(names.get(cat, cat))), rtl_text(name)))
            title = "كل الكتب المضافة" if cid is ALL else f"كتب القسم «{names.get(cid, cid)}»"
            lbl_books.configure(text=rtl_text(f"{title}: {len(books)} كتاباً — حدد كتاباً أو أكثر (Ctrl أو Shift)"))

        v_q.trace_add("write", load_books)
        cat_list.bind("<<TreeviewSelect>>", load_books)

        mbar = ttk.Frame(body)
        mbar.grid(row=3, column=0, sticky="ew", pady=6)
        v_target = ttk.Combobox(mbar, state="readonly", width=28)

        def move_selected():
            sel = book_list.selection()
            tname = v_target.get()
            target = next((c for c in cats[1:] if c[1] == tname), None)
            if not sel or not target:
                messagebox.showwarning("نقل", "حدد كتاباً أو أكثر، واختر القسم الذي تنقلها إليه.", parent=win)
                return
            if not messagebox.askyesno("نقل", f"نقل {len(sel)} كتاب إلى القسم «{target[1]}»؟", parent=win):
                return
            try:
                move_books_to_category(sh, [int(i) for i in sel], target[0], log)
                changed[0] = True
                load_cats()
                load_books()
            except Exception as e:
                messagebox.showerror("خطأ", str(e), parent=win)

        ttk.Button(mbar, text="انقل المحدد", command=move_selected).pack(side="right", padx=3)
        ttk.Label(mbar, text="إلى القسم:").pack(side="right", padx=3)
        v_target.pack(side="right", padx=3)

        def on_close():
            try:
                sh.close()
            except Exception:
                pass
            win.destroy()
            if changed[0]:
                refresh_categories()
                notify_modified("تعديل الأقسام أو نقل الكتب")
                def work():  # حفظ سريع لصفوف الكتب والأقسام في لقطة الاستعادة، في الخلفية
                    try:
                        update_snapshot_rows(log=log)
                    except Exception as e:
                        log(f"تنبيه: تعذر تحديث لقطة الاستعادة: {e} — شغّل «لقطة سريعة» من نافذة النسخ الاحتياطي")
                run_thread(work, "حفظ تغييرات الأقسام في اللقطة")
        win.protocol("WM_DELETE_WINDOW", on_close)
        ttk.Button(body, text="إغلاق", command=on_close).grid(row=4, column=0, columnspan=2, pady=4)
        load_cats(ALL)
        load_books()

    def clone_official_dialog():
        if not ensure_shamela_closed("اعتماد كتاب رسمي"):
            return
        sh_ro = Shamela(log=log)
        try:
            off_books = sh_ro.db.execute(
                "SELECT b.book_id, b.book_name, b.book_category, COALESCE(c.category_name, ''), "
                "COALESCE(a.author_name, ''), a.death_number "
                "FROM book b "
                "LEFT JOIN category c ON c.category_id = b.book_category "
                "LEFT JOIN author a ON a.author_id = b.main_author "
                "WHERE b.book_id < ? AND COALESCE(b.major_ondisk, 0) > 0 "
                "ORDER BY b.book_name",
                (CUSTOM_ID_START,),
            ).fetchall()
            all_cats = sh_ro.categories()
        finally:
            sh_ro.close()

        win = tk.Toplevel(root)
        win.title("خادم الشاملة — اعتماد كتاب من الشاملة ٤")
        win.geometry("980x640")
        win.minsize(780, 520)
        body = ttk.Frame(win, padding=10)
        body.pack(fill="both", expand=True)
        body.columnconfigure(0, weight=1)
        body.rowconfigure(2, weight=1)

        ttk.Label(
            body,
            text="اختر كتاباً رسمياً من الشاملة ٤ لاستنساخه طبق الأصل باسم جديد (معتمد) مع ربط مصوَّره، دون المساس بالكتاب الرسمي أو الشاملة الرسمية.",
            anchor="e", justify="right", wraplength=580, foreground=_THEME_ACCENT,
        ).grid(row=0, column=0, sticky="ew", pady=(0, 6))

        qrow = ttk.Frame(body)
        qrow.grid(row=1, column=0, sticky="ew", pady=(0, 6))
        qrow.columnconfigure(0, weight=1)
        v_q = tk.StringVar()
        RtlEntry(qrow, textvariable=v_q).grid(row=0, column=0, sticky="ew")
        ttk.Label(qrow, text="بحث (بالاسم أو المؤلف أو الرقم):").grid(row=0, column=1, padx=(8, 0))

        tframe = ttk.Frame(body)
        tframe.grid(row=2, column=0, sticky="nsew")
        tframe.rowconfigure(0, weight=1)
        tframe.columnconfigure(0, weight=1)
        tv = ttk.Treeview(tframe, columns=("id", "cat", "author", "name"), show="headings", selectmode="browse")
        tv.heading("id", text=rtl_text("الرقم"), anchor="center")
        tv.heading("cat", text=rtl_text("القسم"), anchor="e")
        tv.heading("author", text=rtl_text("المؤلف"), anchor="e")
        tv.heading("name", text=rtl_text("اسم الكتاب"), anchor="e")
        tv.column("id", width=70, minwidth=55, anchor="center", stretch=False)
        tv.column("cat", width=155, minwidth=90, anchor="e", stretch=False)
        tv.column("author", width=185, minwidth=100, anchor="e", stretch=False)
        tv.column("name", width=360, minwidth=160, anchor="e", stretch=True)
        tv_sb = ttk.Scrollbar(tframe, orient="vertical", command=tv.yview)
        tv.configure(yscrollcommand=tv_sb.set)
        tv.grid(row=0, column=0, sticky="nsew")
        tv_sb.grid(row=0, column=1, sticky="ns")

        by_id = {str(r[0]): r for r in off_books}
        index_rows = [(str(r[0]), _norm_key(r[1]), _norm_key(r[4]), r) for r in off_books]

        def fill_tree(*_a):
            q = _norm_key(v_q.get())
            tv.delete(*tv.get_children())
            shown = 0
            for sid, nk, ak, r in index_rows:
                if not q or q in nk or q in ak or q == sid:
                    tv.insert("", "end", iid=sid, values=(sid, rtl_text(r[3]), rtl_text(r[4]), rtl_text(r[1])))
                    shown += 1
                    if shown >= 500 and not q:
                        break
        v_q.trace_add("write", fill_tree)

        form = ttk.LabelFrame(body, text="بيانات النسخة المعتمدة الجديدة", padding=10)
        form.grid(row=3, column=0, sticky="ew", pady=(8, 6))
        form.columnconfigure(0, weight=1)

        v_new_name = tk.StringVar()
        v_new_cat = tk.StringVar()
        v_pdf_src = tk.StringVar()
        v_pdf_hint = tk.StringVar(value="")
        v_clone_nocopy = tk.BooleanVar(value=True)
        cat_labels = [c[1] for c in all_cats]
        selected_bid = [None]

        RtlEntry(form, textvariable=v_new_name).grid(row=0, column=0, sticky="ew", pady=3)
        ttk.Label(form, text="الاسم الجديد:", anchor="e").grid(row=0, column=1, sticky="e", padx=(10, 0), pady=3)

        cmb_new_cat = ttk.Combobox(form, textvariable=v_new_cat, values=cat_labels, state="readonly", justify="right")
        cmb_new_cat.grid(row=1, column=0, sticky="ew", pady=3)
        ttk.Label(form, text="القسم:", anchor="e").grid(row=1, column=1, sticky="e", padx=(10, 0), pady=3)

        pdf_row = ttk.Frame(form)
        pdf_row.grid(row=2, column=0, sticky="ew", pady=3)
        pdf_row.columnconfigure(0, weight=1)
        ttk.Entry(pdf_row, textvariable=v_pdf_src, justify="left").grid(row=0, column=0, sticky="ew", padx=(0, 6))
        ttk.Button(pdf_row, text="مجلد PDF...", command=lambda: _pick_pdf_dir()).grid(row=0, column=1, padx=2)
        ttk.Button(pdf_row, text="ملف PDF...", command=lambda: _pick_pdf_file()).grid(row=0, column=2, padx=2)
        ttk.Button(pdf_row, text="مسح", command=lambda: (v_pdf_src.set(""), v_pdf_hint.set(""))).grid(row=0, column=3, padx=2)
        ttk.Label(form, text="مصوَّر الكتاب (اختياري):", anchor="e").grid(row=2, column=1, sticky="e", padx=(10, 0), pady=3)

        lbl_hint = ttk.Label(form, textvariable=v_pdf_hint, anchor="e", foreground="#116611", font=("Tahoma", 9, "bold"))
        lbl_hint.grid(row=3, column=0, columnspan=2, sticky="e", pady=(0, 2))
        ttk.Checkbutton(
            form, text="ربط المصوَّرات دون نسخ إضافي لتوفير المساحة (ربط صلب)", variable=v_clone_nocopy
        ).grid(row=4, column=0, columnspan=2, sticky="e", pady=2)

        def _update_pdf_hint(p):
            if p and os.path.isdir(p):
                cnt = sum(1 for fn in os.listdir(p) if fn.lower().endswith(".pdf"))
                v_pdf_hint.set(rtl_text(f"تم العثور على {cnt} ملف PDF في المجلد المختار."))
            elif p and os.path.isfile(p):
                v_pdf_hint.set(rtl_text("تم اختيار ملف PDF واحد."))
            else:
                v_pdf_hint.set("")

        def _pick_pdf_dir():
            p = filedialog.askdirectory(title="اختر مجلد ملفات PDF للكتاب", parent=win)
            if p:
                p = os.path.normpath(p)
                v_pdf_src.set(p)
                _update_pdf_hint(p)

        def _pick_pdf_file():
            p = filedialog.askopenfilename(filetypes=[("PDF", "*.pdf")], parent=win)
            if p:
                p = os.path.normpath(p)
                v_pdf_src.set(p)
                _update_pdf_hint(p)

        def on_select(_e=None):
            sel = tv.selection()
            if not sel:
                return
            r = by_id.get(sel[0])
            if not r:
                return
            bid, bname, bcat, cname, aname, death = r
            selected_bid[0] = bid
            v_new_name.set(f"{bname} (معتمد)")
            if cname in cat_labels:
                v_new_cat.set(cname)
            elif cat_labels:
                v_new_cat.set(cat_labels[0])
            found_dir = find_official_pdf_dir(HOME, bname, aname, death)
            v_pdf_src.set(found_dir)
            if found_dir:
                cnt = sum(1 for fn in os.listdir(found_dir) if fn.lower().endswith(".pdf"))
                v_pdf_hint.set(rtl_text(f"تم العثور تلقائياً على مجلد المصوَّر ({cnt} ملف PDF) — لن تُمسّ النسخة الرسمية."))
            else:
                v_pdf_hint.set(rtl_text("لم يُعثر على مجلد PDF تلقائياً — يمكنك اختياره يدوياً أو تركه نصاً فقط."))

        tv.bind("<<TreeviewSelect>>", on_select)

        btns = ttk.Frame(body)
        btns.grid(row=4, column=0, sticky="ew")
        ttk.Button(btns, text="إغلاق", command=win.destroy).pack(side="left")

        def do_clone():
            if not ensure_shamela_closed("اعتماد كتاب رسمي", parent=win):
                return
            bid = selected_bid[0]
            if not bid:
                messagebox.showwarning("اعتماد كتاب رسمي", "اختر كتاباً من القائمة أولاً.", parent=win)
                return
            new_nm = v_new_name.get().strip()
            if not new_nm:
                messagebox.showwarning("اعتماد كتاب رسمي", "اكتب اسماً جديداً للكتاب.", parent=win)
                return
            cat_id = next((c[0] for c in all_cats if c[1] == v_new_cat.get()), None)
            if cat_id is None:
                messagebox.showwarning("اعتماد كتاب رسمي", "اختر القسم.", parent=win)
                return
            pdf_src = v_pdf_src.get().strip() or None
            lmode = "auto" if v_clone_nocopy.get() else "copy"
            if not messagebox.askyesno(
                "تأكيد اعتماد الكتاب",
                f"سيُستنسخ الكتاب الرسمي رقم {bid} طبق الأصل باسم:\n«{new_nm}»\n"
                f"داخل القسم: «{v_new_cat.get()}»\n"
                + (f"مع ربط المصوَّر من:\n{pdf_src}\n" if pdf_src else "بلا مصوَّر (نص فقط).\n")
                + "\nلن يُمسّ الكتاب الرسمي ولا نسختك الرسمية التي تتلقى التحديثات. متابعة؟",
                parent=win,
            ):
                return

            def work():
                sh = None
                try:
                    sh = Shamela(log=log)
                    res = sh.clone_official_book(bid, new_nm, cat_id, pdf_source=pdf_src, link_mode=lmode, backup=True)
                    def _done():
                        state["custom_books_count"] = state.get("custom_books_count", 0) + 1
                        refresh_categories()
                        notify_modified("اعتماد كتاب رسمي")
                        messagebox.showinfo(
                            "تم اعتماد الكتاب",
                            f"أُضيف الكتاب «{new_nm}» بنجاح برقم {res['book_id']}!\n"
                            f"• الصفحات المفهرسة: {res['pages']}\n"
                            f"• العناوين: {res['titles']}\n"
                            f"• ملفات PDF المربوطة: {res['pdfs']}",
                            parent=win,
                        )
                    root.after(0, _done)
                except Exception as e:
                    state["failed"] = True
                    log(f"خطأ في اعتماد الكتاب الرسمي: {e}")
                    root.after(0, lambda e=e: messagebox.showerror("خطأ", str(e), parent=win))
                finally:
                    if sh is not None:
                        sh.close()
            run_thread(work, f"اعتماد الكتاب «{new_nm}»")

        ttk.Button(
            btns, text="اعتماد وإضافة الكتاب الآن", style="Primary.TButton", cursor="hand2", command=do_clone
        ).pack(side="right")
        fill_tree()

    def backup_restore():
        win = tk.Toplevel(root)
        win.title("نسخ احتياطي / استعادة الكتب المضافة")
        win.geometry("520x240")
        ttk.Label(win, text="النسخ الاحتياطي يحفظ كل كتاب أضفته بنصه وبياناته،\n"
                            "فإن مسح تحديث من الشاملة الكتب المضافة أعدتها الاستعادة بنفس أرقامها وأقسامها.",
                  justify="right").pack(padx=10, pady=10)

        def do_backup():
            parent = filedialog.askdirectory(title="اختر مكان حفظ النسخة الاحتياطية")
            if not parent:
                return
            dest = os.path.join(parent, "shamela_custom_backup_" + datetime.datetime.now().strftime("%Y%m%d_%H%M%S"))

            def work():
                sh = None
                try:
                    sh = Shamela(log=log)
                    n = export_custom_books(sh, dest)
                    root.after(0, lambda: messagebox.showinfo(
                        "النسخ الاحتياطي", f"حفظ {n} كتاب في:\n{dest}", parent=win))
                except Exception as e:
                    state["failed"] = True
                    log(f"خطأ في النسخ الاحتياطي: {e}")
                    root.after(0, lambda: messagebox.showerror("خطأ", str(e), parent=win))
                finally:
                    if sh is not None:
                        sh.close()
            run_thread(work, "إنشاء نسخة احتياطية كاملة")

        def do_restore():
            src = filedialog.askdirectory(title="اختر مجلد النسخة الاحتياطية (الذي فيه backup.json)")
            if not src:
                return
            if not os.path.isfile(os.path.join(src, "backup.json")):
                messagebox.showwarning("تنبيه", "هذا المجلد ليس نسخة احتياطية (لا يوجد فيه backup.json)", parent=win)
                return
            if not messagebox.askyesno("تأكيد الاستعادة",
                                       "استعادة الكتب المضافة من هذه النسخة إلى الشاملة؟\n"
                                       "الكتب الموجودة أصلاً تتخطى ولا تكرر. تأكد أن برنامج الشاملة مغلق.", parent=win):
                return

            def work():
                sh = None
                try:
                    sh = Shamela(log=log)
                    ok, skip, fail = restore_custom_books(sh, src)
                    root.after(0, lambda: messagebox.showinfo(
                        "الاستعادة", f"أعيد {ok} كتاب، تخطي {skip} موجود أصلاً، فشل {fail}", parent=win))
                except Exception as e:
                    state["failed"] = True
                    log(f"خطأ في الاستعادة: {e}")
                    root.after(0, lambda: messagebox.showerror("خطأ", str(e), parent=win))
                finally:
                    if sh is not None:
                        sh.close()
            run_thread(work, "استعادة النسخة الاحتياطية")

        def do_snapshot():
            def work():
                sh = None
                try:
                    sh = Shamela(log=log)
                    n = snapshot_custom_books(sh, log=log)
                    root.after(0, lambda: messagebox.showinfo("لقطة", f"حُفظت لقطة {n} كتاب في custom_backup", parent=win))
                except Exception as e:
                    state["failed"] = True
                    log(f"خطأ في اللقطة: {e}")
                    root.after(0, lambda: messagebox.showerror("خطأ", str(e), parent=win))
                finally:
                    if sh is not None:
                        sh.close()
            run_thread(work, "حفظ لقطة سريعة")

        def do_after_update():
            if not os.path.isfile(os.path.join(SCRIPT_DIR, SNAPSHOT_DIR, "registry.json")):
                messagebox.showwarning("تنبيه", "لا توجد لقطة في custom_backup بعد", parent=win)
                return
            if not messagebox.askyesno("بعد تحديث الشاملة",
                    "إعادة الكتب المضافة كما كانت بأرقامها من آخر لقطة؟\n"
                    "السليم منها لا يمس. تأكد أن برنامج الشاملة مغلق.", parent=win):
                return

            def work():
                sh = None
                try:
                    sh = Shamela(log=log)
                    st = restore_after_update(sh, log=log)
                    root.after(0, lambda: messagebox.showinfo("بعد التحديث",
                        f"سليم {st.get('ok', 0)}، أعيد تسجيله {st.get('rows', 0)}، "
                        f"أعيدت إضافته {st.get('readded', 0)}، فشل {st.get('fail', 0)}", parent=win))
                except Exception as e:
                    state["failed"] = True
                    log(f"خطأ في الاستعادة بعد التحديث: {e}")
                    root.after(0, lambda: messagebox.showerror("خطأ", str(e), parent=win))
                finally:
                    if sh is not None:
                        sh.close()
            run_thread(work, "الاستعادة بعد التحديث")

        win.geometry("520x330")
        ttk.Button(win, text="بعد تحديث الشاملة: أعد الكتب المضافة كما كانت", command=do_after_update).pack(pady=6)
        ttk.Button(win, text="لقطة سريعة الآن (تتم آلياً بعد كل استيراد)", command=do_snapshot).pack(pady=6)
        ttk.Button(win, text="نسخة احتياطية كاملة في مجلد تختاره", command=do_backup).pack(pady=6)
        ttk.Button(win, text="استعادة من نسخة احتياطية كاملة", command=do_restore).pack(pady=6)

    def refresh_categories():
        sh_tmp = None
        try:
            sh_tmp = Shamela(log=log)
            categories[:] = sh_tmp.categories()
            names = [c[1] for c in categories]
            cmb_cat["values"] = names
        finally:
            if sh_tmp is not None:
                sh_tmp.close()

    def manage():
        win = tk.Toplevel(root)
        win.title("الكتب المضافة")
        win.geometry("880x560")
        win.minsize(720, 440)

        sh_list = Shamela(log=log)
        try:
            books = [
                dict(r)
                for r in sh_list.db.execute(
                    "SELECT b.book_id, b.book_name, a.author_name, "
                    "(CASE WHEN b.pdf_links IS NOT NULL THEN 1 ELSE 0 END) AS has_pdf "
                    "FROM book b LEFT JOIN author a ON a.author_id = b.main_author "
                    "WHERE b.book_id >= ? ORDER BY b.book_id",
                    (CUSTOM_ID_START,),
                )
            ]
        finally:
            sh_list.close()

        books_by_id = {str(b["book_id"]): b for b in books}

        top_bar = ttk.Frame(win, padding=(8, 8, 8, 4))
        top_bar.pack(fill="x")
        top_bar.columnconfigure(1, weight=1)
        v_search = tk.StringVar()
        v_nopdf_only = tk.BooleanVar(value=False)
        ttk.Checkbutton(top_bar, text="بلا مصوَّر فقط", variable=v_nopdf_only).grid(row=0, column=0, padx=(0, 10))
        RtlEntry(top_bar, textvariable=v_search).grid(row=0, column=1, sticky="ew")
        ttk.Label(top_bar, text="بحث (الكتاب أو المؤلف):").grid(row=0, column=2, padx=(8, 0))

        lbl_count = ttk.Label(win, text="", anchor="e")
        lbl_count.pack(fill="x", padx=8, pady=(0, 4))

        tree_frame = ttk.Frame(win)
        tree_frame.pack(fill="both", expand=True, padx=8, pady=(0, 8))
        tree_frame.rowconfigure(0, weight=1)
        tree_frame.columnconfigure(0, weight=1)

        tree = ttk.Treeview(tree_frame, columns=("id", "pdf", "author", "name"), show="headings", selectmode="extended")
        tree.heading("id", text=rtl_text("الرقم"), anchor="center")
        tree.heading("pdf", text=rtl_text("مصوَّر"), anchor="center")
        tree.heading("author", text=rtl_text("المؤلف"), anchor="e")
        tree.heading("name", text=rtl_text("اسم الكتاب"), anchor="e")
        tree.column("id", width=80, minwidth=70, anchor="center", stretch=False)
        tree.column("pdf", width=65, minwidth=55, anchor="center", stretch=False)
        tree.column("author", width=190, minwidth=110, anchor="e", stretch=False)
        tree.column("name", width=460, minwidth=200, anchor="e", stretch=True)

        scroll_y = ttk.Scrollbar(tree_frame, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=scroll_y.set)
        tree.grid(row=0, column=0, sticky="nsew")
        scroll_y.grid(row=0, column=1, sticky="ns")

        def _row_values(b):
            return (
                str(b["book_id"]),
                rtl_text("نعم") if b["has_pdf"] else "—",
                rtl_text(b["author_name"] or ""),
                rtl_text(b["book_name"]),
            )

        def refresh_tree(*_a):
            q_raw = v_search.get().strip()
            q = _norm_key(q_raw)
            only_nopdf = bool(v_nopdf_only.get())
            tree.delete(*tree.get_children())
            shown = 0
            for b in books:
                if only_nopdf and b["has_pdf"]:
                    continue
                if q_raw:
                    if not (q_raw in str(b["book_id"]) or (q and (q in _norm_key(b["book_name"]) or q in _norm_key(b["author_name"] or "")))):
                        continue
                tree.insert("", "end", iid=str(b["book_id"]), values=_row_values(b))
                shown += 1
            lbl_count.configure(text=rtl_text(f"المعروض: {shown} من {len(books)} كتاباً — حدد كتاباً أو أكثر بـ Ctrl أو Shift"))

        v_search.trace_add("write", refresh_tree)
        v_nopdf_only.trace_add("write", refresh_tree)
        refresh_tree()

        def _selected_books():
            return [books_by_id[iid] for iid in tree.selection() if iid in books_by_id]

        def _refresh_row(b):
            iid = str(b["book_id"])
            if tree.exists(iid):
                tree.item(iid, values=_row_values(b))

        def select_all():
            tree.selection_set(tree.get_children())

        def delete():
            chosen = _selected_books()
            if not chosen:
                return
            if state["busy"]:
                messagebox.showinfo("جاري العمل", "توجد عملية أخرى قيد التنفيذ حالياً، انتظر حتى تنتهي.", parent=win)
                return
            names = "\n".join("• " + b["book_name"] for b in chosen[:10])
            if len(chosen) > 10:
                names += f"\n... و{len(chosen) - 10} كتاب آخر"
            if not messagebox.askyesno("حذف جماعي سريع",
                                       f"حذف {len(chosen)} كتاب نهائياً من الشاملة؟\n{names}\n\n"
                                       "سيتم الحذف دفعة واحدة في الخلفية دون تجميد النافذة.", parent=win):
                return
            ids = [b["book_id"] for b in chosen]
            id_set = set(ids)
            btn_del.configure(state="disabled")

            def work():
                sh = None
                try:
                    sh = Shamela(log=log)
                    res = sh.delete_books_batch(
                        ids, backup=True, delete_pdfs=True,
                        progress=lambda a, b, nm: root.after(0, lambda a=a, b=b, nm=nm: set_progress(a, b, nm)),
                    )
                    try:
                        update_snapshot_rows(home=HOME, log=log)
                    except Exception:
                        pass
                    def _done_ui():
                        for bid in id_set:
                            books_by_id.pop(str(bid), None)
                        books[:] = [x for x in books if x["book_id"] not in id_set]
                        state["custom_books_count"] = max(0, state.get("custom_books_count", 0) - res["deleted"])
                        notify_modified("حذف كتب مضافة")
                        refresh_categories()
                        if win.winfo_exists():
                            refresh_tree()
                            btn_del.configure(state="normal")
                        messagebox.showinfo(
                            "تم الحذف السريع",
                            f"تم حذف {res['deleted']} كتاباً دفعة واحدة.\n"
                            f"مؤلفون أُزيلوا لعدم بقاء كتب لهم: {res['authors']}\n"
                            f"مجلدات مصوَّرات أُزيلت: {res['pdf_dirs']}",
                            parent=win if win.winfo_exists() else root,
                        )
                    root.after(0, _done_ui)
                except Exception as e:
                    state["failed"] = True
                    log(f"خطأ في الحذف الجماعي: {e}")
                    def _err_ui(e=e):
                        if win.winfo_exists():
                            btn_del.configure(state="normal")
                        messagebox.showerror("خطأ", str(e), parent=win if win.winfo_exists() else root)
                    root.after(0, _err_ui)
                finally:
                    if sh is not None:
                        sh.close()
            run_thread(work, f"حذف {len(ids)} كتاباً دفعة واحدة")

        def link_selected():
            chosen = _selected_books()
            if not chosen:
                return
            b = chosen[0]
            pdf = filedialog.askopenfilename(filetypes=[("PDF", "*.pdf")], parent=win)
            if not pdf:
                return
            mode = "auto" if v_nocopy.get() else "copy"
            sh = Shamela(log=log)
            try:
                dest = link_book_pdf(sh, b["book_id"], pdf, 1, log=log, link_mode=mode)
                b["has_pdf"] = 1
                _refresh_row(b)
                update_snapshot_rows(home=HOME, log=log)
                notify_modified("ربط مصوَّر")
                messagebox.showinfo("تم الربط", f"تم ربط PDF بـ«{b['book_name']}»:\n{dest}", parent=win)
            except Exception as e:
                messagebox.showerror("خطأ", str(e), parent=win)
            finally:
                sh.close()

        def auto_link_selected():
            chosen = _selected_books()
            if not chosen:
                return
            root_dir = load_settings().get("old_pdf_root", "")
            if not root_dir:
                root_dir = filedialog.askdirectory(title="مجلد PDF الشاملة القديمة", parent=win) or ""
                if root_dir:
                    s = load_settings()
                    s["old_pdf_root"] = root_dir
                    save_settings(s)
            if not root_dir:
                return
            win.configure(cursor="watch")
            win.update_idletasks()
            try:
                index = build_old_pdf_index(root_dir, log=log)
                sh = Shamela(log=log)
                mode = "auto" if v_nocopy.get() else "copy"
                ok, missing, failed = 0, [], []
                try:
                    for b in chosen:
                        found = find_old_pdfs(index, b["book_name"], b["author_name"])
                        if not found:
                            missing.append(b["book_name"])
                            continue
                        try:
                            link_book_pdfs(sh, b["book_id"], found, 1, log=log, link_mode=mode, clean_stale=True)
                            b["has_pdf"] = 1
                            _refresh_row(b)
                            ok += 1
                        except Exception as e:
                            failed.append(f"{b['book_name']}: {e}")
                    if ok:
                        update_snapshot_rows(home=HOME, log=log)
                        notify_modified("ربط مصوَّرات تلقائياً")
                finally:
                    sh.close()
            finally:
                win.configure(cursor="")
            msg = f"ربط تلقائي: نجح {ok} من {len(chosen)} كتاب."
            if missing:
                msg += "\nلم يعثر على PDF: " + "، ".join(missing[:10])
            if failed:
                msg += "\nفشل: " + "\n".join(failed[:5])
            messagebox.showinfo("بحث وربط تلقائي", msg, parent=win)

        def link_folder_selected():
            chosen = _selected_books()
            if not chosen:
                return
            b = chosen[0]
            folder = filedialog.askdirectory(title="اختر مجلد PDF الكتاب (بأجزائه)", parent=win)
            if not folder:
                return
            found = scan_pdf_folder(folder)
            if not found:
                messagebox.showwarning("تنبيه", "لا ملفات PDF في هذا المجلد", parent=win)
                return
            # حماية: تحذير واضح عند اختلاف كبير بين عدد ملفات المجلد وعدد أجزاء الكتاب
            db_parts_n = _count_book_parts(HOME, b["book_id"])
            if (db_parts_n > 0 and len(found) > db_parts_n + 2) or (db_parts_n == 1 and len(found) > 2):
                if not messagebox.askyesno(
                    "تنبيه اختلاف عدد المجلدات",
                    f"الكتاب «{b['book_name']}» يحتوي على {db_parts_n} جزء في النص،\n"
                    f"بينما المجلد الذي اخترته يحتوي على {len(found)} ملف PDF!\n\n"
                    "قد يكون هذا المجلد يخص كتاباً آخر.\nهل أنت متأكد أنك تريد المتابعة وربطه بهذا الكتاب؟",
                    parent=win,
                ):
                    return
            mode = "auto" if v_nocopy.get() else "copy"
            sh = Shamela(log=log)
            try:
                dest = link_book_pdfs(sh, b["book_id"], found, 1, log=log, link_mode=mode, clean_stale=True)
                b["has_pdf"] = 1
                _refresh_row(b)
                update_snapshot_rows(home=HOME, log=log)
                notify_modified("ربط مجلد مصوَّر")
                messagebox.showinfo("تم الربط", f"ربط {len(found)} ملف PDF (الأجزاء بترتيبها) بـ«{b['book_name']}»\nإلى:\n{dest}", parent=win)
            except Exception as e:
                messagebox.showerror("خطأ", str(e), parent=win)
            finally:
                sh.close()

        def rename_selected():
            if not ensure_shamela_closed("إعادة التسمية", parent=win):
                return
            chosen = _selected_books()
            if not chosen:
                return
            b = chosen[0]
            new_nm = _ask_arabic_string(
                win, "إعادة تسمية كتاب", "الاسم الجديد للكتاب:",
                initialvalue=b["book_name"], RtlEntry=RtlEntry,
            )
            if not new_nm or new_nm.strip() == b["book_name"]:
                return
            sh = Shamela(log=log)
            try:
                res = sh.rename_custom_books([(b["book_id"], new_nm.strip())], backup=True)
                if res["renamed"]:
                    final_nm = res["renamed"][0][2]
                    b["book_name"] = final_nm
                    _refresh_row(b)
                    notify_modified("إعادة تسمية كتاب")
                    messagebox.showinfo(
                        "تمت إعادة التسمية",
                        f"تغيّر اسم الكتاب وفهرس البحث ومجلد المصوَّر إلى:\n«{final_nm}»",
                        parent=win,
                    )
            except Exception as e:
                messagebox.showerror("خطأ", str(e), parent=win)
            finally:
                sh.close()

        btn_bar = ttk.Frame(win, padding=(8, 0, 8, 8))
        btn_bar.pack(fill="x")
        ttk.Button(btn_bar, text="ربط PDF بالمحدد", command=link_selected).pack(side="right", padx=4)
        ttk.Button(btn_bar, text="ربط مجلد PDF بالمحدد", command=link_folder_selected).pack(side="right", padx=4)
        ttk.Button(btn_bar, text="بحث وربط تلقائي من القديمة", command=auto_link_selected).pack(side="right", padx=4)
        ttk.Button(btn_bar, text="إعادة تسمية المحدد", command=rename_selected).pack(side="right", padx=4)
        btn_del = ttk.Button(btn_bar, text="حذف المحددة", command=delete)
        btn_del.pack(side="left", padx=4)
        ttk.Button(btn_bar, text="تحديد الكل", command=select_all).pack(side="left", padx=4)

    # =========================================================================
    # اللسان 1: البدء السريع — الشاملة القديمة (داخل ScrollableFrame)
    # =========================================================================
    tab_old_wrap = ScrollableFrame(nb, padding=8)
    nb.add(tab_old_wrap, text="  البدء السريع — الشاملة القديمة  ")
    tab_old = tab_old_wrap.inner

    # شريط التوجيه الذكي الملوّن للمبتدئ
    banner_frame = tk.Frame(tab_old, bg="#e8f4fd", highlightthickness=1, highlightbackground="#90caf9", padx=12, pady=8)
    banner_frame.grid(row=0, column=0, sticky="ew", pady=(0, 8))
    banner_frame.columnconfigure(1, weight=1)
    banner_action_cb = [refresh_status]
    btn_banner = ttk.Button(banner_frame, text="تحديث الحالة", command=lambda: banner_action_cb[0]())
    btn_banner.grid(row=0, column=0, sticky="w", padx=(0, 12))
    lbl_banner = tk.Label(
        banner_frame,
        text=rtl_text("جاري فحص حالة النسخة ..."),
        bg="#e8f4fd",
        fg="#0b5394",
        font=("Tahoma", 11, "bold"),
        anchor="e",
        justify="right",
        wraplength=560,
    )
    lbl_banner.grid(row=0, column=1, sticky="ew")
    _bind_auto_wrap(
        banner_frame, [lbl_banner],
        reserve_fn=lambda: (btn_banner.winfo_reqwidth() + 48) if btn_banner.winfo_ismapped() else 36,
    )

    def notify_modified(reason=""):
        mark_vault_dirty(reason, home=HOME)
        state["vault_dirty"] = True
        state["vault_dirty_reason"] = str(reason or "")
        state["session_modified"] = True
        refresh_vault_info()
        update_guided_banner()

    def update_guided_banner():
        if state["shamela_running"]:
            bg, bd, fg = "#fde8e8", "#f5a6a6", "#9b1c1c"
            msg = "تنبيه: الشاملة مفتوحة الآن — أغلق برنامج الشاملة أولاً قبل البدء"
            btn_txt, cb = "تحديث الحالة", refresh_status
            show_btn = True
        elif state["fw_blocked"] is False:
            bg, bd, fg = "#fde8e8", "#f5a6a6", "#9b1c1c"
            msg = "الخطوة ١: أغلِق الإنترنت عن الشاملة لمنع التحديث التلقائي من حذف كتبك"
            btn_txt, cb = "اضغط هنا لغلق الإنترنت عن الشاملة", lambda: fw_action(True)
            show_btn = True
        elif state.get("vault_dirty"):
            bg, bd, fg = "#fff8e1", "#f5c16c", "#8a4b00"
            msg = "تذكير: أضفتَ أو عدّلتَ كتباً/مصوَّرات بعد آخر حفظ — يُنصَح بحفظ نسخة احتياطية الآن"
            btn_txt, cb = "حفظ كتبك المضافة الآن", lambda: (nb.select(tab_mng_wrap), do_vault_save())
            show_btn = True
        elif state["fw_blocked"] is True:
            bg, bd, fg = "#e8f5e9", "#a5d6a7", "#1b5e20"
            msg = "الخطوة ٢: اختر ما تريد إضافته للشاملة بالأسفل، ثم اضغط على «بدء الاستيراد الآن»."
            btn_txt, cb = "", refresh_status
            show_btn = False
        elif state["fw_blocked"] is None and state["mirror_exists"] is None:
            bg, bd, fg = "#e8f4fd", "#90caf9", "#0b5394"
            msg = "جاري فحص حالة النسخة والإنترنت ..."
            btn_txt, cb = "", refresh_status
            show_btn = False
        else:
            bg, bd, fg = "#e8f5e9", "#a5d6a7", "#1b5e20"
            msg = "الخطوة ٢: اختر ما تريد إضافته للشاملة بالأسفل، ثم اضغط على «بدء الاستيراد الآن»."
            btn_txt, cb = "", refresh_status
            show_btn = False
        banner_frame.configure(bg=bg, highlightbackground=bd)
        lbl_banner.configure(text=rtl_text(msg), bg=bg, fg=fg)
        banner_action_cb[0] = cb
        if show_btn:
            btn_banner.configure(text=rtl_text(btn_txt))
            btn_banner.grid()
        else:
            btn_banner.grid_remove()
        bw = banner_frame.winfo_width()
        if bw > 80:
            res = (btn_banner.winfo_reqwidth() + 48) if show_btn else 36
            lbl_banner.configure(wraplength=min(580, max(160, bw - res)))

    def refresh_drive_warning():
        old_p = load_settings().get("old_pdf_root") or mv_root.get().strip()
        old_d = _drive_letter(old_p)
        new_d = _drive_letter(HOME)
        if old_d and new_d and old_d != new_d:
            v_drive_warn.set(rtl_text(
                f"تنبيه: الشاملة القديمة على القرص ({old_d}) والشاملة الجديدة على القرص ({new_d}) "
                "— يُفضَّل وضعهما على نفس القرص لتوفير المساحة وتسريع الربط."
            ))
            lbl_drive_warn.grid()
        else:
            v_drive_warn.set("")
            lbl_drive_warn.grid_remove()

    # مجلد الشاملة القديمة
    lf_old_src = ttk.LabelFrame(tab_old, text="١ - مجلد الشاملة القديمة", padding=10)
    lf_old_src.grid(row=1, column=0, sticky="ew", pady=(0, 8))
    lf_old_src.columnconfigure(1, weight=1)

    def browse_mega_root():
        p = filedialog.askdirectory(title="مجلد الشاملة القديمة الرئيس (فيه Books وFiles)")
        if p:
            mv_root.set(os.path.normpath(p))
            state["old_cats_cache"] = None
            state["selected_old_cats"] = {}
            _update_sel_cats_summary()
            save_mega_settings()
            refresh_drive_warning()

    ttk.Button(lf_old_src, text="استعراض...", command=browse_mega_root).grid(row=0, column=0, padx=(0, 8))
    ttk.Entry(lf_old_src, textvariable=mv_root, justify="left").grid(row=0, column=1, sticky="ew")
    lbl_drive_warn = ttk.Label(
        lf_old_src, textvariable=v_drive_warn, foreground="#b45309",
        anchor="e", justify="right", font=("Tahoma", 10, "bold"),
    )
    lbl_drive_warn.grid(row=1, column=0, columnspan=2, sticky="e", pady=(4, 0))
    refresh_drive_warning()

    # 5 خيارات حصرية
    lf_mega = ttk.LabelFrame(tab_old, text="٢ - اختر ما تريد إضافته (خيار واحد فقط)", padding=10)
    lf_mega.grid(row=2, column=0, sticky="ew", pady=(0, 8))
    lf_mega.columnconfigure(0, weight=1)

    for idx_r, (val, txt) in enumerate((
        ("all_with_pdf", "أضف كل كتب الشاملة النصية بلا استثناء مع إضافة المصوَّرات المتوفرة"),
        ("all_no_pdf", "أضف كل كتب الشاملة من غير المصوَّرات (نص فقط)"),
        ("mutamad_all", "أضف كل الكتب المكتوب أمامها «معتمد» (بالمصوَّرات وبغير المصوَّرات)"),
        ("mutamad_pdf", "أضف الكتب المكتوب أمامها «معتمد» التي لها مصوَّرات فقط"),
        ("selected_cats", "أضف أقساماً محددة فقط"),
    )):
        ttk.Radiobutton(lf_mega, text=txt, value=val, variable=mv_mode).grid(
            row=idx_r, column=0, sticky="e", pady=2
        )

    sel_cats_row = ttk.Frame(lf_mega)
    sel_cats_row.grid(row=5, column=0, sticky="ew", padx=(0, 22), pady=(2, 4))
    sel_cats_row.columnconfigure(0, weight=1)
    ttk.Label(sel_cats_row, textvariable=v_sel_cats_summary, anchor="e", foreground="#0b5394").grid(
        row=0, column=0, sticky="e", padx=(0, 8)
    )
    ttk.Button(
        sel_cats_row,
        text="اختيار الأقسام من الشاملة القديمة...",
        command=pick_old_categories,
    ).grid(row=0, column=1, sticky="e")

    def _toggle_cats_row(*_a):
        if mv_mode.get() == "selected_cats":
            sel_cats_row.grid()
        else:
            sel_cats_row.grid_remove()

    mv_mode.trace_add("write", _toggle_cats_row)
    _toggle_cats_row()

    ttk.Separator(lf_mega, orient="horizontal").grid(row=6, column=0, sticky="ew", pady=6)
    ttk.Checkbutton(
        lf_mega, text="توزيع كل كتاب على قسمه الأصلي في الشاملة القديمة", variable=mv_old_cats
    ).grid(row=7, column=0, sticky="e", pady=1)
    ttk.Checkbutton(
        lf_mega, text="ربط المصوَّرات دون نسخ إضافي لتوفير المساحة (ربط صلب)", variable=v_nocopy
    ).grid(row=8, column=0, sticky="e", pady=1)
    ttk.Checkbutton(
        lf_mega, text="تجاوز الكتب المكررة نصياً (نفس الطبعة وإن اختلف الاسم — اختياري)", variable=mv_skip_content_dup
    ).grid(row=9, column=0, sticky="e", pady=1)

    pfx_row = ttk.Frame(lf_mega)
    pfx_row.grid(row=10, column=0, sticky="e", pady=(4, 2))
    ttk.Label(pfx_row, text="وسم/بادئة لأسماء الكتب المضافة (اختياري):").pack(side="right", padx=(6, 0))
    ttk.Combobox(pfx_row, textvariable=mv_name_prefix, values=("", "◆", "(حم)", "(وقفية)", "(ديوان)"), width=16).pack(side="right", padx=(6, 0))
    ttk.Label(pfx_row, text="(اتركه فارغاً بلا وسم، أو اكتب أي رمز/كلمة)", foreground="#555").pack(side="right")

    mega_btns = ttk.Frame(lf_mega)
    mega_btns.grid(row=11, column=0, sticky="e", pady=(8, 2))
    ttk.Button(mega_btns, text="بدء الاستيراد الآن", style="Primary.TButton", cursor="hand2", command=do_mega_start).pack(side="right", padx=(8, 0))
    ttk.Button(mega_btns, text="معاينة العدد قبل البدء (فحص أولي)", command=do_mega_scan).pack(side="right")

    def sync_old_names_dialog():
        if not ensure_shamela_closed("مزامنة أسماء الكتب"):
            return
        root.configure(cursor="watch")
        root.update_idletasks()
        sh_ro = None
        try:
            sh_ro = Shamela(log=log)
            changes = scan_old_name_changes(sh_ro)
        except Exception as e:
            root.configure(cursor="")
            messagebox.showerror("مزامنة أسماء الكتب", str(e))
            return
        finally:
            if sh_ro is not None:
                sh_ro.close()
        root.configure(cursor="")
        if not changes:
            messagebox.showinfo(
                "مزامنة أسماء الكتب",
                "أسماء كل الكتب المضافة مطابقة تماماً للشاملة القديمة — لا توجد تغييرات.",
            )
            return

        win = tk.Toplevel(root)
        win.title("خادم الشاملة — مزامنة أسماء الكتب من القديمة")
        win.geometry("960x560")
        win.minsize(720, 420)
        body = ttk.Frame(win, padding=10)
        body.pack(fill="both", expand=True)
        body.columnconfigure(0, weight=1)
        body.rowconfigure(1, weight=1)
        ttk.Label(
            body,
            text=f"وُجدت {len(changes)} كتب تغيّرت أسماؤها في الشاملة القديمة — حدد ما تريد تحديث اسمه وفهرسه ومجلد مصوَّره:",
            anchor="e", justify="right", foreground=_THEME_ACCENT,
        ).grid(row=0, column=0, sticky="ew", pady=(0, 6))

        tframe = ttk.Frame(body)
        tframe.grid(row=1, column=0, sticky="nsew")
        tframe.rowconfigure(0, weight=1)
        tframe.columnconfigure(0, weight=1)
        tv = ttk.Treeview(tframe, columns=("id", "new", "old"), show="headings", selectmode="extended")
        tv.heading("id", text=rtl_text("الرقم"), anchor="center")
        tv.heading("new", text=rtl_text("الاسم الجديد (من القديمة)"), anchor="e")
        tv.heading("old", text=rtl_text("الاسم الحالي (في الجديدة)"), anchor="e")
        tv.column("id", width=85, minwidth=65, anchor="center", stretch=False)
        tv.column("new", width=380, minwidth=150, anchor="e", stretch=True)
        tv.column("old", width=380, minwidth=150, anchor="e", stretch=True)
        sb = ttk.Scrollbar(tframe, orient="vertical", command=tv.yview)
        tv.configure(yscrollcommand=sb.set)
        tv.grid(row=0, column=0, sticky="nsew")
        sb.grid(row=0, column=1, sticky="ns")

        by_iid = {}
        for bid, old_nm, new_nm, _ob in changes:
            iid = str(bid)
            by_iid[iid] = (bid, new_nm)
            tv.insert("", "end", iid=iid, values=(iid, rtl_text(new_nm), rtl_text(old_nm)))
        tv.selection_set(tv.get_children())

        bar = ttk.Frame(body)
        bar.grid(row=2, column=0, sticky="ew", pady=(8, 0))
        ttk.Button(bar, text="إغلاق", command=win.destroy).pack(side="left")
        ttk.Button(bar, text="تحديد الكل", command=lambda: tv.selection_set(tv.get_children())).pack(side="left", padx=6)

        def apply_renames():
            sel = tv.selection()
            if not sel:
                messagebox.showwarning("مزامنة الأسماء", "حدد كتاباً واحداً على الأقل.", parent=win)
                return
            pairs = [by_iid[i] for i in sel if i in by_iid]
            win.destroy()

            def work():
                sh = None
                try:
                    sh = Shamela(log=log)
                    res = sh.rename_custom_books(pairs, backup=True, allow_same_norm_key=True)
                    n_ren = len(res["renamed"])
                    n_dir = res["pdf_dirs_renamed"]
                    if n_ren:
                        root.after(0, lambda: notify_modified("مزامنة أسماء الكتب"))
                    root.after(0, lambda: messagebox.showinfo(
                        "تمت مزامنة الأسماء",
                        f"حُدّثت أسماء {n_ren} كتاب بنجاح في الشاملة الجديدة وفهرس البحث.\n"
                        f"• مجلدات PDF التي أُعيدت تسميتها: {n_dir}",
                    ))
                except Exception as e:
                    state["failed"] = True
                    log(f"خطأ في مزامنة أسماء الكتب: {e}")
                    root.after(0, lambda e=e: messagebox.showerror("خطأ", str(e)))
                finally:
                    if sh is not None:
                        sh.close()
            run_thread(work, f"مزامنة أسماء {len(pairs)} كتاباً من القديمة")

        ttk.Button(
            bar, text="تطبيق الأسماء الجديدة على المحدد", style="Primary.TButton", cursor="hand2", command=apply_renames
        ).pack(side="right")

    # قسم تحديث المصورات والأسماء أسفل الشاشة الرئيسة مباشرة
    lf_pdfs = ttk.LabelFrame(tab_old, text="٣ - تحديث المصوَّرات والأسماء من القديمة", padding=10)
    lf_pdfs.grid(row=3, column=0, sticky="ew", pady=(0, 4))
    lf_pdfs.columnconfigure(0, weight=1)
    lbl_pdf_desc = ttk.Label(
        lf_pdfs,
        text="إذا أضفتَ مصوَّراً جديداً أو عدّلتَ/بدّلتَ مصوَّر كتاب في الشاملة القديمة، اضغط هنا ليُحدَّث فوراً في الجديدة دون حذف الكتاب.",
        anchor="e", justify="right", wraplength=420,
    )
    lbl_pdf_desc.grid(row=0, column=0, sticky="ew", padx=(0, 10), pady=2)
    btn_pdf_sync = ttk.Button(
        lf_pdfs, text="تحديث وتبديل المصوَّرات من القديمة", width=32, command=do_sync_old_pdfs
    )
    btn_pdf_sync.grid(row=0, column=1, sticky="e", pady=2)
    lbl_name_desc = ttk.Label(
        lf_pdfs,
        text="إذا عدّلتَ اسم كتاب أو حذفتَ كلمة «معتمد» من اسمه في الشاملة القديمة، اضغط هنا ليُحدَّث اسمه وفهرس البحث ومجلد المصوَّر في الجديدة فوراً.",
        anchor="e", justify="right", wraplength=420,
    )
    lbl_name_desc.grid(row=1, column=0, sticky="ew", padx=(0, 10), pady=(6, 2))
    btn_name_sync = ttk.Button(
        lf_pdfs, text="مزامنة أسماء الكتب من القديمة", width=32, command=sync_old_names_dialog
    )
    btn_name_sync.grid(row=1, column=1, sticky="e", pady=(6, 2))
    _bind_auto_wrap(lf_pdfs, [lbl_pdf_desc, lbl_name_desc], reserve_fn=lambda: btn_pdf_sync.winfo_reqwidth() + 44)

    # =========================================================================
    # اللسان 2: الحماية والإنترنت والإدارة (داخل ScrollableFrame)
    # =========================================================================
    tab_mng_wrap = ScrollableFrame(nb, padding=8)
    nb.add(tab_mng_wrap, text="  الحماية والإنترنت والإدارة  ")
    tab_mng = tab_mng_wrap.inner

    lf_fast = ttk.LabelFrame(tab_mng, text="الحماية والنسخ الاحتياطي والاستعادة الفورية", padding=10)
    lf_fast.grid(row=0, column=0, sticky="ew", pady=(0, 8))
    lf_fast.columnconfigure(0, weight=1)

    v_vault_info = tk.StringVar(value=rtl_text("جاري فحص النسخة المحفوظة ..."))
    v_vault_path = tk.StringVar()
    lbl_vault_info = ttk.Label(lf_fast, textvariable=v_vault_info, anchor="e", justify="right", font=("Tahoma", 11, "bold"), wraplength=500)
    lbl_vault_info.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, 2))
    _bind_auto_wrap(lf_fast, [lbl_vault_info], reserve_fn=36)

    vault_path_row = ttk.Frame(lf_fast)
    vault_path_row.grid(row=1, column=0, columnspan=2, sticky="e", pady=(0, 6))
    ttk.Label(vault_path_row, textvariable=v_vault_path, foreground="#555555", justify="left").pack(side="left", padx=(0, 6))
    ttk.Label(vault_path_row, text="مسار الحفظ:", foreground="#555555").pack(side="left")

    def _apply_vault_info(info):
        state["mirror_exists"] = bool(info["exists"])
        dirty, d_reason, _d_at = get_vault_dirty()
        if state.get("session_modified"):
            dirty = True
        state["vault_dirty"] = dirty
        if d_reason:
            state["vault_dirty_reason"] = d_reason
        v_vault_path.set("\u200E" + info["path"])
        if info["exists"]:
            sz_txt = f" — الحجم: {info['size_text']}" if info.get("size_text") else ""
            cnt_txt = f" ({info['book_count']} كتاباً مضافاً)" if info.get("book_count") is not None else ""
            if dirty:
                v_vault_info.set(rtl_text(
                    f"آخر حفظ: {info.get('created_at') or 'غير معروف'}{cnt_txt}{sz_txt} — تنبيه: لديك تعديلات غير محفوظة (اضغط «حفظ كتبك المضافة الآن»)"
                ))
                lbl_vault_info.configure(foreground="#b45309")
            else:
                v_vault_info.set(rtl_text(f"آخر حفظ: {info.get('created_at') or 'غير معروف'}{cnt_txt}{sz_txt}"))
                lbl_vault_info.configure(foreground="#116611")
        else:
            v_vault_info.set(rtl_text("لا توجد نسخة محفوظة بعد — اضغط «حفظ كتبك المضافة الآن» أولاً"))
            lbl_vault_info.configure(foreground="#aa5500")
        update_guided_banner()

    def refresh_vault_info():
        def _bg():
            info = custom_vault_info(home=HOME)
            root.after(0, lambda: _apply_vault_info(info))
        threading.Thread(target=_bg, daemon=True).start()

    refresh_mirror_info = refresh_vault_info

    def do_vault_restore():
        if not ensure_shamela_closed("الاستعادة"):
            return
        vdir = vault_dir_path(HOME)
        info = custom_vault_info(vault_dir=vdir, home=HOME)
        if not info["exists"]:
            picked = filedialog.askdirectory(
                title="اختر مجلد نسخة الكتب المضافة (الذي يحتوي على manifest.json)",
                initialdir=os.path.dirname(vdir) if os.path.isdir(os.path.dirname(vdir)) else None,
            )
            if not picked:
                return
            vdir = os.path.normpath(picked)
            info = custom_vault_info(vault_dir=vdir, home=HOME)
            if not info["exists"]:
                messagebox.showerror(
                    "الاستعادة",
                    f"المجلد المختار لا يحتوي على نسخة صالحة للكتب المضافة:\n{vdir}"
                )
                return
        cnt_line = f"\nعدد الكتب المضافة فيها: {info['book_count']}" if info.get("book_count") is not None else ""
        sz_line = f"\nحجم النسخة: {info['size_text']}" if info.get("size_text") else ""
        if not messagebox.askyesno(
            "تأكيد الاستعادة",
            f"استعادة كتبك المضافة الآن في ثوانٍ مع إبقاء تحديثات الشاملة الجديدة 100%؟\n"
            f"تاريخ الحفظ: {info.get('created_at') or 'غير معروف'}{cnt_line}{sz_line}\n"
            "لن تُمسّ الكتب الرسمية ولا ملاحظاتك في مجلد user."
        ):
            return

        def work():
            try:
                res = restore_custom_vault(
                    HOME, vault_dir=vdir, log=log,
                    progress=lambda c, t, s, f: root.after(0, lambda c=c, t=t, s=s, f=f: set_copy_progress(c, t, s, f)),
                    cancel_event=state.get("cancel_event"),
                )
                root.after(0, refresh_categories)
                root.after(0, refresh_vault_info)
                mode_ar = "دمج فوري مباشر" if res.get("mode") == "fast_merge" else "إعادة فهرسة تلقائية (لتغيّر جيل الفهرس)"
                root.after(0, lambda: messagebox.showinfo(
                    "تمت الاستعادة",
                    f"تمت استعادة {res['book_count']} كتاباً مضافاً بنجاح.\n"
                    f"الطريقة: {mode_ar}\n"
                    "تم الحفاظ على كل الكتب والتحديثات الرسمية للشاملة الجديدة.\nيمكنك فتح الشاملة الآن."
                ))
            except Exception as e:
                state["failed"] = True
                log(f"خطأ في الاستعادة: {e}")
                root.after(0, lambda e=e: messagebox.showerror("الاستعادة", str(e)))
        run_thread(work, "استعادة الكتب المضافة")

    def do_vault_save():
        if not ensure_shamela_closed("الحفظ"):
            return

        def work():
            try:
                res = save_custom_vault(
                    HOME, log=log,
                    progress=lambda c, t, s, f: root.after(0, lambda c=c, t=t, s=s, f=f: set_copy_progress(c, t, s, f)),
                    cancel_event=state.get("cancel_event"),
                )
                state["vault_dirty"] = False
                state["vault_dirty_reason"] = ""
                state["session_modified"] = False
                root.after(0, lambda: _apply_vault_info(res))
                mode_ar = {
                    "fast_meta": "تحديث فوري للروابط والبيانات",
                    "incremental": "حفظ ذكي للتغييرات فقط",
                    "full": "حفظ كامل",
                }.get(res.get("save_mode"), "حفظ كامل")
                elapsed = res.get("elapsed_sec", "")
                elapsed_txt = f" ({elapsed} ثانية)" if elapsed != "" else ""
                root.after(0, lambda: messagebox.showinfo(
                    "تم الحفظ",
                    f"تم حفظ كتبك المضافة بنجاح في:\n{res['path']}\n"
                    f"الطريقة: {mode_ar}{elapsed_txt}\n"
                    f"عدد الكتب: {res['book_count']}\n"
                    f"الحجم: {res['size_text']}"
                ))
            except Exception as e:
                state["failed"] = True
                log(f"خطأ في الحفظ: {e}")
                root.after(0, lambda e=e: messagebox.showerror("الحفظ", str(e)))
        run_thread(work, "حفظ الكتب المضافة")

    def do_sync_online():
        if not ensure_shamela_closed("تحديث من الشاملة المتصلة"):
            return
        cur_online = default_online_shamela_home(HOME)
        if not cur_online:
            picked = filedialog.askdirectory(title="اختر مجلد الشاملة الرسمية المتصلة بالإنترنت (للقراءة فقط)")
            if not picked:
                return
            if not os.path.isfile(os.path.join(picked, "database", "master.db")):
                messagebox.showerror("خطأ", "المجلد المختار لا يحتوي على database\\master.db.")
                return
            if os.path.normcase(os.path.abspath(picked)) == os.path.normcase(os.path.abspath(HOME)):
                messagebox.showerror("خطأ", "اختر مجلد الشاملة المتصلة بالإنترنت وليس نفس مجلد الشاملة العملية.")
                return
            cur_online = picked
            st = load_settings()
            st["online_shamela_home"] = cur_online
            save_settings(st)
        if not messagebox.askyesno(
            "تحديث من الشاملة المتصلة",
            f"سيُحدَّث مجلد الشاملة العملية ومصوَّراتها الرسمية من:\n{cur_online}\n\n"
            "• لن يُعدَّل أي ملف في الشاملة المتصلة.\n"
            "• تُربط المصوَّرات الرسمية بالربط الصلب (0 بايت مساحة إضافية).\n"
            "• تبقى كتبك المضافة محفوظة ومميزة كما هي.\n\nهل تريد المتابعة؟",
        ):
            return

        def work():
            try:
                res = sync_from_online_shamela(
                    HOME, online_home=cur_online, log=log,
                    progress=lambda c, t, s, f: root.after(0, lambda c=c, t=t, s=s, f=f: set_copy_progress(c, t, s, f)),
                    cancel_event=state.get("cancel_event"),
                )
                if res["mode"] == "pdf_only":
                    msg = (
                        f"تم ربط وتفعيل المصوَّرات الرسمية في {res['elapsed_sec']} ثانية!\n\n"
                        f"• مصوَّرات رُبطت جديداً (0 بايت): {res['hardlinked']}\n"
                        f"• مصوَّرات كانت مرتبطة مسبقاً: {res['already_linked']}\n"
                        f"• كتب رسمية فُعّلت مصوَّراتها: {res['updated_books']}\n"
                        f"• ملفات متخطّاة (ملف مخصّص موجود): {res['skipped_existing']}"
                    )
                else:
                    msg = (
                        f"تمت المزامنة الكاملة وإعادة دمج كتبك في {res['elapsed_sec']} ثانية!\n\n"
                        f"• إجمالي الكتب الرسمية: {res['official_books']}\n"
                        f"• مصوَّرات رسمية جديدة (0 بايت): {res['hardlinked']}\n"
                        f"• كتبك المضافة المستعادة: {res['restored_custom']}"
                    )
                root.after(0, lambda: messagebox.showinfo("تم التحديث من الشاملة المتصلة", msg))
            except Exception as e:
                state["failed"] = True
                log(f"خطأ في المزامنة: {e}")
                root.after(0, lambda e=e: messagebox.showerror("المزامنة", str(e)))
        run_thread(work, "تحديث من الشاملة المتصلة")

    def do_tag_custom():
        if not ensure_shamela_closed("وسم الكتب"):
            return
        ans = messagebox.askyesnocancel(
            "علامة تمييز كتب القديمة (◆)",
            "اختر ما تريد فعله بجميع الكتب المضافة (من الشاملة القديمة 1000001+):\n\n"
            "• «نعم»: وضع علامة ◆ في أول اسم كل كتاب مضاف.\n"
            "• «لا»: إزالة علامة ◆ من أول أسماء الكتب المضافة.\n"
            "• «إلغاء»: الرجوع دون أي تعديل.",
        )
        if ans is None:
            return
        remove = (ans is False)

        def work():
            try:
                res = tag_custom_books_prefix(
                    HOME, prefix="◆ ", remove=remove, log=log,
                    progress=lambda c, t, s, f: root.after(0, lambda c=c, t=t, s=s, f=f: set_copy_progress(c, t, s, f)),
                )
                if res["renamed_count"]:
                    root.after(0, lambda: notify_modified("وسم كتب القديمة بعلامة ◆"))
                act = "إزالة العلامة ◆ من" if remove else "وضع العلامة ◆ على"
                root.after(0, lambda: messagebox.showinfo(
                    "اكتمل الوسم",
                    f"تم {act} {res['renamed_count']} كتاباً مضافاً (من أصل {res['total_custom']}).\n"
                    f"مجلدات المصوَّرات التي حُدّثت أسماؤها: {res['pdf_dirs_renamed']}"
                ))
            except Exception as e:
                state["failed"] = True
                log(f"خطأ في الوسم: {e}")
                root.after(0, lambda e=e: messagebox.showerror("وسم الكتب", str(e)))
        run_thread(work, "وسم كتب القديمة")

    fast_desc_labels = []
    fast_btns = []
    for idx_f, (btn_txt, cmd, desc, style_name) in enumerate((
        ("حفظ كتبك المضافة الآن", do_vault_save,
         "يحفظ كتبك المضافة وحدها فقط؛ وفي المرات التالية يُحدّث التغييرات والروابط فقط في ثوانٍ فوق النسخة السابقة.",
         "Primary.TButton"),
        ("استعادة كتبك المضافة الآن (في ثوانٍ)", do_vault_restore,
         "يعيد كتبك المضافة في ثوانٍ مع إبقاء تحديثات الشاملة الجديدة 100%؛ وإذا تغيّر جيل الفهرس ينتقل آلياً لإعادة الفهرسة.",
         "TButton"),
        ("تحديث نسختي ومصوّراتها من الشاملة المتصلة", do_sync_online,
         "يجلب أحدث مصوَّرات وكتب الشاملة الرسمية المتصلة بالإنترنت بمساحة 0 بايت (ربط صلب) مع إبقاء كتبك المضافة كما هي.",
         "TButton"),
        ("وسم كتب القديمة بعلامة ◆ (أو إزالتها)", do_tag_custom,
         "يضع علامة ◆ في أول أسماء جميع كتب الشاملة القديمة (1000001+) لتمييزها عن كتب الجديدة، ويحدّث الفهرس ومجلدات PDF.",
         "TButton"),
    ), start=2):
        dl = ttk.Label(lf_fast, text=desc, anchor="e", justify="right", wraplength=420)
        dl.grid(row=idx_f, column=0, sticky="ew", padx=(0, 12), pady=4)
        bt = ttk.Button(lf_fast, text=btn_txt, width=36, style=style_name, cursor="hand2", command=cmd)
        bt.grid(row=idx_f, column=1, sticky="e", pady=4)
        fast_desc_labels.append(dl)
        fast_btns.append(bt)
    _bind_auto_wrap(lf_fast, fast_desc_labels, reserve_fn=lambda: fast_btns[0].winfo_reqwidth() + 44)

    lf_fw = ttk.LabelFrame(tab_mng, text="الوضع غير المتصل — التحكّم في إنترنت هذه النسخة (جدار حماية ويندوز)", padding=10)
    lf_fw.grid(row=1, column=0, sticky="ew", pady=(0, 8))
    lf_fw.columnconfigure(0, weight=1)

    fw_state_row = ttk.Frame(lf_fw)
    fw_state_row.grid(row=0, column=0, columnspan=2, sticky="e", pady=(0, 4))
    v_fw_state = tk.StringVar(value=rtl_text("جاري الفحص ..."))
    lbl_fw_state = ttk.Label(fw_state_row, textvariable=v_fw_state, anchor="e", font=("Tahoma", 11, "bold"), foreground="#aa5500")
    lbl_fw_state.pack(side="left")
    lbl_fw_prefix = ttk.Label(fw_state_row, text="الحالة:", anchor="e", font=("Tahoma", 11, "bold"), foreground="#cc0000")
    lbl_fw_prefix.pack(side="left", padx=(6, 0))
    lbl_fw_desc = ttk.Label(
        lf_fw, anchor="e", justify="right", foreground="#555555", wraplength=500,
        text="قسم اختياري: يغلق الإنترنت عن نسخة الشاملة التي اخترتها أنت فقط عبر جدار حماية ويندوز الرسمي، "
             "ويمكنك فتحه في أي وقت لتحديث الشاملة."
    )
    lbl_fw_desc.grid(row=1, column=0, columnspan=2, sticky="ew", pady=(0, 6))
    _bind_auto_wrap(lf_fw, [lbl_fw_desc], reserve_fn=36)

    def _apply_fw_state(blocked, has_exes):
        state["fw_blocked"] = blocked
        lbl_fw_prefix.configure(foreground="#cc0000")  # كلمة «الحالة:» حمراء دائماً
        if os.name != "nt":
            v_fw_state.set(rtl_text("هذا القسم يعمل على ويندوز فقط"))
            lbl_fw_state.configure(foreground="#555555")
        elif not has_exes:
            v_fw_state.set(rtl_text("لم يُعثر على shamela.exe داخل مجلد الشاملة المختار"))
            lbl_fw_state.configure(foreground="#aa5500")
        elif blocked is True:
            v_fw_state.set(rtl_text("الإنترنت مغلق عن هذه النسخة"))
            lbl_fw_state.configure(foreground="#116611")
        elif blocked is False:
            v_fw_state.set(rtl_text("الإنترنت مفتوح لهذه النسخة"))
            lbl_fw_state.configure(foreground="#cc0000")
        else:
            v_fw_state.set(rtl_text("جزئية أو تعذر الفحص — اضغط أحد الزرين لضبطها كاملة"))
            lbl_fw_state.configure(foreground="#aa5500")
        update_guided_banner()

    def refresh_fw_state():
        def _bg():
            if os.name != "nt":
                root.after(0, lambda: _apply_fw_state(None, False))
                return
            has_exes = bool(_shamela_exe_paths(HOME))
            blocked = _firewall_blocked(HOME) if has_exes else None
            root.after(0, lambda: _apply_fw_state(blocked, has_exes))
        threading.Thread(target=_bg, daemon=True).start()

    def fw_action(block):
        rules = _firewall_rules(HOME)
        if not rules:
            messagebox.showwarning("الوضع غير المتصل", "لم يُعثر على shamela.exe داخل مجلد الشاملة المختار.")
            refresh_fw_state()
            return
        if block:
            lines = []
            for name, exe in rules:
                lines.append(f'netsh advfirewall firewall delete rule name="{name}"')
                lines.append(f'netsh advfirewall firewall add rule name="{name}" dir=out '
                             f'action=block program="{exe}" profile=any enable=yes')
        else:
            lines = [f'netsh advfirewall firewall delete rule name="{name}"' for name, _exe in rules]

        def work():
            if _run_elevated_cmd(lines):
                log("أُغلق الإنترنت عن نسخة الشاملة المختارة عبر جدار حماية ويندوز." if block
                    else "فُتح الإنترنت لنسخة الشاملة المختارة عبر جدار حماية ويندوز.")
            else:
                root.after(0, lambda: messagebox.showinfo(
                    "الوضع غير المتصل",
                    "أُلغي طلب صلاحيات المسؤول أو تعذر تنفيذه، فلم يتغير شيء."
                ))
            refresh_fw_state()
        run_thread(work, "إغلاق الإنترنت عن هذه النسخة" if block else "فتح الإنترنت لهذه النسخة")

    fw_btn_row = ttk.Frame(lf_fw)
    fw_btn_row.grid(row=2, column=0, columnspan=2, sticky="e")
    ttk.Button(fw_btn_row, text="فتح الإنترنت لهذه النسخة", width=28,
               command=lambda: fw_action(False)).pack(side="left", padx=(0, 8))
    ttk.Button(fw_btn_row, text="إغلاق الإنترنت عن هذه النسخة", width=28,
               command=lambda: fw_action(True)).pack(side="left")

    lf_mng = ttk.LabelFrame(tab_mng, text="إدارة الكتب والأقسام والإعدادات", padding=10)
    lf_mng.grid(row=2, column=0, sticky="ew")
    lf_mng.columnconfigure(0, weight=1)

    def do_diag_pdf():
        def work():
            try:
                p = make_pdf_report(log=log)
                root.after(0, lambda: messagebox.showinfo("تقرير تشخيص ربط المصوَّرات", f"كتب التقرير في:\n{p}"))
            except Exception as e:
                state["failed"] = True
                log(f"خطأ في تقرير التشخيص: {e}")
                root.after(0, lambda e=e: messagebox.showerror("تقرير تشخيص ربط المصوَّرات", str(e)))
        run_thread(work, "إنشاء تقرير تشخيص ربط المصوَّرات")

    def do_fix_continuous_pdfs():
        if not ensure_shamela_closed("إصلاح مصوّرات الكتب ذات الترقيم المسلسل"):
            return
        try:
            cands = scan_continuous_pdf_books(HOME)
        except Exception as e:
            messagebox.showerror("إصلاح مصوّرات الكتب ذات الترقيم المسلسل", f"تعذر فحص الكتب:\n{e}")
            return
        if not cands:
            messagebox.showinfo(
                "إصلاح مصوّرات الكتب ذات الترقيم المسلسل",
                "لم يُعثر على كتب مضافة ذات ترقيم مسلسل عبر ملفات PDF منفصلة.",
            )
            return
        sample_names = "\n".join(f"• {c['book_name']}" for c in cands[:6])
        more = f"\n... وغيرهم ({len(cands) - 6} كتاباً)" if len(cands) > 6 else ""
        if not messagebox.askyesno(
            "إصلاح مصوّرات الكتب ذات الترقيم المسلسل",
            f"تم العثور على {len(cands)} كتاباً محتملاً بترقيم مسلسل عبر ملفات منفصلة:\n"
            f"{sample_names}{more}\n\n"
            "سيتم دمج ملفات كل سلسلة متسلسلة في ملف PDF واحد داخل مجلد الشاملة ٤ فقط "
            "(مطابق لطريقة الشاملة الرسمية)، مع:\n"
            "• عدم المساس بملفات الشاملة القديمة (pdf_Alukah).\n"
            "• إبقاء ترقيم المطبوع الحقيقي داخل الكتاب كما هو.\n"
            "• حفظ نسخة احتياطية من master.db قبل التعديل.\n\n"
            "هل تريد المتابعة؟",
        ):
            return

        def work():
            try:
                res = fix_continuous_pdf_books(
                    HOME, log=log,
                    progress=lambda a, b, nm: root.after(0, lambda a=a, b=b, nm=nm: set_progress(a, b, nm)),
                    cancel_event=state.get("cancel_event"),
                )
                if res.get("fixed", 0) > 0:
                    root.after(0, lambda: notify_modified("دمج مصوَّرات الكتب المسلسلة"))
                root.after(0, lambda: messagebox.showinfo(
                    "إصلاح مصوّرات الكتب ذات الترقيم المسلسل",
                    f"تم الفحص والإصلاح بنجاح:\n"
                    f"• الكتب التي أُصلحت: {res['fixed']}\n"
                    f"• الملفات المدمجة: {res['merged_chains']} ({_format_size_ar(res['added_bytes'])})\n"
                    f"• المتخطّاة (سليمة أصلاً): {res['skipped']}\n"
                    f"• الفاشلة: {res['failed']}",
                ))
            except Exception as e:
                state["failed"] = True
                log(f"خطأ في إصلاح المصوَّرات المسلسلة: {e}")
                root.after(0, lambda e=e: messagebox.showerror("إصلاح مصوّرات الكتب ذات الترقيم المسلسل", str(e)))
        run_thread(work, "إصلاح مصوّرات الكتب ذات الترقيم المسلسل")

    def pdf_alignment_dialog():
        win = tk.Toplevel(root)
        win.title("خادم الشاملة — إصلاح المصوّرات المرحّلة وغير المطابقة")
        win.geometry("920x740")
        win.minsize(760, 600)
        win.transient(root)

        outer = ttk.Frame(win, padding=10)
        outer.pack(fill="both", expand=True)
        outer.columnconfigure(0, weight=1)
        outer.rowconfigure(1, weight=1)

        # القسم 1: دمج الأجزاء المتسلسلة تلقائياً
        lf_merge = ttk.LabelFrame(
            outer, text="١ - دمج الأجزاء المتسلسلة الترقيم (رسالة «لا يقابلها شيء»)", padding=10
        )
        lf_merge.grid(row=0, column=0, sticky="ew", pady=(0, 8))
        lf_merge.columnconfigure(0, weight=1)
        ttk.Label(
            lf_merge,
            text="يكتشف الكتب المضافة ذات الترقيم المسلسل عبر ملفات منفصلة ويدمج كل سلسلة في ملف واحد داخل الشاملة ٤ فقط، مع إبقاء ترقيم المطبوع وملفات القديمة كما هي.",
            anchor="e", justify="right", wraplength=540, foreground="#444444",
        ).grid(row=0, column=0, sticky="ew", padx=(0, 12))
        ttk.Button(
            lf_merge, text="فحص ودمج الأجزاء المتسلسلة تلقائياً",
            width=32, cursor="hand2", command=do_fix_continuous_pdfs,
        ).grid(row=0, column=1, sticky="e")
        ttk.Button(
            lf_merge, text="دمج الكتاب المختار من القائمة أسفل فقط",
            width=32, cursor="hand2", command=lambda: do_fix_selected_book(),
        ).grid(row=1, column=1, sticky="e", pady=(6, 0))
        ttk.Label(
            lf_merge,
            text="أو اختر كتاباً واحداً من قائمة القسم الثاني أسفل ثم اضغط هذا الزر، فيُفحص ويُدمج وحده دون بقية الكتب.",
            anchor="e", justify="right", wraplength=540, foreground="#444444",
        ).grid(row=1, column=0, sticky="ew", padx=(0, 12), pady=(6, 0))

        # القسم 2: ضبط ترحيل صفحات المصوّر لكتاب محدد
        lf_shift = ttk.LabelFrame(
            outer, text="٢ - ضبط ترحيل صفحات المصوّر لكتاب محدد (± صفحات)", padding=10
        )
        lf_shift.grid(row=1, column=0, sticky="nsew")
        lf_shift.columnconfigure(0, weight=1)
        lf_shift.rowconfigure(1, weight=1)

        qrow = ttk.Frame(lf_shift)
        qrow.grid(row=0, column=0, sticky="ew", pady=(0, 6))
        qrow.columnconfigure(1, weight=1)
        v_q = tk.StringVar()

        def _paste_search():
            try:
                txt = win.clipboard_get()
            except Exception:
                return
            if txt:
                v_q.set(str(txt).strip().splitlines()[0].strip())

        ttk.Button(qrow, text="لصق", width=6, cursor="hand2", command=_paste_search).grid(row=0, column=0, padx=(0, 6))
        RtlEntry(qrow, textvariable=v_q).grid(row=0, column=1, sticky="ew")
        ttk.Label(qrow, text="بحث (باسم الكتاب أو الرقم):").grid(row=0, column=2, padx=(8, 0))

        tframe = ttk.Frame(lf_shift)
        tframe.grid(row=1, column=0, sticky="nsew", pady=(0, 8))
        tframe.columnconfigure(0, weight=1)
        tframe.rowconfigure(0, weight=1)
        tv = ttk.Treeview(tframe, columns=("id", "name"), show="headings", selectmode="browse", height=9)
        tv.heading("id", text=rtl_text("الرقم"), anchor="center")
        tv.heading("name", text=rtl_text("اسم الكتاب المضاف (المربوط بمصوَّر)"), anchor="e")
        tv.column("id", width=110, stretch=False, anchor="center")
        tv.column("name", width=700, stretch=True, anchor="e")
        sb_tv = ttk.Scrollbar(tframe, orient="vertical", command=tv.yview)
        tv.configure(yscrollcommand=sb_tv.set)
        tv.grid(row=0, column=0, sticky="nsew")
        sb_tv.grid(row=0, column=1, sticky="ns")

        # تحميل الكتب المضافة المربوطة بمصوَّر
        all_books = []
        try:
            db_p = os.path.join(HOME, "database", "master.db")
            if os.path.isfile(db_p):
                con = sqlite3.connect(f"file:{db_p}?mode=ro", uri=True)
                try:
                    all_books = con.execute(
                        "SELECT book_id, book_name FROM book "
                        "WHERE book_id >= ? AND pdf_links IS NOT NULL ORDER BY book_name",
                        (CUSTOM_ID_START,),
                    ).fetchall()
                finally:
                    con.close()
        except Exception as ex:
            log(f"تعذر قراءة قائمة الكتب المربوطة بمصوَّرات: {ex}")

        sel_state = {"book_id": None, "book_name": "", "files_info": [], "cur_file": None}

        def populate_books(*_args):
            q = (v_q.get() or "").strip().lower()
            for iid in tv.get_children():
                tv.delete(iid)
            for bid, bname in all_books:
                if not q or q in str(bid) or q in (bname or "").lower():
                    tv.insert("", "end", iid=str(bid), values=(str(bid), rtl_text(bname or "")))

        v_q.trace_add("write", populate_books)
        populate_books()

        ctrl = ttk.Frame(lf_shift)
        ctrl.grid(row=2, column=0, sticky="ew")
        ctrl.columnconfigure(0, weight=1)

        # صف اختيار الملف
        frow = ttk.Frame(ctrl)
        frow.grid(row=0, column=0, sticky="ew", pady=(0, 6))
        frow.columnconfigure(0, weight=1)
        v_file_lbl = tk.StringVar()
        cmb_file = ttk.Combobox(frow, textvariable=v_file_lbl, state="readonly", justify="right")
        cmb_file.grid(row=0, column=0, sticky="ew")
        ttk.Label(frow, text="ملف الـ PDF المستهدف:").grid(row=0, column=1, padx=(8, 0))

        # حاسبة تلقائية: رقمان فقط (الشاملة / صورة المصوّر) فيُحسب الاتجاه والعدد ونقطة البداية
        calc_frame = ttk.LabelFrame(
            ctrl, text="حساب تلقائي سريع (اختياري): اكتب الرقمين ليختار البرنامج الاتجاه والعدد ونقطة البداية",
            padding=6,
        )
        calc_frame.grid(row=1, column=0, sticky="ew", pady=(0, 6))
        calc_frame.columnconfigure(0, weight=1)
        calc_row = ttk.Frame(calc_frame)
        calc_row.grid(row=0, column=0, sticky="e")
        v_calc_sh = tk.StringVar()
        v_calc_pdf = tk.StringVar()
        v_calc_msg = tk.StringVar()
        ent_calc_pdf = ttk.Entry(calc_row, textvariable=v_calc_pdf, width=9, justify="center")
        ent_calc_pdf.pack(side="left", padx=(0, 6))
        ttk.Label(calc_row, text="رقم الصفحة الظاهرة في صورة الـ PDF:").pack(side="left", padx=(0, 18))
        ent_calc_sh = ttk.Entry(calc_row, textvariable=v_calc_sh, width=9, justify="center")
        ent_calc_sh.pack(side="left", padx=(0, 6))
        ttk.Label(calc_row, text="رقم الصفحة في الشاملة:").pack(side="left")
        lbl_calc_msg = ttk.Label(
            calc_frame, textvariable=v_calc_msg, anchor="e", justify="right",
            font=("Tahoma", 10, "bold"), foreground="#116611", wraplength=640,
        )
        lbl_calc_msg.grid(row=1, column=0, sticky="ew", pady=(4, 0))

        # اتجاه الإزاحة
        drow = ttk.Frame(ctrl)
        drow.grid(row=2, column=0, sticky="e", pady=(0, 6))
        v_dir = tk.StringVar(value="ahead")
        ttk.Radiobutton(
            drow, variable=v_dir, value="ahead",
            text="المصوّر سابق النص (مثال: النص ص 781 والمصوّر يعرض ص 782 ← إضافة صفحات بيضاء لتأخيره)",
        ).pack(anchor="e", pady=2)
        ttk.Radiobutton(
            drow, variable=v_dir, value="behind",
            text="المصوّر متأخر عن النص (مثال: النص ص 781 والمصوّر يعرض ص 780 ← حذف صفحات زائدة لتقديمه)",
        ).pack(anchor="e", pady=2)

        # صف عدد الصفحات ونقطة البداية (مربع رقمي صريح + قائمة سريعة لبداية الأجزاء بدون تداخل RTL)
        nrow = ttk.Frame(ctrl)
        nrow.grid(row=3, column=0, sticky="e", pady=(0, 8))
        v_start_preset = tk.StringVar(value="")
        v_start_pg = tk.StringVar(value="1")
        cmb_start = ttk.Combobox(nrow, textvariable=v_start_preset, width=28, state="readonly", justify="right")
        cmb_start.pack(side="left", padx=(0, 8))
        ttk.Label(nrow, text="أو بداية جزء:").pack(side="left", padx=(0, 12))
        ent_start = ttk.Entry(nrow, textvariable=v_start_pg, width=8, justify="center")
        ent_start.pack(side="left", padx=(0, 6))
        ttk.Label(nrow, text="ابتداءً من الصفحة رقم:").pack(side="left", padx=(0, 14))
        v_count = tk.StringVar(value="1")
        spn_count = ttk.Spinbox(nrow, from_=1, to=500, width=6, textvariable=v_count, justify="center")
        spn_count.pack(side="left", padx=(0, 6))
        ttk.Label(nrow, text="عدد الصفحات:").pack(side="left")

        def on_start_preset_selected(_evt=None):
            idx_s = cmb_start.current()
            sugs_cur = sel_state.get("split_sugs") or []
            if 0 <= idx_s < len(sugs_cur):
                v_start_pg.set(str(sugs_cur[idx_s][0]))

        cmb_start.bind("<<ComboboxSelected>>", on_start_preset_selected)

        _AR_DIGITS = str.maketrans("٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹", "01234567890123456789")

        def _parse_calc_int(txt):
            s = str(txt or "").translate(_AR_DIGITS).strip()
            return int(s) if s.isdigit() else None

        def on_calc_change(*_args):
            sh_pg = _parse_calc_int(v_calc_sh.get())
            pdf_pg = _parse_calc_int(v_calc_pdf.get())
            if sh_pg is None or pdf_pg is None or sh_pg < 1 or pdf_pg < 1:
                v_calc_msg.set("")
                return
            diff = pdf_pg - sh_pg
            if diff > 0:
                v_dir.set("ahead")
                v_count.set(str(diff))
                lbl_calc_msg.configure(foreground="#116611")
                msg = f"المحسوب تلقائياً: المصوّر سابق النص بـ {pages_ar(diff)} ← إضافة {pages_ar(diff)} بيضاء"
            elif diff < 0:
                v_dir.set("behind")
                v_count.set(str(abs(diff)))
                lbl_calc_msg.configure(foreground="#116611")
                msg = f"المحسوب تلقائياً: المصوّر متأخر عن النص بـ {pages_ar(diff)} ← حذف {pages_ar(diff)} زائدة"
            else:
                lbl_calc_msg.configure(foreground="#aa5500")
                v_calc_msg.set(rtl_text("الصفحتان متطابقتان تماماً — لا يوجد فارق يحتاج تعديلاً."))
                return
            fi_cur = sel_state.get("cur_file")
            if fi_cur:
                best = None
                for sug_pg, sug_lbl in (fi_cur.get("split_suggestions") or []):
                    if sug_pg <= sh_pg and (best is None or sug_pg >= best[0]):
                        best = (sug_pg, sug_lbl)
                if best is not None:
                    cmb_start.set(best[1])
                    v_start_pg.set(str(best[0]))
                    msg += f" — ابتداءً من: {best[1]}"
            v_calc_msg.set(rtl_text(msg))

        v_calc_sh.trace_add("write", on_calc_change)
        v_calc_pdf.trace_add("write", on_calc_change)

        v_info_line = tk.StringVar(value=rtl_text("اختر كتاباً من القائمة أعلاه لعرض ملفات مصوَّره."))
        lbl_info_line = ttk.Label(ctrl, textvariable=v_info_line, anchor="e", justify="right", foreground="#0b5394")
        lbl_info_line.grid(row=4, column=0, sticky="ew", pady=(0, 6))

        btn_row = ttk.Frame(ctrl)
        btn_row.grid(row=5, column=0, sticky="ew")
        ttk.Button(btn_row, text="إغلاق", width=14, command=win.destroy).pack(side="left")
        btn_apply = ttk.Button(
            btn_row, text="تطبيق ضبط الإزاحة الآن", style="Primary.TButton",
            width=26, cursor="hand2",
        )
        btn_apply.pack(side="right")
        btn_batch = ttk.Button(
            btn_row, text="ضبط كل الأجزاء دفعة واحدة...",
            width=26, cursor="hand2", command=lambda: open_batch_shift_dialog(),
        )
        btn_batch.pack(side="right", padx=(0, 8))

        def apply_selected_file(_evt=None):
            idx = cmb_file.current()
            finfo = sel_state["files_info"]
            if idx < 0 or idx >= len(finfo):
                sel_state["cur_file"] = None
                return
            fi = finfo[idx]
            sel_state["cur_file"] = fi
            v_calc_sh.set("")
            v_calc_pdf.set("")
            v_calc_msg.set("")
            sugs = fi.get("split_suggestions") or [(1, "1 — بداية الملف")]
            sel_state["split_sugs"] = sugs
            sug_labels = [lbl for _pg, lbl in sugs]
            cmb_start["values"] = sug_labels
            pick_idx = 1 if len(sugs) >= 2 else 0
            cmb_start.set(sugs[pick_idx][1])
            v_start_pg.set(str(sugs[pick_idx][0]))
            if fi["exists"]:
                pts_txt = "، ".join(fi["parts"]) if fi["parts"] else "غير محدد"
                info_txt = (
                    f"الملف المختار: {fi['name']} — عدد الصفحات الحالي: {fi['pages']} — الأجزاء: {pts_txt}"
                )
                past = [
                    h for h in load_shift_history()
                    if h.get("book_id") == sel_state.get("book_id") and h.get("file") == fi["name"]
                ]
                if past:
                    last = past[-1]
                    d = int(last.get("delta") or 0)
                    act = f"إضافة {pages_ar(d)}" if d > 0 else f"حذف {pages_ar(d)}"
                    info_txt += (
                        f" — آخر ضبط مطبق على هذا الملف: {act} ابتداءً من ص {last.get('start_page')} "
                        f"({last.get('old_pages')} ← {last.get('new_pages')}) بتاريخ {str(last.get('when') or '')[:16].replace('T', ' ')}"
                    )
                v_info_line.set(rtl_text(info_txt))
            else:
                v_info_line.set(rtl_text(f"تنبيه: الملف غير موجود على القرص: {fi['name']}"))

        cmb_file.bind("<<ComboboxSelected>>", apply_selected_file)

        def load_book_files(bid):
            v_info_line.set(rtl_text("جاري فحص ملفات PDF للكتاب ..."))
            cmb_file["values"] = []
            v_file_lbl.set("")
            sel_state["files_info"] = []
            sel_state["cur_file"] = None

            def _bg():
                try:
                    info = get_book_pdf_files_info(HOME, bid)
                except Exception as ex:
                    win.after(0, lambda ex=ex: v_info_line.set(rtl_text(f"تعذر فحص ملفات الكتاب: {ex}")))
                    return

                def _ui():
                    if not win.winfo_exists() or sel_state["book_id"] != bid:
                        return
                    sel_state["book_name"] = info["book_name"]
                    finfo = info["files"]
                    sel_state["files_info"] = finfo
                    if not finfo:
                        v_info_line.set(rtl_text("لا توجد ملفات PDF مسجلة لهذا الكتاب."))
                        return
                    labels = []
                    default_idx = 0
                    for i, fi in enumerate(finfo):
                        pts_txt = "، ".join(fi["parts"]) if fi["parts"] else "عام"
                        labels.append(f"{fi['name']} — الأجزاء: {pts_txt} ({fi['pages']} صفحة)")
                        if len(fi["parts"]) >= 2 and default_idx == 0:
                            default_idx = i
                    cmb_file["values"] = labels
                    cmb_file.current(default_idx)
                    apply_selected_file()
                win.after(0, _ui)
            threading.Thread(target=_bg, daemon=True).start()

        def on_book_select(_evt=None):
            sel = tv.selection()
            if not sel:
                return
            bid = int(sel[0])
            if bid == sel_state["book_id"]:
                return
            sel_state["book_id"] = bid
            load_book_files(bid)

        tv.bind("<<TreeviewSelect>>", on_book_select)

        def do_apply_shift():
            if not ensure_shamela_closed("ضبط ترحيل الصفحات", parent=win):
                return
            fi = sel_state.get("cur_file")
            bid = sel_state.get("book_id")
            if not bid or not fi:
                messagebox.showwarning("ضبط ترحيل الصفحات", "اختر كتاباً وملف PDF أولاً.", parent=win)
                return
            if not fi.get("exists"):
                messagebox.showerror("ضبط ترحيل الصفحات", f"الملف غير موجود على القرص:\n{fi['path']}", parent=win)
                return
            try:
                cnt = int(str(v_count.get() or "").translate(_AR_DIGITS).strip())
                if cnt <= 0:
                    raise ValueError
            except Exception:
                messagebox.showwarning("ضبط ترحيل الصفحات", "أدخل عدداً صحيحاً موجباً لعدد الصفحات.", parent=win)
                return
            raw_start = str(v_start_pg.get() or "").translate(_AR_DIGITS).strip()
            if not raw_start.isdigit() or int(raw_start) < 1:
                messagebox.showwarning("ضبط ترحيل الصفحات", "أدخل رقم صفحة بداية صحيحاً (1 أو أكثر).", parent=win)
                return
            start_pg = int(raw_start)
            delta = cnt if v_dir.get() == "ahead" else -cnt
            act_desc = f"إضافة {pages_ar(cnt)} بيضاء" if delta > 0 else f"حذف {pages_ar(cnt)}"
            repeat_warn = ""
            for h in load_shift_history():
                if (h.get("book_id") == bid and h.get("file") == fi["name"]
                        and int(h.get("delta") or 0) == delta
                        and int(h.get("start_page") or 0) == start_pg):
                    repeat_warn = (
                        "\n\nتنبيه: هذا الضبط نفسه طُبق على هذا الملف من قبل "
                        f"بتاريخ {str(h.get('when') or '')[:16].replace('T', ' ')}، "
                        "فإن كان المصوَّر مطابقاً الآن فلا تطبّقه مرة ثانية."
                    )
                    break
            if not messagebox.askyesno(
                "تأكيد ضبط إزاحة المصوّر",
                f"الكتاب: {sel_state['book_name']}\n"
                f"الملف: {fi['name']}\n"
                f"الإجراء: {act_desc} ابتداءً من الصفحة {start_pg}\n\n"
                "سيُعدَّل الملف داخل مجلد الشاملة ٤ فقط، ولن تُمسّ ملفات الشاملة القديمة (pdf_Alukah)، "
                "وستُحفظ نسخة احتياطية منه قبل التعديل."
                f"{repeat_warn}\n"
                "هل تريد المتابعة؟",
                parent=win,
            ):
                return

            btn_apply.configure(state="disabled")
            v_info_line.set(rtl_text("جاري تعديل ملف PDF ..."))

            def _bg():
                try:
                    res = shift_book_pdf_pages(HOME, bid, fi["name"], delta, start_page=start_pg, log=log)
                except Exception as ex:
                    def _err(ex=ex):
                        if win.winfo_exists():
                            btn_apply.configure(state="normal")
                            v_info_line.set(rtl_text(f"فشل التعديل: {ex}"))
                            messagebox.showerror("ضبط ترحيل الصفحات", str(ex), parent=win)
                    win.after(0, _err)
                    return

                def _ok():
                    if not win.winfo_exists():
                        return
                    btn_apply.configure(state="normal")
                    # تحديث عدد الصفحات المعروض
                    sel_state["book_id"] = bid
                    load_book_files(bid)
                    notify_modified("ضبط إزاحة صفحات مصوَّر")
                    messagebox.showinfo(
                        "تم ضبط المصوّر",
                        f"تم التعديل بنجاح:\n"
                        f"• الملف: {fi['name']}\n"
                        f"• الإجراء: {act_desc} ابتداءً من ص {start_pg}\n"
                        f"• عدد الصفحات: {res['old_pages']} ← {res['new_pages']}\n\n"
                        "يمكنك فتح الشاملة الآن للتحقّق من التطابق.",
                        parent=win,
                    )
                win.after(0, _ok)
            threading.Thread(target=_bg, daemon=True).start()

        def open_batch_shift_dialog():
            bid = sel_state.get("book_id")
            finfo = [fi for fi in (sel_state.get("files_info") or []) if fi.get("exists")]
            if not bid or not finfo:
                messagebox.showwarning(
                    "ضبط كل الأجزاء دفعة واحدة",
                    "اختر كتاباً له ملفات PDF موجودة أولاً من القائمة.",
                    parent=win,
                )
                return

            bwin = tk.Toplevel(win)
            bwin.title(f"ضبط كل أجزاء الكتاب دفعة واحدة — {sel_state.get('book_name') or bid}")
            bwin.geometry("920x620")
            bwin.minsize(780, 440)
            bwin.transient(win)

            bouter = ttk.Frame(bwin, padding=10)
            bouter.pack(fill="both", expand=True)
            bouter.columnconfigure(0, weight=1)
            bouter.rowconfigure(2, weight=1)

            ttk.Label(
                bouter,
                text=(
                    f"الكتاب: {sel_state.get('book_name') or bid}  ({len(finfo)} ملف PDF)\n"
                    "اكتب الإزاحة مباشرةً لكل جزء (مثل -1 لحذف صفحة زائدة، أو +2 لإضافة صفحتين بيضاوين، "
                    "أو اتركه فارغاً/0 لتخطي الجزء)، أو اكتب رقمي «ص الشاملة» و«ص الـ PDF» ليُحسب الفارق تلقائياً."
                ),
                anchor="e", justify="right", wraplength=820, foreground="#333333",
            ).grid(row=0, column=0, sticky="ew", pady=(0, 8))

            # شريط التعميم السريع على كل الأجزاء
            qbar = ttk.LabelFrame(bouter, text="تعميم إزاحة واحدة على كل الأجزاء (اختياري)", padding=6)
            qbar.grid(row=1, column=0, sticky="ew", pady=(0, 8))
            v_all_sh = tk.StringVar()
            v_all_pdf = tk.StringVar()
            v_all_delta = tk.StringVar()
            v_all_start = tk.StringVar(value="1")

            def _on_all_calc(*_args):
                sh_pg = _parse_calc_int(v_all_sh.get())
                pdf_pg = _parse_calc_int(v_all_pdf.get())
                if sh_pg is None or pdf_pg is None or sh_pg < 1 or pdf_pg < 1:
                    return
                diff = pdf_pg - sh_pg
                v_all_delta.set(f"+{diff}" if diff > 0 else str(diff))

            v_all_sh.trace_add("write", _on_all_calc)
            v_all_pdf.trace_add("write", _on_all_calc)

            def _parse_signed_int(txt):
                s = str(txt or "").translate(_AR_DIGITS).strip().replace(" ", "")
                if not s:
                    return None
                if re.fullmatch(r"[+-]?\d+", s):
                    return int(s)
                return "ERR"

            row_vars = []

            def _apply_all_delta():
                d_val = _parse_signed_int(v_all_delta.get())
                s_val = str(v_all_start.get() or "").translate(_AR_DIGITS).strip()
                if d_val in (None, "ERR"):
                    messagebox.showwarning("تعميم الإزاحة", "أدخل عدداً صحيحاً مثل -1 أو +2.", parent=bwin)
                    return
                if not s_val.isdigit() or int(s_val) < 1:
                    messagebox.showwarning("تعميم الإزاحة", "أدخل رقم صفحة بداية صحيحاً (1 أو أكثر).", parent=bwin)
                    return
                d_txt = f"+{d_val}" if d_val > 0 else str(d_val)
                for rv in row_vars:
                    rv["delta"].set(d_txt)
                    rv["start"].set(s_val)

            def _clear_all():
                v_all_sh.set("")
                v_all_pdf.set("")
                v_all_delta.set("")
                v_all_start.set("1")
                for rv in row_vars:
                    rv["sh"].set("")
                    rv["pdf"].set("")
                    rv["delta"].set("")
                    rv["start"].set("1")

            ttk.Button(qbar, text="مسح الكل", width=9, command=_clear_all).pack(side="left", padx=(0, 6))
            ttk.Button(qbar, text="تعميم على الكل", width=13, command=_apply_all_delta).pack(side="left", padx=(0, 10))
            ttk.Label(qbar, text="ص الشاملة:").pack(side="right", padx=(0, 4))
            ttk.Entry(qbar, textvariable=v_all_sh, width=6, justify="center").pack(side="right", padx=(10, 0))
            ttk.Label(qbar, text="ص الـ PDF:").pack(side="right", padx=(0, 4))
            ttk.Entry(qbar, textvariable=v_all_pdf, width=6, justify="center").pack(side="right", padx=(10, 0))
            ttk.Label(qbar, text="الإزاحة (±):").pack(side="right", padx=(0, 4))
            ttk.Entry(qbar, textvariable=v_all_delta, width=7, justify="center").pack(side="right", padx=(10, 0))
            ttk.Label(qbar, text="من ص:").pack(side="right", padx=(0, 4))
            ttk.Entry(qbar, textvariable=v_all_start, width=6, justify="center").pack(side="right", padx=(6, 0))

            # جدول الأجزاء القابل للتمرير
            wrap = ttk.Frame(bouter)
            wrap.grid(row=2, column=0, sticky="nsew")
            wrap.columnconfigure(0, weight=1)
            wrap.rowconfigure(0, weight=1)
            canvas = tk.Canvas(wrap, highlightthickness=0, bg="#ffffff")
            vsb = ttk.Scrollbar(wrap, orient="vertical", command=canvas.yview)
            inner = ttk.Frame(canvas, padding=6)
            inner.bind("<Configure>", lambda _e: canvas.configure(scrollregion=canvas.bbox("all")))
            inner_win = canvas.create_window((0, 0), window=inner, anchor="nw")
            canvas.bind("<Configure>", lambda e: canvas.itemconfigure(inner_win, width=e.width))
            canvas.configure(yscrollcommand=vsb.set)
            canvas.grid(row=0, column=0, sticky="nsew")
            vsb.grid(row=0, column=1, sticky="ns")

            def _on_wheel(e):
                if canvas.winfo_exists():
                    canvas.yview_scroll(int(-1 * (e.delta / 120)), "units")

            canvas.bind("<Enter>", lambda _e: canvas.bind_all("<MouseWheel>", _on_wheel))
            canvas.bind("<Leave>", lambda _e: canvas.unbind_all("<MouseWheel>"))

            # عناوين الأعمدة (من اليسار لليمين بالترتيب RTL بصرياً)
            inner.columnconfigure(4, weight=1)
            for col_i, (hdr_t, anc) in enumerate((
                ("من ص", "center"),
                ("الإزاحة (±)", "center"),
                ("ص الـ PDF", "center"),
                ("ص الشاملة", "center"),
                ("ملف الجزء", "e"),
            )):
                ttk.Label(inner, text=hdr_t, font=("Tahoma", 9, "bold"), anchor=anc).grid(
                    row=0, column=col_i, sticky="ew", padx=4, pady=(0, 6)
                )
            ttk.Separator(inner, orient="horizontal").grid(row=1, column=0, columnspan=5, sticky="ew", pady=(0, 4))

            for r_i, fi in enumerate(finfo, 2):
                v_sh = tk.StringVar()
                v_pf = tk.StringVar()
                v_dl = tk.StringVar()
                v_st = tk.StringVar(value="1")

                def _make_calc(vs=v_sh, vp=v_pf, vd=v_dl):
                    def _cb(*_a):
                        a = _parse_calc_int(vs.get())
                        b = _parse_calc_int(vp.get())
                        if a is None or b is None or a < 1 or b < 1:
                            return
                        diff = b - a
                        vd.set(f"+{diff}" if diff > 0 else str(diff))
                    return _cb

                cb = _make_calc()
                v_sh.trace_add("write", cb)
                v_pf.trace_add("write", cb)

                ttk.Entry(inner, textvariable=v_st, width=7, justify="center").grid(row=r_i, column=0, padx=4, pady=3)
                ttk.Entry(inner, textvariable=v_dl, width=9, justify="center").grid(row=r_i, column=1, padx=4, pady=3)
                ttk.Entry(inner, textvariable=v_pf, width=8, justify="center").grid(row=r_i, column=2, padx=4, pady=3)
                ttk.Entry(inner, textvariable=v_sh, width=8, justify="center").grid(row=r_i, column=3, padx=4, pady=3)
                pts_txt = "، ".join(fi["parts"]) if fi["parts"] else "عام"
                ttk.Label(
                    inner, text=f"{fi['name']} — الأجزاء: {pts_txt} ({fi['pages']} ص)",
                    anchor="e", justify="right",
                ).grid(row=r_i, column=4, sticky="ew", padx=4, pady=3)
                row_vars.append({"fi": fi, "sh": v_sh, "pdf": v_pf, "delta": v_dl, "start": v_st})

            v_bstatus = tk.StringVar(value=rtl_text("جاهز — املأ الإزاحة للأجزاء المطلوبة ثم اضغط «تنفيذ الترحيل»."))
            ttk.Label(bouter, textvariable=v_bstatus, anchor="e", justify="right", foreground="#0b5394").grid(
                row=3, column=0, sticky="ew", pady=(8, 4)
            )
            bbtns = ttk.Frame(bouter)
            bbtns.grid(row=4, column=0, sticky="ew")
            ttk.Button(bbtns, text="إغلاق", width=14, command=bwin.destroy).pack(side="left")
            btn_run_batch = ttk.Button(
                bbtns, text="تنفيذ الترحيل على كل الأجزاء المحدَّدة",
                style="Primary.TButton", width=34, cursor="hand2",
            )
            btn_run_batch.pack(side="right")

            def _run_batch():
                if not ensure_shamela_closed("ضبط ترحيل الأجزاء", parent=bwin):
                    return
                jobs = []
                for rv in row_vars:
                    d_val = _parse_signed_int(rv["delta"].get())
                    if d_val is None or d_val == 0:
                        continue
                    if d_val == "ERR":
                        messagebox.showwarning(
                            "قيمة غير صالحة",
                            f"قيمة الإزاحة للملف «{rv['fi']['name']}» غير صحيحة.\nاستخدم رقماً صحيحاً مثل -1 أو +2.",
                            parent=bwin,
                        )
                        return
                    s_raw = str(rv["start"].get() or "").translate(_AR_DIGITS).strip()
                    if not s_raw.isdigit() or int(s_raw) < 1:
                        messagebox.showwarning(
                            "قيمة غير صالحة",
                            f"رقم صفحة البداية للملف «{rv['fi']['name']}» غير صحيح.",
                            parent=bwin,
                        )
                        return
                    jobs.append((rv["fi"], int(d_val), int(s_raw)))
                if not jobs:
                    messagebox.showinfo("ضبط الأجزاء", "لم تُحدَّد أي إزاحة غير صفرية لأي جزء.", parent=bwin)
                    return

                preview = "\n".join(
                    f"• {fi['name']}: {'+' if d > 0 else ''}{d} (ابتداءً من ص {sp})"
                    for fi, d, sp in jobs[:12]
                )
                if len(jobs) > 12:
                    preview += f"\n... و{len(jobs) - 12} ملفات أخرى"
                if not messagebox.askyesno(
                    "تأكيد الترحيل الجماعي للأجزاء",
                    f"سيتم تعديل {len(jobs)} ملف PDF داخل الشاملة ٤ فقط (مع حفظ نسخة احتياطية لكل ملف):\n\n"
                    f"{preview}\n\nهل تريد المتابعة؟",
                    parent=bwin,
                ):
                    return

                btn_run_batch.configure(state="disabled")

                def _bg_batch():
                    done, errs = [], []
                    for idx_j, (fi, d_val, sp) in enumerate(jobs, 1):
                        if bwin.winfo_exists():
                            bwin.after(0, lambda idx_j=idx_j, fn=fi["name"]: v_bstatus.set(
                                rtl_text(f"جاري تعديل ملف {idx_j}/{len(jobs)}: {fn} ...")
                            ))
                        try:
                            res = shift_book_pdf_pages(HOME, bid, fi["name"], d_val, start_page=sp, log=log)
                            done.append((fi["name"], d_val, sp, res["old_pages"], res["new_pages"]))
                        except Exception as ex:
                            errs.append((fi["name"], str(ex)))

                    def _fin():
                        if done:
                            notify_modified("ضبط إزاحة أجزاء مصوَّر دفعة واحدة")
                            if win.winfo_exists():
                                sel_state["book_id"] = bid
                                load_book_files(bid)
                        if bwin.winfo_exists():
                            btn_run_batch.configure(state="normal")
                            v_bstatus.set(rtl_text(f"اكتمل: عُدِّل {len(done)} ملف، أخطاء: {len(errs)}."))
                            msg = f"تم تعديل {len(done)} من {len(jobs)} ملف PDF بنجاح."
                            if errs:
                                msg += "\n\nملفات تعذّر تعديلها:\n" + "\n".join(f"• {fn}: {er}" for fn, er in errs[:8])
                            messagebox.showinfo("نتيجة الترحيل الجماعي", msg, parent=bwin)
                    bwin.after(0, _fin)

                threading.Thread(target=_bg_batch, daemon=True).start()

            btn_run_batch.configure(command=_run_batch)

        def do_fix_selected_book():
            bid = sel_state.get("book_id")
            if not bid:
                messagebox.showwarning(
                    "دمج كتاب محدد",
                    "اختر الكتاب أولاً من قائمة القسم الثاني أسفل، ثم اضغط الزر.",
                    parent=win,
                )
                return
            if not ensure_shamela_closed("دمج كتاب محدد", parent=win):
                return
            bname = sel_state.get("book_name") or str(bid)
            try:
                cands = scan_continuous_pdf_books(HOME, book_ids=[bid])
            except Exception as e:
                messagebox.showerror("دمج كتاب محدد", f"تعذر فحص الكتاب:\n{e}", parent=win)
                return
            if not cands:
                messagebox.showinfo(
                    "دمج كتاب محدد",
                    f"الكتاب «{bname}» لا يحتاج دمجاً: إما أن أجزاءه مدمجة أصلاً، "
                    "أو ترقيمه غير مسلسل عبر ملفات منفصلة.",
                    parent=win,
                )
                return
            if not messagebox.askyesno(
                "دمج كتاب محدد",
                f"سيُدمج مصوَّر الكتاب «{bname}» وحده:\n"
                "• دمج ملفات كل سلسلة متسلسلة في ملف PDF واحد داخل مجلد الشاملة ٤ فقط.\n"
                "• عدم المساس بملفات الشاملة القديمة (pdf_Alukah).\n"
                "• إبقاء ترقيم المطبوع الحقيقي داخل الكتاب كما هو.\n"
                "• حفظ نسخة احتياطية من master.db قبل التعديل.\n\n"
                "هل تريد المتابعة؟",
                parent=win,
            ):
                return

            def _bg():
                try:
                    res = fix_continuous_pdf_books(HOME, book_ids=[bid], log=log)
                except Exception as ex:
                    win.after(0, lambda ex=ex: messagebox.showerror(
                        "دمج كتاب محدد", str(ex), parent=win))
                    return

                def _ok():
                    if not win.winfo_exists():
                        return
                    load_book_files(bid)
                    messagebox.showinfo(
                        "دمج كتاب محدد",
                        f"انتهى فحص «{bname}»:\n"
                        f"• أُصلح: {res['fixed']} — ملفات مدمجة: {res['merged_chains']}\n"
                        f"• متخطّى (سليم أصلاً): {res['skipped']} — فاشل: {res['failed']}",
                        parent=win,
                    )
                win.after(0, _ok)
            threading.Thread(target=_bg, daemon=True).start()

        btn_apply.configure(command=do_apply_shift)

    def do_reset_all_custom():
        if not ensure_shamela_closed("إرجاع الشاملة كما كانت"):
            return
        try:
            con = sqlite3.connect(os.path.join(HOME, "database", "master.db"))
            try:
                nb_custom = con.execute("SELECT COUNT(*) FROM book WHERE book_id >= ?", (CUSTOM_ID_START,)).fetchone()[0]
                na_custom = con.execute("SELECT COUNT(*) FROM author WHERE author_id >= ?", (CUSTOM_ID_START,)).fetchone()[0]
                nc_custom = con.execute("SELECT COUNT(*) FROM category WHERE category_id >= ?", (CUSTOM_ID_START,)).fetchone()[0]
            finally:
                con.close()
        except Exception as e:
            messagebox.showerror("إرجاع الشاملة كما كانت", f"تعذر قراءة قاعدة البيانات:\n{e}")
            return
        if not nb_custom and not na_custom and not nc_custom:
            messagebox.showinfo("إرجاع الشاملة كما كانت", "لا توجد كتب أو أقسام مضافة — الشاملة نظيفة أصلاً كما كانت.")
            return
        if not messagebox.askyesno(
            "تأكيد إرجاع الشاملة كما كانت",
            f"سيتم حذف كل ما أضافته الأداة دفعة واحدة وبسرعة:\n"
            f"• الكتب المضافة: {nb_custom}\n"
            f"• المؤلفون المضافون: {na_custom}\n"
            f"• الأقسام المضافة: {nc_custom}\n\n"
            "لن تُمسّ الكتب الرسمية للشاملة، ولا ملاحظاتك في database\\user، ولا ملفات الشاملة القديمة.\n"
            "وسيُحفظ احتياطياً master.db قبل التنفيذ.\n\nهل تريد المتابعة؟",
        ):
            return

        def work():
            sh = None
            try:
                sh = Shamela(log=log)
                res = sh.reset_all_custom(
                    backup=True, delete_pdfs=True,
                    progress=lambda a, b, nm: root.after(0, lambda a=a, b=b, nm=nm: set_progress(a, b, nm)),
                )
                def _after():
                    state["custom_books_count"] = 0
                    refresh_categories()
                    notify_modified("حذف جميع الكتب المضافة")
                    update_guided_banner()
                    messagebox.showinfo(
                        "تم إرجاع الشاملة كما كانت",
                        f"تم التنظيف بنجاح:\n"
                        f"• الكتب المحذوفة: {res['books']}\n"
                        f"• المؤلفون المحذوفون: {res['authors']}\n"
                        f"• الأقسام المحذوفة: {res['categories']}\n"
                        f"• مجلدات المصوَّرات المحذوفة: {res['pdf_dirs']}",
                    )
                root.after(0, _after)
            except Exception as e:
                state["failed"] = True
                log(f"خطأ في إرجاع الشاملة كما كانت: {e}")
                root.after(0, lambda e=e: messagebox.showerror("إرجاع الشاملة كما كانت", str(e)))
            finally:
                if sh is not None:
                    sh.close()
        run_thread(work, "إرجاع الشاملة كما كانت (حذف كل المضاف)")

    mng_desc_labels = []
    mng_btns = []
    for idx_m, (btn_txt, cmd, desc) in enumerate((
        ("الكتب المضافة / ربط مصوَّر / حذف", manage,
         "استعراض كتبك المضافة، وربط ملف أو مجلد مصوَّر بأي كتاب، أو حذف كتب محددة."),
        ("الأقسام المضافة ونقل الكتب", categories_window,
         "إنشاء أقسام جديدة، وإعادة تسميتها، ونقل كتبك المضافة بينها."),
        ("اعتماد كتاب من الشاملة ٤ (كمعتمد)", clone_official_dialog,
         "ينسخ كتاباً رسمياً من الشاملة ٤ طبق الأصل (بنصه وترقيمه وعناوينه وموافقته للمطبوع) باسم جديد كمعتمد ويربط به مصوَّره دون المساس بالرسمي."),
        ("فحص وإصلاح كل المصوَّرات", do_repair_pdf,
         "يفحص روابط مصوَّرات كل الكتب المضافة، ويكمل الأجزاء الناقصة، ويكتب تقرير الفحص."),
        ("إصلاح المصوّرات المرحّلة وغير المطابقة", pdf_alignment_dialog,
         "يعالج المصوّرات التي تظهر فيها رسالة «لا يقابلها شيء» أو تكون سابقةً أو متأخرةً بصفحة أو أكثر أمام النص (دون لمس ملفات القديمة)."),
        ("إعدادات المسارات...", lambda: paths_dialog(
             root, on_save=lambda: (
                 lbl_home_path.configure(text=HOME),
                 refresh_status(),
                 refresh_mirror_info(),
                 refresh_fw_state(),
                 refresh_drive_warning(),
                 refresh_categories(),
             )),
         "تغيير مسار الشاملة القديمة أو مجلد المصوَّرات أو النسخة الآمنة أو مجلد حفظ الكتب المضافة."),
        ("تقرير تشخيص ربط المصوَّرات", do_diag_pdf,
         "إنشاء تقرير نصي لفحص حالة ربط المصوَّرات عند الحاجة."),
    )):
        dl = ttk.Label(lf_mng, text=desc, anchor="e", justify="right", wraplength=420)
        dl.grid(row=idx_m, column=0, sticky="ew", padx=(0, 12), pady=4)
        bt = ttk.Button(lf_mng, text=btn_txt, width=34, command=cmd)
        bt.grid(row=idx_m, column=1, sticky="e", pady=4)
        mng_desc_labels.append(dl)
        mng_btns.append(bt)
    lbl_reset_warn = ttk.Label(
        lf_mng, anchor="e", justify="right", wraplength=420, foreground="#9b1c1c",
        text="يحذف كل الكتب والأقسام والمصوَّرات المضافة (1000001+) دفعةً واحدة لترجع الشاملة كما كانت تماماً."
    )
    lbl_reset_warn.grid(row=7, column=0, sticky="ew", padx=(0, 12), pady=(10, 4))
    mng_desc_labels.append(lbl_reset_warn)
    btn_reset_all = ttk.Button(
        lf_mng, text="إرجاع الشاملة كما كانت (حذف كل المضاف)",
        style="Danger.TButton", width=34, cursor="hand2",
        command=do_reset_all_custom,
    )
    btn_reset_all.grid(row=7, column=1, sticky="e", pady=(10, 4))
    _bind_auto_wrap(lf_mng, mng_desc_labels, reserve_fn=lambda: mng_btns[0].winfo_reqwidth() + 44)

    # =========================================================================
    # اللسان 3: إضافة كتب خارجية (bok / txt / epub / pdf) (داخل ScrollableFrame)
    # =========================================================================
    tab_gen_wrap = ScrollableFrame(nb, padding=8)
    nb.add(tab_gen_wrap, text="  إضافة كتب خارجية  ")
    tab_gen = tab_gen_wrap.inner

    lf_files = ttk.LabelFrame(tab_gen, text="١ - اختيار ملفات الكتب", padding=10)
    lf_files.grid(row=0, column=0, sticky="ew", pady=(0, 6))
    lf_files.columnconfigure(0, weight=1)
    ttk.Entry(lf_files, textvariable=v_file, justify="right").grid(row=0, column=0, sticky="ew", pady=(0, 6))
    f_btns = ttk.Frame(lf_files)
    f_btns.grid(row=1, column=0, sticky="e")
    ttk.Button(f_btns, text="اختيار ملف / ملفات...", command=browse).pack(side="right", padx=(0, 6))
    ttk.Button(f_btns, text="اختيار مجلد كامل...", command=browse_folder).pack(side="right", padx=(0, 6))
    btn_batch_info = ttk.Button(f_btns, text="تعديل بيانات كل كتاب...", command=edit_batch_info, state="disabled")
    btn_batch_info.pack(side="right")

    lf_info = ttk.LabelFrame(tab_gen, text="٢ - بيانات الكتاب", padding=10)
    lf_info.grid(row=1, column=0, sticky="ew", pady=(0, 6))
    lf_info.columnconfigure(0, weight=1)

    RtlEntry(lf_info, textvariable=v_name).grid(row=0, column=0, sticky="ew", pady=2)
    ttk.Label(lf_info, text="اسم الكتاب", anchor="e").grid(row=0, column=1, sticky="e", padx=8, pady=2)

    cmb_cat = ttk.Combobox(lf_info, textvariable=v_cat, values=[c[1] for c in categories], state="readonly", justify="right")
    cmb_cat.grid(row=1, column=0, sticky="ew", pady=2)
    ttk.Label(lf_info, text="القسم", anchor="e").grid(row=1, column=1, sticky="e", padx=8, pady=2)

    cmb_author = ttk.Combobox(lf_info, textvariable=v_author_pick, values=author_labels, justify="right")
    cmb_author.bind("<KeyRelease>", filter_authors)
    cmb_author.grid(row=2, column=0, sticky="ew", pady=2)
    ttk.Label(lf_info, text="المؤلف من الشاملة", anchor="e").grid(row=2, column=1, sticky="e", padx=8, pady=2)

    new_auth_row = ttk.Frame(lf_info)
    new_auth_row.grid(row=3, column=0, sticky="ew", pady=2)
    new_auth_row.columnconfigure(3, weight=1)
    ttk.Checkbutton(new_auth_row, text="موافق للمطبوع", variable=v_printed).grid(row=0, column=0, sticky="w", padx=(0, 10))
    ttk.Entry(new_auth_row, textvariable=v_death, width=8, justify="center").grid(row=0, column=1, padx=(0, 6))
    ttk.Label(new_auth_row, text="الوفاة (هـ):").grid(row=0, column=2, sticky="e", padx=(0, 10))
    RtlEntry(new_auth_row, textvariable=v_author).grid(row=0, column=3, sticky="ew")
    ttk.Label(lf_info, text="أو مؤلف جديد", anchor="e").grid(row=3, column=1, sticky="e", padx=8, pady=2)

    txt_biblio = tk.Text(lf_info, height=3, wrap="word")
    txt_biblio.tag_configure("rtl", justify="right")
    txt_biblio.grid(row=4, column=0, sticky="ew", pady=2)
    ttk.Label(lf_info, text="بطاقة الكتاب", anchor="e").grid(row=4, column=1, sticky="ne", padx=8, pady=2)

    lf_pdf = ttk.LabelFrame(tab_gen, text="٣ - ربط ملف مصوَّر (اختياري)", padding=10)
    lf_pdf.grid(row=2, column=0, sticky="ew", pady=(0, 6))
    lf_pdf.columnconfigure(0, weight=1)

    def browse_pdf():
        p = filedialog.askopenfilename(filetypes=[("PDF", "*.pdf")])
        if p:
            v_pdf.set(p)

    pdf_pick_row = ttk.Frame(lf_pdf)
    pdf_pick_row.grid(row=0, column=0, sticky="ew", pady=2)
    pdf_pick_row.columnconfigure(2, weight=1)
    ttk.Entry(pdf_pick_row, textvariable=v_cover, width=5, justify="center").grid(row=0, column=0, padx=(0, 6))
    ttk.Label(pdf_pick_row, text="الغلاف:").grid(row=0, column=1, padx=(0, 10))
    ttk.Entry(pdf_pick_row, textvariable=v_pdf, justify="left").grid(row=0, column=2, sticky="ew", padx=(0, 6))
    ttk.Button(pdf_pick_row, text="استعراض...", command=browse_pdf).grid(row=0, column=3)
    ttk.Label(lf_pdf, text="ملف المصوَّر", anchor="e").grid(row=0, column=1, sticky="e", padx=8, pady=2)

    pdf_chk_row = ttk.Frame(lf_pdf)
    pdf_chk_row.grid(row=1, column=0, columnspan=2, sticky="e", pady=2)
    ttk.Checkbutton(pdf_chk_row, text="اربط دون نسخ إن أمكن (ربط صلب)", variable=v_nocopy).pack(anchor="e", pady=1)
    ttk.Checkbutton(pdf_chk_row, text="ابحث تلقائياً عن المصوَّر في مجلد القديمة", variable=v_autofind).pack(anchor="e", pady=1)

    adv_open = [False]
    adv_frame = ttk.LabelFrame(tab_gen, text="خيارات الملفات النصية والإلكترونية", padding=10)
    adv_frame.columnconfigure(0, weight=1)
    ttk.Entry(adv_frame, textvariable=v_regex, justify="left").grid(row=0, column=0, sticky="ew", pady=2)
    ttk.Label(adv_frame, text="تعبير فاصل الصفحات").grid(row=0, column=1, sticky="e", padx=8, pady=2)
    ttk.Entry(adv_frame, textvariable=v_size, width=8, justify="center").grid(row=1, column=0, sticky="e", pady=2)
    ttk.Label(adv_frame, text="حجم الصفحة الآلي (حرف)").grid(row=1, column=1, sticky="e", padx=8, pady=2)
    ttk.Checkbutton(adv_frame, text="اكتشاف العناوين آلياً (باب / فصل / كتاب...)", variable=v_auto).grid(row=2, column=0, columnspan=2, sticky="e")
    ttk.Checkbutton(adv_frame, text="تحويل إحالات الهوامش (1) إلى صيغة الشاملة", variable=v_notes).grid(row=3, column=0, columnspan=2, sticky="e")
    adv_btns = ttk.Frame(adv_frame)
    adv_btns.grid(row=4, column=0, columnspan=2, sticky="e", pady=(4, 0))
    ttk.Button(adv_btns, text="قواعد الملفات النصية", command=lambda: messagebox.showinfo("قواعد الملفات النصية", TXT_HELP)).pack(side="right", padx=(0, 8))
    ttk.Button(adv_btns, text="إعادة القراءة بهذه الخيارات", command=read_file).pack(side="right")

    def toggle_adv():
        if adv_open[0]:
            adv_frame.grid_remove()
            adv_open[0] = False
            btn_adv.configure(text=rtl_text("خيارات متقدمة للملفات النصية (فاصل الصفحات والهوامش)"))
        else:
            adv_frame.grid(row=4, column=0, sticky="ew", pady=(4, 0))
            adv_open[0] = True
            btn_adv.configure(text=rtl_text("إخفاء الخيارات المتقدمة"))

    gen_act_row = ttk.Frame(tab_gen)
    gen_act_row.grid(row=3, column=0, sticky="ew", pady=(4, 2))
    btn_adv = ttk.Button(gen_act_row, text="خيارات متقدمة للملفات النصية (فاصل الصفحات والهوامش)", command=toggle_adv)
    btn_adv.pack(side="left")
    ttk.Button(gen_act_row, text="إضافة إلى الشاملة", style="Primary.TButton", cursor="hand2", command=do_add).pack(side="right")

    def _on_tab_changed(_event=None):
        try:
            cur = nb.select()
            if cur == str(tab_gen_wrap):
                ensure_authors_loaded(sync=False)
            elif cur == str(tab_mng_wrap):
                refresh_fw_state()
                refresh_mirror_info()
        except Exception:
            pass

    nb.bind("<<NotebookTabChanged>>", _on_tab_changed)

    # =========================================================================
    # الشريط السفلي المشترك: حالة التنفيذ الحالية + شريط التقدم + السجل القابل للتكبير
    # =========================================================================
    bottom_pane = ttk.Frame(paned, padding=(8, 6, 8, 8))
    bottom_pane.columnconfigure(0, weight=1)
    bottom_pane.rowconfigure(2, weight=1)
    paned.add(nb, weight=3)
    paned.add(bottom_pane, weight=1)

    act_row = ttk.Frame(bottom_pane)
    act_row.grid(row=0, column=0, sticky="ew", pady=(0, 2))
    act_row.columnconfigure(0, weight=1)
    lbl_activity = ttk.Label(act_row, textvariable=v_activity, anchor="e", font=("Tahoma", 10, "bold"), foreground="#555555")
    lbl_activity.grid(row=0, column=0, sticky="e")

    prog_row = ttk.Frame(bottom_pane)
    prog_row.grid(row=1, column=0, sticky="ew", pady=(0, 4))
    prog_row.columnconfigure(0, weight=1)
    progress = ttk.Progressbar(prog_row, mode="determinate", maximum=100, value=0)
    progress.grid(row=0, column=0, sticky="ew", padx=(0, 6))

    def clear_log():
        txt_log.configure(state="normal")
        txt_log.delete("1.0", "end")
        txt_log.configure(state="disabled")

    def open_large_log():
        lw = tk.Toplevel(root)
        lw.title("السجل الكامل")
        lw.geometry("900x600")
        lw.columnconfigure(0, weight=1)
        lw.rowconfigure(0, weight=1)
        lframe = ttk.Frame(lw, padding=6)
        lframe.grid(row=0, column=0, sticky="nsew")
        lframe.columnconfigure(0, weight=1)
        lframe.rowconfigure(0, weight=1)
        lt = tk.Text(lframe, wrap="word", background="#f9f9f9", font=("Tahoma", 10))
        lsb = ttk.Scrollbar(lframe, orient="vertical", command=lt.yview)
        lt.configure(yscrollcommand=lsb.set)
        lt.grid(row=0, column=0, sticky="nsew")
        lsb.grid(row=0, column=1, sticky="ns")
        make_log_widget(lt)

        def _refresh_log():
            raw = txt_log.get("1.0", "end-1c")
            lt.configure(state="normal")
            lt.delete("1.0", "end")
            lt.insert("1.0", raw, "rtl")
            lt.configure(state="disabled")
            lt.see("end")

        def _copy_all():
            clean = txt_log.get("1.0", "end")
            for ch in (RLM, LRE, RLE, PDF_BIDI):
                clean = clean.replace(ch, "")
            lw.clipboard_clear()
            lw.clipboard_append(clean)

        lbtns = ttk.Frame(lw, padding=(6, 0, 6, 8))
        lbtns.grid(row=1, column=0, sticky="ew")
        ttk.Button(lbtns, text="إغلاق", command=lw.destroy).pack(side="left", padx=4)
        ttk.Button(lbtns, text="تحديث", command=_refresh_log).pack(side="right", padx=4)
        ttk.Button(lbtns, text="نسخ السجل كله", command=_copy_all).pack(side="right", padx=4)
        _refresh_log()

    btn_stop = ttk.Button(prog_row, text="إيقاف العملية", command=request_cancel, state="disabled")
    btn_stop.grid(row=0, column=1, padx=(0, 6))
    ttk.Button(prog_row, text="تكبير السجل", command=open_large_log).grid(row=0, column=2, padx=(0, 6))
    ttk.Button(prog_row, text="مسح السجل", command=clear_log).grid(row=0, column=3)

    log_frame = ttk.Frame(bottom_pane)
    log_frame.grid(row=2, column=0, sticky="nsew")
    log_frame.columnconfigure(0, weight=1)
    log_frame.rowconfigure(0, weight=1)
    txt_log = tk.Text(
        log_frame, height=7, wrap="word",
        background="#fbfdff", foreground=_THEME_TEXT,
        relief="solid", borderwidth=1,
        highlightthickness=1, highlightbackground=_THEME_BORDER,
        font=("Tahoma", 10),
    )
    txt_log_sb = ttk.Scrollbar(log_frame, orient="vertical", command=txt_log.yview)
    txt_log.configure(yscrollcommand=txt_log_sb.set)
    txt_log.grid(row=0, column=0, sticky="nsew")
    txt_log_sb.grid(row=0, column=1, sticky="ns")
    make_log_widget(txt_log)

    # شريط التعريف بالعمل والتواصل (ثابت أسفل النافذة مع أيقونة واتساب ورابط مخفي)
    credit_bar = tk.Frame(outer, bg=_THEME_TINT, highlightthickness=1, highlightbackground=_THEME_BORDER, padx=12, pady=5)
    credit_bar.grid(row=2, column=0, sticky="ew", pady=(6, 0))
    credit_inner = tk.Frame(credit_bar, bg=_THEME_TINT)
    credit_inner.pack(anchor="center")
    tk.Label(
        credit_inner,
        text=rtl_text("عمل/ د. محمد عبد الرحمن زيادة"),
        font=("Tahoma", 10, "bold"),
        fg=_THEME_ACCENT,
        bg=_THEME_TINT,
    ).pack(side="right")
    tk.Label(
        credit_inner,
        text="   |   ",
        font=("Tahoma", 10),
        fg="#8aa3b8",
        bg=_THEME_TINT,
    ).pack(side="right")
    wa_icon = tk.PhotoImage(data=_WHATSAPP_ICON_B64)
    root._wa_icon = wa_icon
    wa_font_normal = ("Tahoma", 10, "bold")
    wa_font_hover = ("Tahoma", 10, "bold", "underline")
    lbl_wa = tk.Label(
        credit_inner,
        text=rtl_text("للتواصل عبر واتساب: "),
        image=wa_icon,
        compound="right",
        font=wa_font_normal,
        fg="#127c56",
        bg=_THEME_TINT,
        cursor="hand2",
    )
    lbl_wa.pack(side="right", padx=(0, 2))
    lbl_wa_num = tk.Label(
        credit_inner,
        text="\u200E+201147759365",
        justify="left",
        font=wa_font_normal,
        fg="#127c56",
        bg=_THEME_TINT,
        cursor="hand2",
    )
    lbl_wa_num.pack(side="right", padx=(0, 6))

    def _open_wa(_event=None):
        import webbrowser
        webbrowser.open("https://wa.me/201147759365")

    def _wa_enter(_e=None):
        lbl_wa.configure(fg="#0b5c3f", font=wa_font_hover)
        lbl_wa_num.configure(fg="#0b5c3f", font=wa_font_hover)

    def _wa_leave(_e=None):
        lbl_wa.configure(fg="#127c56", font=wa_font_normal)
        lbl_wa_num.configure(fg="#127c56", font=wa_font_normal)

    for _w in (lbl_wa, lbl_wa_num):
        _w.bind("<Button-1>", _open_wa)
        _w.bind("<Enter>", _wa_enter)
        _w.bind("<Leave>", _wa_leave)

    refresh_status()
    if state["shamela_running"]:
        log("تنبيه: برنامج الشاملة يعمل الآن، أغلقه قبل التعديل.")
    root.after(50, lambda: (refresh_mirror_info(), refresh_fw_state()))
    if bad:
        root.after(300, lambda: paths_dialog(root, startup_note="هذه المسارات غير موجودة على هذا الجهاز: "
                                             + "، ".join(bad) + "\nاخترها من جديد."))
    def on_app_close():
        if state.get("busy"):
            if not messagebox.askyesno("تنبيه", "هناك عملية تعمل الآن — هل تريد الإغلاق رغم ذلك؟"):
                return
            root.destroy()
            return
        if state.get("session_modified"):
            ans = messagebox.askyesnocancel(
                "تذكير بالحفظ الاحتياطي",
                "قمتَ بإضافة أو تعديل كتب أو مصوَّرات في هذه الجلسة دون تحديث خزنتك الفورية.\n\n"
                "هل تريد حفظ نسخة احتياطية الآن قبل الإغلاق؟",
            )
            if ans is True:
                nb.select(tab_mng_wrap)
                do_vault_save()
                return
            if ans is None:
                return
        root.destroy()

    root.protocol("WM_DELETE_WINDOW", on_app_close)
    root.mainloop()


# ---------------------------------------------------------------------------
# سطر الأوامر
# ---------------------------------------------------------------------------


# (اسم الوحدة، اسم الحزمة في pip، الغرض، إلزامية؟)
REQUIREMENTS = [
    ("access_parser", "access-parser", "قراءة ملفات bok", True),
    ("pypdf", "pypdf", "قراءة ملفات pdf", False),
    ("bidi", "python-bidi", "تصحيح اتجاه النص في pdf", False),
]


def pip_install(packages):
    """يركّب الحزم ببايثون نفسه الذي يشغّل الأداة (sys.executable) لا بأي pip آخر في PATH."""
    env = dict(os.environ, PYTHONUTF8="1", PIP_DISABLE_PIP_VERSION_CHECK="1", PIP_NO_INPUT="1")
    base = [sys.executable, "-m", "pip"]
    try:
        if subprocess.run(base + ["--version"], capture_output=True, env=env).returncode != 0:
            subprocess.run([sys.executable, "-m", "ensurepip", "--upgrade"], env=env)
        return subprocess.run(base + ["install", "--upgrade"] + list(packages), env=env).returncode == 0
    except Exception as e:
        print(f"تعذر تشغيل pip: {e}")
        return False


def _ask_auto_install(names):
    text = ("مكتبات ناقصة لا بد منها: " + "، ".join(names) +
            f"\n\nبايثون المستعمل: {sys.executable}\n\nهل تريد تركيبها الآن تلقائياً؟ (يلزم اتصال بالإنترنت، وقد يستغرق دقيقة)")
    if len(sys.argv) == 1:  # الواجهة الرسومية
        try:
            import tkinter as tk
            from tkinter import messagebox
            root = tk.Tk()
            root.withdraw()
            answer = messagebox.askyesno("مكتبات ناقصة", text)
            root.destroy()
            return answer
        except Exception:
            pass
    print(text)
    try:
        return sys.stdin is not None and sys.stdin.isatty() and input("[y/n] ").strip().lower() in ("y", "yes", "ن", "نعم")
    except Exception:
        return False


def check_requirements():
    """يتحقق من المكتبات عند الإقلاع؛ إن نقصت إلزامية يعرض تركيبها آلياً، وإلا يطبع أمر التركيب ويخرج.
    في الملف التنفيذي المجمّد المكتبات مضمّنة، فلا فحص ولا تركيب."""
    import importlib
    import importlib.util
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass
    if getattr(sys, "frozen", False):
        return

    def find_missing():
        return [r for r in REQUIREMENTS if importlib.util.find_spec(r[0]) is None]

    missing = find_missing()
    if not missing:
        return
    required = [r for r in missing if r[3]]
    optional = [r for r in missing if not r[3]]
    if required and _ask_auto_install([r[1] for r in required]):
        if pip_install([r[1] for r in required]):
            if optional:
                pip_install([r[1] for r in optional])  # فشلها لا يمنع العمل
            importlib.invalidate_caches()
            try:  # مجلد مكتبات المستخدم قد يُنشأ أثناء التركيب فلا يكون في sys.path
                import site
                user_site = site.getusersitepackages()
                if os.path.isdir(user_site) and user_site not in sys.path:
                    site.addsitedir(user_site)
            except Exception:
                pass
            missing = find_missing()
            if not missing:
                return
            required = [r for r in missing if r[3]]
            optional = [r for r in missing if not r[3]]
            if not required:
                print("تنبيه: مكتبات اختيارية ناقصة: " + "، ".join(r[1] for r in optional))
                return
    pip = f'"{sys.executable}" -m pip install '
    command = pip + " ".join(r[1] for r in required + optional)
    path = os.path.join(SCRIPT_DIR, "تركيب_المكتبات.txt")
    try:
        with open(path, "w", encoding="utf-8-sig", newline="\r\n") as f:
            f.write("انسخ السطر التالي إلى سطر الأوامر (cmd أو PowerShell) ونفّذه، ثم أعد تشغيل الأداة:\n\n")
            f.write(command + "\n\n")
            f.write("المكتبات الناقصة:\n")
            for r in required + optional:
                f.write(f"  {r[1]} — {r[2]} ({'إلزامية' if r[3] else 'اختيارية'})\n")
            f.write("\nأو دفعة واحدة من ملف المتطلبات:\n" + pip + "-r requirements.txt\n")
    except OSError:
        path = None
    if required:
        message = "مكتبات ناقصة لا بد منها: " + "، ".join(r[1] for r in required) + "\n"
    else:
        message = "مكتبات اختيارية ناقصة: " + "، ".join(r[1] for r in optional) + "\n"
    if path:
        message += f"انسخ سطر الأوامر من الملف:\n{path}\nثم نفّذه وأعد تشغيل الأداة."
    else:
        message += "لتركيبها نفّذ:\n" + command
    if required:
        print(message)
        if len(sys.argv) == 1:  # الواجهة الرسومية: تظهر الرسالة أيضاً في نافذة
            try:
                import tkinter as tk
                from tkinter import messagebox
                root = tk.Tk()
                root.withdraw()
                messagebox.showerror("مكتبات ناقصة", message)
            except Exception:
                pass
        sys.exit(1)
    print("تنبيه: " + message)


def self_test(home=None, no_popup=False):
    """اختبار ذاتي: بيئة التشغيل، وغياب jpype/fitz، وفحص جسر الجافا بـ ping
    إن وُجد مجلد شاملة. لا يعدّل شيئاً في مجلد الشاملة."""
    import importlib.util
    home = home or HOME
    frozen = bool(getattr(sys, "frozen", False))
    lines = []

    def out(msg=""):
        lines.append(str(msg))

    out(f"version: {APP_VERSION}")
    out(f"frozen: {str(frozen).lower()}")
    out(f"python: {sys.version.split()[0]}")
    out(f"architecture: {platform.architecture()[0]} ({platform.machine()})")
    out(f"os_64bit: {str(_os_is_64bit()).lower()}")
    ok = True
    for mod in ("jpype", "fitz"):
        present = mod in sys.modules or importlib.util.find_spec(mod) is not None
        out(f"{mod}: {'present (unexpected)' if present else 'absent'}")
        if mod in sys.modules:
            ok = False
    jar = _indexer_jar_path()
    out(f"indexer_jar: {jar} ({'found' if os.path.isfile(jar) else 'missing'})")
    java, xmx = _find_java_exe(home)
    out(f"shamela_home: {home}")
    out(f"java_exe: {java or 'not found'} ({xmx or '-'})")
    if java and os.path.isfile(jar):
        try:
            resp = JavaLuceneBridge.get(home).ping()
            out(f"ping: ok java_version={resp.get('java_version')} os_arch={resp.get('os_arch')} "
                f"lucene={resp.get('lucene')} codec={resp.get('codec')}")
        except Exception as e:
            ok = False
            out(f"ping: FAILED {e}")
    else:
        out("ping: skipped (no java.exe or no shamela_indexer.jar)")
    out("self-test: " + ("ok" if ok else "FAILED"))
    text = "\n".join(lines)
    attached = False
    if frozen and os.name == "nt":
        try:  # الملف التنفيذي بلا نافذة أوامر: الالتصاق بنافذة الأب إن شُغّل منها
            import ctypes
            if ctypes.windll.kernel32.AttachConsole(-1):
                attached = True
                sys.stdout = open("CONOUT$", "w", encoding="utf-8", errors="replace")
        except Exception:
            pass
    try:
        print(text)
    except Exception:
        pass
    if frozen:
        try:
            with open(os.path.join(SCRIPT_DIR, "shamela_self_test.txt"), "w", encoding="utf-8") as fh:
                fh.write(text + "\n")
        except OSError:
            pass
        if not no_popup and not attached:  # لا نافذة حوار في الاختبارات الآلية
            try:
                import tkinter as tk
                from tkinter import messagebox
                root = tk.Tk()
                root.withdraw()
                messagebox.showinfo("خادم الشاملة — فحص ذاتي", text)
                root.destroy()
            except Exception:
                pass
    return 0 if ok else 1


def main():
    if "--self-test" in sys.argv:
        home = None
        if "--home" in sys.argv:
            i = sys.argv.index("--home")
            if i + 1 < len(sys.argv):
                home = sys.argv[i + 1]
        sys.exit(self_test(home, no_popup="--no-popup" in sys.argv))
    check_requirements()
    if len(sys.argv) == 1:
        run_gui()
        return
    ap = argparse.ArgumentParser(description="إضافة كتب إلى المكتبة الشاملة")
    ap.add_argument("--home", default=HOME, help="مجلد الشاملة (الافتراضي: مجلد هذا الملف)")
    sub = ap.add_subparsers(dest="cmd")
    a = sub.add_parser("add", help="إضافة كتاب")
    a.add_argument("file", nargs="+", help="ملف واحد أو عدة ملفات، أو مجلد كامل (تضاف كل كتبه)")
    a.add_argument("--no-recursive", dest="recursive", action="store_false", default=True,
                   help="مع مجلد: لا تدخل المجلدات الفرعية")
    a.add_argument("--format", choices=["bok", "txt", "epub", "pdf"])
    a.add_argument("--heading-styles", help="أنماط فقرات إنديزاين التي تُعدّ عناوين، مثل: عنوان-وسط-عريض=1,عنوان-جانبي-عريض=2 "
                                            "(الافتراضي: كل نمط اسمه فيه «عنوان»)")
    a.add_argument("--no-quran", action="store_true", help="لا تستبدل وسوم الآيات بنصها من الشاملة")
    a.add_argument("--quran-partial", choices=["full", "tag"], default="full",
                   help="الاقتباس الجزئي من آية: full يضع الآية كاملة ويسرد المواضع للمراجعة (الافتراضي)، "
                        "tag يبقيه وسماً {آية السورة:رقم}")
    a.add_argument("--quran-docx", help="ملف docx للقرآن بديلاً عن فهرس الشاملة (الافتراضي quran.docx بجوار الأداة)")
    a.add_argument("--pdf-rtl", choices=["auto", "yes", "no"], default="auto", help="هل نص pdf مستخرج معكوساً؟")
    a.add_argument("--category", type=int, required=True, help="رقم القسم (انظر الأمر categories)")
    a.add_argument("--name", help="اسم الكتاب")
    a.add_argument("--author", help="اسم المؤلف (يُبحث عنه في الشاملة وإلا أنشئ جديداً)")
    a.add_argument("--author-id", type=int, help="رقم مؤلف موجود في الشاملة")
    a.add_argument("--death", type=int, help="سنة وفاة المؤلف الجديد")
    a.add_argument("--book-id", type=int, help="رقم الكتاب (الافتراضي آلي من 1000001)")
    a.add_argument("--page-regex", default=DEFAULT_TXT_PAGE_REGEX)
    a.add_argument("--page-size", type=int, default=DEFAULT_PAGE_SIZE)
    a.add_argument("--auto-titles", action="store_true")
    a.add_argument("--no-footnote-convert", action="store_true")
    a.add_argument("--printed", action="store_true", help="موافق للمطبوع")
    a.add_argument("--pdf", help="ملف PDF لربطه بالكتاب (مع كتاب واحد فقط)")
    a.add_argument("--pdf-cover", type=int, default=1, help="رقم صفحة الغلاف داخل PDF (الافتراضي 1)")
    a.add_argument("--link-mode", choices=["auto", "copy", "link"], default="auto",
                   help="auto: ربط صلب دون نسخ إن أمكن وإلا نسخ (الافتراضي)، copy: نسخ دائماً، link: ربط صلب فقط")
    a.add_argument("--old-pdf-root", help="مجلد PDF الشاملة القديمة للبحث التلقائي")
    a.add_argument("--auto-pdf", action="store_true", help="ابحث تلقائياً عن PDF كل كتاب في --old-pdf-root واربطه")
    a.add_argument("--dry-run", action="store_true", help="قراءة الملف وعرض ملخص دون إضافة")
    sub.add_parser("list", help="الكتب المضافة بهذه الأداة")
    d = sub.add_parser("delete", help="حذف كتاب مضاف")
    d.add_argument("book_id", type=int)
    sub.add_parser("categories", help="عرض الأقسام")
    sub.add_parser("pdf-report", help="فحص صيغة ربط PDF في كتب الشاملة الرسمية (تشخيص)")
    sub.add_parser("repair-pdf-links", help="إصلاح ربط PDF للكتب المضافة (تجريد أسماء المؤلفين من التشكيل، وإسناد جزء للصفحات بلا جزء)")
    sub.add_parser("check-pdf", help="فحص مصوَّر كل الكتب المضافة وإصلاح ما يمكن آلياً، مع تقرير بالباقي")
    sp = sub.add_parser("sync-old-pdf", help="مزامنة المصوَّرات الجديدة المضافة في الشاملة القديمة مع الكتب الموجودة هنا")
    sp.add_argument("--old-root", help="مجلد الشاملة القديمة (الافتراضي من الإعدادات)")
    sub.add_parser("repair-part-links", help="إكمال ربط أجزاء النص التي ليس لها ملف مصوَّر في الكتب المضافة")
    sub.add_parser("snapshot", help="لقطة سريعة للكتب المضافة في custom_backup (تتم آلياً بعد كل استيراد)")
    sub.add_parser("fast-backup", help="حفظ نسخة مرآة سريعة لقاعدة الشاملة (مع استثناء مجلد user)")
    sub.add_parser("fast-restore", help="استعادة فورية لقاعدة الشاملة من النسخة المرآة")
    ra = sub.add_parser("restore-after-update", help="بعد تحديث الشاملة: إعادة الكتب المضافة كما كانت بأرقامها")
    ra.add_argument("--from", dest="from_dir", help="مجلد اللقطة (الافتراضي custom_backup بجوار الأداة)")
    ra.add_argument("--old-root", help="مجلد الشاملة القديمة (الافتراضي من الإعدادات)")
    bk = sub.add_parser("backup", help="نسخ احتياطي للكتب المضافة (نصوصها وبياناتها)")
    bk.add_argument("dest", nargs="?", help="مجلد النسخة (الافتراضي بجوار الأداة بتاريخ اليوم)")
    rs = sub.add_parser("restore", help="استعادة الكتب المضافة من نسخة احتياطية")
    rs.add_argument("folder", help="مجلد النسخة الاحتياطية (الذي فيه backup.json)")
    lp = sub.add_parser("link-pdf", help="ربط كتاب موجود بملف PDF")
    lp.add_argument("book_id", type=int)
    lp.add_argument("file", help="ملف PDF")
    lp.add_argument("--cover", type=int, default=1, help="رقم صفحة الغلاف داخل PDF")
    lp.add_argument("--link-mode", choices=["auto", "copy", "link"], default="auto")
    lf = sub.add_parser("link-folder", help="ربط كتاب بمجلد PDF كامل (يتعرف على الأجزاء)")
    lf.add_argument("book_id", type=int)
    lf.add_argument("folder")
    lf.add_argument("--cover", type=int, default=1)
    lf.add_argument("--link-mode", choices=["auto", "copy", "link"], default="auto")
    mg = sub.add_parser("mega-import", help="استيراد كتب القديمة المرتبطة بـPDF من كتالوجها (قابل للتكرار بعد التحديثات)")
    mg.add_argument("old_root", help="مجلد الشاملة القديمة الرئيس (فيه Books وFiles)")
    mg.add_argument("--category", type=int, required=True, help="رقم قسم الكتب المستوردة")
    mg.add_argument("--limit", type=int, help="حد أقصى لعدد الكتب المستوردة")
    mg.add_argument("--mutamad-only", action="store_true", help="الكتب الموسومة «معتمد» فقط")
    mg.add_argument("--link-mode", choices=["auto", "copy", "link"], default="auto")
    mg.add_argument("--source", action="append", default=[], metavar="BKID=PATH",
                    help="ملف بديل لنص كتاب من القديمة (bok مصدَّر من برنامجها) حين لا يُقرأ ملفه الأصلي")
    mg.add_argument("--include-no-pdf", action="store_true",
                    help="واستورد أيضاً كتب القديمة التي ليس لها مصوَّر (نصاً فقط)")
    mg.add_argument("--only", type=int, nargs="+", help="أرقام كتب في القديمة (bkid) لاستيرادها وحدها، للتجربة")
    mg.add_argument("--single-category", action="store_true",
                    help="وضع كل الكتب المستوردة في القسم المحدد بـ --category بدلاً من أقسامها القديمة")
    so = sub.add_parser("scan-old", help="فحص الشاملة القديمة بحثاً عن موضع روابط PDF")
    so.add_argument("root", help="مجلد الشاملة القديمة الرئيس")
    sl = sub.add_parser("scan-links", help="فحص روابط PDF داخل ملفات bok القديمة")
    sl.add_argument("root", help="مجلد PDF الشاملة القديمة (pdf_Alukah)")
    args = ap.parse_args()

    try:
        if args.cmd == "categories":
            for cid, name in Shamela(args.home).categories():
                print(cid, name)
        elif args.cmd == "list":
            for b in Shamela(args.home).custom_books():
                print(b["book_id"], b["book_name"], "—", b["author_name"])
        elif args.cmd == "scan-links":
            print(scan_old_links(args.root))
        elif args.cmd == "scan-old":
            print(scan_old_shamela(args.root))
        elif args.cmd == "mega-import":
            mega_import(Shamela(args.home), args.old_root, args.category,
                        limit=args.limit, link_mode=args.link_mode,
                        mutamad_only=args.mutamad_only, only=args.only,
                        include_no_pdf=args.include_no_pdf,
                        overrides={int(x.split("=", 1)[0]): x.split("=", 1)[1] for x in args.source},
                        use_old_categories=not args.single_category)
        elif args.cmd == "link-folder":
            found = scan_pdf_folder(args.folder)
            if not found:
                print("لا ملفات PDF في هذا المجلد")
                sys.exit(1)
            print(link_book_pdfs(Shamela(args.home), args.book_id, found, args.cover, link_mode=args.link_mode))
        elif args.cmd == "link-pdf":
            print(link_book_pdf(Shamela(args.home), args.book_id, args.file, args.cover, link_mode=args.link_mode))
        elif args.cmd == "check-pdf":
            sh = Shamela(args.home)
            audit_custom_pdfs(sh)
            snapshot_custom_books(sh)
        elif args.cmd == "sync-old-pdf":
            sync_old_pdfs(Shamela(args.home), args.old_root)
        elif args.cmd == "repair-part-links":
            sh = Shamela(args.home)
            repair_custom_part_links(sh)
            snapshot_custom_books(sh)
        elif args.cmd == "snapshot":
            snapshot_custom_books(Shamela(args.home))
        elif args.cmd == "fast-backup":
            save_fast_mirror(args.home)
        elif args.cmd == "fast-restore":
            restore_fast_mirror(args.home)
        elif args.cmd == "restore-after-update":
            restore_after_update(Shamela(args.home), args.from_dir, args.old_root)
        elif args.cmd == "backup":
            dest = args.dest or os.path.join(
                SCRIPT_DIR, "shamela_custom_backup_" + datetime.datetime.now().strftime("%Y%m%d_%H%M%S"))
            export_custom_books(Shamela(args.home), dest)
        elif args.cmd == "restore":
            restore_custom_books(Shamela(args.home), args.folder)
        elif args.cmd == "pdf-report":
            print(make_pdf_report(args.home))
        elif args.cmd == "repair-pdf-links":
            sh = Shamela(args.home)
            repair_custom_pdf_links(sh)
            repair_custom_null_parts(sh)
        elif args.cmd == "delete":
            Shamela(args.home).delete_book(args.book_id)
        elif args.cmd == "add":
            ok, bad = run_add_batch(args)
            if bad:
                sys.exit(2)
        else:
            ap.print_help()
    except RuntimeError as e:
        print("خطأ:", e)
        sys.exit(1)


if __name__ == "__main__":
    main()
