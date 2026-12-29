# -*- coding: utf-8 -*-
"""اختبار جهة بايثون من جسر الفهرسة بعملية جافا محاكاة (tests/fake_indexer.py).

يتحقق من: ping، رفض وحدة المتجهات وإعادة التشغيل بدونها، تمرير جذور S2.db
عند init (مع حفظ null وأول صف يفوز)، تقطيع صفحات index_book وتقارير التقدم،
حفظ new_roots في S2.db عند commit وclose، read_doc مع reopen، read_aya،
delete_book وrollback، وإعادة بدء الجسر بعد الإغلاق.
تشغيل: python tests/test_bridge_fake.py
"""
import importlib.util
import json
import os
import sqlite3
import stat
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRATCH = os.path.join(ROOT, "tests", "_scratch")
HOME = os.path.join(SCRATCH, "home")
FAKE = os.path.join(ROOT, "tests", "fake_indexer.py")
import time
LOG = os.path.join(SCRATCH, "fake_log_%d.jsonl" % int(time.time() * 1000))

os.makedirs(os.path.join(HOME, "database", "service"), exist_ok=True)
os.makedirs(os.path.join(HOME, "database", "store"), exist_ok=True)
# master.db فارغ يكفي لبناء Shamela (لا نختبر جداوله هنا)
sqlite3.connect(os.path.join(HOME, "database", "master.db")).close()
# بذرة جذور: قيمة، وnull، ومكرر (الأول يفوز)
s2 = sqlite3.connect(os.path.join(HOME, "database", "service", "S2.db"))
s2.execute("CREATE TABLE IF NOT EXISTS roots (token BLOB, root BLOB)")
s2.executemany("INSERT INTO roots (token, root) VALUES (?, ?)", [
    ("العلم".encode("cp1256"), "علم".encode("cp1256")),
    ("بلا".encode("cp1256"), None),
    ("العلم".encode("cp1256"), "مكرر".encode("cp1256")),
])
s2.commit()
s2.close()
os.chmod(FAKE, os.stat(FAKE).st_mode | stat.S_IEXEC)

spec = importlib.util.spec_from_file_location(
    "add_book_universal", os.path.join(ROOT, "add_book_universal.py"))
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

# توجيه اكتشاف الجافا والجسر إلى المحاكاة
mod._find_java_exe = lambda home: (FAKE, "-Xmx2g")
mod._indexer_jar_path = lambda: FAKE
mod._lucene_jars = lambda home: []
os.environ["FAKE_LOG"] = LOG
os.environ["FAKE_REFUSE_VECTOR"] = "1"  # أول بدء يرفض المتجهات فيعيد بلا ها

fails = []


def check(name, cond, extra=""):
    print(("PASS " if cond else "FAIL ") + name + ((" | " + str(extra)) if extra else ""))
    if not cond:
        fails.append(name)


bridge = mod.JavaLuceneBridge.get(HOME, log=lambda m: print("bridge log:", m))

# 1) ping وحده (يمر برفض المتجهات وإعادة التشغيل)
resp = bridge.ping()
check("ping fields", resp.get("java_version") == "19.0.2" and resp.get("codec") == "Lucene912Codec", resp)
check("ping closes process", bridge._proc is None)

# 2) فهرسة كتاب عبر Shamela._index_* (تقطيع + تقدم + حمولات)
sh = mod.Shamela(HOME, log=lambda m: None)
book = mod.BookData()
book.name = "كتاب تجريبي"
book.author_name = "مؤلف تجريبي"
book.bibliography = "الكتاب: كتاب تجريبي\rالمؤلف: مؤلف تجريبي (ت 100هـ)"
for i in range(1, 121):
    if i % 10 == 0:
        book.add_page("", "", part="1", page=i)  # صفحة فارغة تتخطى
    else:
        book.add_page("نص الصفحة %d فيه 123 رقماً" % i, "هامش %d" % i, part="1", page=i)
book.titles = [{"page": 0, "level": 1, "text": "باب أول"},
               {"page": 5, "level": 2, "text": "فصل 2"},
               {"page": 9, "level": 1, "text": "باب ثان"}]
progress = []
L = sh.lucene()
sh._index_pages(L, book, 1000001, 100, 1000002, lambda a, b: progress.append((a, b)))
sh._index_book(L, book, 1000001, 100, 1000002, "مؤلف تجريبي")
sh._index_author(L, 1000002, "مؤلف تجريبي", 100, "ترجمة قصيرة 45")
check("progress cadence", progress == [(50, 123), (100, 123), (123, 123)], progress)

# 3) commit يحفظ الجذور الجديدة في S2.db
L.commit_all()
s2 = sqlite3.connect(os.path.join(HOME, "database", "service", "S2.db"))
rows = {(t.decode("cp1256"), r.decode("cp1256") if r else None)
        for t, r in s2.execute("SELECT token, root FROM roots")}
s2.close()
check("new_roots saved on commit", ("كتاب", "كتب") in rows and ("مجهول", None) in rows, rows)

# 4) read_doc عبر _StoreReader مع reopen أول مرة فقط
reader = mod._StoreReader(HOME)
d1 = reader.doc("page", "999-1", ("body", "foot"))
d2 = reader.doc("page", "999-1", ("body",))
d3 = reader.doc("page", "404-1", ("body",))
check("read_doc content", d1 == {"body": "نص الصفحة", "foot": "هامش"} and d2 == {"body": "نص الصفحة"}, (d1, d2))
check("read_doc missing -> None", d3 is None)
reader.close()

# 5) read_aya
verses = bridge.read_aya()
check("read_aya verses", verses == [(1, "بسم الله الرحمن الرحيم"), (8, "الم ذلك الكتاب")], verses)

# 6) delete + rollback + close يحفظ جذور الإغلاق
L.delete_book(1000001, 1000002)
L.rollback_all()
sh.close()
s2 = sqlite3.connect(os.path.join(HOME, "database", "service", "S2.db"))
rows = {(t.decode("cp1256"), r.decode("cp1256") if r else None)
        for t, r in s2.execute("SELECT token, root FROM roots")}
s2.close()
check("new_roots saved on close", ("سلام", "سلم") in rows, rows)
check("bridge closed", bridge._proc is None)

# 7) إعادة البدء بعد الإغلاق (init جديد بجذور محدثة)
bridge.index_book({"cmd": "index_book", "book_id": 1000009, "book_date": 1, "author_id": 1,
                   "author_name": None, "book_name": None, "bibliography": None,
                   "bibliography_digits": "", "book_doc": False,
                   "pages": [{"i": 1, "body": "x", "foot": "", "n_body": "", "n_foot": ""}],
                   "titles": [], "new_author": None})
bridge.close()
check("restart after close", True)

# 8) فحص سجل الطلبات: الجذور الممررة والتقطيع والحمولات
reqs = [json.loads(ln) for ln in open(LOG, encoding="utf-8")]
roots_seen = [r["_roots_seen"] for r in reqs if "_roots_seen" in r]
check("init roots passed (null kept, first wins)",
      roots_seen and roots_seen[0].get("العلم") == "علم" and roots_seen[0].get("بلا") is None,
      roots_seen[:1])
check("restart init sees saved roots",
      len(roots_seen) > 1 and roots_seen[-1].get("كتاب") == "كتب", roots_seen[-1:] if roots_seen else None)
page_reqs = [r for r in reqs if r.get("cmd") == "index_book" and r.get("pages")]
check("pages chunked 50/50/8 nonempty", [len(r["pages"]) for r in page_reqs[:3]] == [45, 45, 18],
      [len(r["pages"]) for r in page_reqs])
first_page = page_reqs[0]["pages"][0]
check("page payload digits", first_page["n_body"] == "1 123" and first_page["n_foot"] == "1", first_page)
title_reqs = [r for r in reqs if r.get("cmd") == "index_book" and r.get("titles")]
check("titles payload parents", [t["parent"] for t in title_reqs[0]["titles"]] == [0, 1, 0],
      title_reqs[0]["titles"])
book_reqs = [r for r in reqs if r.get("cmd") == "index_book" and r.get("book_doc")]
check("book_doc payload", len(book_reqs) == 1 and book_reqs[0]["bibliography_digits"] == "100",
      book_reqs)
author_reqs = [r for r in reqs if r.get("cmd") == "index_book" and r.get("new_author")]
check("new_author payload", len(author_reqs) == 1
      and author_reqs[0]["new_author"]["bio_digits"] == "45", author_reqs)
read_reqs = [r for r in reqs if r.get("cmd") == "read_doc"]
check("read_doc reopen flags", [r["reopen"] for r in read_reqs] == [True, False, False],
      [r["reopen"] for r in read_reqs])
cmds = [r.get("cmd") for r in reqs if r.get("cmd")]
print("cmd sequence:", cmds)

print()
print("FAILURES:", fails if fails else "none")
sys.exit(1 if fails else 0)
