# -*- coding: utf-8 -*-
"""يحوّل reference/add_book.py إلى add_book_universal.py بتحويلات جراحية مؤكدة بالمراسي.

كل تحويل يتحقق أن مرساه موجود بالعدد المتوقع تماماً، وإلا توقف. ما عدا المناطق
المذكورة يبقى النص مطابقاً للأصل حرفياً. بلا --write: فحص في الذاكرة فقط.
بـ --write: يكتب add_book_universal.py مرة واحدة (يرفض الكتابة فوق ملف موجود).
"""
import os
import re
import sys

BASE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(BASE, "reference", "add_book.py")
DST = os.path.join(BASE, "add_book_universal.py")

text = open(SRC, encoding="utf-8-sig").read().replace("\r\n", "\n")
changes = []


def repl(old, new, label, count=1):
    global text
    found = text.count(old)
    assert found == count, "%s: anchor found %dx, expected %d: %r" % (label, found, count, old[:90])
    text = text.replace(old, new)
    changes.append(label)


def repl_region(start, end, new, label):
    global text
    assert text.count(start) == 1, "%s: start anchor not unique: %r" % (label, start[:90])
    i = text.index(start)
    j = text.index(end, i)
    text = text[:i] + new + text[j:]
    changes.append(label)


# ---------------------------------------------------------------------------
# 1) الترويسة والاستيرادات ومسار الأداة
# ---------------------------------------------------------------------------
repl('add_book.py — إضافة كتب إلى المكتبة الشاملة (الإصدار 4 / 1448)',
     'ShamelaBooksTool — أداة الكتب والمصوَّرات للمكتبة الشاملة (الإصدار 4 / 1448)\n'
     'نسخة عامة مفتوحة المصدر (MIT) من أداة إضافة الكتب إلى الشاملة.',
     "docstring title")
repl('المتطلبات:  Python 3.8+ (64 بت)  و  pip install JPype1 access-parser\n'
     'يستعمل آلة جافا ومكتبات Lucene المرفقة مع برنامج الشاملة نفسه.',
     'لا تحتاج تثبيت بايثون ولا جافا: الفهرسة تتم بجسر جافا صغير (shamela_indexer.jar)\n'
     'يعمل بآلة جافا ومكتبات Lucene المرفقة مع برنامج الشاملة نفسه على جهاز المستخدم.\n'
     'عند التشغيل من المصدر: Python 3.8+ و pip install access-parser pypdf python-bidi',
     "docstring requirements")
repl('python add_book.py', 'ShamelaBooksTool.exe', "docstring usage", count=6)

repl('import argparse\nimport collections',
     'import argparse\nimport atexit\nimport collections', "import atexit")
repl('import os\nimport posixpath\nimport re',
     'import os\nimport platform\nimport posixpath\nimport queue\nimport re', "import platform/queue")
repl('import sys\nimport threading',
     'import sys\nimport tempfile\nimport threading', "import tempfile")
repl('SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))',
     'if getattr(sys, "frozen", False):  # ملف تنفيذي مجمّد بـ PyInstaller: الإعدادات بجوار الـ exe\n'
     '    SCRIPT_DIR = os.path.dirname(os.path.abspath(sys.executable))\n'
     'else:\n'
     '    SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))',
     "SCRIPT_DIR frozen-aware")

repl('''    """مجلد الشاملة 4: المختار في نافذة «المسارات»، ثم مجلد هذا الملف، ثم المتغير SHAMELA_HOME،
    ثم المسارات المعروفة."""
    candidates = [_early_settings().get("shamela_home", ""), SCRIPT_DIR, os.environ.get("SHAMELA_HOME", ""),
                  r"E:\\shamela4_1", r"D:\\libraries\\shamela4"]''',
     '''    """مجلد الشاملة 4: المختار في نافذة «المسارات»، ثم مجلد الأداة، ثم المتغير SHAMELA_HOME."""
    candidates = [_early_settings().get("shamela_home", ""), SCRIPT_DIR, os.environ.get("SHAMELA_HOME", "")]''',
     "find_shamela_home no personal paths")

# ---------------------------------------------------------------------------
# 2) QuranText عبر الجسر
# ---------------------------------------------------------------------------
repl('''    def __init__(self, home=HOME, docx=None, log=print):
        self.verses = {}''',
     '''    def __init__(self, home=None, docx=None, log=print):
        home = home or HOME
        self.verses = {}''',
     "QuranText home=None")
repl_region('    def _from_shamela(self, home):', '    def _from_docx(self, path):',
            '''    def _from_shamela(self, home):
        bridge = JavaLuceneBridge.get(home)
        bases, total = [], 0
        for c in AYAH_COUNTS:
            bases.append(total)
            total += c
        for gid, body in bridge.read_aya():
            sura = next(s for s in range(114, 0, -1) if bases[s - 1] < gid)
            self.verses[(sura, gid - bases[sura - 1])] = body

''', "QuranText._from_shamela via bridge")

# ---------------------------------------------------------------------------
# 3) قراءة pdf بـ pypdf بدل PyMuPDF
# ---------------------------------------------------------------------------
repl('# قارئ ملفات pdf (يحتاج PyMuPDF:  pip install pymupdf)',
     '# قارئ ملفات pdf (يحتاج pypdf:  pip install pypdf)', "pdf comment")
repl_region('def read_pdf(path, rtl="auto", convert_notes=True, log=print):', '    if not sizes:',
            r'''def _pdf_page_lines(page):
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
''', "read_pdf via pypdf")

# ---------------------------------------------------------------------------
# 4) كلاس Lucene (JPype) ← JavaLuceneBridge
# ---------------------------------------------------------------------------
BRIDGE = r'''# ---------------------------------------------------------------------------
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

    def delete_book(self, book_id, delete_author_id=None):
        self._call({"cmd": "delete_book", "book_id": book_id, "delete_author_id": delete_author_id})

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


'''
repl_region('# ---------------------------------------------------------------------------\n# Lucene عبر JPype',
            '# ---------------------------------------------------------------------------\n# قاعدة الشاملة',
            BRIDGE, "Lucene class -> JavaLuceneBridge")

# ---------------------------------------------------------------------------
# 5) كلاس Shamela: home ديناميكي، إغلاق كامل، فهرسة عبر الجسر
# ---------------------------------------------------------------------------
repl('''class Shamela:
    def __init__(self, home=HOME, log=print):
        self.home = home''',
     '''class Shamela:
    def __init__(self, home=None, log=print):
        home = home or HOME
        self.home = home''',
     "Shamela home=None")
repl('            self._lucene = Lucene(self.home)',
     '            self._lucene = JavaLuceneBridge.get(self.home, self.log)',
     "Shamela.lucene bridge")
repl('''    def close(self):
        """إغلاق كاتبات الفهرسة مرة واحدة في نهاية العملية الجماعية (تبقى مفتوحة
        ومشتركة بين كتب العملية الواحدة توفيراً لكلفة فتحها وإغلاقها لكل كتاب)."""
        if self._lucene is not None:
            try:
                self._lucene.close()
            except Exception:
                pass
            self._lucene = None''',
     '''    def close(self):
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
            pass''',
     "Shamela.close closes db too")
repl('''            else:
                for idx_name, field_name, val in (
                    ("page", "book_key", str(book_id)),
                    ("title", "book_key", str(book_id)),
                    ("book", "id", str(book_id)),
                    ("s_book", "id", str(book_id)),
                ):
                    try:
                        lucene.writer(idx_name).deleteDocuments(lucene.Term(field_name, val))
                    except Exception:
                        pass
                if new_author:
                    for idx_name in ("author", "s_author"):
                        try:
                            lucene.writer(idx_name).deleteDocuments(lucene.Term("id", str(author_id)))
                        except Exception:
                            pass''',
     '''            else:
                try:
                    lucene.delete_book(book_id, author_id if new_author else None)
                except Exception:
                    pass''',
     "add_book cleanup via bridge delete")
repl_region('    def _base_doc(self, L, book_id, book_date, author_id, doc_id, page_value):',
            '    # --- الحذف ---',
            r'''    @staticmethod
    def _index_payload(book_id, book_date, author_id, pages=None, titles=None,
                       book_doc=False, book_name=None, author_name=None,
                       bibliography=None, bibliography_digits="", new_author=None):
        return {"cmd": "index_book", "book_id": book_id, "book_date": book_date,
                "author_id": author_id, "author_name": author_name, "book_name": book_name,
                "bibliography": bibliography, "bibliography_digits": bibliography_digits,
                "book_doc": book_doc, "pages": pages or [], "titles": titles or [],
                "new_author": new_author}

    def _index_pages(self, L, book, book_id, book_date, author_id, progress):
        total = len(book.pages) + len(book.titles)
        chunk = []
        for i, page in enumerate(book.pages, 1):
            if page["body"] or page["foot"]:
                chunk.append({"i": i, "body": page["body"], "foot": page["foot"],
                              "n_body": digits_only(page["body"]),
                              "n_foot": digits_only(page["foot"])})
            if i % 50 == 0:
                if chunk:
                    L.index_book(self._index_payload(book_id, book_date, author_id, pages=chunk))
                    chunk = []
                if progress:
                    progress(i, total)
        if chunk:
            L.index_book(self._index_payload(book_id, book_date, author_id, pages=chunk))
        parents = self.title_parents(book.titles)
        titles = [{"i": i, "text": t["text"], "parent": parents[i - 1],
                   "n_body": digits_only(t["text"])} for i, t in enumerate(book.titles, 1)]
        for start in range(0, len(titles), 500):
            L.index_book(self._index_payload(book_id, book_date, author_id,
                                             titles=titles[start:start + 500]))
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

''', "_index_pages/_index_book/_index_author via bridge")
repl('''        L = self.lucene()
        try:
            L.writer("page").deleteDocuments(L.Term("book_key", str(book_id)))
            L.writer("title").deleteDocuments(L.Term("book_key", str(book_id)))
            L.writer("book").deleteDocuments(L.Term("id", str(book_id)))
            L.writer("s_book").deleteDocuments(L.Term("id", str(book_id)))
            others = self.db.execute("SELECT COUNT(*) FROM author_book WHERE author_id = ? AND book_id <> ?", (author_id, book_id)).fetchone()[0]
            drop_author = author_id >= CUSTOM_ID_START and others == 0
            if drop_author:
                L.writer("author").deleteDocuments(L.Term("id", str(author_id)))
                L.writer("s_author").deleteDocuments(L.Term("id", str(author_id)))
            L.commit_all()''',
     '''        L = self.lucene()
        try:
            others = self.db.execute("SELECT COUNT(*) FROM author_book WHERE author_id = ? AND book_id <> ?", (author_id, book_id)).fetchone()[0]
            drop_author = author_id >= CUSTOM_ID_START and others == 0
            L.delete_book(book_id, author_id if drop_author else None)
            L.commit_all()''',
     "delete_book via bridge")

# ---------------------------------------------------------------------------
# 6) تقرير PDF و_StoreReader عبر الجسر
# ---------------------------------------------------------------------------
repl('def make_pdf_report(home=HOME, log=print):',
     'def make_pdf_report(home=None, log=print):', "make_pdf_report home=None")
repl('''    صيغة pdf_links، وأماكن ملفات PDF الفعلية على القرص، وأي إعداد يحدد مجلدها."""
    import glob as _glob''',
     '''    صيغة pdf_links، وأماكن ملفات PDF الفعلية على القرص، وأي إعداد يحدد مجلدها."""
    home = home or HOME
    import glob as _glob''',
     "make_pdf_report home resolve")
repl('''    log(f"كتب تقرير ربط PDF في: {target}")
    return target''',
     '''    log(f"كتب تقرير ربط PDF في: {target}")
    db.close()
    return target''',
     "make_pdf_report closes Shamela")
repl_region('class _StoreReader:',
            '# ---------------------------------------------------------------------------\n# سجل الكتب المضافة',
            '''class _StoreReader:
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


''', "_StoreReader via bridge")

# ---------------------------------------------------------------------------
# 7) النسخة الآمنة والمرآة: افتراضيات بجوار مجلد الشاملة، بلا مسارات شخصية
# ---------------------------------------------------------------------------
repl('SAFE_DEFAULT = r"D:\\AI programs\\shamela4_safe"\n', '', "remove SAFE_DEFAULT")
repl('SAFE_FILES = ["add_book.py",',
     'SAFE_FILES = ["ShamelaBooksTool.exe", "add_book.py",', "SAFE_FILES add exe")
repl(r'D:\\libraries\\shamela4', '{home}', "SAFE_README home placeholder", count=5)
repl(r'  - مجلد الشاملة القديمة D:\\shamlas في مكانه',
     '  - مجلد الشاملة القديمة {old_root} في مكانه', "SAFE_README old_root placeholder")
repl('للاحتياط من تلف القرص D:', 'للاحتياط من تلف القرص:', "SAFE_README no drive letter")
repl('''  - custom_sources.jsonl      : مصدر كل كتاب مضاف في الشاملة القديمة وملفات مصوَّره بأجزائها.''',
     '''  - custom_sources.jsonl      : مصدر كل كتاب مضاف في الشاملة القديمة وملفات مصوَّره بأجزائها.
  - ShamelaBooksTool.exe      : الأداة نفسها (النسخة العامة).''',
     "SAFE_README exe line")
repl('''def safe_copy_dir():
    return load_settings().get("safe_copy_dir") or SAFE_DEFAULT''',
     '''def _beside_home(home, suffix):
    """مجلد بجوار مجلد الشاملة 4: <الأب>/<اسم مجلد الشاملة><لاحقة>."""
    home = home or HOME
    parent = os.path.dirname(os.path.normpath(home)) or home
    name = os.path.basename(os.path.normpath(home)) or "shamela4"
    return os.path.join(parent, f"{name}{suffix}")


def safe_copy_dir(home=None):
    """مكان النسخة الآمنة: المختار في «المسارات»، وإلا بجوار مجلد الشاملة 4."""
    return load_settings().get("safe_copy_dir") or _beside_home(home, "_safe")''',
     "safe_copy_dir beside home")
repl('    dest = safe_copy_dir()\n    if os.path.normcase(os.path.abspath(dest))',
     '    dest = safe_copy_dir(home)\n    if os.path.normcase(os.path.abspath(dest))',
     "mirror_safe_copy dest")
repl('''    with open(os.path.join(dest, "اقرأني - الاستعادة.txt"), "w", encoding="utf-8") as fh:
        fh.write(SAFE_README)''',
     '''    with open(os.path.join(dest, "اقرأني - الاستعادة.txt"), "w", encoding="utf-8") as fh:
        fh.write(SAFE_README.replace("{home}", home).replace(
            "{old_root}", load_settings().get("old_root") or "مجلد الشاملة القديمة"))''',
     "SAFE_README formatted with real paths")
repl('    alt = os.path.join(safe_copy_dir(), rel)',
     '    alt = os.path.join(safe_copy_dir(home), rel)', "_safe_alt home")
repl('''def mirror_dir(home=HOME):
    """مسار مجلد النسخة المرآة السريعة لقاعدة الشاملة."""
    d = load_settings().get("mirror_dir")
    if d:
        return d
    name = os.path.basename(os.path.normpath(home or HOME)) or "shamela4"
    return os.path.join(r"D:\\AI programs", f"{name}_db_mirror")''',
     '''def mirror_dir(home=None):
    """مسار مجلد النسخة المرآة السريعة لقاعدة الشاملة: المختار في «المسارات»،
    وإلا بجوار مجلد الشاملة 4."""
    d = load_settings().get("mirror_dir")
    if d:
        return d
    return _beside_home(home, "_db_mirror")''',
     "mirror_dir beside home")
repl('def mirror_backup_info(dest=None, home=HOME):',
     'def mirror_backup_info(dest=None, home=None):', "mirror_backup_info home=None")
repl('''    path = dest or mirror_dir(home)''',
     '''    home = home or HOME
    path = dest or mirror_dir(home)''',
     "mirror_backup_info home resolve")
repl('''def save_fast_mirror(home=HOME, dest=None, log=print):
    """يحفظ نسخة مرآة سريعة كاملة لقاعدة الشاملة (مع استثناء مجلد user)."""''',
     '''def save_fast_mirror(home=None, dest=None, log=print):
    """يحفظ نسخة مرآة سريعة كاملة لقاعدة الشاملة (مع استثناء مجلد user)."""
    home = home or HOME
    JavaLuceneBridge.close_shared(home)  # لا مقبض مفتوح يحجب robocopy''',
     "save_fast_mirror home=None + close bridge")
repl('''def restore_fast_mirror(home=HOME, src=None, log=print):
    """يستعيد قاعدة الشاملة فوراً من النسخة المرآة مع الحفاظ على مجلد user."""''',
     '''def restore_fast_mirror(home=None, src=None, log=print):
    """يستعيد قاعدة الشاملة فوراً من النسخة المرآة مع الحفاظ على مجلد user."""
    home = home or HOME
    JavaLuceneBridge.close_shared(home)  # لا مقبض مفتوح يحجب robocopy''',
     "restore_fast_mirror home=None + close bridge")
repl('log(f"تنبيه: تعذر تحديث النسخة الآمنة في {safe_copy_dir()}: {e}")',
     'log(f"تنبيه: تعذر تحديث النسخة الآمنة في {safe_copy_dir(home)}: {e}")',
     "snapshot safe_copy_dir(home)")
repl('    dest = safe_copy_dir()\n    if dest and os.path.isdir(os.path.join(dest, SNAPSHOT_DIR)):',
     '    dest = safe_copy_dir(home)\n    if dest and os.path.isdir(os.path.join(dest, SNAPSHOT_DIR)):',
     "update_snapshot_rows safe_copy_dir(home)")
repl('        alt = os.path.join(safe_copy_dir(), SNAPSHOT_DIR)',
     '        alt = os.path.join(safe_copy_dir(shamela.home), SNAPSHOT_DIR)',
     "restore_after_update safe snapshot")
repl('        alt = os.path.join(safe_copy_dir(), SOURCES_NAME)',
     '        alt = os.path.join(safe_copy_dir(shamela.home), SOURCES_NAME)',
     "restore_after_update safe sources")

# ---------------------------------------------------------------------------
# 8) نافذة المسارات وأول تشغيل بلا إعادة فتح الأداة
# ---------------------------------------------------------------------------
repl('''    defaults = {
        "shamela_home": HOME,
        "safe_copy_dir": safe_copy_dir() if "safe_copy_dir" in globals() else "",
        "mirror_dir": mirror_dir(HOME) if "mirror_dir" in globals() else "",
    }''',
     '''    defaults = {
        "shamela_home": HOME,
        "safe_copy_dir": safe_copy_dir(HOME),
        "mirror_dir": mirror_dir(HOME),
    }''',
     "paths_dialog defaults beside home")
repl('''        def browse(v=v, label=label):
            d = filedialog.askdirectory(title=label, initialdir=v.get() or None, parent=win)
            if d:
                v.set(os.path.normpath(d))
                if v is vars_["old_root"] and not os.path.isdir(vars_["old_pdf_root"].get()):
                    vars_["old_pdf_root"].set(os.path.join(os.path.normpath(d), "pdf_Alukah"))''',
     '''        def browse(v=v, label=label, key=key):
            d = filedialog.askdirectory(title=label, initialdir=v.get() or None, parent=win)
            if d:
                d = os.path.normpath(d)
                if key == "shamela_home":
                    # النسخة الآمنة والمرآة بجوار مجلد الشاملة المختار، ما لم يغيّرهما المستخدم
                    for k2, suffix in (("safe_copy_dir", "_safe"), ("mirror_dir", "_db_mirror")):
                        cur = vars_[k2].get().strip()
                        if not cur or _norm_dir(cur) == _norm_dir(
                                _beside_home(vars_["shamela_home"].get() or HOME, suffix)):
                            vars_[k2].set(_beside_home(d, suffix))
                v.set(d)
                if key == "old_root" and not os.path.isdir(vars_["old_pdf_root"].get()):
                    vars_["old_pdf_root"].set(os.path.join(d, "pdf_Alukah"))''',
     "paths_dialog browse fills beside-home defaults")
repl('''        cur = load_settings()
        for key, _l, _c in fields:
            cur[key] = os.path.normpath(vars_[key].get().strip()) if vars_[key].get().strip() else ""
        cur.setdefault("recorded_old_root", cur.get("old_root"))
        cur.setdefault("recorded_old_pdf_root", cur.get("old_pdf_root"))
        save_settings(cur)
        restart = _norm_dir(cur.get("shamela_home")) != _norm_dir(HOME)
        messagebox.showinfo("المسارات", "حُفظت المسارات لهذا الجهاز." +
                            ("\\nأعد فتح الأداة ليعمل مجلد الشاملة 4 الجديد." if restart else ""), parent=win)''',
     '''        cur = load_settings()
        for key, _l, _c in fields:
            cur[key] = os.path.normpath(vars_[key].get().strip()) if vars_[key].get().strip() else ""
        if cur.get("shamela_home"):
            if not cur.get("safe_copy_dir"):
                cur["safe_copy_dir"] = _beside_home(cur["shamela_home"], "_safe")
            if not cur.get("mirror_dir"):
                cur["mirror_dir"] = _beside_home(cur["shamela_home"], "_db_mirror")
        cur.setdefault("recorded_old_root", cur.get("old_root"))
        cur.setdefault("recorded_old_pdf_root", cur.get("old_pdf_root"))
        save_settings(cur)
        if cur.get("shamela_home"):
            globals()["HOME"] = cur["shamela_home"]  # يعمل فوراً دون إعادة فتح الأداة
        messagebox.showinfo("المسارات", "حُفظت المسارات لهذا الجهاز.", parent=win)''',
     "paths_dialog save: beside-home fill + HOME update, no restart")
repl('''    bad = check_paths()
    try:
        shamela = Shamela()
    except Exception as e:
        paths_dialog(startup_note=f"لم تُعثر على الشاملة 4 ({e}).\\nاختر المسارات على هذا الجهاز ثم أعد فتح الأداة.")
        return''',
     '''    bad = check_paths()
    first_run = not os.path.isfile(SETTINGS_PATH)
    if first_run or bad:
        paths_dialog(startup_note=(
            "أول تشغيل للأداة: اختر مجلد الشاملة 4 (ومجلد الشاملة القديمة إن وجد) ثم احفظ."
            if first_run else
            "هذه المسارات غير موجودة على هذا الجهاز: " + "، ".join(bad) + "\\nاخترها من جديد."))
        bad = check_paths()
    try:
        shamela = Shamela()
    except Exception as e:
        paths_dialog(startup_note=f"لم تُعثر على الشاملة 4 ({e}).\\nاختر مجلد الشاملة 4 على هذا الجهاز ثم احفظ.")
        bad = check_paths()
        try:
            shamela = Shamela()
        except Exception:
            return''',
     "run_gui first-run paths dialog, no restart")
repl('    shamela.db.close()\n    author_labels',
     '    shamela.close()\n    author_labels', "run_gui startup close")
repl('("إعدادات المسارات...", lambda: paths_dialog(root, on_save=refresh_mirror_info),',
     '("إعدادات المسارات...", lambda: paths_dialog(\n             root, on_save=lambda: (refresh_mirror_info(), refresh_categories())),',
     "paths button refreshes categories too")
repl('    mv_root = tk.StringVar(value=s0.get("old_root") or r"D:\\shamlas")',
     '    mv_root = tk.StringVar(value=s0.get("old_root") or "")',
     "mega old_root no personal default")

# ---------------------------------------------------------------------------
# 9) إغلاق مقابض Shamela كاملة في الواجهة (جسر + قاعدة)
# ---------------------------------------------------------------------------
repl('sh_auth.db.close()', 'sh_auth.close()', "GUI sh_auth close")
repl('sh.db.close()', 'sh.close()', "GUI sh close", count=8)
repl('sh_tmp.db.close()', 'sh_tmp.close()', "GUI sh_tmp close")
repl('sh_list.db.close()', 'sh_list.close()', "GUI sh_list close")
repl('''            db.close()
            state["batch"] = []''',
     '''            db.close()  # إغلاق كامل: جسر الفهرسة وقاعدة master.db
            state["batch"] = []''',
     "batch add close comment")
for old, new, label in (
    ('''            def work():
                try:
                    n = export_custom_books(Shamela(log=log), dest)''',
     '''            def work():
                sh = None
                try:
                    sh = Shamela(log=log)
                    n = export_custom_books(sh, dest)''',
     "GUI backup closes Shamela"),
    ('''            def work():
                try:
                    ok, skip, fail = restore_custom_books(Shamela(log=log), src)''',
     '''            def work():
                sh = None
                try:
                    sh = Shamela(log=log)
                    ok, skip, fail = restore_custom_books(sh, src)''',
     "GUI restore closes Shamela"),
    ('''            def work():
                try:
                    n = snapshot_custom_books(Shamela(log=log), log=log)''',
     '''            def work():
                sh = None
                try:
                    sh = Shamela(log=log)
                    n = snapshot_custom_books(sh, log=log)''',
     "GUI snapshot closes Shamela"),
    ('''            def work():
                try:
                    st = restore_after_update(Shamela(log=log), log=log)''',
     '''            def work():
                sh = None
                try:
                    sh = Shamela(log=log)
                    st = restore_after_update(sh, log=log)''',
     "GUI after-update closes Shamela"),
):
    repl(old, new, label)
# finally blocks for the four handlers above (identical except-block tails are
# distinguished by their log lines)
for logline in ("خطأ في النسخ الاحتياطي", "خطأ في الاستعادة", "خطأ في اللقطة", "خطأ في الاستعادة بعد التحديث"):
    old = '                except Exception as e:\n                    state["failed"] = True\n                    log(f"%s: {e}")' % logline
    assert text.count(old) == 1, "handler except anchor: " + logline
    # append finally after the except block: find the run_thread line that follows
    i = text.index(old)
    j = text.index("            run_thread(work,", i)
    text = text[:j] + "                finally:\n                    if sh is not None:\n                        sh.close()\n" + text[j:]
    changes.append("finally sh.close() after " + logline)

# ---------------------------------------------------------------------------
# 10) المتطلبات والاختبار الذاتي ونقطة الدخول
# ---------------------------------------------------------------------------
repl('''REQUIREMENTS = [
    ("jpype", "JPype1", "تشغيل Lucene (فهارس الشاملة)", True),
    ("access_parser", "access-parser", "قراءة ملفات bok", True),
    ("fitz", "pymupdf", "قراءة ملفات pdf", False),
    ("bidi", "python-bidi", "تصحيح اتجاه النص في pdf", False),
]''',
     '''REQUIREMENTS = [
    ("access_parser", "access-parser", "قراءة ملفات bok", True),
    ("pypdf", "pypdf", "قراءة ملفات pdf", False),
    ("bidi", "python-bidi", "تصحيح اتجاه النص في pdf", False),
]''',
     "REQUIREMENTS without jpype/fitz")
repl('''def check_requirements():
    """يتحقق من المكتبات عند الإقلاع؛ إن نقصت إلزامية يعرض تركيبها آلياً، وإلا يطبع أمر التركيب ويخرج."""
    import importlib
    import importlib.util
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass''',
     '''def check_requirements():
    """يتحقق من المكتبات عند الإقلاع؛ إن نقصت إلزامية يعرض تركيبها آلياً، وإلا يطبع أمر التركيب ويخرج.
    في الملف التنفيذي المجمّد المكتبات مضمّنة، فلا فحص ولا تركيب."""
    import importlib
    import importlib.util
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass
    if getattr(sys, "frozen", False):
        return''',
     "check_requirements disabled when frozen")
repl('''def main():
    check_requirements()''',
     r'''def self_test(home=None, no_popup=False):
    """اختبار ذاتي: بيئة التشغيل، وغياب jpype/fitz، وفحص جسر الجافا بـ ping
    إن وُجد مجلد شاملة. لا يعدّل شيئاً في مجلد الشاملة."""
    import importlib.util
    home = home or HOME
    frozen = bool(getattr(sys, "frozen", False))
    lines = []

    def out(msg=""):
        lines.append(str(msg))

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
                messagebox.showinfo("ShamelaBooksTool --self-test", text)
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
    check_requirements()''',
     "--self-test mode")


# ---------------------------------------------------------------------------
# الوضع غير المتصل (جدار حماية ويندوز): قسم اختياري بأمر صريح من المستخدم
# 2026-12-18، ناسخاً استبعاد الدليل الهندسي الأصلي لهذا المحتوى من النسخة العامة.
# ---------------------------------------------------------------------------
repl("import glob\nimport html",
       "import glob\nimport hashlib\nimport html",
       "hashlib import for firewall rule names")

repl('\n\ndef paths_dialog(parent=None, startup_note="", on_save=None):',
       r'''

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


def paths_dialog(parent=None, startup_note="", on_save=None):''',
       "offline-mode firewall helpers (discover/state/elevated netsh)")

repl('''        ttk.Button(lf_mng, text=btn_txt, width=30, command=cmd).grid(row=idx_m, column=1, sticky="e", pady=5)

    # =========================================================================
    # الشريط السفلي المشترك: حالة التنفيذ الحالية + شريط التقدم + السجل''',
       r'''        ttk.Button(lf_mng, text=btn_txt, width=30, command=cmd).grid(row=idx_m, column=1, sticky="e", pady=5)

    lf_fw = ttk.LabelFrame(tab_mng, text="الوضع غير المتصل — التحكّم في إنترنت هذه النسخة (جدار حماية ويندوز)", padding=10)
    lf_fw.grid(row=2, column=0, sticky="ew", pady=(8, 0))
    lf_fw.columnconfigure(0, weight=1)

    v_fw_state = tk.StringVar(value="الحالة: ...")
    lbl_fw_state = ttk.Label(lf_fw, textvariable=v_fw_state, anchor="e", font=("Tahoma", 10, "bold"))
    lbl_fw_state.grid(row=0, column=0, columnspan=2, sticky="e", pady=(0, 4))
    ttk.Label(lf_fw, anchor="e", justify="right", foreground="#555555",
              text="قسم اختياري: يغلق الإنترنت عن نسخة الشاملة التي اخترتها أنت فقط عبر جدار حماية ويندوز الرسمي، "
                   "ويمكنك فتحه في أي وقت لتحديث الشاملة.").grid(row=1, column=0, columnspan=2, sticky="e", pady=(0, 6))

    def refresh_fw_state():
        if os.name != "nt":
            v_fw_state.set(rtl_text("الحالة: هذا القسم يعمل على ويندوز فقط"))
            lbl_fw_state.configure(foreground="#555555")
            return
        if not _shamela_exe_paths(HOME):
            v_fw_state.set(rtl_text("الحالة: لم يُعثر على shamela.exe داخل مجلد الشاملة المختار"))
            lbl_fw_state.configure(foreground="#aa5500")
            return
        blocked = _firewall_blocked(HOME)
        if blocked is True:
            v_fw_state.set(rtl_text("الحالة: الإنترنت مغلق عن هذه النسخة"))
            lbl_fw_state.configure(foreground="#116611")
        elif blocked is False:
            v_fw_state.set(rtl_text("الحالة: الإنترنت مفتوح لهذه النسخة"))
            lbl_fw_state.configure(foreground="#555555")
        else:
            v_fw_state.set(rtl_text("الحالة: جزئية أو تعذر الفحص — اضغط أحد الزرين لضبطها كاملة"))
            lbl_fw_state.configure(foreground="#aa5500")

    def fw_action(block):
        rules = _firewall_rules(HOME)
        if not rules:
            messagebox.showwarning("الوضع غير المتصل",
                                   "لم يُعثر على shamela.exe داخل مجلد الشاملة المختار.")
            refresh_fw_state()
            return
        if block:
            lines = []
            for name, exe in rules:
                # حذف ثم إضافة: قاعدة واحدة بالاسم نفسه مهما تكرر الضغط
                lines.append(f'netsh advfirewall firewall delete rule name="{name}"')
                lines.append(f'netsh advfirewall firewall add rule name="{name}" dir=out '
                             f'action=block program="{exe}" profile=any enable=yes')
        else:
            lines = [f'netsh advfirewall firewall delete rule name="{name}"'
                     for name, _exe in rules]
        if _run_elevated_cmd(lines):
            log("أُغلق الإنترنت عن نسخة الشاملة المختارة عبر جدار حماية ويندوز." if block
                else "فُتح الإنترنت لنسخة الشاملة المختارة عبر جدار حماية ويندوز.")
        else:
            messagebox.showinfo("الوضع غير المتصل",
                                "أُلغي طلب صلاحيات المسؤول أو تعذر تنفيذه، فلم يتغير شيء.")
        refresh_fw_state()

    fw_btn_row = ttk.Frame(lf_fw)
    fw_btn_row.grid(row=2, column=0, columnspan=2, sticky="e")
    ttk.Button(fw_btn_row, text="فتح الإنترنت لهذه النسخة", width=30,
               command=lambda: fw_action(False)).pack(side="left", padx=(0, 8))
    ttk.Button(fw_btn_row, text="إغلاق الإنترنت عن هذه النسخة", width=30,
               command=lambda: fw_action(True)).pack(side="left")

    def _fw_tab_shown(_event=None):
        try:
            if nb.select() == str(tab_mng):
                refresh_fw_state()
        except Exception:
            pass

    nb.bind("<<NotebookTabChanged>>", _fw_tab_shown)
    refresh_fw_state()

    # =========================================================================
    # الشريط السفلي المشترك: حالة التنفيذ الحالية + شريط التقدم + السجل''',
       "offline-mode section in admin tab")


# ---------------------------------------------------------------------------
# فحوص وكتابة
# ---------------------------------------------------------------------------
compile(text, "add_book_universal.py", "exec")
print("compile: OK")
import ast as _ast
_ast.parse(text, feature_version=(3, 8))
print("compile py3.8 grammar: OK")
for pat in ("removeprefix", "removesuffix", "start_jvm", "Lucene(", "Lucene.", "import jpype", "import fitz"):
    hits = [ln.strip() for ln in text.split("\n") if pat in ln]
    print("dangling %s: %d %s" % (pat, len(hits), hits[:2]))
    assert not hits, (pat, hits[:3])
print("home=HOME remaining:", [ln.strip()[:70] for ln in text.split("\n") if "home=HOME" in ln])
for pat in ("D:" + chr(92) + "shamlas", "D:" + chr(92) + "libraries",
            "D:" + chr(92) + "AI programs", "E:" + chr(92) + "shamela"):
    hits = [ln for ln in text.split("\n") if pat in ln]
    print("cleanliness %s: %d" % (pat, len(hits)))
    assert not hits, hits[:3]
for pat in ("jpype", "JPype", "fitz", "pymupdf", "PyMuPDF"):
    hits = [ln.strip() for ln in text.split("\n") if pat in ln]
    print("residue %s: %d %s" % (pat, len(hits), hits[:2]))
cmds = sorted(set(re.findall(r'"cmd": "(\w+)"', text)))
print("protocol cmds (python):", cmds)
print("lines: %d -> %d" % (open(SRC, encoding="utf-8-sig").read().count("\n") + 1,
                           text.count("\n") + 1))
print("changes (%d):" % len(changes))
for c in changes:
    print("  -", c)

if "--write" in sys.argv:
    if os.path.exists(DST):
        print("REFUSING to overwrite existing", DST)
        sys.exit(2)
    with open(DST, "wb") as fh:
        fh.write(text.replace("\n", "\r\n").encode("utf-8"))  # UTF-8 بلا BOM
    print("written:", DST)
else:
    print("(check only; pass --write to write add_book_universal.py)")
