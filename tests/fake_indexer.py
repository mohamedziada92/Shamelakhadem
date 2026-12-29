#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""محاكاة لعملية جافا الجسر (shamela_indexer.jar) لاختبار جهة بايثون دون جافا.

يتكلم بروتوكول JSON-Lines نفسه، ويسجل كل طلب في ملف FAKE_LOG إن عُيّن.
إن عُيّن FAKE_REFUSE_VECTOR=1 رفض خيار وحدة المتجهات كما تفعل جافا قديمة.
"""
import json
import os
import sys
import tempfile


def main():
    if os.environ.get("FAKE_REFUSE_VECTOR") == "1" and \
            "--add-modules=jdk.incubator.vector" in sys.argv:
        sys.stderr.write("Error occurred during initialization of boot layer\n"
                         "java.lang.module.FindException: Module jdk.incubator.vector not found\n")
        return 1
    log_path = os.environ.get("FAKE_LOG")
    initialized = False
    commits = 0
    out = sys.stdout
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        req = json.loads(line)
        cmd = req.get("cmd")
        if log_path:
            with open(log_path, "a", encoding="utf-8") as fh:
                fh.write(json.dumps(req, ensure_ascii=False) + "\n")
        resp = {"ok": True}
        if cmd == "ping":
            resp.update({"java_version": "19.0.2", "os_arch": "amd64",
                         "lucene": "9.12.0", "codec": "Lucene912Codec",
                         "initialized": initialized})
        elif cmd == "init":
            initialized = True
            roots_file = req.get("roots_file")
            if roots_file and os.path.isfile(roots_file):
                with open(roots_file, encoding="utf-8") as fh:
                    roots = json.load(fh).get("roots", {})
                if log_path:
                    with open(log_path, "a", encoding="utf-8") as fh:
                        fh.write(json.dumps({"_roots_seen": roots}, ensure_ascii=False) + "\n")
        elif cmd == "commit":
            commits += 1
            resp["new_roots"] = [["كتاب", "كتب"], ["مجهول", None]] if commits == 1 else []
        elif cmd == "close":
            resp["new_roots"] = [["سلام", "سلم"]]
            out.write(json.dumps(resp, ensure_ascii=False) + "\n")
            out.flush()
            return 0
        elif cmd == "read_doc":
            if req.get("doc_id") == "999-1":
                doc = {"body": "نص الصفحة", "foot": "هامش", "body_store": "بطاقة", "id": "999-1"}
                resp["doc"] = {f: doc.get(f) for f in req.get("fields", [])}
            else:
                resp["doc"] = None
        elif cmd == "read_aya":
            fd, path = tempfile.mkstemp(prefix="fake_aya_", suffix=".json")
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                json.dump({"verses": [[1, "بسم الله الرحمن الرحيم"], [8, "الم ذلك الكتاب"]]},
                          fh, ensure_ascii=False)
            resp.update({"file": path, "count": 2})
        elif cmd in ("index_book", "delete_book", "rollback"):
            pass
        else:
            resp = {"ok": False, "error": "unknown cmd: %s" % cmd}
        out.write(json.dumps(resp, ensure_ascii=False) + "\n")
        out.flush()
    return 0


if __name__ == "__main__":
    sys.exit(main())
