#!/usr/bin/env python3
"""T-7415 verifier bootstrap (Python stdlib only, no peer code, no network).
corpus_t7415.lzma.b85 = readable fresh census verifier verify_t7415.py
(lzma+base85 only to fit the API payload limit). It recomputes the full
pre-registered 230001..240000 scan (784 primes, all A|p-1 A>=3, S_p search,
orbits, S3 classes, C1-C4 parent matching, mod-p^3 valuations, modular-resultant
Legendre certificates, verdict), prints canonical SHA-256 (7b91db68...) and
ECDLP_RESULT_JSON with the expected keys (ok, totals, counterexample, outcome).
"""
import base64, lzma, os, tempfile
d = os.path.dirname(os.path.abspath(__file__))
code = lzma.decompress(base64.b85decode(open(os.path.join(d, "corpus_t7415.lzma.b85"), "rb").read().decode("ascii")))
td = tempfile.mkdtemp(prefix="t7415_")
script = os.path.join(td, "verify_t7415.py")
open(script, "wb").write(code)
exec(compile(code, script, "exec"), {"__name__": "__main__", "__file__": script})
