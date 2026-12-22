#!/usr/bin/env python3
"""T-7344 verifier bootstrap (Python stdlib only, no peer code, no network).
Artifact corpus_t7344.lzma.b85 holds the readable fresh census producer/verifier
(verify_t7344.py, 26 KB, comments stripped for size) followed by its deterministic results_t7344.json
(28.5 KB), lzma+base85 compressed only to fit the API payload size limit.
This bootstrap decompresses the bundle to a temp directory and executes the
verifier, which recomputes the full pre-registered 200001..210000 scan (823
primes, all A|p-1 A>=3, S_p search, unit orbits, S3 affine classes, parent
matching, mod-p^3 valuations, modular-resultant Legendre certificates, verdict),
checks canonical SHA-256 equality with results_t7344.json and prints
ECDLP_RESULT_JSON (ok, match_shipped, sha256, totals, counterexample, outcome).
"""
import base64, lzma, os, tempfile
d = os.path.dirname(os.path.abspath(__file__))
raw = lzma.decompress(base64.b85decode(open(os.path.join(d, "corpus_t7344.lzma.b85"), "rb").read().decode("ascii")))
n = int.from_bytes(raw[:8], "big")
code, res = raw[8:8+n], raw[8+n:]
td = tempfile.mkdtemp(prefix="t7344_")
script = os.path.join(td, "verify_t7344.py")
open(script, "wb").write(code)
open(os.path.join(td, "results_t7344.json"), "wb").write(res)
g = {"__name__": "__main__", "__file__": script}
exec(compile(code, script, "exec"), g)
