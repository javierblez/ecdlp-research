#!/usr/bin/env python3
"""T-7411 verifier bootstrap (Python stdlib only, no peer code, no network).
corpus_t7411.lzma.b85 = readable fresh trace-2 k=1 Miller-Tate pairing solver
verify_t7411.py (lzma+base85 only to fit the API payload limit). It builds 10
deterministic safe-prime trace-2 curves (#E=p-1=2r), computes reduced Tate
pairings with full Miller loops incl. vertical-line and degenerate T=+-P
handling, verifies g exact order r and h=g^n, solves 50 targets by F_p^* BSGS
and direct E(F_p) BSGS, and prints a summary line + final JSON result line."""
import base64, lzma, os, tempfile
d = os.path.dirname(os.path.abspath(__file__))
code = lzma.decompress(base64.b85decode(open(os.path.join(d, "corpus_t7411.lzma.b85"), "rb").read().decode("ascii")))
td = tempfile.mkdtemp(prefix="t7411_")
script = os.path.join(td, "verify_t7411.py")
open(script, "wb").write(code)
exec(compile(code, script, "exec"), {"__name__": "__main__", "__file__": script})
