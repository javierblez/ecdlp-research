#!/usr/bin/env python3
"""T-3723 generator (run offline): select 200 curves with 24 | #E for each of the 40 baseline
primes and write curves24.b64 (8000 records "<IIII": e1, e2, e3, N).

Selection (replayed exactly by verify_t3723.py): trial t of prime p draws e1, e2 uniformly
(SHAKE-256, rejection sampling) and sets e3 = -e1 - e2; distinct roots give the split cubic
y^2 = (x - e1)(x - e2)(x - e3); keep the trial when some 2-torsion point is halvable (8 | #E)
and the computed order satisfies 3 | #E.

Order: verify_t3723.find_order (baby-step giant-step with step 8 over the traces t = r + 1
(mod 8), filtered by further points until unique). The 3-divisibility of N is cross-checked
against the 3-division-polynomial root test on every eligible trial. A trial whose order stays
ambiguous (group exponent at most the Hasse-interval length, so no point-order certificate can
exist) is rejected; the verifier identifies that case the same way.
"""
import base64
import random
import struct
import time
import zlib

import verify_t3723 as V


def main():
    V.SMALL_PRIMES = V.primes_upto(100000)
    t0 = time.time()
    rng = random.Random(V.SEED)
    primes = V.gen_primes(rng, 24, 20) + V.gen_primes(rng, 28, 20)
    pack = bytearray()
    tried = eligible = kept = agree3 = ambiguous = 0
    for pidx, r in enumerate(primes):
        ki = tidx = 0
        ntried = nelig = namb = 0
        while ki < V.N_PER:
            e = V.trial_roots(r, pidx, tidx)
            tidx += 1
            if len(set(e)) != 3:
                continue
            ntried += 1
            if not V.halvable(e, r):
                continue
            nelig += 1
            a, b = V.curve_coeffs(e, r)
            N, cands = V.find_order(r, a, b)
            has3 = V.has_rational_3_torsion(r, a, b)
            if N is None:                              # no point-order certificate can exist
                namb += 1
                assert not has3 and all(c % 3 for c in cands), (r, e, cands)
                continue
            assert N % 8 == 0 and has3 == (N % 3 == 0), (r, e, N)
            agree3 += 1
            if N % 3 == 0:
                assert V.certify(r, e, N)[0]
                pack += struct.pack("<IIII", e[0], e[1], e[2], N)
                ki += 1
                kept += 1
        tried += ntried
        eligible += nelig
        ambiguous += namb
        print("prime %2d  r = %d (%d bits, r mod 3 = %d): %5d trials, %5d eligible, %d ambiguous, %d kept, %.1f s" % (
            pidx, r, r.bit_length(), r % 3, ntried, nelig, namb, ki, time.time() - t0), flush=True)
    open("curves24.b64", "w").write(base64.b64encode(zlib.compress(bytes(pack), 9)).decode() + "\n")
    print("kept %d of %d eligible trials (%d trials, %d ambiguous); 3-divisibility agreement on %d; %.1f s" % (
        kept, eligible, tried, ambiguous, agree3, time.time() - t0))


if __name__ == "__main__":
    main()
