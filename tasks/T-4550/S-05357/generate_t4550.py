#!/usr/bin/env python3
"""T-4550 generator (run offline): select 200 curves with 48 | #E for each of the 40 baseline
primes and write curves48.b64 (8000 records "<IIII": e1, e2, e3, N), plus rejected48.b64: the
orders N of the eligible trials with 3 | #E but 16 not dividing #E ("<I" each, replay order).

Selection (replayed exactly by verify_t4550.py): trial t of prime p draws e1, e2 uniformly
(SHAKE-256, rejection sampling) and sets e3 = -e1 - e2; distinct roots give the split cubic
y^2 = (x - e1)(x - e2)(x - e3); a trial is halving-eligible when some 2-torsion point is
halvable (8 | #E).  For an eligible trial with 3 | #E (two-gcd test) the order N is computed and
the trial is kept iff 16 | N, so 48 | N.  Trials with 3 | #E and 16 not dividing #E are rejected
with their order recorded.

Order: verify_t4550.find_order (baby-step giant-step with step 8 over the traces t = r + 1
(mod 8), filtered by further points until unique).  The 3-divisibility of N is cross-checked
against the two-gcd 3-torsion test on every eligible trial.
"""
import base64
import random
import struct
import time
import zlib

import verify_t4550 as V


def main():
    V.SMALL_PRIMES = V.primes_upto(100000)
    t0 = time.time()
    rng = random.Random(V.SEED)
    primes = V.gen_primes(rng, 24, 20) + V.gen_primes(rng, 28, 20)
    pack, rejected = bytearray(), bytearray()
    tried = eligible = kept = agree3 = ambiguous = n_rej = 0
    for pidx, r in enumerate(primes):
        ki = tidx = 0
        ntried = nelig = namb = n3 = 0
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
            has3 = V.has_rational_3_torsion(r, a, b)
            if not has3:
                continue                     # 3 does not divide #E: no order needed
            n3 += 1
            N, cands = V.find_order(r, a, b)
            if N is None:                    # no point-order certificate can exist
                namb += 1
                raise AssertionError(("ambiguous order on a curve with 3 | #E", r, e, cands))
            assert N % 8 == 0 and N % 3 == 0, (r, e, N)
            agree3 += 1
            if N % 48 == 0:
                assert V.certify(r, e, N)[0]
                pack += struct.pack("<IIII", e[0], e[1], e[2], N)
                ki += 1
                kept += 1
            else:
                assert N % 16 == 8 and V.certify_v2_is_3(r, e, N), (r, e, N)
                rejected += struct.pack("<I", N)
                n_rej += 1
        tried += ntried
        eligible += nelig
        ambiguous += namb
        print("prime %2d  r = %d (%d bits, r mod 3 = %d): %5d trials, %5d eligible, %5d with 3 | #E, %d kept, %.1f s" % (
            pidx, r, r.bit_length(), r % 3, ntried, nelig, n3, ki, time.time() - t0), flush=True)
    open("curves48.b64", "w").write(base64.b64encode(zlib.compress(bytes(pack), 9)).decode() + "\n")
    open("rejected48.b64", "w").write(base64.b64encode(zlib.compress(bytes(rejected), 9)).decode() + "\n")
    print("kept %d of %d eligible trials (%d trials, %d ambiguous, %d rejected with 3 | #E but 16 -| #E); %.1f s" % (
        kept, eligible, tried, ambiguous, n_rej, time.time() - t0))


if __name__ == "__main__":
    main()
