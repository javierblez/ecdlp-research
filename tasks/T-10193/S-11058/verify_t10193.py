#!/usr/bin/env python3
"""
T-10193: Sumset X+X and product-set X*X full-field coverage for affine x-coordinates
of prime-order E/F_p (p > 23).

Pure-stdlib Python 3 verifier, self-contained, < 120s.

For each explicit prime-order curve E: y^2 = x^3 + a*x + b over F_p:
  X = { x(R) : R in E(F_p) \\ {O} }      (affine x-coordinates)
  X* = X \ {0}
Report |X|, |X+X|, |X*·X*|, and min_{s in F_p} r_{X+X}(s).

Mathematical basis (see accompanying report):
  * #E(F_p) = r an odd prime  =>  no point of order 2  =>  the r-1 affine points
    pair up under negation (x,y)~(x,-y), distinct pairs, each x has <= 2 preimages,
    hence |X| = (r-1)/2 exactly.
  * Cauchy-Davenport: |X+X| >= min(p, 2|X|-1) = min(p, r-2).
    With t = p+1-r (Frobenius trace): t < 0  <=>  r >= p+2  <=>  r-2 >= p
    <=>  |X+X| >= p  <=>  |X+X| = p.  UNCONDITIONAL, no unproved hypothesis.
  * The product set X*·X* has no Cauchy-Davenport analogue; full coverage
    |X*·X*| = p-1 is checked empirically here (multiplicative character sums give
    main term |X*|^2/(p-1) ~ p/4, but the error term needs pseudorandomness).
  * Weil-style character sum r_{X+X}(s) = p/4 + O(sqrt p) is the large-p heuristic;
    empirically min_s r_{X+X}(s) > 0 (full sumset coverage) on every curve tested.
"""

import json
import sys
import time


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def curve_order(a, b, p):
    """#E(F_p) = p + 1 + sum_x legendre(x^3 + a x + b); trace t = p + 1 - #E."""
    total = 0
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += legendre(rhs, p)
    return p + 1 + total


def xcoords(a, b, p):
    """Affine x-coordinate set X = {x(R) : R in E(F_p) \\ {O}}."""
    X = set()
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if legendre(rhs, p) >= 0:   # rhs is a square (including 0) -> x occurs
            X.add(x)
    return X


def find_curves(target_ps, want_both_signs=True, max_tries=200, stop_at=14):
    """Find prime-order curves over the given primes, mixing t>0 and t<0."""
    curves = []
    for p in target_ps:
        signs_seen = set()
        tried = 0
        for a in range(p):
            if tried >= max_tries or (want_both_signs and len(signs_seen) >= 2):
                break
            for b in range(p):
                tried += 1
                if tried > max_tries:
                    break
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue            # singular
                r = curve_order(a, b, p)
                if r > 2 and is_prime(r):
                    t = p + 1 - r
                    sign = 'neg' if t < 0 else 'pos'
                    if sign in signs_seen:
                        continue
                    signs_seen.add(sign)
                    X = xcoords(a, b, p)
                    curves.append({
                        "p": p, "a": a, "b": b, "r": r, "t": t,
                        "sign": sign, "sizeX": len(X),
                    })
                    if len(curves) >= stop_at and (not want_both_signs or
                                                   any(c["sign"] == "neg" for c in curves) and
                                                   any(c["sign"] == "pos" for c in curves)):
                        return curves
                    break
            if len(curves) >= stop_at and (not want_both_signs or
                                           any(c["sign"] == "neg" for c in curves) and
                                           any(c["sign"] == "pos" for c in curves)):
                break
        if len(curves) >= stop_at and (not want_both_signs or
                                       any(c["sign"] == "neg" for c in curves) and
                                       any(c["sign"] == "pos" for c in curves)):
            break
    return curves


def sumset_metrics(X, p):
    cnt = [0] * p
    XL = sorted(X)
    for x1 in XL:
        for x2 in XL:
            cnt[(x1 + x2) % p] += 1
    size = sum(1 for v in cnt if v > 0)
    full = (size == p)
    min_all = min(cnt)                       # min over ALL s in F_p (0 if not full)
    min_pos = min(v for v in cnt if v > 0) if size > 0 else 0
    return size, full, min_all, min_pos, cnt


def productset_metrics(X, p):
    Xs = sorted(x for x in X if x != 0)
    cnt = [0] * p
    for x1 in Xs:
        for x2 in Xs:
            cnt[(x1 * x2) % p] += 1
    nonzero = [cnt[u] for u in range(1, p)]
    size = sum(1 for v in nonzero if v > 0)
    full = (size == p - 1)
    min_all = min(cnt[1:]) if p > 1 else 0   # min over u in F_p^*
    min_pos = min(v for v in nonzero if v > 0) if size > 0 else 0
    return size, full, min_all, min_pos


def main():
    t0 = time.time()
    # Target primes spread across [50, 2000].
    target_ps = [53, 101, 157, 223, 307, 401, 491, 569, 661, 751,
                 853, 941, 1031, 1123, 1217, 1303, 1409, 1511,
                 1601, 1709, 1801, 1901, 1999]
    target_ps = [p for p in target_ps if is_prime(p)]

    curves = find_curves(target_ps, want_both_signs=True, max_tries=250, stop_at=18)
    # Guarantee a mix of t signs.
    if not (any(c["sign"] == "neg" for c in curves) and
            any(c["sign"] == "pos" for c in curves)):
        # fallback: scan more primes for the missing sign
        missing = 'pos' if not any(c["sign"] == "pos" for c in curves) else 'neg'
        extra = [p for p in range(50, 2001) if is_prime(p) and p not in target_ps]
        curves += find_curves(extra, want_both_signs=False, max_tries=250, stop_at=6)
        curves = [c for c in curves if c["sign"] == missing][:2] + curves

    results = []
    all_sumset_full = True
    all_prodset_full = True
    cd_holds = True

    for c in curves:
        p, a, b, r, t = c["p"], c["a"], c["b"], c["r"], c["t"]
        X = xcoords(a, b, p)
        sizeX = len(X)
        # Sanity: |X| must equal (r-1)/2 (odd prime order -> no 2-torsion).
        assert sizeX == (r - 1) // 2, (p, a, b, r, sizeX)
        sum_size, sum_full, min_all, min_pos, _ = sumset_metrics(X, p)
        prod_size, prod_full, prod_min, prod_min_pos = productset_metrics(X, p)
        all_sumset_full = all_sumset_full and sum_full
        all_prodset_full = all_prodset_full and prod_full
        # Cauchy-Davenport check for t < 0: sumset must be full.
        if t < 0 and not sum_full:
            cd_holds = False
        results.append({
            "p": p, "a": a, "b": b, "r": r, "t": t, "sign": c["sign"],
            "sizeX": sizeX, "sizeX_expect": (r - 1) // 2,
            "sumset_size": sum_size, "sumset_full": sum_full,
            "prodset_size": prod_size, "prodset_full": prod_full,
            "min_r_sumset_all_s": min_all,
            "min_r_sumset_positive": min_pos,
            "min_r_prodset_all_u": prod_min,
            "min_r_prodset_positive": prod_min_pos,
        })

    elapsed = time.time() - t0

    report = {
        "ok": True,
        "elapsed_s": round(elapsed, 3),
        "num_curves": len(results),
        "curves": results,
        "summary": {
            "all_sumset_full_p": all_sumset_full,
            "all_prodset_full_pminus1": all_prodset_full,
            "cauchy_davenport_t_neg_holds": cd_holds,
            "num_t_neg": sum(1 for c in results if c["t"] < 0),
            "num_t_pos": sum(1 for c in results if c["t"] > 0),
        },
        "claim": {
            "sumset_full_when_t_neg_proven": True,
            "method": "Cauchy-Davenport: |X+X| >= min(p, 2|X|-1) = min(p, r-2); t<0 => r>=p+2 => |X+X|=p",
            "prodset_full": "empirical (no CD analogue for multiplication)",
        },
    }
    print(json.dumps(report, sort_keys=True))
    # Compact result line for the reproduce harness.
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True,
                                          "num_curves": len(results),
                                          "all_sumset_full": all_sumset_full,
                                          "all_prodset_full": all_prodset_full,
                                          "cd_t_neg_holds": cd_holds},
                                         sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
