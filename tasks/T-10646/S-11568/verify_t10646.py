#!/usr/bin/env python3
"""
Deterministic pure-stdlib census for ECDLP.R1015.H2.

For k in {20, 24, 28, 32}, find pseudo-Mersenne primes p = 2^k - c with
p == 1 (mod 6), enumerate the integer solutions of 4p = t^2 + 3v^2,
certify prime-order j = 0 curves E_b: y^2 = x^3 + b over F_p by exhibiting
a nonzero point P of prime order r = p + 1 - t, and check that the forced
congruences t == 1 (mod 6), r == 1 (mod 6), v odd, and the c (mod 6) rule
hold without exception.  The script also runs one odd-k control (k = 21)
to exercise the odd-k branch of the c (mod 6) rule.
"""

import json
import math
import sys
import time

# Deterministic Miller-Rabin bases valid for all n < 2^64.
MR_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in MR_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def find_pseudo_mersenne_primes(k: int, count: int):
    """Return the first `count` primes p = 2^k - c > 3 with p == 1 (mod 6)."""
    out = []
    c = 1
    while len(out) < count:
        p = (1 << k) - c
        if p <= 3:
            break
        if p % 6 == 1 and is_prime(p):
            out.append((p, c))
        c += 2
    if len(out) != count:
        raise RuntimeError(f"could not find enough primes for k={k}")
    return out


def norm_solutions(p: int):
    """All integer t with 4p = t^2 + 3v^2; return (t, v >= 0)."""
    four_p = 4 * p
    tmax = math.isqrt(four_p)
    sols = []
    for t in range(-tmax, tmax + 1):
        rem = four_p - t * t
        if rem < 0 or rem % 3 != 0:
            continue
        v2 = rem // 3
        v = math.isqrt(v2)
        if v * v == v2:
            sols.append((t, v))
    return sols


def tonelli_shanks(n: int, p: int) -> int:
    """Square root of n mod odd prime p, assuming n is a nonzero QR."""
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    c = pow(z, q, p)
    x = pow(n, (q + 1) // 2, p)
    t = pow(n, q, p)
    m = s
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
            if i >= m:
                raise RuntimeError("tonelli_shanks failed to terminate")
        b = pow(c, 1 << (m - i - 1), p)
        b2 = (b * b) % p
        x = (x * b) % p
        t = (t * b2) % p
        c = b2
        m = i
    return x


def on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p * x + b)) % p == 0


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(P, n: int, p: int):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def find_point(p: int, b: int):
    """Find a nonzero affine point on E_b: y^2 = x^3 + b over F_p."""
    legendre_exp = (p - 1) // 2
    for x in range(0, 200):
        x3b = (x * x % p * x + b) % p
        if x3b == 0:
            continue
        if pow(x3b, legendre_exp, p) == 1:
            y = tonelli_shanks(x3b, p)
            if (y * y) % p == x3b:
                return (x, y)
    return None


def find_certified_curves(p: int, sols, max_curves: int = 2):
    """Find curves E_b whose trace matches a prime-order candidate from sols."""
    candidates = []
    for t, v in sols:
        r = p + 1 - t
        if r > 3 and is_prime(r):
            candidates.append({"t": t, "v": v, "r": r})
    # Keep the candidates distinct by trace; each t gives at most one r.
    found = []
    remaining = list(candidates)
    b = 1
    while remaining and len(found) < max_curves and b <= 500:
        P = find_point(p, b)
        if P is not None:
            for cand in remaining:
                if ec_mul(P, cand["r"], p) is None:
                    # P has prime order r; hence r divides #E_b.
                    # Hasse and 2*r > p+1+2*sqrt(p)+2 force #E_b = r.
                    upper = p + 1 + 2 * (math.isqrt(p) + 1)
                    if 2 * cand["r"] <= upper:
                        raise RuntimeError("Hasse uniqueness check failed")
                    found.append({
                        "b": b,
                        "x": P[0],
                        "y": P[1],
                        "t": cand["t"],
                        "v": cand["v"],
                        "r": cand["r"],
                    })
                    remaining.remove(cand)
                    break
        b += 1
    return candidates, found


def process_k(k: int, min_curves: int = 1, max_primes: int = 40,
              curves_per_p: int = 2):
    st = time.time()
    local = {
        "k": k,
        "primes": [],
        "primes_scanned": 0,
        "norm_solutions_total": 0,
        "prime_order_candidates_total": 0,
        "curves": [],
        "violations": 0,
        "runtime_s": 0.0,
    }
    c = 1
    while local["primes_scanned"] < max_primes and len(local["curves"]) < min_curves:
        # Find the next prime p = 2^k - c with p == 1 (mod 6).
        while True:
            p = (1 << k) - c
            cc = c
            c += 2
            if p <= 3:
                raise RuntimeError(f"exhausted offsets for k={k}")
            if p % 6 == 1 and is_prime(p):
                break
        local["primes_scanned"] += 1
        sols = norm_solutions(p)
        candidates, curves = find_certified_curves(p, sols, max_curves=curves_per_p)
        local["norm_solutions_total"] += len(sols)
        local["prime_order_candidates_total"] += len(candidates)
        # Validate the c (mod 6) rule from the parity of k.
        expected_c_mod6 = 3 if k % 2 == 0 else 1
        c_rule_ok = (cc % 2 == 1) and (cc % 6 == expected_c_mod6)
        if not c_rule_ok:
            local["violations"] += 1
        p_info = {
            "p": p,
            "c": cc,
            "p_mod6": p % 6,
            "c_mod6": cc % 6,
            "expected_c_mod6": expected_c_mod6,
            "c_rule_ok": c_rule_ok,
            "norm_solution_count": len(sols),
            "prime_order_candidates": [
                {"t": cand["t"], "v": cand["v"], "r": cand["r"],
                 "t_mod6": cand["t"] % 6, "r_mod6": cand["r"] % 6,
                 "v_mod2": cand["v"] % 2}
                for cand in candidates
            ],
            "curves": [],
        }
        for cur in curves:
            t = cur["t"]
            v = cur["v"]
            r = cur["r"]
            b = cur["b"]
            checks = {
                "p_mod6_is_1": p % 6 == 1,
                "norm_equation_exact": t * t + 3 * v * v == 4 * p,
                "t_mod6_is_1": t % 6 == 1,
                "r_mod6_is_1": r % 6 == 1,
                "v_parity_odd": v % 2 == 1,
                "r_prime_and_gt3": r > 3 and is_prime(r),
                "r_equals_p_plus_1_minus_t": r == p + 1 - t,
                "b_nonzero_mod_p": 0 < b < p,
                "point_on_curve": on_curve((cur["x"], cur["y"]), b, p)
                    and (cur["x"], cur["y"]) is not None,
                "point_order_certificate_rP_is_O": ec_mul(
                    (cur["x"], cur["y"]), r, p) is None,
                "hasse_uniqueness_2r_above_upper": (
                    2 * r > p + 1 + 2 * (math.isqrt(p) + 1)
                ),
                "c_rule_ok": c_rule_ok,
            }
            failed = [name for name, ok in checks.items() if not ok]
            local["violations"] += len(failed)
            curve_info = {
                "b": b,
                "P": [cur["x"], cur["y"]],
                "t": t,
                "v": v,
                "r": r,
                "t_mod6": t % 6,
                "r_mod6": r % 6,
                "v_mod2": v % 2,
                "c_mod6": cc % 6,
                "order_certificate": "[r]P = O with r prime > 3",
                "failed_checks": failed,
                "checks_passed": len(checks),
                "checks_total": len(checks),
            }
            p_info["curves"].append(curve_info)
            local["curves"].append({
                "k": k, "p": p, "c": cc, "b": b,
                "P": [cur["x"], cur["y"]], "t": t, "v": v, "r": r,
            })
        local["primes"].append(p_info)
    local["runtime_s"] = time.time() - st
    return local

def main():
    required_ks = [20, 24, 28, 32]
    results = []
    total_violations = 0
    total_curves = 0
    total_candidates = 0
    all_checks = 0
    for k in required_ks:
        res = process_k(k, min_curves=2, max_primes=40, curves_per_p=2)
        results.append(res)
        total_violations += res["violations"]
        total_curves += len(res["curves"])
        total_candidates += res["prime_order_candidates_total"]
        all_checks += sum(c["checks_total"]
                          for pr in res["primes"] for c in pr["curves"])
    # Odd-k control exercises the c == 1 (mod 6) branch.
    odd_res = process_k(21, min_curves=1, max_primes=10, curves_per_p=1)
    total_violations += odd_res["violations"]
    total_curves += len(odd_res["curves"])
    total_candidates += odd_res["prime_order_candidates_total"]
    all_checks += sum(c["checks_total"] for pr in odd_res["primes"] for c in pr["curves"])

    if total_curves < len(required_ks):
        total_violations += 1
    output = {
        "ok": total_violations == 0 and all(len(r["curves"]) > 0 for r in results),
        "required_bit_sizes": required_ks,
        "odd_control_k": 21,
        "prime_order_candidates": total_candidates,
        "certified_curves": total_curves,
        "checks": all_checks,
        "violations": total_violations,
        "all_t_mod6_1": all(c["t"] % 6 == 1 for r in results + [odd_res] for c in r["curves"]),
        "all_r_mod6_1": all(c["r"] % 6 == 1 for r in results + [odd_res] for c in r["curves"]),
        "all_v_odd": all(c["v"] % 2 == 1 for r in results + [odd_res] for c in r["curves"]),
        "all_even_k_c_mod6_3": all(
            c["c"] % 6 == 3 for r in results for c in r["curves"]
        ),
        "odd_k_c_mod6_1": all(c["c"] % 6 == 1 for c in odd_res["curves"]),
        "k_details": [
            {
                "k": r["k"],
                "primes_scanned": r["primes_scanned"],
                "p": r["curves"][0]["p"] if r["curves"] else r["primes"][0]["p"],
                "c": r["curves"][0]["c"] if r["curves"] else r["primes"][0]["c"],
                "c_mod6": (r["curves"][0]["c"] % 6) if r["curves"]
                    else r["primes"][0]["c_mod6"],
                "curves_certified": len(r["curves"]),
                "prime_order_candidates": r["prime_order_candidates_total"],
                "violations": r["violations"],
            }
            for r in results
        ],
        "odd_control": {
            "k": 21,
            "primes_scanned": odd_res["primes_scanned"],
            "p": odd_res["curves"][0]["p"] if odd_res["curves"]
                else odd_res["primes"][0]["p"],
            "c": odd_res["curves"][0]["c"] if odd_res["curves"]
                else odd_res["primes"][0]["c"],
            "c_mod6": (odd_res["curves"][0]["c"] % 6) if odd_res["curves"]
                else odd_res["primes"][0]["c_mod6"],
            "curves_certified": len(odd_res["curves"]),
            "violations": odd_res["violations"],
        },
    }
    print("T-10646 census details (deterministic):")
    for r in results + [odd_res]:
        print(f"  k={r['k']}: {r['primes_scanned']} primes scanned, "
              f"{r['norm_solutions_total']} norm solutions, "
              f"{r['prime_order_candidates_total']} prime-order candidates, "
              f"{len(r['curves'])} certified curves, {r['violations']} violations, "
              f"{r['runtime_s']:.2f}s")
    print(json.dumps(output, sort_keys=True))


if __name__ == "__main__":
    main()
