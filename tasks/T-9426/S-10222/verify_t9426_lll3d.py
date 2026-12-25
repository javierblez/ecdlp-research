#!/usr/bin/env python3
"""
T-9426 (D-06): Falsifiable test of 3D relation-lattice unique-SVP phase transition
for k_1 P + k_2 Q + k_3 R = O via exact-integer de Weger LLL (delta = 3/4) on
certified 36-to-40-bit prime-order short-Weierstrass curves E/F_p.

Pure-stdlib, deterministic (SEED=9426), Hasse-unique unreduced [r]P = O,
exact-Fraction verification of LLL postconditions & |det| = r, unreduced EC closure
on 100% of reduced basis vectors, flat timing-free ECDLP_RESULT_JSON on final stdout line.
"""

from fractions import Fraction
import json
import math
import random
import sys
import time

SEED = 9426
RAND_TRIALS_PER_CURVE = 50
PLANTED_TRIALS_PER_CURVE = 150
C_VALUES = [0.20, 0.40, 0.70, 1.00]

# 6 distinct 36..40-bit CM curve specs with |D| == 3 (mod 8) (2 inert => odd/prime orders exist)
CURVE_SPECS = [
    (3, 0, 36),
    (11, -32768, 37),
    (19, -884736, 38),
    (43, -884736000, 39),
    (67, -147197952000, 39),
    (163, -262537412640768000, 40),
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Unreduced double-and-add scalar multiplication (never k %= r)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R


def find_point(a: int, b: int, p: int):
    for x in range(1, 500):
        y = mod_sqrt((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("no point found")


def find_non_square(p: int) -> int:
    for d in range(2, 500):
        if legendre(d, p) == -1:
            return d
    raise RuntimeError("no non-square found")


def construct_certified_cm_curve(abs_D: int, j_D: int, target_bits: int, used_p: set):
    """
    Construct and Hasse-uniquely certify a 36..40-bit prime-order short-Weierstrass
    curve E/F_p via class-number-1 CM: 4p = t^2 + |D| y^2, prime r = p + 1 - t (or sextic twist).
    """
    y_start = math.isqrt((1 << (target_bits + 1)) // abs_D) | 1
    for dy in range(0, 50000):
        y = y_start + dy
        for t in range(1, 2000, 2):
            if (t * t + abs_D * y * y) % 4 != 0:
                continue
            p = (t * t + abs_D * y * y) // 4
            if p.bit_length() != target_bits or p in used_p or not is_prime(p):
                continue
            if abs_D == 3:
                if p % 3 != 1:
                    continue
                cand_orders = [p + 1 - t, p + 1 + t,
                               p + 1 - (t + 3 * y) // 2, p + 1 + (t + 3 * y) // 2,
                               p + 1 - (t - 3 * y) // 2, p + 1 + (t - 3 * y) // 2]
                prime_orders = [r for r in cand_orders if r != p and is_prime(r) and (r - (p + 1)) ** 2 <= 4 * p]
                if not prime_orders:
                    continue
                seen = set()
                for b in range(1, 200):
                    cls = pow(b, (p - 1) // 6, p)
                    if cls in seen:
                        continue
                    seen.add(cls)
                    G = find_point(0, b, p)
                    for r in prime_orders:
                        if ec_mul_unreduced(r, G, 0, p) is None:
                            assert ec_mul_unreduced(r - 1, G, 0, p) == ec_neg(G, p)
                            used_p.add(p)
                            return {"D": -3, "p": p, "a": 0, "b": b, "r": r, "G": G}
            else:
                prime_orders = [r for r in (p + 1 - t, p + 1 + t) if r != p and is_prime(r) and (r - (p + 1)) ** 2 <= 4 * p]
                if not prime_orders:
                    continue
                j_mod = j_D % p
                if j_mod in (0, 1728 % p):
                    continue
                k0 = (j_mod * pow((1728 - j_mod) % p, -1, p)) % p
                a0, b0 = (3 * k0) % p, (2 * k0) % p
                d_ns = find_non_square(p)
                a1, b1 = (a0 * d_ns * d_ns) % p, (b0 * d_ns * d_ns * d_ns) % p
                for a, b in ((a0, b0), (a1, b1)):
                    if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                        continue
                    G = find_point(a, b, p)
                    for r in prime_orders:
                        if ec_mul_unreduced(r, G, a, p) is None:
                            assert ec_mul_unreduced(r - 1, G, a, p) == ec_neg(G, p)
                            used_p.add(p)
                            return {"D": -abs_D, "p": p, "a": a, "b": b, "r": r, "G": G}
    raise RuntimeError(f"failed curve D=-{abs_D}, bits={target_bits}")


# ---- Exact-integer de Weger LLL (delta = 3/4) & exact-Fraction verifier ----

def dot(u, v) -> int:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def det3(B) -> int:
    (a, b, c), (d, e, f), (g, h, i) = B
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def round_div_nearest(num: int, den: int) -> int:
    """Exact nearest-integer rounding of num / den (den > 0), ties rounded toward +inf."""
    assert den > 0
    return (2 * num + den) // (2 * den)


def de_weger_lll_3d(B_in, delta_num: int = 3, delta_den: int = 4):
    """
    Exact-integer de Weger LLL reduction for 3D row basis B_in (zero floating point).
    Maintains integer Gram-Schmidt quantities:
      d[0] = 1, d[k] = det(G_k) > 0, lam[i][j] = d[j+1] * mu[i][j] in Z.
    """
    n = 3
    B = [list(row) for row in B_in]

    def compute_exact_gs_int():
        d = [1] * (n + 1)
        lam = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1):
                u = dot(B[i], B[j])
                for k in range(j):
                    u = (d[k + 1] * u - lam[i][k] * lam[j][k]) // d[k]
                if j < i:
                    lam[i][j] = u
                else:
                    d[i + 1] = u
        return d, lam

    d, lam = compute_exact_gs_int()
    k = 1
    while k < n:
        # Size-reduce B[k] against B[j] for j = k-1 down to 0
        for j in range(k - 1, -1, -1):
            if 2 * abs(lam[k][j]) > d[j + 1]:
                q = round_div_nearest(lam[k][j], d[j + 1])
                for c in range(n):
                    B[k][c] -= q * B[j][c]
                lam[k][j] -= q * d[j + 1]
                for i in range(j):
                    lam[k][i] -= q * lam[j][i]
        # Exact Lovasz test: delta_den * (d[k+1]*d[k-1] + lam[k][k-1]^2) < delta_num * d[k]^2
        lhs = delta_den * (d[k + 1] * d[k - 1] + lam[k][k - 1] * lam[k][k - 1])
        rhs = delta_num * d[k] * d[k]
        if lhs < rhs:
            B[k], B[k - 1] = B[k - 1], B[k]
            d, lam = compute_exact_gs_int()
            k = max(1, k - 1)
        else:
            k += 1
    return [tuple(row) for row in B]


def verify_lll_postconditions_exact(B, expected_abs_det: int, delta=Fraction(3, 4)) -> bool:
    """Independent exact-Fraction check of |det|, size-reduction |mu_ij|<=1/2, and Lovasz."""
    if abs(det3(B)) != expected_abs_det:
        return False
    n = 3
    B_star = []
    B_star_norm2 = []
    mu = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        vi = [Fraction(x) for x in B[i]]
        for j in range(i):
            num = sum(Fraction(B[i][c]) * B_star[j][c] for c in range(n))
            mij = num / B_star_norm2[j]
            mu[i][j] = mij
            if abs(mij) > Fraction(1, 2):
                return False
            vi = [vi[c] - mij * B_star[j][c] for c in range(n)]
        norm2 = sum(x * x for x in vi)
        if norm2 <= 0:
            return False
        B_star.append(vi)
        B_star_norm2.append(norm2)
    for k in range(1, n):
        if B_star_norm2[k] < (delta - mu[k][k - 1] ** 2) * B_star_norm2[k - 1]:
            return False
    return True


def verify_ec_closure(vec, P, Q, R, a_curve: int, p: int) -> bool:
    x1, x2, x3 = vec
    s1 = ec_mul_unreduced(x1, P, a_curve, p)
    s2 = ec_mul_unreduced(x2, Q, a_curve, p)
    s3 = ec_mul_unreduced(x3, R, a_curve, p)
    return ec_add(ec_add(s1, s2, a_curve, p), s3, a_curve, p) is None


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    used_p = set()
    curves = [construct_certified_cm_curve(d, j, bits, used_p) for (d, j, bits) in CURVE_SPECS]

    # Exact theoretical bounds on ||v1||_2 / r^(1/3)
    lll_tight_bound = math.sqrt(2.0)                  # 2^(1/2) ~= 1.414214
    hyp_bound = math.sqrt(2.0) * math.sqrt(4.0 / 3.0) # 2^(1/2)*(4/3)^(1/2) ~= 1.632993

    total_bases_reduced = 0
    lll_postcond_passed = 0
    ec_closure_passed = 0
    ec_closure_total = 0

    # Part 1: Random 3D relation lattices -> empirical 3D Hermite factor ||v1||_2 / r^(1/3)
    rand_hermite_ratios = []
    rand_max_ratio = 0.0
    rand_below_tight = 0
    rand_below_hyp = 0

    # Part 2: Planted short relation recovery across c in {0.20, 0.40, 0.70, 1.00}
    planted_stats = {c: {"trials": 0, "v1_hits": 0, "any_basis_hits": 0, "max_ratio": 0.0} for c in C_VALUES}

    print("=== T-9426: 3D Relation-Lattice LLL & Minkowski Unique-SVP Phase Transition ===")
    for ci, cv in enumerate(curves):
        p, a_c, b_c, r, P = cv["p"], cv["a"], cv["b"], cv["r"], cv["G"]
        r_cbrt = r ** (1.0 / 3.0)
        print(f"Curve {ci+1}: D={cv['D']:3d} p={p} ({p.bit_length()}b) r={r} ({r.bit_length()}b) r^(1/3)={r_cbrt:.1f}")

        # Random 3D lattices
        for _ in range(RAND_TRIALS_PER_CURVE):
            a = rng.randrange(1, r)
            b = rng.randrange(1, r)
            Q = ec_mul_unreduced(a, P, a_c, p)
            R = ec_mul_unreduced(b, P, a_c, p)
            B0 = ((r, 0, 0), (-a, 1, 0), (-b, 0, 1))
            B_red = de_weger_lll_3d(B0)
            total_bases_reduced += 1

            if verify_lll_postconditions_exact(B_red, r):
                lll_postcond_passed += 1
            else:
                violations += 1

            for vec in B_red:
                ec_closure_total += 1
                if (vec[0] + a * vec[1] + b * vec[2]) % r == 0 and verify_ec_closure(vec, P, Q, R, a_c, p):
                    ec_closure_passed += 1
                else:
                    violations += 1

            v1 = B_red[0]
            ratio = math.sqrt(dot(v1, v1)) / r_cbrt
            rand_hermite_ratios.append(ratio)
            if ratio > rand_max_ratio:
                rand_max_ratio = ratio
            if ratio <= lll_tight_bound + 1e-12:
                rand_below_tight += 1
            else:
                violations += 1
            if ratio <= hyp_bound + 1e-12:
                rand_below_hyp += 1
            else:
                violations += 1

        # Planted short relations across c in C_VALUES
        for c_val in C_VALUES:
            B_box = max(2, int(math.floor(c_val * r_cbrt)))
            st = planted_stats[c_val]
            for _ in range(PLANTED_TRIALS_PER_CURVE):
                while True:
                    k1 = rng.randint(-B_box, B_box)
                    k2 = rng.randint(-B_box, B_box)
                    k3 = rng.randint(-B_box, B_box)
                    if k3 != 0 and math.gcd(math.gcd(abs(k1), abs(k2)), abs(k3)) == 1:
                        break
                while True:
                    a = rng.randrange(1, r)
                    b = (-(k1 + a * k2) * pow(k3 % r, -1, r)) % r
                    if b != 0:
                        break
                assert (k1 + a * k2 + b * k3) % r == 0
                Q = ec_mul_unreduced(a, P, a_c, p)
                R = ec_mul_unreduced(b, P, a_c, p)
                B0 = ((r, 0, 0), (-a, 1, 0), (-b, 0, 1))
                B_red = de_weger_lll_3d(B0)
                total_bases_reduced += 1
                st["trials"] += 1

                if verify_lll_postconditions_exact(B_red, r):
                    lll_postcond_passed += 1
                else:
                    violations += 1

                for vec in B_red:
                    ec_closure_total += 1
                    if (vec[0] + a * vec[1] + b * vec[2]) % r == 0 and verify_ec_closure(vec, P, Q, R, a_c, p):
                        ec_closure_passed += 1
                    else:
                        violations += 1

                v1 = B_red[0]
                ratio = math.sqrt(dot(v1, v1)) / r_cbrt
                if ratio > st["max_ratio"]:
                    st["max_ratio"] = ratio
                if ratio > hyp_bound + 1e-12:
                    violations += 1

                planted = (k1, k2, k3)
                neg_planted = (-k1, -k2, -k3)
                if v1 == planted or v1 == neg_planted:
                    st["v1_hits"] += 1
                if any(v == planted or v == neg_planted for v in B_red):
                    st["any_basis_hits"] += 1

    mean_rand_hermite = sum(rand_hermite_ratios) / len(rand_hermite_ratios)
    var_rand_hermite = sum((x - mean_rand_hermite) ** 2 for x in rand_hermite_ratios) / (len(rand_hermite_ratios) - 1)
    sd_rand_hermite = math.sqrt(var_rand_hermite)

    rates_v1 = {c: planted_stats[c]["v1_hits"] / planted_stats[c]["trials"] for c in C_VALUES}
    rates_any = {c: planted_stats[c]["any_basis_hits"] / planted_stats[c]["trials"] for c in C_VALUES}
    global_max_ratio = max([rand_max_ratio] + [planted_stats[c]["max_ratio"] for c in C_VALUES])

    hypothesis_supported = (
        violations == 0
        and rates_v1[0.20] >= 0.90
        and rates_v1[1.00] < 0.25
        and global_max_ratio <= hyp_bound
        and lll_postcond_passed == total_bases_reduced
        and ec_closure_passed == ec_closure_total
    )
    verdict = "supports" if hypothesis_supported else "refutes"

    print(f"\nRandom 3D lattices (n={len(rand_hermite_ratios)}): mean ||v1||_2/r^(1/3) = {mean_rand_hermite:.6f} "
          f"(SD={sd_rand_hermite:.6f}, max={rand_max_ratio:.6f} <= tight sqrt(2)={lll_tight_bound:.6f} <= hyp={hyp_bound:.6f})")
    print("Planted short-relation recovery across c in {0.20, 0.40, 0.70, 1.00}:")
    for c_val in C_VALUES:
        st = planted_stats[c_val]
        print(f"  c={c_val:.2f}: v1_exact={st['v1_hits']:3d}/{st['trials']} ({100*rates_v1[c_val]:5.1f}%), "
              f"any_basis={st['any_basis_hits']:3d}/{st['trials']} ({100*rates_any[c_val]:5.1f}%), max_ratio={st['max_ratio']:.4f}")
    print(f"Total LLL bases={total_bases_reduced}, postcond_pass={lll_postcond_passed}/{total_bases_reduced}, "
          f"unreduced EC closures={ec_closure_passed}/{ec_closure_total}, violations={violations}, verdict={verdict}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9426",
        "seed": SEED,
        "curves_certified": len(curves),
        "min_prime_bits": min(c["p"].bit_length() for c in curves),
        "max_prime_bits": max(c["p"].bit_length() for c in curves),
        "random_trials_total": len(rand_hermite_ratios),
        "planted_trials_per_c": planted_stats[0.20]["trials"],
        "total_bases_reduced": total_bases_reduced,
        "lll_postcond_passed": lll_postcond_passed,
        "ec_closure_total": ec_closure_total,
        "ec_closure_passed": ec_closure_passed,
        "rand_mean_hermite_factor": round(mean_rand_hermite, 6),
        "rand_sd_hermite_factor": round(sd_rand_hermite, 6),
        "rand_max_hermite_factor": round(rand_max_ratio, 6),
        "global_max_hermite_factor": round(global_max_ratio, 6),
        "lll_tight_bound_sqrt2": round(lll_tight_bound, 6),
        "hyp_bound_sqrt8_over_3": round(hyp_bound, 6),
        "c020_v1_hits": planted_stats[0.20]["v1_hits"],
        "c020_v1_rate": round(rates_v1[0.20], 6),
        "c020_any_basis_rate": round(rates_any[0.20], 6),
        "c040_v1_hits": planted_stats[0.40]["v1_hits"],
        "c040_v1_rate": round(rates_v1[0.40], 6),
        "c040_any_basis_rate": round(rates_any[0.40], 6),
        "c070_v1_hits": planted_stats[0.70]["v1_hits"],
        "c070_v1_rate": round(rates_v1[0.70], 6),
        "c070_any_basis_rate": round(rates_any[0.70], 6),
        "c100_v1_hits": planted_stats[1.00]["v1_hits"],
        "c100_v1_rate": round(rates_v1[1.00], 6),
        "c100_any_basis_rate": round(rates_any[1.00], 6),
        "verdict": verdict,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
