#!/usr/bin/env python3
"""Pure-stdlib deterministic Pohlig-Hellman solver for T-7889 (Pohlig-PrimePower.2 / R989).

Implements full l-adic prime-power lifting + BSGS per prime factor + Bezout CRT
recombination on 2 inline certified smooth-order elliptic curves E: y^2 = x^3 + 1
(over primes p == 2 mod 3, #E(F_p) = p + 1 = prod l_i^{e_i} with repeated prime-power
factors e_i >= 3 and all l_i < 2^20):
  - Curve 64-bit: p = 9327620064532769999, n = 2^4 * 3^3 * 5^4 * 7^3 * 11^3 * 13^2 * 17 * 26339
  - Curve 96-bit: p = 40629398640525270165730139999,
                  n = 2^5 * 3^4 * 5^4 * 7^3 * 11^3 * 13^3 * 17^3 * 19^2 * 23^2 * 29 * 919

Solves 25 deterministic ECDLP instances per curve (50/50 total), verifies [k]G = Q
and every explicit l-adic lifting digit, counts exact EC group operations (additions +
doublings), and compares actual ops against sum e_i * sqrt(l_i) and generic sqrt(n).
"""
import json
import math
import random

CURVES = [
    {
        "name": "c64",
        "bits": 64,
        "p": 9327620064532769999,
        "n": 9327620064532770000,
        "factors": [(2, 4), (3, 3), (5, 4), (7, 3), (11, 3), (13, 2), (17, 1), (26339, 1)],
        "G": (3792822465948657164, 14),
    },
    {
        "name": "c96",
        "bits": 96,
        "p": 40629398640525270165730139999,
        "n": 40629398640525270165730140000,
        "factors": [
            (2, 5), (3, 4), (5, 4), (7, 3), (11, 3), (13, 3),
            (17, 3), (19, 2), (23, 2), (29, 1), (919, 1),
        ],
        "G": (34925017414281068826887636710, 27),
    },
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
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


class ECGroup:
    """Short Weierstrass E: y^2 = x^3 + 1 over F_p with exact group-operation counter."""

    __slots__ = ("p", "ops")

    def __init__(self, p: int):
        self.p = p
        self.ops = 0

    def neg(self, P):
        return None if P is None else (P[0], (-P[1]) % self.p)

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        self.ops += 1
        p = self.p
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k: int, P):
        if k < 0:
            k = -k
            P = self.neg(P)
        res = None
        cur = P
        while k > 0:
            if k & 1:
                res = self.add(res, cur)
            cur = self.add(cur, cur)
            k >>= 1
        return res


def egcd(a: int, b: int):
    if b == 0:
        return a, 1, 0
    g, x1, y1 = egcd(b, a % b)
    return g, y1, x1 - (a // b) * y1


def crt_pair(r1: int, m1: int, r2: int, m2: int):
    g, u, v = egcd(m1, m2)
    assert g == 1 and u * m1 + v * m2 == 1
    prod = m1 * m2
    x = (r1 * v * m2 + r2 * u * m1) % prod
    return x, prod


def bsgs_subdlp(grp: ECGroup, base_l, target, ell: int) -> int:
    """Solve [d]base_l = target for 0 <= d < ell via exact Baby-Step Giant-Step."""
    m = math.isqrt(ell) + 1
    baby = {}
    cur = None
    for j in range(m):
        baby[cur] = j
        if j + 1 < m:
            cur = grp.add(cur, base_l)
    neg_m_base = grp.neg(grp.mul(m, base_l))
    giant = target
    for i in range(m + 1):
        j = baby.get(giant)
        if j is not None:
            d = i * m + j
            if d < ell:
                return d
        giant = grp.add(giant, neg_m_base)
    raise RuntimeError(f"BSGS failed for ell={ell}")


def pohlig_hellman_solve(grp: ECGroup, G, Q, n: int, factors: list[tuple[int, int]]):
    """Full l-adic prime-power Pohlig-Hellman + BSGS + Bezout CRT solver.
    Returns (k_recovered, lifting_digits_by_factor, total_ops, bsgs_ops)."""
    ops_start = grp.ops
    bsgs_ops = 0
    residues = []
    digits_map = {}

    for ell, e in factors:
        pe = ell ** e
        cofactor = n // pe
        G_pe = grp.mul(cofactor, G)   # Exact order ell^e
        Q_pe = grp.mul(cofactor, Q)
        base_l = grp.mul(ell ** (e - 1), G_pe)  # Exact order ell

        k_lo = 0
        digits = []
        pow_ell_j = 1
        for j in range(e):
            # Target projection: ell^(e - 1 - j) * (Q_pe - [k_lo]G_pe) == [d_j]base_l
            diff = grp.add(Q_pe, grp.neg(grp.mul(k_lo, G_pe))) if k_lo > 0 else Q_pe
            proj = grp.mul(ell ** (e - 1 - j), diff)
            b0 = grp.ops
            d_j = bsgs_subdlp(grp, base_l, proj, ell)
            bsgs_ops += grp.ops - b0
            digits.append(d_j)
            k_lo += d_j * pow_ell_j
            pow_ell_j *= ell

        residues.append((k_lo, pe))
        digits_map[ell] = digits

    # Bezout CRT recombination across all prime powers
    x, mod = 0, 1
    for r_i, m_i in residues:
        x, mod = crt_pair(x, mod, r_i, m_i)
    assert mod == n
    return x, digits_map, grp.ops - ops_start, bsgs_ops


def certify_curve(cfg: dict) -> bool:
    p, n, factors, G = cfg["p"], cfg["n"], cfg["factors"], cfg["G"]
    if p.bit_length() != cfg["bits"] or n.bit_length() != cfg["bits"]:
        return False
    if p % 3 != 2 or not is_prime(p):
        return False
    if n != p + 1:
        return False
    prod = 1
    has_ge3 = False
    for ell, e in factors:
        if not is_prime(ell) or ell >= (1 << 20):
            return False
        if e >= 3:
            has_ge3 = True
        prod *= ell ** e
    if prod != n or not has_ge3:
        return False
    if (G[1] * G[1] - (pow(G[0], 3, p) + 1)) % p != 0:
        return False
    grp = ECGroup(p)
    if grp.mul(n, G) is not None:
        return False
    for ell, _ in factors:
        if grp.mul(n // ell, G) is None:
            return False
    return True


def main() -> None:
    n_inst = 25
    violations = 0
    total_solved = 0
    total_digits_verified = 0

    out = {
        "ok": True,
        "violations": 0,
        "curves_tested": len(CURVES),
        "instances_per_curve": n_inst,
        "total_solved": 0,
        "total_digits_verified": 0,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    for cidx, cfg in enumerate(CURVES):
        name = cfg["name"]
        p, n, factors, G = cfg["p"], cfg["n"], cfg["factors"], cfg["G"]
        if not certify_curve(cfg):
            violations += 1
            continue

        grp = ECGroup(p)
        rng = random.Random(788900 + cidx)
        secrets = [rng.randrange(1, n) for _ in range(n_inst)]

        solved_c = 0
        ops_sum = 0
        bsgs_ops_sum = 0
        sum_e_sqrt_l = sum(e * math.sqrt(ell) for ell, e in factors)
        sqrt_n = math.sqrt(float(n))
        max_prime_factor = max(ell for ell, _ in factors)
        max_exponent = max(e for _, e in factors)

        for k_true in secrets:
            Q = grp.mul(k_true, G)
            k_got, digits_map, tot_ops, b_ops = pohlig_hellman_solve(grp, G, Q, n, factors)
            ops_sum += tot_ops
            bsgs_ops_sum += b_ops

            # Verify [k]G = Q, k == k_true, and every explicit l-adic lifting digit
            if k_got != k_true or grp.mul(k_got, G) != Q:
                violations += 1
            else:
                solved_c += 1
                total_solved += 1

            for ell, e in factors:
                rem = k_true % (ell ** e)
                expected_digits = [(rem // (ell ** j)) % ell for j in range(e)]
                if digits_map[ell] != expected_digits:
                    violations += 1
                else:
                    total_digits_verified += e

        mean_ops = ops_sum / n_inst
        mean_bsgs_ops = bsgs_ops_sum / n_inst
        speedup_vs_sqrt_n = sqrt_n / mean_ops

        if speedup_vs_sqrt_n <= 1e6:
            violations += 1

        out[f"{name}_bits"] = cfg["bits"]
        out[f"{name}_p"] = str(p)
        out[f"{name}_n"] = str(n)
        out[f"{name}_max_prime_factor"] = max_prime_factor
        out[f"{name}_max_exponent"] = max_exponent
        out[f"{name}_solved"] = solved_c
        out[f"{name}_sum_e_sqrt_l"] = round(sum_e_sqrt_l, 2)
        out[f"{name}_mean_total_ops"] = round(mean_ops, 2)
        out[f"{name}_mean_bsgs_ops"] = round(mean_bsgs_ops, 2)
        out[f"{name}_bsgs_ops_over_sum_e_sqrt_l"] = round(mean_bsgs_ops / sum_e_sqrt_l, 4)
        out[f"{name}_sqrt_n"] = round(sqrt_n, 2)
        out[f"{name}_speedup_over_sqrt_n"] = round(speedup_vs_sqrt_n, 2)
        out[f"{name}_log10_speedup"] = round(math.log10(speedup_vs_sqrt_n), 4)

    out["total_solved"] = total_solved
    out["total_digits_verified"] = total_digits_verified
    out["violations"] = violations
    out["ok"] = (violations == 0 and total_solved == len(CURVES) * n_inst)

    print(
        f"T-7889 Pohlig-Hellman 64-bit & 96-bit smooth solver: {total_solved}/50 solved, "
        f"{total_digits_verified} l-adic digits verified, "
        f"64-bit speedup={out.get('c64_speedup_over_sqrt_n')}x (10^{out.get('c64_log10_speedup')}), "
        f"96-bit speedup={out.get('c96_speedup_over_sqrt_n')}x (10^{out.get('c96_log10_speedup')}), "
        f"violations={violations}."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
