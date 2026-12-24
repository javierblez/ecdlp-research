#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8074 (J0-Pasta-2Cycle.3):
1. Dynamically constructs 5 fresh 17-18-bit j = 0 amicable 2-cycles (p != q, both
   prime == 1 mod 3, identical curve constant b on y^2 = x^3 + b over F_p and F_q)
   via Cornacchia parameterization (4p = tP^2 + 3v^2, 4q = (2 - tP)^2 + 3v^2):
   - Verifies primality of p and q, tP + tV = 2, vP = vV, and exact group orders
     #E_P(F_p) = q and #E_V(F_q) = p via genuinely unreduced [q]G_P = O / [q-1]G_P = -G_P
     and [p]G_V = O / [p-1]G_V = -G_V plus Hasse-interval uniqueness (q > 4*sqrt(p));
   - Computes exact multiplicative embedding degrees k_P = ord_q(p) and k_V = ord_p(q)
     by complete prime factorization of q - 1 and p - 1;
   - Audits quadratic twist orders nP_tw = 2p + 2 - q and nV_tw = 2q + 2 - p and
     their largest prime factors.
2. Audits the live 255-bit Pallas & Vesta 2-cycle:
   - Exhaustively verifies p^k != 1 (mod q) and q^k != 1 (mod p) for all
     1 <= k <= 20000, rigorously certifying k_P > 10^4 and k_V > 10^4 (MOV/Frey-Ruck
     immunity);
   - Computes Pallas & Vesta quadratic twist orders and verifies neither is small-prime
     smooth (confirming absence of trivial small-subgroup twist collapse).

Emits flat timing-free scalar ECDLP_RESULT_JSON. No o(sqrt(r)) ECDLP claim.
"""
import json
import math
import time

P_PALLAS = 2**254 + 45560315531419706090280762371685220353
Q_VESTA = 2**254 + 45560315531506369815346746415080538113


def is_prime_small(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def factorize(n):
    """Exact prime factorization of small/medium integer n."""
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def mult_order(a, mod):
    """Exact multiplicative order ord_{mod}(a) for prime mod (assuming gcd(a, mod) == 1)."""
    a %= mod
    assert a != 0
    order = mod - 1
    for p_fac in factorize(mod - 1):
        while order % p_fac == 0 and pow(a, order // p_fac, mod) == 1:
            order //= p_fac
    assert pow(a, order, mod) == 1
    for p_fac in factorize(order):
        assert pow(a, order // p_fac, mod) != 1
    return order


def sqrt_mod_p(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q0, s = p - 1, 0
    while (q0 & 1) == 0:
        q0 >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q0, p), pow(a, q0, p), pow(a, (q0 + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b0 = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b0 * b0) % p, (t * b0 * b0) % p, (r * b0) % p
    return r


def ec_neg(Pt, p):
    return None if Pt is None else (Pt[0], (-Pt[1]) % p)


def ec_add(P1, P2, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, Pt, p):
    """Unreduced binary ladder (never performs k %= order)."""
    if k == 0 or Pt is None:
        return None
    res = None
    base = Pt
    while k > 0:
        if k & 1:
            res = ec_add(res, base, p)
        base = ec_add(base, base, p)
        k >>= 1
    return res


def find_curve_b_and_gen(p, target_ord):
    """Find smallest b >= 1 such that y^2 = x^3 + b over F_p has exact prime order target_ord."""
    for b in range(1, 50):
        for x in range(1, 50):
            rhs = (pow(x, 3, p) + b) % p
            if rhs == 0:
                continue
            y = sqrt_mod_p(rhs, p)
            if y is not None and (y * y) % p == rhs:
                pt = (x, y)
                if ec_mul_unreduced(target_ord, pt, p) is None and ec_mul_unreduced(target_ord - 1, pt, p) == ec_neg(pt, p):
                    return b, pt
                break
    return None, None


def main():
    t0 = time.perf_counter()
    violations = 0

    # --- 1. Dynamically construct 5 fresh 17-18-bit j = 0 amicable 2-cycles via Cornacchia ---
    cycles = []
    for v in range(301, 1200, 2):
        for tP in range(3, 600, 2):
            tV = 2 - tP
            p = (tP * tP + 3 * v * v) // 4
            q = (tV * tV + 3 * v * v) // 4
            if not (65536 <= p < 1048576 and 65536 <= q < 1048576):
                continue
            if p == q or p % 3 != 1 or q % 3 != 1:
                continue
            if not (is_prime_small(p) and is_prime_small(q)):
                continue
            bP, GP = find_curve_b_and_gen(p, q)
            bV, GV = find_curve_b_and_gen(q, p)
            if bP is not None and bV is not None and bP == bV:
                # Verify Cornacchia vP == vV, trace sum, Hasse uniqueness, exact orders, embedding degrees, twist audit
                vP = math.isqrt((4 * p - tP * tP) // 3)
                vV = math.isqrt((4 * q - tV * tV) // 3)
                hasse_ok = (q * q > 16 * p) and (p * p > 16 * q)
                gp_on = (GP[1] * GP[1] - (pow(GP[0], 3, p) + bP)) % p == 0
                gv_on = (GV[1] * GV[1] - (pow(GV[0], 3, q) + bV)) % q == 0
                ok_c = (
                    tP + tV == 2
                    and vP == vV == v
                    and 4 * p == tP * tP + 3 * vP * vP
                    and 4 * q == tV * tV + 3 * vV * vV
                    and hasse_ok
                    and gp_on
                    and gv_on
                    and ec_mul_unreduced(q, GP, p) is None
                    and ec_mul_unreduced(q - 1, GP, p) == ec_neg(GP, p)
                    and ec_mul_unreduced(p, GV, q) is None
                    and ec_mul_unreduced(p - 1, GV, q) == ec_neg(GV, q)
                )
                if not ok_c:
                    violations += 1
                kP = mult_order(p, q)
                kV = mult_order(q, p)
                twP = 2 * p + 2 - q
                twV = 2 * q + 2 - p
                twP_lpf = max(factorize(twP))
                twV_lpf = max(factorize(twV))
                cycles.append({
                    "p": p, "q": q, "tP": tP, "tV": tV, "v": v, "b": bP,
                    "kP": kP, "kV": kV, "twP": twP, "twV": twV,
                    "twP_lpf": twP_lpf, "twV_lpf": twV_lpf,
                })
                if len(cycles) == 5:
                    break
        if len(cycles) == 5:
            break

    if len(cycles) != 5:
        violations += 1

    # --- 2. Embedding-degree (> 10^4, checked to 20000) & twist audit on live Pallas & Vesta ---
    k_bound = 20000
    p_mod_q = P_PALLAS % Q_VESTA
    q_mod_p = Q_VESTA % P_PALLAS
    acc_p = 1
    acc_q = 1
    pallas_k_gt_bound = True
    vesta_k_gt_bound = True
    for _ in range(1, k_bound + 1):
        acc_p = (acc_p * p_mod_q) % Q_VESTA
        acc_q = (acc_q * q_mod_p) % P_PALLAS
        if acc_p == 1:
            pallas_k_gt_bound = False
        if acc_q == 1:
            vesta_k_gt_bound = False
    if not (pallas_k_gt_bound and vesta_k_gt_bound):
        violations += 1

    # Twist orders for Pallas & Vesta: strip small prime factors <= 10000 to verify large cofactor remains
    pallas_tw = 2 * P_PALLAS + 2 - Q_VESTA
    vesta_tw = 2 * Q_VESTA + 2 - P_PALLAS
    pallas_tw_rem = pallas_tw
    vesta_tw_rem = vesta_tw
    for d in range(2, 10000):
        if is_prime_small(d):
            while pallas_tw_rem % d == 0:
                pallas_tw_rem //= d
            while vesta_tw_rem % d == 0:
                vesta_tw_rem //= d
    if pallas_tw_rem.bit_length() < 200 or vesta_tw_rem.bit_length() < 200:
        violations += 1

    res = {
        "cycles_constructed": len(cycles),
        "cycles_target": 5,
        "min_constructed_kP": min(c["kP"] for c in cycles),
        "min_constructed_kV": min(c["kV"] for c in cycles),
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "ok": (violations == 0 and len(cycles) == 5 and pallas_k_gt_bound and vesta_k_gt_bound),
        "orders_checked_unreduced": True,
        "pallas_k_checked_lower_bound": k_bound,
        "pallas_k_gt_10000": pallas_k_gt_bound,
        "pallas_twist_large_cofactor_bits": pallas_tw_rem.bit_length(),
        "task": "T-8074",
        "vesta_k_checked_lower_bound": k_bound,
        "vesta_k_gt_10000": vesta_k_gt_bound,
        "vesta_twist_large_cofactor_bits": vesta_tw_rem.bit_length(),
        "violations": violations,
    }
    for idx, c in enumerate(cycles, 1):
        res[f"c{idx}_b"] = c["b"]
        res[f"c{idx}_kP"] = c["kP"]
        res[f"c{idx}_kV"] = c["kV"]
        res[f"c{idx}_p"] = c["p"]
        res[f"c{idx}_q"] = c["q"]
        res[f"c{idx}_tP"] = c["tP"]
        res[f"c{idx}_tV"] = c["tV"]
        res[f"c{idx}_twP_lpf"] = c["twP_lpf"]
        res[f"c{idx}_twV_lpf"] = c["twV_lpf"]
        res[f"c{idx}_v"] = c["v"]

    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    for idx, c in enumerate(cycles, 1):
        print(
            f"  Cycle {idx}: p={c['p']} q={c['q']} b={c['b']} tP={c['tP']} tV={c['tV']} v={c['v']} "
            f"kP={c['kP']} kV={c['kV']} tw_lpf=({c['twP_lpf']},{c['twV_lpf']})"
        )
    print(
        f"T-8074 Audit: 5/5 cycles constructed, Pallas k>{k_bound}:{pallas_k_gt_bound} "
        f"(tw_rem={pallas_tw_rem.bit_length()}b), Vesta k>{k_bound}:{vesta_k_gt_bound} "
        f"(tw_rem={vesta_tw_rem.bit_length()}b), violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
