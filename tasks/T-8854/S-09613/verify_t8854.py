#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8854:
B-smooth order density of E_a : y^2 = x^3 + a x + 1 over F_65537
(a = 1..500) vs Dickman rho(u), plus full Pohlig-Hellman + CRT ECDLP
recovery on every B3-smooth curve found.

Steps:
  1. Compute exact group order #E_a(F_65537) for all a = 1..500 via
     deterministic seeded Shanks-Mestre/BSGS over the Hasse interval
     [p+1-2 sqrt(p), p+1+2 sqrt(p)] (unique t in [-512,512] solved by
     baby-step/giant-step and validated on independent random points).
  2. Factor every order completely; measure B2=256-smooth (u=2) and
     B3=40-smooth (u=3) fractions and compare exact integer thresholds
     against Dickman rho(2) ~ 0.3069 (band [0.23,0.39]) and
     rho(3) ~ 0.0486 (band [0.015,0.11]).
  3. Cross-check the exact orders of all B3-smooth curves by direct
     Legendre point counting over F_p.
  4. On every B3-smooth curve, choose a deterministic point G of maximal
     sampled order M (M = N for cyclic groups; M = group exponent for
     non-cyclic groups), choose a seeded secret k in [1, M-1], form
     Q = [k]G, and execute full Pohlig-Hellman digit lifting on every
     prime-power factor of M, CRT recombination, and exact recovery
     check x == k and [x]G = Q.  Count exact affine EC group operations
     (additions + doublings) used by the PH solver and separately record
     the standard subgroup-DLP work metric sum e_i * sqrt(q_i).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
experiment only; no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import random
import sys
import time

P = 65537
A_MIN = 1
A_MAX = 500
TOTAL_CURVES = 500
B2 = 256
B3 = 40
RHO2 = 0.3068528194400547
RHO3 = 0.0486083882911315
SEED = 8854
HASSE_T = 512  # 512^2 = 262144 <= 4*65537 = 262148

# Find a fixed non-square modulo P for Tonelli-Shanks (P-1 = 2^16).
_NONRES = 2
while pow(_NONRES, (P - 1) // 2, P) != P - 1:
    _NONRES += 1


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def sqrt_mod(n):
    n %= P
    if n == 0:
        return 0
    if pow(n, (P - 1) // 2, P) != 1:
        return None
    m = 16
    c = _NONRES
    t = n
    r = n
    while t != 1:
        i = 1
        t2 = t * t % P
        while t2 != 1:
            t2 = t2 * t2 % P
            i += 1
        b = pow(c, 1 << (m - i - 1), P)
        m = i
        c = b * b % P
        t = t * c % P
        r = r * b % P
    return r


class EC:
    def __init__(self, a):
        self.a = a
        self.ops = 0
        self.counting = False

    def add(self, A, Bp):
        if A is None:
            return Bp
        if Bp is None:
            return A
        if self.counting:
            self.ops += 1
        x1, y1 = A
        x2, y2 = Bp
        if x1 == x2:
            if (y1 + y2) % P == 0:
                return None
            lam = (3 * x1 * x1 + self.a) * pow(2 * y1 % P, -1, P) % P
        else:
            lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
        x3 = (lam * lam - x1 - x2) % P
        y3 = (lam * (x1 - x3) - y1) % P
        return (x3, y3)

    def neg(self, A):
        return None if A is None else (A[0], (-A[1]) % P)

    def mul(self, k, A):
        if k == 0 or A is None:
            return None
        if k < 0:
            A = self.neg(A)
            k = -k
        bits = bin(k)[2:]
        res = A
        for bit in bits[1:]:
            res = self.add(res, res)
            if bit == "1":
                res = self.add(res, A)
        return res


def rand_point(a, rng):
    while True:
        x = rng.randrange(P)
        rhs = (x * x % P * x + a * x + 1) % P
        y = sqrt_mod(rhs)
        if y is not None:
            if y == 0:
                return (x, 0)
            return (x, y if rng.randrange(2) == 0 else (-y) % P)


def factorize(n):
    fs = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs[d] = fs.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fs[n] = fs.get(n, 0) + 1
    return fs


def mestre_order(a, rng):
    """Exact #E_a(F_p) via Shanks-Mestre BSGS over the Hasse interval."""
    ec = EC(a)
    for _attempt in range(40):
        Pt = rand_point(a, rng)
        Q = ec.mul(P + 1, Pt)
        # Solve [t]P = Q for t in [-512,512] by writing u = t + 512 in [0,1024]
        R = ec.add(Q, ec.mul(HASSE_T, Pt))
        m = 33  # ceil(sqrt(1025))
        table = {}
        cur = None
        for j in range(m):
            if cur not in table:
                table[cur] = j
            cur = ec.add(cur, Pt)
        step = ec.neg(ec.mul(m, Pt))
        gamma = R
        sols = []
        for i in range(33):
            if gamma in table:
                u = i * m + table[gamma]
                if 0 <= u <= 2 * HASSE_T:
                    sols.append(u - HASSE_T)
            gamma = ec.add(gamma, step)
        for t in sols:
            N = P + 1 - t
            if not (P + 1 - 2 * (HASSE_T + 1) <= N
                    <= P + 1 + 2 * (HASSE_T + 1)):
                continue
            ok = True
            for _ in range(2):
                P2 = rand_point(a, rng)
                if ec.mul(N, P2) is not None:
                    ok = False
                    break
            if ok:
                return N, t
    raise RuntimeError("Mestre order computation failed for a=%d" % a)


def legendre_order(a):
    exp = (P - 1) // 2
    cnt = 1
    for x in range(P):
        rhs = (x * x % P * x + a * x + 1) % P
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, P) == 1:
            cnt += 2
    return cnt


def point_order(Pt, a, N, factors):
    ec = EC(a)
    order = N
    for q in factors:
        while order % q == 0:
            if ec.mul(order // q, Pt) is None:
                order //= q
            else:
                break
    return order


def build_dlog_table(B, q, ec):
    """Build baby-step table for a subgroup of prime order q <= 40."""
    if q <= 7:
        table = {}
        cur = None
        for j in range(q):
            table[cur] = j
            if j < q - 1:
                cur = ec.add(cur, B)
        return table, None, 0, q
    m = math.isqrt(q - 1) + 1
    table = {}
    cur = None
    for j in range(m):
        table[cur] = j
        if j < m - 1:
            cur = ec.add(cur, B)
        else:
            # Compute mB with one final addition (unless q divides m).
            cur = ec.add(cur, B)
    return table, ec.neg(cur), m, q


def dlog_subgroup(T, q, prep, ec):
    table, factor, m, _ = prep
    if q <= 7:
        return table[T]
    gamma = T
    i = 0
    while gamma not in table:
        gamma = ec.add(gamma, factor)
        i += 1
    return (i * m + table[gamma]) % q


def ph_solve(a, M, G, Q, factors):
    """Full Pohlig-Hellman + CRT solver; returns (x, solver_ops, verify_ops)."""
    ec = EC(a)
    ec.counting = True
    residues = []
    moduli = []
    for q, e in sorted(factors.items()):
        qe = q ** e
        cof = M // qe
        Gq = ec.mul(cof, G)
        Qq = ec.mul(cof, Q)
        B = ec.mul(q ** (e - 1), Gq)
        prep = build_dlog_table(B, q, ec)
        digits = []
        Gcur = Gq
        Qcur = Qq
        for j in range(e):
            exp = q ** (e - 1 - j)
            T = ec.mul(exp, Qcur)
            d = dlog_subgroup(T, q, prep, ec)
            digits.append(d)
            if d:
                dG = ec.mul(d, Gcur)
                Qcur = ec.add(Qcur, ec.neg(dG))
            if j < e - 1:
                Gcur = ec.mul(q, Gcur)
        residues.append(sum(digits[j] * q ** j for j in range(e)))
        moduli.append(qe)
    M_total = 1
    for m in moduli:
        M_total *= m
    x = 0
    for r, m in zip(residues, moduli):
        Mi = M_total // m
        inv = pow(Mi % m, -1, m)
        x = (x + r * Mi * inv) % M_total
    solver_ops = ec.ops
    # Final verification of recovered scalar (counted separately).
    ec.ops = 0
    check = ec.mul(x, G)
    verify_ops = ec.ops
    return x, solver_ops, verify_ops, (check == Q and M_total == M)


def main():
    t0 = time.perf_counter()
    violations = 0

    p_prime = is_prime(P)
    if not p_prime:
        violations += 1

    rng = random.Random(SEED)
    orders = []
    singular_count = 0
    for a in range(A_MIN, A_MAX + 1):
        disc = (4 * a * a * a + 27) % P
        if disc == 0:
            singular_count += 1
            continue
        N, t = mestre_order(a, rng)
        # Hasse interval and trace consistency check
        if not (P + 1 - 2 * (HASSE_T + 1) <= N
                <= P + 1 + 2 * (HASSE_T + 1)):
            violations += 1
        if t != P + 1 - N:
            violations += 1
        orders.append((a, N))
    if len(orders) != TOTAL_CURVES or singular_count != 0:
        violations += 1

    facs = {}
    b2_count = 0
    b3_count = 0
    b3_curves = []
    for a, N in orders:
        f = factorize(N)
        facs[a] = f
        max_p = max(f) if f else 1
        if max_p <= B2:
            b2_count += 1
        if max_p <= B3:
            b3_count += 1
            b3_curves.append((a, N, f))

    b2_rate = b2_count / TOTAL_CURVES
    b3_rate = b3_count / TOTAL_CURVES
    # Exact integer band comparisons:
    # B2 in [0.23, 0.39] <=> 115 <= count <= 195
    # B3 in [0.015, 0.11] <=> 8 <= count <= 55 (7.5 <= count <= 55)
    b2_band_ok = (23 * TOTAL_CURVES <= 100 * b2_count <= 39 * TOTAL_CURVES)
    b3_band_ok = (15 * TOTAL_CURVES <= 1000 * b3_count <= 110 * TOTAL_CURVES)
    if not b2_band_ok:
        # B2 out-of-band is not an arithmetic violation; it just changes verdict.
        pass

    # Independent direct Legendre point-count cross-check for all B3 curves.
    b3_direct_ok = 0
    for a, N, f in b3_curves:
        if legendre_order(a) == N:
            b3_direct_ok += 1
        else:
            violations += 1

    # Full Pohlig-Hellman + CRT on every B3-smooth curve.
    ph_recovered = 0
    ph_solver_ops_list = []
    ph_verify_ops_list = []
    ph_cyclic = 0
    ph_noncyclic = 0
    ph_metric_list = []
    ph_failures = []
    for a, N, f in b3_curves:
        pr = random.Random(a * 777 + 1)
        best_G = None
        best_order = 1
        for _ in range(200):
            Pt = rand_point(a, pr)
            o = point_order(Pt, a, N, f)
            if o > best_order:
                best_order = o
                best_G = Pt
            if best_order == N:
                break
        if best_G is None:
            violations += 1
            continue
        if best_order == N:
            ph_cyclic += 1
        else:
            ph_noncyclic += 1
        fr = random.Random(a * 999 + 3)
        k_secret = fr.randrange(1, best_order)
        ec_key = EC(a)
        Q = ec_key.mul(k_secret, best_G)
        f_ord = factorize(best_order)
        x, solver_ops, verify_ops, ok = ph_solve(
            a, best_order, best_G, Q, f_ord
        )
        ph_solver_ops_list.append(solver_ops)
        ph_verify_ops_list.append(verify_ops)
        metric = sum(e * math.sqrt(q) for q, e in f_ord.items())
        ph_metric_list.append(metric)
        if ok and x == k_secret:
            ph_recovered += 1
        else:
            ph_failures.append(a)

    max_solver_ops = max(ph_solver_ops_list) if ph_solver_ops_list else 0
    min_solver_ops = min(ph_solver_ops_list) if ph_solver_ops_list else 0
    max_verify_ops = max(ph_verify_ops_list) if ph_verify_ops_list else 0
    max_metric = max(ph_metric_list) if ph_metric_list else 0.0
    ops_under_150 = sum(1 for v in ph_solver_ops_list if v < 150)
    solver_ops_all_lt150 = (len(ph_solver_ops_list) == len(b3_curves)
                            and ops_under_150 == len(b3_curves))
    metric_all_lt150 = all(m < 150.0 for m in ph_metric_list) and bool(ph_metric_list)

    ph_all_recovered = (ph_recovered == len(b3_curves) and bool(b3_curves))
    if not ph_all_recovered:
        violations += 1

    # Hypothesis: B2 band AND B3 band AND all B3 curves PH-recovered in
    # <150 group operations (literal counted EC additions/doublings).
    hypothesis_holds = (b2_band_ok and b3_band_ok
                        and ph_all_recovered and solver_ops_all_lt150)
    supported_by_b3_band = b3_band_ok
    refuted_by_b3_band = not b3_band_ok

    print("| smoothness | B | count | empirical rate | Dickman rho(u) | band | band ok |",
          file=sys.stderr)
    print("|---|---:|---:|---:|---:|---|---|", file=sys.stderr)
    print(
        f"| B2 (u=2) | {B2} | {b2_count}/{TOTAL_CURVES} | {b2_rate:.6f} | "
        f"{RHO2:.6f} | [0.23,0.39] | {b2_band_ok} |",
        file=sys.stderr,
    )
    print(
        f"| B3 (u=3) | {B3} | {b3_count}/{TOTAL_CURVES} | {b3_rate:.6f} | "
        f"{RHO3:.6f} | [0.015,0.11] | {b3_band_ok} |",
        file=sys.stderr,
    )
    print(
        f"B3 PH: recovered={ph_recovered}/{len(b3_curves)}, "
        f"cyclic={ph_cyclic}, noncyclic={ph_noncyclic}, "
        f"solver EC ops min/max={min_solver_ops}/{max_solver_ops}, "
        f"verify ops max={max_verify_ops}, "
        f"subgroup metric max e_i*sqrt(q_i)={max_metric:.4f}",
        file=sys.stderr,
    )
    if ph_failures:
        print(f"PH failures on a={ph_failures}", file=sys.stderr)

    out = {
        "task": "T-8854",
        "p": P,
        "p_prime_ok": p_prime,
        "a_min": A_MIN,
        "a_max": A_MAX,
        "curves_total": TOTAL_CURVES,
        "curves_computed": len(orders),
        "singular_curves_count": singular_count,
        "orders_via_mestre_ok": len(orders) == TOTAL_CURVES,
        "B2": B2,
        "B3": B3,
        "b2_smooth_count": b2_count,
        "b2_fraction": round(b2_rate, 6),
        "rho2_dickman": round(RHO2, 6),
        "b2_band_0p23_0p39_ok": b2_band_ok,
        "b3_smooth_count": b3_count,
        "b3_fraction": round(b3_rate, 6),
        "rho3_dickman": round(RHO3, 6),
        "b3_band_0p015_0p11_ok": b3_band_ok,
        "b3_direct_legendre_crosscheck_ok": b3_direct_ok,
        "b3_ph_curves": len(b3_curves),
        "b3_ph_recovered_ok": ph_recovered,
        "b3_cyclic_curves": ph_cyclic,
        "b3_noncyclic_curves": ph_noncyclic,
        "ph_solver_ec_ops_min": min_solver_ops,
        "ph_solver_ec_ops_max": max_solver_ops,
        "ph_solver_ec_ops_under_150_count": ops_under_150,
        "ph_solver_ec_ops_all_lt150_ok": solver_ops_all_lt150,
        "ph_verify_ec_ops_max": max_verify_ops,
        "ph_subgroup_metric_max": round(max_metric, 6),
        "ph_subgroup_metric_all_lt150_ok": metric_all_lt150,
        "b2_band_ok": b2_band_ok,
        "b3_band_ok": b3_band_ok,
        "hypothesis_refuted_by_b3_band": refuted_by_b3_band,
        "hypothesis_supported_by_b3_band": supported_by_b3_band,
        "no_ecdlp_security_claim": True,
        "hypothesis_verdict": "verified" if hypothesis_holds else "falsified",
        "violations": violations,
        "ok": violations == 0 and ph_all_recovered,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8854 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
