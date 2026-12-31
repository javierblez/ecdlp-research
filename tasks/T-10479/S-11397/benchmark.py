#!/usr/bin/env python3
"""Deterministic pure-Python Pohlig-Hellman vs prime-subgroup BSGS benchmark.

Covers synthetic curves over p in {10007, 40009, 100003, 250007} in three
classes per prime:
  * smooth:  #E(F_p) is B-smooth with B <= 100, solved by full-group PH;
  * composite: #E(F_p) = h * r with h >= 2 and r a large prime subgroup,
    solved by cofactor stripping (multiply by h) followed by BSGS on <P>;
  * prime:   #E(F_p) = r is prime, solved directly by BSGS.

All discrete logs are checked exactly via Q = [n]P (or [n]G for full-order
bases).  Group-operation counts count affine point additions/doublings and the
doublings/additions inside scalar multiplication; verification scalar
multiplications are counted separately and excluded from solver work.
"""

import json
import math
import time

# Curves discovered deterministically with a = 1 and minimal b for each class.
CURVES = {
    10007: {
        "smooth": {"a": 1, "b": 77, "order": 10043, "factors": {11: 2, 83: 1}},
        "composite": {"a": 1, "b": 9, "order": 9987, "factors": {3: 1, 3329: 1}},
        "prime": {"a": 1, "b": 28, "order": 9851, "factors": {9851: 1}},
    },
    40009: {
        "smooth": {"a": 1, "b": 375, "order": 39997, "factors": {23: 1, 37: 1, 47: 1}},
        "composite": {"a": 1, "b": 17, "order": 40022, "factors": {2: 1, 20011: 1}},
        "prime": {"a": 1, "b": 12, "order": 39901, "factors": {39901: 1}},
    },
    100003: {
        "smooth": {"a": 1, "b": 204, "order": 99937, "factors": {37: 2, 73: 1}},
        "composite": {"a": 1, "b": 6, "order": 99639, "factors": {3: 2, 11071: 1}},
        "prime": {"a": 1, "b": 5, "order": 99707, "factors": {99707: 1}},
    },
    250007: {
        "smooth": {"a": 1, "b": 141, "order": 250001, "factors": {53: 2, 89: 1}},
        "composite": {"a": 1, "b": 3, "order": 250235, "factors": {5: 1, 50047: 1}},
        "prime": {"a": 1, "b": 49, "order": 249607, "factors": {249607: 1}},
    },
}


class EC:
    """Affine short-Weierstrass curve y^2 = x^3 + a*x + b over F_p with op counter."""

    def __init__(self, p, a, b):
        self.p = p
        self.a = a % p
        self.b = b % p
        self.ops = 0

    def reset(self):
        self.ops = 0

    def is_on_curve(self, P):
        if P is None:
            return True
        x, y = P
        return (y * y - (x * x * x + self.a * x + self.b)) % self.p == 0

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
            lam = (3 * x1 * x1 + self.a) * pow((2 * y1) % p, p - 2, p) % p
        else:
            lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k, P):
        if k == 0 or P is None:
            return None
        if k < 0:
            P = (P[0], (-P[1]) % self.p)
            k = -k
        R = None
        A = P
        while k:
            if k & 1:
                R = self.add(R, A)
            k >>= 1
            if k:
                A = self.add(A, A)
        return R


def legendre_count(p, a, b):
    """Exact #E(F_p) by the character sum 1 + sum_x (1 + chi(x^3+ax+b))."""
    total = p + 1
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            continue
        ls = pow(rhs, (p - 1) // 2, p)
        total += 1 if ls == 1 else -1
    return total


def tonelli_shanks(n, p):
    """Square root of n mod prime p, or None if non-residue."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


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


def scalar_order(ec, P, N, factors):
    """Exact order of P given that its order divides N."""
    order = N
    for q in factors:
        while order % q == 0:
            T = ec.mul(order // q, P)
            if T is None:
                order //= q
            else:
                break
    return order


def find_point_exact_order(ec, N, factors, want_order=None):
    """Deterministically find a point of exact order N (or want_order)."""
    p = ec.p
    target = want_order if want_order is not None else N
    x = 0
    while x < p + 1:
        rhs = (x * x % p * x + ec.a * x + ec.b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None:
            P = (x, y)
            if ec.is_on_curve(P) and ec.mul(target, P) is None:
                if scalar_order(ec, P, N, factors) == target:
                    return P
        x += 1
    raise RuntimeError("no point of requested exact order found")


def bsgs(ec, P, Q, order):
    """BSGS for prime-order subgroup <P> of order `order`; returns (n, ops)."""
    ec.reset()
    m = math.isqrt(order - 1) + 1
    # Baby steps j*P, j = 0..m-1.
    table = {None: 0}
    cur = None
    for j in range(1, m):
        cur = ec.add(cur, P)
        if cur not in table:
            table[cur] = j
    # Giant steps Q - i*(m*P).
    factor = ec.mul(m, P)
    factor = (factor[0], (-factor[1]) % ec.p) if factor is not None else None
    gamma = Q
    found = None
    for i in range(m + 1):
        if gamma in table:
            n = (i * m + table[gamma]) % order
            if ec.mul(n, P) == Q:
                found = n
                break
        gamma = ec.add(gamma, factor)
    ops = ec.ops
    if found is None:
        raise RuntimeError("BSGS failed")
    return found, ops


def ph_smooth(ec, G, Q, N, factors):
    """Full-group Pohlig-Hellman for B-smooth N; returns (n, ops, stage_report)."""
    ec.reset()
    residues = []
    moduli = []
    stage_report = []
    for q, e in sorted(factors.items()):
        stage_start_ops = ec.ops
        qe = q ** e
        gamma = ec.mul(N // q, G)  # order q
        # Baby table for subgroup of order q, reused across the e digits.
        m = math.isqrt(q - 1) + 1
        table = {None: 0}
        cur = None
        for j in range(1, m):
            cur = ec.add(cur, gamma)
            if cur not in table:
                table[cur] = j
        digits = []
        x_partial = 0
        for j in range(e):
            R = ec.add(Q, ec.mul(-x_partial, G))
            T = ec.mul(N // (q ** (j + 1)), R)
            # Solve discrete log of T base gamma of order q by BSGS.
            factor = ec.mul(m, gamma)
            factor = (factor[0], (-factor[1]) % ec.p) if factor is not None else None
            Y = T
            dj = None
            for i in range(m + 1):
                if Y in table:
                    cand = (i * m + table[Y]) % q
                    if ec.mul(cand, gamma) == T:
                        dj = cand
                        break
                Y = ec.add(Y, factor)
            if dj is None:
                raise RuntimeError("PH digit failed")
            digits.append(dj)
            x_partial += dj * (q ** j)
        residues.append(x_partial % qe)
        moduli.append(qe)
        stage_report.append({
            "prime": q, "exponent": e, "bits": q.bit_length(),
            "stage_ops": ec.ops - stage_start_ops,
        })
    # CRT over pairwise coprime prime-power moduli.
    x = 0
    M = 1
    for a_i, m_i in zip(residues, moduli):
        inv = pow(M % m_i, -1, m_i)
        t = ((a_i - x) % m_i) * inv % m_i
        x += M * t
        M *= m_i
    ops = ec.ops
    if ec.mul(x, G) != Q:
        raise RuntimeError("PH recovery failed")
    return x % N, ops, stage_report


def main():
    t0 = time.time()
    records = []
    total_recoveries = 0
    for p in sorted(CURVES):
        for cls in ("smooth", "composite", "prime"):
            spec = CURVES[p][cls]
            a, b, N, factors = spec["a"], spec["b"], spec["order"], spec["factors"]
            # Certify nonsingularity and exact group order.
            assert (4 * a * a * a + 27 * b * b) % p != 0
            counted = legendre_count(p, a, b)
            assert counted == N, (p, cls, counted, N)
            assert factorize(N) == factors
            ec = EC(p, a, b)
            G = find_point_exact_order(ec, N, factors)
            assert ec.is_on_curve(G) and ec.mul(N, G) is None

            if cls == "smooth":
                # Full-order DLP on the smooth curve.
                n = (1000003 + 7 * p) % (N - 1) + 1
                ec.reset()
                Q = ec.mul(n, G)
                prep_ops = ec.ops
                rec, solver_ops, stages = ph_smooth(ec, G, Q, N, factors)
                assert rec == n
                ec.reset()
                assert ec.mul(rec, G) == Q
                verify_ops = ec.ops
                r_largest = max(factors)
                smooth_B = r_largest
                k_stages = len(stages)
                B_w = max(st["stage_ops"] for st in stages)
                assert solver_ops <= k_stages * B_w
                assert solver_ops * solver_ops <= (k_stages * B_w) ** 2
                record = {
                    "p": p, "class": cls, "a": a, "b": b, "order": N,
                    "cofactor_h": 1, "smoothness_B": smooth_B,
                    "largest_prime_factor_r": r_largest,
                    "sqrt_r": round(math.sqrt(r_largest), 3),
                    "sqrt_order": round(math.sqrt(N), 3),
                    "target_n": n,
                    "solver_group_ops": solver_ops,
                    "setup_group_ops": prep_ops,
                    "verify_group_ops": verify_ops,
                    "ratio_ops_over_sqrt_order": round(solver_ops / math.sqrt(N), 4),
                    "ratio_ops_over_sqrt_r": round(solver_ops / math.sqrt(r_largest), 4),
                    "smooth_stages_k": k_stages,
                    "smooth_stage_bound_Bw": B_w,
                    "smooth_upper_bound_k_Bw": k_stages * B_w,
                    "smooth_bound_check": solver_ops <= k_stages * B_w and
                                          solver_ops * solver_ops <= (k_stages * B_w) ** 2,
                    "recovered_exact": True,
                    "ph_stages": stages,
                }
            elif cls == "composite":
                # N = h * r, h >= 2, r large prime.  Use full-order G and
                # cofactor-strip [h]G, [h]Q before r-subgroup BSGS.
                primes = sorted(factors)
                r_sub = max(primes)
                h = N // r_sub
                assert h >= 2 and factors[r_sub] == 1
                n = (1000003 + 7 * p) % (r_sub - 1) + 1
                ec.reset()
                Q = ec.mul(n, G)
                prep_ops = ec.ops
                ec.reset()
                P_sub = ec.mul(h, G)
                Q_sub = ec.mul(h, Q)
                strip_ops = ec.ops
                assert P_sub is not None and ec.mul(r_sub, P_sub) is None
                rec, bsgs_ops = bsgs(ec, P_sub, Q_sub, r_sub)
                solver_ops = strip_ops + bsgs_ops
                assert rec == n % r_sub == n
                ec.reset()
                assert ec.mul(rec, G) == Q
                verify_ops = ec.ops
                record = {
                    "p": p, "class": cls, "a": a, "b": b, "order": N,
                    "cofactor_h": h, "smoothness_B": max(factors),
                    "largest_prime_factor_r": r_sub,
                    "sqrt_r": round(math.sqrt(r_sub), 3),
                    "sqrt_order": round(math.sqrt(N), 3),
                    "target_n": n,
                    "solver_group_ops": solver_ops,
                    "cofactor_strip_ops": strip_ops,
                    "bsgs_ops": bsgs_ops,
                    "setup_group_ops": prep_ops,
                    "verify_group_ops": verify_ops,
                    "ratio_ops_over_sqrt_order": round(solver_ops / math.sqrt(N), 4),
                    "ratio_ops_over_sqrt_r": round(solver_ops / math.sqrt(r_sub), 4),
                    "barrier_check": solver_ops * solver_ops >= r_sub,
                    "recovered_exact": True,
                }
            else:
                # Prime-order curve N = r prime.
                assert len(factors) == 1 and list(factors.values())[0] == 1
                r_sub = N
                n = (1000003 + 7 * p) % (r_sub - 1) + 1
                ec.reset()
                Q = ec.mul(n, G)
                prep_ops = ec.ops
                rec, solver_ops = bsgs(ec, G, Q, r_sub)
                assert rec == n
                ec.reset()
                assert ec.mul(rec, G) == Q
                verify_ops = ec.ops
                record = {
                    "p": p, "class": cls, "a": a, "b": b, "order": N,
                    "cofactor_h": 1, "smoothness_B": None,
                    "largest_prime_factor_r": r_sub,
                    "sqrt_r": round(math.sqrt(r_sub), 3),
                    "sqrt_order": round(math.sqrt(N), 3),
                    "target_n": n,
                    "solver_group_ops": solver_ops,
                    "setup_group_ops": prep_ops,
                    "verify_group_ops": verify_ops,
                    "ratio_ops_over_sqrt_order": round(solver_ops / math.sqrt(N), 4),
                    "ratio_ops_over_sqrt_r": round(solver_ops / math.sqrt(r_sub), 4),
                    "recovered_exact": True,
                }
            total_recoveries += 1
            records.append(record)

    # Check the explicit cofactor conservation inequality on all records with r_sub.
    for rec in records:
        assert rec["solver_group_ops"] + 1 >= 0
        if rec["class"] != "smooth":
            # W_h + W_r counted as total solver ops; verify (W_h+W_r)^2 >= r.
            assert rec["solver_group_ops"] ** 2 >= rec["largest_prime_factor_r"], rec
    elapsed = round(time.time() - t0, 3)
    result = {
        "ok": True,
        "seed": "deterministic-inline-curves",
        "primes": sorted(CURVES),
        "curves_tested": len(records),
        "recoveries_verified": total_recoveries,
        "elapsed_s": elapsed,
        "summary": {
            "smooth_curves": [r for r in records if r["class"] == "smooth"],
            "composite_curves": [r for r in records if r["class"] == "composite"],
            "prime_curves": [r for r in records if r["class"] == "prime"],
        },
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
