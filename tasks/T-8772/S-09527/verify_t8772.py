#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8772.

Implements exact F_{p^2} = F_p[u]/(u^2 - alpha) and F_{p^3} = F_p[v]/(v^3 - gamma)
tower arithmetic over p in {1009, 2029} for 4 distinct ordinary elliptic curves
E_{a,b}(F_p) : y^2 = x^3 + a*x + b.

For each curve:
  1. Computes exact |E(F_p)| via Legendre summation and trace t = p + 1 - |E(F_p)|,
     plus Weil-zeta traces t_2 = t^2 - 2*p, t_3 = t^3 - 3*p*t and extension orders
     N_2 = p^2 + 1 - t_2, N_3 = p^3 + 1 - t_3.
  2. Samples 50 deterministic random points P in E(F_{p^2}) \ E(F_p) (strictly
     non-base-field: pi(P) != P) and 50 points Q in E(F_{p^3}) \ E(F_p)
     (400 total extension-field points).
  3. Verifies Frobenius annihilation pi^2(P) + [p]P == [t]pi(P) on 100% (400/400)
     of points (and verifies wrong trace t + 1 fails on 400/400 controls).
  4. Verifies Weil-zeta extension order annihilation [p^2 + 1 - t_2]P == O
     (200/200) and [p^3 + 1 - t_3]Q == O (200/200) via unreduced scalar mul,
     plus pi^2(P) == P on F_{p^2} and pi^3(Q) == Q on F_{p^3}.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

SAMPLES_PER_EXT = 50
SEED = 8772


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


def legendre(a, p):
    v = pow(a % p, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def count_fp_points(p, a, b):
    total = p + 1
    for x in range(p):
        total += legendre(x * x * x + a * x + b, p)
    return total


def find_qnr(p):
    for g in range(2, p):
        if pow(g, (p - 1) // 2, p) == p - 1:
            return g
    raise RuntimeError(f"No QNR mod {p}")


def find_cnr(p):
    for g in range(2, p):
        if pow(g, (p - 1) // 3, p) != 1:
            return g
    raise RuntimeError(f"No CNR mod {p}")


# ---------------- F_{p^2} = F_p[u] / (u^2 - alpha) ----------------
class Fp2Field:
    def __init__(self, p, alpha):
        self.p = p
        self.alpha = alpha
        self.zero = (0, 0)
        self.one = (1, 0)
        self.q = p * p
        # Find deterministic non-square in F_{p^2} for Tonelli-Shanks
        exp = (self.q - 1) // 2
        self.nsq = None
        for c1 in range(1, p):
            for c0 in range(p):
                cand = (c0, c1)
                if self.pow(cand, exp) != self.one:
                    self.nsq = cand
                    break
            if self.nsq is not None:
                break

    def fp(self, x):
        return (x % self.p, 0)

    def add(self, a, b):
        return ((a[0] + b[0]) % self.p, (a[1] + b[1]) % self.p)

    def sub(self, a, b):
        return ((a[0] - b[0]) % self.p, (a[1] - b[1]) % self.p)

    def neg(self, a):
        return ((-a[0]) % self.p, (-a[1]) % self.p)

    def mul(self, a, b):
        p, al = self.p, self.alpha
        return (
            (a[0] * b[0] + al * a[1] * b[1]) % p,
            (a[0] * b[1] + a[1] * b[0]) % p,
        )

    def sq(self, a):
        p, al = self.p, self.alpha
        return ((a[0] * a[0] + al * a[1] * a[1]) % p, (2 * a[0] * a[1]) % p)

    def inv(self, a):
        p, al = self.p, self.alpha
        norm = (a[0] * a[0] - al * a[1] * a[1]) % p
        inv_n = pow(norm, -1, p)
        return ((a[0] * inv_n) % p, ((-a[1]) * inv_n) % p)

    def pow(self, a, e):
        res = self.one
        base = a
        n = e
        while n:
            if n & 1:
                res = self.mul(res, base)
            base = self.sq(base)
            n >>= 1
        return res

    def sqrt(self, n):
        if n == self.zero:
            return self.zero
        if self.pow(n, (self.q - 1) // 2) != self.one:
            return None
        q1 = self.q - 1
        s = 0
        while q1 % 2 == 0:
            q1 //= 2
            s += 1
        c = self.pow(self.nsq, q1)
        t = self.pow(n, q1)
        r = self.pow(n, (q1 + 1) // 2)
        m = s
        while t != self.one:
            i = 1
            t2 = self.sq(t)
            while t2 != self.one:
                t2 = self.sq(t2)
                i += 1
            b = self.pow(c, 1 << (m - i - 1))
            m = i
            c = self.sq(b)
            t = self.mul(t, c)
            r = self.mul(r, b)
        return r


# ---------------- F_{p^3} = F_p[v] / (v^3 - gamma) ----------------
class Fp3Field:
    def __init__(self, p, gamma):
        self.p = p
        self.gamma = gamma
        self.zero = (0, 0, 0)
        self.one = (1, 0, 0)
        self.q = p * p * p
        exp = (self.q - 1) // 2
        self.nsq = None
        for c1 in range(1, p):
            cand = (1, c1, 0)
            if self.pow(cand, exp) != self.one:
                self.nsq = cand
                break

    def fp(self, x):
        return (x % self.p, 0, 0)

    def add(self, a, b):
        p = self.p
        return ((a[0] + b[0]) % p, (a[1] + b[1]) % p, (a[2] + b[2]) % p)

    def sub(self, a, b):
        p = self.p
        return ((a[0] - b[0]) % p, (a[1] - b[1]) % p, (a[2] - b[2]) % p)

    def neg(self, a):
        p = self.p
        return ((-a[0]) % p, (-a[1]) % p, (-a[2]) % p)

    def mul(self, a, b):
        p, g = self.p, self.gamma
        a0, a1, a2 = a
        b0, b1, b2 = b
        c0 = (a0 * b0 + g * (a1 * b2 + a2 * b1)) % p
        c1 = (a0 * b1 + a1 * b0 + g * a2 * b2) % p
        c2 = (a0 * b2 + a1 * b1 + a2 * b0) % p
        return (c0, c1, c2)

    def sq(self, a):
        return self.mul(a, a)

    def inv(self, a):
        p, g = self.p, self.gamma
        a0, a1, a2 = a
        c0 = (a0 * a0 - g * a1 * a2) % p
        c1 = (g * a2 * a2 - a0 * a1) % p
        c2 = (a1 * a1 - a0 * a2) % p
        norm = (a0 * c0 + g * (a1 * c2 + a2 * c1)) % p
        inv_n = pow(norm, -1, p)
        return ((c0 * inv_n) % p, (c1 * inv_n) % p, (c2 * inv_n) % p)

    def pow(self, a, e):
        res = self.one
        base = a
        n = e
        while n:
            if n & 1:
                res = self.mul(res, base)
            base = self.sq(base)
            n >>= 1
        return res

    def sqrt(self, n):
        if n == self.zero:
            return self.zero
        if self.pow(n, (self.q - 1) // 2) != self.one:
            return None
        q1 = self.q - 1
        s = 0
        while q1 % 2 == 0:
            q1 //= 2
            s += 1
        c = self.pow(self.nsq, q1)
        t = self.pow(n, q1)
        r = self.pow(n, (q1 + 1) // 2)
        m = s
        while t != self.one:
            i = 1
            t2 = self.sq(t)
            while t2 != self.one:
                t2 = self.sq(t2)
                i += 1
            b = self.pow(c, 1 << (m - i - 1))
            m = i
            c = self.sq(b)
            t = self.mul(t, c)
            r = self.mul(r, b)
        return r


# Generic short-Weierstrass arithmetic over any field object F
def ec_on_curve(F, a_el, b_el, pt):
    if pt is None:
        return True
    x, y = pt
    lhs = F.sq(y)
    rhs = F.add(F.add(F.mul(F.sq(x), x), F.mul(a_el, x)), b_el)
    return lhs == rhs


def ec_neg(F, pt):
    return None if pt is None else (pt[0], F.neg(pt[1]))


def ec_add(F, a_el, P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if F.add(y1, y2) == F.zero:
            return None
        num = F.add(F.mul(F.fp(3), F.sq(x1)), a_el)
        den = F.mul(F.fp(2), y1)
        lam = F.mul(num, F.inv(den))
    else:
        lam = F.mul(F.sub(y2, y1), F.inv(F.sub(x2, x1)))
    x3 = F.sub(F.sub(F.sq(lam), x1), x2)
    y3 = F.sub(F.mul(lam, F.sub(x1, x3)), y1)
    return (x3, y3)


def ec_mul_unreduced(F, a_el, k, pt):
    """Exact unreduced scalar multiplication supporting any integer k."""
    if k == 0 or pt is None:
        return None
    if k < 0:
        pt = ec_neg(F, pt)
        k = -k
    R = None
    Q = pt
    for bit in bin(k)[2:]:
        R = ec_add(F, a_el, R, R)
        if bit == "1":
            R = ec_add(F, a_el, R, Q)
    return R


def ec_frob(F, pt):
    if pt is None:
        return None
    return (F.pow(pt[0], F.p), F.pow(pt[1], F.p))


def sample_ext_points(F, a_el, b_el, deg, count, rng):
    pts = []
    seen = set()
    p = F.p
    while len(pts) < count:
        if deg == 2:
            x = (rng.randrange(p), rng.randrange(1, p))
        else:
            c1 = rng.randrange(p)
            c2 = rng.randrange(p)
            if c1 == 0 and c2 == 0:
                c1 = rng.randrange(1, p)
            x = (rng.randrange(p), c1, c2)
        if x in seen:
            continue
        rhs = F.add(F.add(F.mul(F.sq(x), x), F.mul(a_el, x)), b_el)
        y = F.sqrt(rhs)
        if y is None:
            continue
        if rng.randrange(2) == 1:
            y = F.neg(y)
        P = (x, y)
        if ec_frob(F, P) == P:
            continue
        seen.add(x)
        pts.append(P)
    return pts


def main():
    t0 = time.perf_counter()
    violations = 0

    fields = {}
    for p in (1009, 2029):
        if not is_prime(p):
            violations += 1
        alpha = find_qnr(p)
        gamma = find_cnr(p)
        F2 = Fp2Field(p, alpha)
        F3 = Fp3Field(p, gamma)
        # Field inversion self-checks
        z2 = (7, 13)
        z3 = (5, 11, 17)
        if F2.mul(z2, F2.inv(z2)) != F2.one or F3.mul(z3, F3.inv(z3)) != F3.one:
            violations += 1
        fields[p] = (alpha, gamma, F2, F3)

    curves = [
        ("c0", 1009, 1, 5),
        ("c1", 1009, 0, 11),
        ("c2", 2029, 2, 7),
        ("c3", 2029, 3, 1),
    ]

    out = {
        "task": "T-8772",
        "seed": SEED,
        "curves_tested": len(curves),
        "samples_per_ext_per_curve": SAMPLES_PER_EXT,
    }

    total_frob_ok = 0
    total_ctrl_fail_ok = 0
    total_fp2_order_ok = 0
    total_fp3_order_ok = 0
    total_fp2_frob2_ok = 0
    total_fp3_frob3_ok = 0

    for idx, (cname, p, a, b) in enumerate(curves):
        alpha, gamma, F2, F3 = fields[p]
        disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
        ord_fp = count_fp_points(p, a, b)
        t = p + 1 - ord_fp
        ordinary = (t % p != 0) and (disc != 0)
        if not ordinary:
            violations += 1

        t2 = t * t - 2 * p
        t3 = t * t * t - 3 * p * t
        N2 = p * p + 1 - t2
        N3 = p * p * p + 1 - t3

        rng = random.Random(SEED * 100 + idx)

        # F_{p^2} checks
        a2, b2 = F2.fp(a), F2.fp(b)
        pts2 = sample_ext_points(F2, a2, b2, 2, SAMPLES_PER_EXT, rng)
        f2_frob_ok = 0
        f2_ctrl_ok = 0
        f2_ord_ok = 0
        f2_cyc_ok = 0
        for P in pts2:
            if not ec_on_curve(F2, a2, b2, P):
                violations += 1
                continue
            piP = ec_frob(F2, P)
            pi2P = ec_frob(F2, piP)
            lhs = ec_add(F2, a2, pi2P, ec_mul_unreduced(F2, a2, p, P))
            rhs = ec_mul_unreduced(F2, a2, t, piP)
            if lhs == rhs:
                f2_frob_ok += 1
            else:
                violations += 1
            rhs_bad = ec_mul_unreduced(F2, a2, t + 1, piP)
            if lhs != rhs_bad:
                f2_ctrl_ok += 1
            else:
                violations += 1
            if ec_mul_unreduced(F2, a2, N2, P) is None:
                f2_ord_ok += 1
            else:
                violations += 1
            if pi2P == P and piP != P:
                f2_cyc_ok += 1
            else:
                violations += 1

        # F_{p^3} checks
        a3, b3 = F3.fp(a), F3.fp(b)
        pts3 = sample_ext_points(F3, a3, b3, 3, SAMPLES_PER_EXT, rng)
        f3_frob_ok = 0
        f3_ctrl_ok = 0
        f3_ord_ok = 0
        f3_cyc_ok = 0
        for Q in pts3:
            if not ec_on_curve(F3, a3, b3, Q):
                violations += 1
                continue
            piQ = ec_frob(F3, Q)
            pi2Q = ec_frob(F3, piQ)
            pi3Q = ec_frob(F3, pi2Q)
            lhs = ec_add(F3, a3, pi2Q, ec_mul_unreduced(F3, a3, p, Q))
            rhs = ec_mul_unreduced(F3, a3, t, piQ)
            if lhs == rhs:
                f3_frob_ok += 1
            else:
                violations += 1
            rhs_bad = ec_mul_unreduced(F3, a3, t + 1, piQ)
            if lhs != rhs_bad:
                f3_ctrl_ok += 1
            else:
                violations += 1
            if ec_mul_unreduced(F3, a3, N3, Q) is None:
                f3_ord_ok += 1
            else:
                violations += 1
            if pi3Q == Q and piQ != Q:
                f3_cyc_ok += 1
            else:
                violations += 1

        total_frob_ok += f2_frob_ok + f3_frob_ok
        total_ctrl_fail_ok += f2_ctrl_ok + f3_ctrl_ok
        total_fp2_order_ok += f2_ord_ok
        total_fp3_order_ok += f3_ord_ok
        total_fp2_frob2_ok += f2_cyc_ok
        total_fp3_frob3_ok += f3_cyc_ok

        out.update({
            f"{cname}_p": p,
            f"{cname}_a": a,
            f"{cname}_b": b,
            f"{cname}_ord_fp": ord_fp,
            f"{cname}_trace_t": t,
            f"{cname}_ordinary_ok": ordinary,
            f"{cname}_N2": N2,
            f"{cname}_N3": N3,
            f"{cname}_fp2_frob_ok": f2_frob_ok,
            f"{cname}_fp2_order_ok": f2_ord_ok,
            f"{cname}_fp3_frob_ok": f3_frob_ok,
            f"{cname}_fp3_order_ok": f3_ord_ok,
        })

    expected_half = len(curves) * SAMPLES_PER_EXT
    expected_all = 2 * expected_half
    ok = (
        violations == 0
        and total_frob_ok == expected_all
        and total_ctrl_fail_ok == expected_all
        and total_fp2_order_ok == expected_half
        and total_fp3_order_ok == expected_half
        and total_fp2_frob2_ok == expected_half
        and total_fp3_frob3_ok == expected_half
    )
    out.update({
        "p1009_qnr_alpha": fields[1009][0],
        "p1009_cnr_gamma": fields[1009][1],
        "p2029_qnr_alpha": fields[2029][0],
        "p2029_cnr_gamma": fields[2029][1],
        "total_extension_points": expected_all,
        "total_frob_annihilation_ok": total_frob_ok,
        "total_wrong_trace_rejected_ok": total_ctrl_fail_ok,
        "total_fp2_order_ok": total_fp2_order_ok,
        "total_fp3_order_ok": total_fp3_order_ok,
        "total_fp2_frob2_id_ok": total_fp2_frob2_ok,
        "total_fp3_frob3_id_ok": total_fp3_frob3_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8772 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
