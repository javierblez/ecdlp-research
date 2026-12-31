#!/usr/bin/env python3
"""
T-10666: Hasse-Witt congruence, canonical Teichmuller lift section, and
p-adic defect pseudorandomness on prime-order E(F_p).

Pure-Python verification (standard library only).  The script:

1. Certifies the six deterministic curves E_p: y^2 = x^3 + x + b_p with
   minimal b_p >= 1, odd prime r_p = #E_p(F_p) != p, and the base point P
   with minimal x >= 0 and 0 < y < p/2.
2. Computes the Hasse-Witt coefficient A_p = [x^{p-1}](x^3+x+b_p)^{(p-1)/2}
   mod p by an O(p) multinomial sum and cross-checks it against a truncated
   polynomial power; verifies A_p == p+1-r_p mod p.
3. Lifts E to E~ over Z/p^2 and builds the canonical Teichmuller section
   sigma(Q) = [p] * Hensel([p^{-1} mod r_p] Q) with fixed-x Hensel lifts.
   Verifies [r_p]sigma(P) = O and sigma([j]P)+sigma([k]P)=sigma([j+k]P)
   on 100 deterministic pairs per curve (projective equality).
4. Defines the defect tau(P) as the formal-group parameter
   (-X/Y)/p of sigma(P) - P~ and verifies tau([-k]P) == -tau([k]P)
   for all 1 <= k <= (r_p-1)/2.
5. Computes the Pearson correlation between k and tau([k]P) over the
   half-range, the per-curve z_p = rho_p*sqrt(N_p-1), and the pooled
   Stouffer score; checks max|z_p| <= 3 and |Z_pool| <= 2.5.

The final stdout line is ECDLP_RESULT_JSON: {...} and the process exits 0.
"""

import json
import math
import time

PRIMES = [1009, 1511, 2003, 2503, 3001, 4001]


# ---------------------------------------------------------------- basic utils
def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, math.isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


def count_points(p, a, b):
    """#E(F_p) by iterating x and using the Legendre symbol."""
    n = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            n += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            n += 2
    return n


def sqrt_mod(n, p):
    """Square root mod p (Tonelli-Shanks)."""
    n %= p
    if n == 0:
        return 0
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
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def minimal_curve(p):
    """Minimal b>=1 with odd prime r != p for y^2=x^3+x+b."""
    for b in range(1, p):
        r = count_points(p, 1, b)
        if r != p and r % 2 == 1 and is_prime(r):
            return b, r
    raise RuntimeError("no suitable curve")


def base_point(p, b):
    """Point with minimal x>=0 and 0<y<p/2 (y chosen in the lower half)."""
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = sqrt_mod(rhs, p)
            y = min(y, p - y)
            if 0 < y < p / 2:
                return (x, y)
    raise RuntimeError("no base point")


# ---------------------------------------------------------------- Hasse-Witt
def hasse_combinatorial(p, b):
    """Coefficient of x^{p-1} in (x^3+x+b)^n, n=(p-1)/2, via multinomials."""
    n = (p - 1) // 2
    fact = [1] * (n + 1)
    for i in range(1, n + 1):
        fact[i] = fact[i - 1] * i % p
    invfact = [1] * (n + 1)
    invfact[n] = pow(fact[n], p - 2, p)
    for i in range(n, 0, -1):
        invfact[i - 1] = invfact[i] * i % p
    A = 0
    lo = (p - 1 + 3) // 4  # ceil((p-1)/4)
    hi = (p - 1) // 3
    for i in range(lo, hi + 1):
        j = p - 1 - 3 * i
        k = 2 * i - n
        if j < 0 or k < 0:
            continue
        coeff = fact[n] * invfact[i] % p * invfact[j] % p * invfact[k] % p
        A = (A + coeff * pow(b % p, k, p)) % p
    return A


def hasse_dp(p, b):
    """Independent truncated-polynomial coefficient (cross-check)."""
    n = (p - 1) // 2
    poly = [0] * p
    poly[0] = 1
    for _ in range(n):
        new = [0] * p
        for d, c in enumerate(poly):
            if c:
                if d + 3 < p:
                    new[d + 3] = (new[d + 3] + c) % p
                if d + 1 < p:
                    new[d + 1] = (new[d + 1] + c) % p
                new[d] = (new[d] + b * c) % p
        poly = new
    return poly[p - 1]


# --------------------------------------------------- E~ over Z/p^2 (Jacobian)
class EC2:
    """E: y^2=x^3+x+b over Z/p^2 in Jacobian coordinates (X:Y:Z),
    affine x=X/Z^2, y=Y/Z^3; O=(0:1:0)."""

    def __init__(self, p, b):
        self.p = p
        self.mod = p * p
        self.a = 1
        self.b = b % self.mod
        self.O = (0, 1, 0)

    def inv(self, v):
        v %= self.mod
        if v % self.p == 0:
            raise ZeroDivisionError("non-unit")
        return pow(v, -1, self.mod)

    def jac_to_hw(self, P):
        if P == self.O:
            return self.O
        X, Y, Z = P
        return (X * Z % self.mod, Y % self.mod, pow(Z, 3, self.mod))

    def hw_equal(self, P, Q):
        """Projective equality (works without inverting Z)."""
        if P == self.O or Q == self.O:
            return P == Q
        X1, Y1, Z1 = self.jac_to_hw(P)
        X2, Y2, Z2 = self.jac_to_hw(Q)
        return ((X1 * Y2 - X2 * Y1) % self.mod == 0
                and (X1 * Z2 - X2 * Z1) % self.mod == 0
                and (Y1 * Z2 - Y2 * Z1) % self.mod == 0)

    def hw_neg_equal(self, P, Q):
        """Projective equality P == -Q."""
        if P == self.O or Q == self.O:
            return P == Q
        X1, Y1, Z1 = self.jac_to_hw(P)
        X2, Y2, Z2 = self.jac_to_hw(Q)
        Y2n = (-Y2) % self.mod
        return ((X1 * Y2n - X2 * Y1) % self.mod == 0
                and (X1 * Z2 - X2 * Z1) % self.mod == 0
                and (Y1 * Z2 - Y2n * Z1) % self.mod == 0)

    def jac_add(self, P, Q):
        if P == self.O:
            return Q
        if Q == self.O:
            return P
        if self.hw_equal(P, Q):
            return self.jac_double(P)
        if self.hw_neg_equal(P, Q):
            return self.O
        X1, Y1, Z1 = P
        X2, Y2, Z2 = Q
        Z1Z1 = Z1 * Z1 % self.mod
        Z2Z2 = Z2 * Z2 % self.mod
        U1 = X1 * Z2Z2 % self.mod
        U2 = X2 * Z1Z1 % self.mod
        S1 = Y1 * Z2 % self.mod * Z2Z2 % self.mod
        S2 = Y2 * Z1 % self.mod * Z1Z1 % self.mod
        H = (U2 - U1) % self.mod
        I = (2 * H) % self.mod
        I = I * I % self.mod
        J = H * I % self.mod
        r = 2 * (S2 - S1) % self.mod
        V = U1 * I % self.mod
        X3 = (r * r - J - 2 * V) % self.mod
        Y3 = (r * (V - X3) - 2 * S1 * J) % self.mod
        Z3 = 2 * Z1 * Z2 % self.mod * H % self.mod
        if Z3 == 0:
            return self.O
        return (X3, Y3, Z3)

    def jac_double(self, P):
        if P == self.O:
            return self.O
        X, Y, Z = P
        if Y % self.mod == 0:
            return self.O
        S = 4 * X * Y * Y % self.mod
        M = (3 * X * X + self.a * pow(Z, 4, self.mod)) % self.mod
        # Correct Z-scaling for Z3 = 2*Y*Z^2:
        #   X3 = (M^2 - 2S) Z^2, Y3 = (M(3S-M^2)-8Y^4) Z^3
        Z2 = Z * Z % self.mod
        Z3fac = pow(Z, 3, self.mod)
        X3 = (M * M - 2 * S) % self.mod * Z2 % self.mod
        Y3 = (M * (3 * S - M * M) - 8 * pow(Y, 4, self.mod)) % self.mod * Z3fac % self.mod
        Z3 = 2 * Y * Z2 % self.mod
        return (X3, Y3, Z3)

    def jac_mul(self, P, n):
        if n == 0 or P == self.O:
            return self.O
        if n < 0:
            return self.jac_mul(self.neg_jac(P), -n)
        R = self.O
        A = P
        while n:
            if n & 1:
                R = self.jac_add(R, A)
            A = self.jac_double(A)
            n >>= 1
        return R

    def neg_jac(self, P):
        if P == self.O:
            return P
        X, Y, Z = P
        return (X, (-Y) % self.mod, Z)

    def hensel(self, x, y):
        """Fixed-x Hensel lift of an F_p point to Z/p^2 (Jacobian, Z=1)."""
        p = self.p
        mod = self.mod
        N = (x * x * x + x + self.b - y * y) % mod
        assert N % p == 0
        c0 = (N // p) % p
        c = c0 * pow(2 * y % p, -1, p) % p
        y2 = (y + p * c) % mod
        return (x % mod, y2, 1)

    def formal_param(self, D):
        """tau = (-x/y)/p for D in the kernel of reduction (Jacobian)."""
        if D == self.O:
            return 0
        X, Y, Z = D
        p = self.p
        if Z % p != 0:
            raise ValueError("point not in kernel of reduction")
        if X % p == 0 or Y % p == 0:
            raise ValueError("degenerate formal parameter")
        z1 = (Z // p) % p
        # t = -x/y = -X*Z/Y; tau = t/p = -X*(Z/p)/Y mod p
        return (-X % self.mod * z1 % self.mod * pow(Y % p, -1, p)) % p


# ---------------------------------------------------------------- experiment
def run_curve(p):
    t0 = time.time()
    b, r = minimal_curve(p)
    P = base_point(p, b)
    s = pow(p, -1, r)  # p^{-1} mod r_p
    N = (r - 1) // 2

    # ---- (1) Hasse-Witt ----
    A_comb = hasse_combinatorial(p, b)
    A_dp = hasse_dp(p, b)
    hasse_ok = (A_comb == A_dp) and (A_comb == (p + 1 - r) % p)

    ec = EC2(p, b)

    # ---- affine arithmetic mod p ----
    def aff_add(P1, P2):
        if P1 is None:
            return P2
        if P2 is None:
            return P1
        x1, y1 = P1
        x2, y2 = P2
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + 1) * pow(2 * y1 % p, -1, p) % p
        else:
            lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def aff_mul(P, n):
        if n == 0 or P is None:
            return None
        if n < 0:
            return aff_mul((P[0], (-P[1]) % p), -n)
        R = None
        A = P
        while n:
            if n & 1:
                R = aff_add(R, A)
            A = aff_add(A, A)
            n >>= 1
        return R

    # T = [s]P; sequences [k]P and [k]T for k=0..N
    T = aff_mul(P, s)
    assert T is not None
    Pk = [None] * (N + 1)
    Tk = [None] * (N + 1)
    for k in range(1, N + 1):
        Pk[k] = aff_add(Pk[k - 1], P)
        Tk[k] = aff_add(Tk[k - 1], T)
        assert Pk[k] is not None and Tk[k] is not None

    # sigma_k = [p]*Hensel(Tk[k]); Qk~ = Hensel(Pk[k])
    sig = [ec.O] * (N + 1)
    qlift = [ec.O] * (N + 1)
    for k in range(1, N + 1):
        sig[k] = ec.jac_mul(ec.hensel(*Tk[k]), p)
        qlift[k] = ec.hensel(*Pk[k])

    # order of sigma(P) and all sigma([k]P)
    order_ok = ec.jac_mul(sig[1], r) == ec.O
    order_all_ok = all(ec.jac_mul(sig[k], r) == ec.O for k in range(1, N + 1))

    # ---- (2) homomorphism on 100 deterministic pairs (projective equality) ----
    hom_ok = True
    for i in range(100):
        j = (3 * i + 1) % r
        k = (5 * i + 7) % r
        jk = (j + k) % r

        def sigma_of(n):
            if n == 0:
                return ec.O
            return ec.jac_mul(ec.hensel(*aff_mul(T, n)), p)

        if not ec.hw_equal(ec.jac_add(sigma_of(j), sigma_of(k)), sigma_of(jk)):
            hom_ok = False
            break

    # ---- (2) odd symmetry tau([-k]P) == -tau([k]P) for all k ----
    taus = [0] * (N + 1)
    odd_violations = 0
    for k in range(1, N + 1):
        Dp = ec.jac_add(sig[k], ec.neg_jac(qlift[k]))
        taup = ec.formal_param(Dp)
        # tau([-k]P), computed independently from -Pk[k], -Tk[k]
        Qm = (Pk[k][0], (-Pk[k][1]) % p)
        Rm = (Tk[k][0], (-Tk[k][1]) % p)
        sigm = ec.jac_mul(ec.hensel(*Rm), p)
        Dm = ec.jac_add(sigm, ec.neg_jac(ec.hensel(*Qm)))
        taum = ec.formal_param(Dm)
        taus[k] = taup
        if taum != (-taup) % p:
            odd_violations += 1

    # kernel membership/oddness of D_k = sigma([k]P) - ([k]P)~ (extra check)
    kernel_ok = True
    tau_odd_ok = True
    for k in range(1, min(N, 200) + 1):
        Dk = ec.jac_add(sig[k], ec.neg_jac(qlift[k]))
        if Dk == ec.O:
            continue
        if Dk[2] % p != 0:
            kernel_ok = False
            break
        try:
            tk = ec.formal_param(Dk)
        except ValueError:
            kernel_ok = False
            break
        Dkn = ec.neg_jac(Dk)
        tkn = 0 if Dkn == ec.O else ec.formal_param(Dkn)
        if tkn != (-tk) % p:
            tau_odd_ok = False
            break

    # ---- (3) Pearson correlation k vs tau([k]P) ----
    ks = list(range(1, N + 1))
    vals = [taus[k] for k in ks]
    n = len(ks)
    mean_k = sum(ks) / n
    mean_t = sum(vals) / n
    cov = sum((k - mean_k) * (v - mean_t) for k, v in zip(ks, vals)) / n
    var_k = sum((k - mean_k) ** 2 for k in ks) / n
    var_t = sum((v - mean_t) ** 2 for v in vals) / n
    rho = 0.0 if (var_k == 0 or var_t == 0) else cov / math.sqrt(var_k * var_t)
    z = rho * math.sqrt(n - 1)

    return {
        "p": p, "b": b, "r": r, "P": list(P), "N": N,
        "A_p": A_comb, "A_dp": A_dp, "hasse_ok": hasse_ok,
        "order_ok": order_ok, "order_all_ok": order_all_ok,
        "hom_ok": hom_ok, "odd_violations": odd_violations,
        "kernel_ok": kernel_ok, "tau_odd_ok": tau_odd_ok,
        "rho": rho, "z": z, "runtime_s": round(time.time() - t0, 3),
    }


def main():
    t00 = time.time()
    results = [run_curve(p) for p in PRIMES]
    zs = [x["z"] for x in results]
    max_abs_z = max(abs(z) for z in zs)
    Z_pool = sum(zs) / math.sqrt(len(zs))
    clause1 = all(x["hasse_ok"] and x["order_all_ok"] and x["hom_ok"]
                  and x["odd_violations"] == 0 and x["kernel_ok"]
                  and x["tau_odd_ok"] for x in results)
    clause2 = max_abs_z <= 3.0
    clause3 = abs(Z_pool) <= 2.5
    all_ok = clause1 and clause2 and clause3
    out = {
        "ok": all_ok,
        "outcome": "supports" if all_ok else "refutes",
        "curves": results,
        "max_abs_z": max_abs_z,
        "Z_pool": Z_pool,
        "clause1_hasse_order_hom_odd": clause1,
        "clause2_max_abs_z_le_3": clause2,
        "clause3_pooled_le_2.5": clause3,
        "runtime_s": round(time.time() - t00, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()