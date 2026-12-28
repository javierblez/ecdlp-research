#!/usr/bin/env python3
"""
verify_t9951_tau_eisenstein.py
------------------------------
Self-contained, deterministic (pure-stdlib) verifier for T-9951
(Wave R992 Step 2 / H2 on T-0104).

For certified prime-order j = 0 CM curves E_b / F_p : y^2 = x^3 + b over
pseudo-Mersenne primes p = 2^k - c (p = 1 mod 3, #E(F_p) = r prime), this script:
  1. Generates the curve, a point P of prime order r, the CM cube root of unity
     beta (beta^2 + beta + 1 = 0 mod p), and the Eisenstein eigenvalue lambda
     (lambda^2 + lambda + 1 = 0 mod r) with phi(P) = [lambda]P.
  2. Verifies the Eisenstein delta identity   delta^2 = -3   for delta = beta - beta^2.
  3. Verifies the Eisenstein eigenvalue identity (2*lambda + 1)^2 = -3 (mod r).
  4. Verifies that tau = phi - phi^2 commutes with the G_6 = <-1, phi> generators:
     tau(-P) = -tau(P) and tau(phi(P)) = phi(tau(P)) (exact curve arithmetic).

No o(sqrt(r)) claim is made. Runs in well under 120 s and 512 MB. Output ends
with a single JSON object line prefixed by ECDLP_RESULT_JSON:.
"""

import json
import math
import sys

SEED = 9951


def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    x = pow(a, (p - 1) // 2, p)
    if x == 1:
        return 1
    return -1


def tonelli_shanks(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    Q = p - 1
    S = 0
    while Q % 2 == 0:
        Q //= 2
        S += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    M = S
    c = pow(z, Q, p)
    t = pow(a, Q, p)
    R = pow(a, (Q + 1) // 2, p)
    while True:
        if t == 1:
            return R
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = c
        for _ in range(M - i - 1):
            b = (b * b) % p
        R = (R * b) % p
        t = (t * b * b) % p
        c = (b * b) % p
        M = i


class EC:
    """Short Weierstrass curve y^2 = x^3 + b over F_p (a = 0, j = 0)."""

    __slots__ = ("p", "b")

    def __init__(self, p, b):
        self.p = p
        self.b = b % p

    def is_on(self, pt):
        if pt is None:
            return True
        x, y = pt
        return (y * y - (x * x * x + self.b)) % self.p == 0

    def neg(self, pt):
        if pt is None:
            return None
        x, y = pt
        return (x, (-y) % self.p)

    def add(self, P, Q):
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
        else:
            lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k, P):
        R = None
        addend = P
        while k:
            if k & 1:
                R = self.add(R, addend)
            addend = self.add(addend, addend)
            k >>= 1
        return R


def count_points(ec):
    p = ec.p
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + ec.b) % p
        chi = legendre(rhs, p)
        if chi == 1:
            total += 2
        elif chi == 0:
            total += 1
    return total


def cube_root_of_unity(p):
    """Return a primitive cube root of unity beta mod p (beta^2+beta+1=0, beta!=1)."""
    assert p % 3 == 1
    for x in range(2, p):
        if (x * x + x + 1) % p == 0:
            return x
    raise RuntimeError("no cube root of unity found")


def eisenstein_lambda(r):
    """Return both roots lambda of lambda^2 + lambda + 1 = 0 mod r."""
    assert r % 3 == 1 or r == 3
    roots = []
    for x in range(2, r):
        if (x * x + x + 1) % r == 0:
            roots.append(x)
    if len(roots) != 2:
        raise RuntimeError("expected two Eisenstein roots mod r")
    return roots  # [lambda, lambda^2] = [lambda, -1 - lambda]


def generate_instance(k):
    """Certified prime-order j = 0 pseudo-Mersenne curve p = 2^k - c, p = 1 mod 3."""
    base = 1 << k
    c = 1
    while True:
        p = base - c
        if p > 3 and is_prime(p) and p % 3 == 1:
            break
        c += 2
        if c > 10000:
            raise RuntimeError(f"no pseudo-Mersenne prime for k={k}")
    # Scan b until #E(F_p) is prime (cofactor 1, order r).
    b = 1
    while True:
        ec = EC(p, b)
        if (4 * b * b * b) % p == 0:
            b += 1
            continue
        r = count_points(ec)
        if is_prime(r) and r > 3:
            break
        b += 1
        if b > 10000:
            raise RuntimeError(f"no prime-order b for k={k}")
    beta = cube_root_of_unity(p)
    roots = eisenstein_lambda(r)
    # Point P of order r: any non-identity point (r = #E is prime).
    P = None
    for x in range(p):
        rhs = (x * x * x + b) % p
        if legendre(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            P = (x, y)
            break
    assert P is not None and ec.is_on(P)
    # phi acts as one of the two roots on <P>; select the one with phi(P) = [lambda]P.
    phiP = phi(ec, beta, P)
    lam = roots[0] if ec.mul(roots[0], P) == phiP else roots[1]
    assert ec.mul(lam, P) == phiP
    assert ec.mul(r, P) is None, "[r]P must be O"
    assert ec.mul(r - 1, P) == ec.neg(P)
    return ec, P, r, p, b, beta, lam


def phi(ec, beta, pt):
    """Order-3 CM endomorphism phi(x, y) = (beta * x, y)."""
    if pt is None:
        return None
    x, y = pt
    return (beta * x % ec.p, y)


def main():
    results = []
    all_ok = True
    for k in (12, 14, 16):
        ec, P, r, p, b, beta, lam = generate_instance(k)

        # Certification: beta^2 + beta + 1 = 0 mod p, beta != 1.
        assert (beta * beta + beta + 1) % p == 0
        assert beta != 1
        # Certification: lambda^2 + lambda + 1 = 0 mod r.
        assert (lam * lam + lam + 1) % r == 0
        # Certification: phi(P) = [lambda]P.
        assert ec.is_on(phi(ec, beta, P))
        assert phi(ec, beta, P) == ec.mul(lam, P), "phi(P) == [lambda]P"

        # Eisenstein delta identity: delta = beta - beta^2, delta^2 = -3 mod p.
        delta = (beta - beta * beta) % p
        delta_ok = (delta * delta) % p == (-3) % p

        # Eisenstein eigenvalue identity: (2*lambda + 1)^2 = -3 mod r.
        eig = (2 * lam + 1) % r
        eig_ok = (eig * eig) % r == (-3) % r

        # tau = phi - phi^2 commutation with G_6 = <-1, phi>.
        phiP = phi(ec, beta, P)
        phi2P = phi(ec, beta, phiP)  # phi^2(P) = (beta^2 * x, y)
        negP = ec.neg(P)
        tauP = ec.add(phiP, ec.neg(phi2P))  # tau(P) = phi(P) - phi^2(P)
        tau_negP = ec.add(phi(ec, beta, negP), ec.neg(phi(ec, beta, phi(ec, beta, negP))))
        neg_tauP = ec.neg(tauP)
        tau_phiP = ec.add(phi(ec, beta, phiP), ec.neg(phi(ec, beta, phi2P)))
        phi_tauP = phi(ec, beta, tauP)
        comm_neg_ok = (tau_negP == neg_tauP)
        comm_phi_ok = (tau_phiP == phi_tauP)

        ok = delta_ok and eig_ok and comm_neg_ok and comm_phi_ok
        all_ok = all_ok and ok
        results.append({
            "k": k,
            "p": p,
            "c": (1 << k) - p,
            "b": b,
            "r": r,
            "beta": beta,
            "lambda": lam,
            "delta_sq_eq_minus3": delta_ok,
            "eigenvalue_sq_eq_minus3": eig_ok,
            "tau_commutes_neg": comm_neg_ok,
            "tau_commutes_phi": comm_phi_ok,
            "phiP_eq_lambdaP": phi(ec, beta, P) == ec.mul(lam, P),
            "verified": ok,
        })
        print(f"k={k} p={p} c={(1 << k) - p} b={b} r={r} "
              f"delta^2=-3:{delta_ok} (2l+1)^2=-3:{eig_ok} "
              f"tau(-P)=-tau(P):{comm_neg_ok} tau(phi(P))=phi(tau(P)):{comm_phi_ok} verified={ok}")

    result = {
        "ok": all_ok,
        "seed": SEED,
        "curves": results,
        "num_curves": len(results),
        "conclusion": "Eisenstein delta identity delta^2 = -3 and eigenvalue identity "
                      "(2*lambda + 1)^2 = -3 verified on certified prime-order j = 0 "
                      "pseudo-Mersenne CM curves; tau = phi - phi^2 commutes with both "
                      "generators of G_6 = <-1, phi>. No o(sqrt(r)) claim.",
    }
    print("ECDLP_RESULT_JSON:" + json.dumps(result))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
