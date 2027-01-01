"""Deterministic independent verification for ECDLP.R1028.H1.

Checks the integer identities and p-divisibility consequences of
beta^2 + beta + 1 == 0 (mod p), plus concrete mixed addition on small
prime-order j = 0 curves.  Pure Python standard library only.
"""
import json
import random


def U2(x2, z1):
    return x2 * z1 * z1


def H(X1, x2, z1):
    return U2(x2, z1) - X1


def Rmix(Y1, y2, z1):
    return y2 * z1 * z1 * z1 - Y1


def X3(X1, Y1, z1, x2, y2):
    h = H(X1, x2, z1)
    r = Rmix(Y1, y2, z1)
    return r * r - h * h * h - 2 * X1 * h * h


def Y3(X1, Y1, z1, x2, y2):
    h = H(X1, x2, z1)
    r = Rmix(Y1, y2, z1)
    x3 = X3(X1, Y1, z1, x2, y2)
    return r * (X1 * h * h - x3) - Y1 * h * h * h


def Z3(X1, x2, z1):
    return z1 * H(X1, x2, z1)


def modinv(a, p):
    return pow(a % p, p - 2, p)


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def check_exact_z_identities(rng, cases=500):
    """H_phi and Z3_phi hold identically over Z (no relation on beta)."""
    for _ in range(cases):
        beta, X1, x2, z1 = [rng.randint(-50, 50) for _ in range(4)]
        if H(beta * X1, beta * x2, z1) != beta * H(X1, x2, z1):
            return False
        if Z3(beta * X1, beta * x2, z1) != beta * Z3(X1, x2, z1):
            return False
    return True


def check_mod_p_identities(rng, primes, cases_per_prime=300):
    cases = 0
    for p in primes:
        roots = [b for b in range(1, p) if (b * b + b + 1) % p == 0]
        assert roots, f"no cube root of unity mod {p}"
        for beta in roots:
            assert (pow(beta, 3, p) - 1) % p == 0
            for _ in range(cases_per_prime):
                X1, Y1, z1, x2, y2 = [rng.randrange(p) for _ in range(5)]
                assert H(beta * X1, beta * x2, z1) % p == (beta * H(X1, x2, z1)) % p
                assert Z3(beta * X1, beta * x2, z1) % p == (beta * Z3(X1, x2, z1)) % p
                dx = X3(beta * X1, Y1, z1, beta * x2, y2) - X3(X1, Y1, z1, x2, y2)
                dy = Y3(beta * X1, Y1, z1, beta * x2, y2) - Y3(X1, Y1, z1, x2, y2)
                z3 = Z3(X1, x2, z1)
                dsq = beta * (beta * z3) ** 2 - z3 ** 2
                dcu = (beta * z3) ** 3 - z3 ** 3
                assert dx % p == 0 and dy % p == 0
                assert dsq % p == 0 and dcu % p == 0
                cases += 1
    return cases


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * modinv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * modinv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def check_actual_curves():
    tested = []
    for p in [7, 13, 19, 31]:
        roots = [b for b in range(1, p) if (b * b + b + 1) % p == 0]
        assert roots
        beta = roots[0]
        for bcoef in range(1, p):
            # count E: y^2 = x^3 + b
            pts = [None]
            for x in range(p):
                rhs = (x * x * x + bcoef) % p
                for y in range(p):
                    if y * y % p == rhs:
                        pts.append((x, y))
            order = len(pts)
            if order > 3 and is_prime(order):
                # find generator
                gen = None
                for P in pts:
                    if P is not None and ec_mul(order, P, 0, p) is None:
                        # since order prime, any non-identity point has order order
                        gen = P
                        break
                assert gen is not None
                # check phi(P) is a nontrivial multiple: phi(gen) != gen, -gen
                phigen = ((beta * gen[0]) % p, gen[1])
                assert phigen != gen
                assert phigen != (gen[0], (-gen[1]) % p)
                # check phi homomorphism on several multiples
                for k1 in range(1, order):
                    P1 = ec_mul(k1, gen, 0, p)
                    for k2 in range(1, order):
                        P2 = ec_mul(k2, gen, 0, p)
                        S = ec_add(P1, P2, 0, p)
                        phiP1 = ((beta * P1[0]) % p, P1[1])
                        phiP2 = ((beta * P2[0]) % p, P2[1])
                        lhs = ec_add(phiP1, phiP2, 0, p)
                        rhs = None if S is None else ((beta * S[0]) % p, S[1])
                        assert lhs == rhs
                # verify mixed-addition formulas on concrete distinct points
                # using Z1 = 1 and then projectively scaled input (X1,Y1,Z1)
                checked_pairs = 0
                for k1 in range(1, order):
                    P1 = ec_mul(k1, gen, 0, p)
                    for k2 in range(1, order):
                        P2 = ec_mul(k2, gen, 0, p)
                        if P1 == P2 or P1 == (P2[0], (-P2[1]) % p):
                            continue
                        x1, y1 = P1
                        x2, y2 = P2
                        # Jacobian affine (Z1=1) mixed addition recovers P1+P2
                        x3j = X3(x1, y1, 1, x2, y2) % p
                        y3j = Y3(x1, y1, 1, x2, y2) % p
                        z3j = Z3(x1, x2, 1) % p
                        assert z3j != 0
                        invz2 = modinv(z3j * z3j, p)
                        invz3 = modinv(z3j * z3j * z3j, p)
                        Saff = ec_add(P1, P2, 0, p)
                        assert (x3j * invz2 % p, y3j * invz3 % p) == Saff
                        # phi-equivariance in projective coordinates:
                        # using beta-scaled X inputs gives (X3, Y3, beta*Z3)
                        X3b = X3(beta * x1, y1, 1, beta * x2, y2) % p
                        Y3b = Y3(beta * x1, y1, 1, beta * x2, y2) % p
                        Z3b = Z3(beta * x1, beta * x2, 1) % p
                        assert X3b == x3j and Y3b == y3j and Z3b == beta * z3j % p
                        # (X3, Y3, beta*Z3) affine equals phi(P1+P2)
                        Znew = beta * z3j % p
                        invzn2 = modinv(Znew * Znew, p)
                        invzn3 = modinv(Znew * Znew * Znew, p)
                        affine_new = (x3j * invzn2 % p, y3j * invzn3 % p)
                        phiS = ((beta * Saff[0]) % p, Saff[1])
                        assert affine_new == phiS
                        checked_pairs += 1
                tested.append({
                    "p": p, "b": bcoef, "r": order,
                    "beta": beta, "mixed_pairs_checked": checked_pairs
                })
                break
    return tested


def main():
    rng = random.Random(20270101)
    primes = [p for p in range(7, 200) if is_prime(p) and p % 3 == 1]
    exact_ok = check_exact_z_identities(rng)
    mod_cases = check_mod_p_identities(rng, primes)
    curves = check_actual_curves()
    assert exact_ok and mod_cases > 0 and curves
    out = {
        "ok": True,
        "exact_z_identity_cases": 500,
        "primes_tested": primes,
        "mod_p_identity_cases": mod_cases,
        "actual_curves": curves,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
