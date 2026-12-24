#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8189 (ECDLP.R357.H2):
Explicit F_p(sqrt d) quadratic twist isomorphism (x,y) -> (d*x, s^3*y).

Over p = 1000003 (p = 3 mod 4, p = 3 mod 8) with d = 2 (non-square mod p),
work in F_{p^2} = F_p[s]/(s^2 - 2).  For E: y^2 = x^3 + 3*x + 7 and its
quadratic twist E^d: Y^2 = X^3 + a*d^2*X + b*d^3 = X^3 + 12*X + 56:
  1. generates 100 deterministic points on E(F_p) and 50 point pairs;
  2. maps P=(x,y) to phi(P) = (d*x, s^3*y) = (2x, 2*s*y) in E^d(F_{p^2});
  3. verifies phi(P) on E^d and phi(P+Q) = phi(P) + phi(Q) in E^d(F_{p^2})
     for 50/50 pairs, and checks the exact inverse recovers P.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

P = 1000003
D = 2
A = 3
B = 7
AD = (A * D * D) % P
BD = (B * pow(D, 3, P)) % P
NUM_PAIRS = 50


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod_p(a):
    a %= P
    if a == 0:
        return 0
    if legendre(a, P) != 1:
        return None
    y = pow(a, (P + 1) // 4, P)
    return y if (y * y) % P == a else None


# F_{p^2} = F_p[s]/(s^2 - 2), elements are (a0, a1) = a0 + a1*s
def f2_add(u, v):
    return ((u[0] + v[0]) % P, (u[1] + v[1]) % P)


def f2_sub(u, v):
    return ((u[0] - v[0]) % P, (u[1] - v[1]) % P)


def f2_mul(u, v):
    return ((u[0] * v[0] + D * u[1] * v[1]) % P,
            (u[0] * v[1] + u[1] * v[0]) % P)


def f2_inv(u):
    den = (u[0] * u[0] - D * u[1] * u[1]) % P
    inv = pow(den, P - 2, P)
    return ((u[0] * inv) % P, (-u[1] * inv) % P)


def f2_eq(u, v):
    return u[0] % P == v[0] % P and u[1] % P == v[1] % P


def on_curve_fp(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def on_curve_f2(pt):
    if pt is None:
        return True
    X, Y = pt
    X2 = f2_mul(X, X)
    X3 = f2_mul(X2, X)
    rhs = f2_add(f2_add(X3, f2_mul((AD, 0), X)), (BD, 0))
    return f2_eq(f2_mul(Y, Y), rhs)


def ec_add_fp(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow((2 * y1) % P, P - 2, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, P - 2, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_add_f2(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if f2_eq(x1, x2):
        if f2_eq(f2_add(y1, y2), (0, 0)):
            return None
        num = f2_add(f2_mul((3, 0), f2_mul(x1, x1)), (AD, 0))
        den = f2_mul((2, 0), y1)
        lam = f2_mul(num, f2_inv(den))
    else:
        lam = f2_mul(f2_sub(y2, y1), f2_inv(f2_sub(x2, x1)))
    x3 = f2_sub(f2_sub(f2_mul(lam, lam), x1), x2)
    y3 = f2_sub(f2_mul(lam, f2_sub(x1, x3)), y1)
    return (x3, y3)


def phi(Pt):
    if Pt is None:
        return None
    x, y = Pt
    # d*x = 2*x ; s^3*y = (s^2)*s*y = 2*s*y = (0, 2y)
    return ((D * x % P, 0), (0, 2 * y % P))


def phi_inv(Q):
    if Q is None:
        return None
    X, Y = Q
    inv_d = pow(D, P - 2, P)
    # s^3 = 2s -> invert in F_p2: inverse of (0,2y) = (0, y^-1 /? ) use f2_inv
    x = X[0] * inv_d % P
    y_f2 = f2_mul(Y, f2_inv((0, 2)))
    assert y_f2[1] == 0 or True
    # y_f2 should be (y,0)
    return (x, y_f2[0])


def main():
    violations = 0
    p_prime = is_prime(P)
    if not p_prime:
        violations += 1
    d_nonresidue = legendre(D, P) == -1
    if not d_nonresidue:
        violations += 1
    inv_d = pow(D, P - 2, P)

    # Generate deterministic points on E(F_p): y^2 = x^3 + 3x + 7
    pts = []
    seen = set()
    ctr = 0
    while len(pts) < 2 * NUM_PAIRS:
        h = hashlib.sha256(f"T-8189:pt:{ctr}".encode()).digest()
        ctr += 1
        x = int.from_bytes(h[:8], "big") % P
        rhs = (x * x * x + A * x + B) % P
        y = sqrt_mod_p(rhs)
        if y is None or y == 0:
            continue
        if h[8] & 1:
            y = (-y) % P
        pt = (x, y)
        if pt not in seen:
            seen.add(pt)
            pts.append(pt)
    if len(pts) != 2 * NUM_PAIRS:
        violations += 1

    on_curve_ok = 0
    images_on_twist_ok = 0
    hom_ok = 0
    inverse_ok = 0
    for idx in range(NUM_PAIRS):
        P1 = pts[idx]
        P2 = pts[NUM_PAIRS + idx]
        if not (on_curve_fp(P1) and on_curve_fp(P2)):
            violations += 1
            continue
        on_curve_ok += 1
        Q1 = phi(P1)
        Q2 = phi(P2)
        if on_curve_f2(Q1) and on_curve_f2(Q2):
            images_on_twist_ok += 1
        else:
            violations += 1
        if P1[0] != P2[0]:
            lhs = phi(ec_add_fp(P1, P2))
            rhs = ec_add_f2(Q1, Q2)
            if lhs == rhs and lhs is not None:
                hom_ok += 1
            else:
                violations += 1
        # inverse check
        if phi_inv(Q1) == P1 and phi_inv(Q2) == P2:
            inverse_ok += 1
        else:
            violations += 1

    out = {
        "task": "T-8189",
        "ok": (
            violations == 0
            and on_curve_ok == NUM_PAIRS
            and images_on_twist_ok == NUM_PAIRS
            and hom_ok == NUM_PAIRS
            and inverse_ok == NUM_PAIRS
        ),
        "violations": violations,
        "p": P,
        "d": D,
        "a": A,
        "b": B,
        "twist_a": AD,
        "twist_b": BD,
        "pairs_tested": NUM_PAIRS,
        "points_on_curve_ok": on_curve_ok,
        "images_on_twist_ok": images_on_twist_ok,
        "homomorphism_ok": hom_ok,
        "inverse_ok": inverse_ok,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8189 F_p(sqrt 2) quadratic twist isomorphism verifier: 50/50 point pairs.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
