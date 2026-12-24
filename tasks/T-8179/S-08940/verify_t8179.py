#!/usr/bin/env python3
"""Pure-stdlib verifier for T-8179 (ECDLP.R356.H3).

Certifies a prime-order Weierstrass curve over F_p, classifies small primes
ell as Atkin primes (Frobenius characteristic polynomial irreducible mod ell),
constructs F_{ell^2} = F_ell[sqrt(d)], solves for conjugate Frobenius
eigenvalues lam1, lam2, and verifies:
  lam1 + lam2 = t, lam1*lam2 = p,
  lam1^2 + lam2^2 = t^2 - 2p,
  (lam1 - lam2)^2 = t^2 - 4p,
  t^2 = (lam1^2 + lam2^2) + 2p,
  zeta = lam1/lam2 has norm 1 and t^2 = p*(zeta + zeta^{-1} + 2)
over F_{ell^2} for 10 explicit Atkin primes ell. All arithmetic is exact.
"""
import json
import math

# ---------- basic number theory (pure stdlib) ----------

def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if a % n == 0:
            continue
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

def tonelli_shanks(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
            if i == m:
                return None
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

# ---------- affine elliptic curve arithmetic over F_p ----------

def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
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

# ---------- quadratic extension F_{ell^2} = F_ell[sqrt(d)] ----------

def f2_add(u, v, p):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)

def f2_sub(u, v, p):
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)

def f2_mul(u, v, d, p):
    return ((u[0] * v[0] + d * u[1] * v[1]) % p,
            (u[0] * v[1] + u[1] * v[0]) % p)

def f2_scale(c, u, p):
    return ((c * u[0]) % p, (c * u[1]) % p)

def f2_conj(u, p):
    # Frobenius x -> x^ell on F_{ell^2} = F_ell(sqrt(d)) for nonsquare d
    return (u[0], (-u[1]) % p)

def f2_inv(u, d, p):
    a, b = u
    den = (a * a - d * b * b) % p
    assert den != 0, "zero norm in F_{ell^2}"
    inv = pow(den, p - 2, p)
    return ((a * inv) % p, (-b * inv) % p)

# ---------- main ----------

def main():
    # Certified prime-order curve y^2 = x^3 + 7 over F_p, p prime, r prime.
    p = 1000003
    a = 0
    b = 7
    r = 999007
    assert is_prime(p), "p must be prime"
    assert is_prime(r), "r must be prime"
    assert (4 * a * a * a + 27 * b * b) % p != 0, "curve must be nonsingular"

    # Find the first affine point G on the curve.
    G = None
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            G = (x, y)
            break
    assert G is not None, "no affine point found"

    # Certify G has prime order r and [r-1]G = -G (unreduced scalar checks).
    assert ec_mul(r, G, a, p) is None, "[r]G != O"
    minus_G = (G[0], (-G[1]) % p)
    assert ec_mul(r - 1, G, a, p) == minus_G, "[r-1]G != -G"

    # Hasse interval contains a unique multiple of r, so #E(F_p) = r.
    t = p + 1 - r
    assert abs(t) <= 2 * math.isqrt(p) + 1, "Hasse bound violated"
    multiples = [k for k in range(max(1, (p + 1 - 2 * math.isqrt(p) - 10) // r),
                                    (p + 1 + 2 * math.isqrt(p) + 10) // r + 1)
                 if k * r >= p + 1 - 2 * math.isqrt(p) - 2 and
                    k * r <= p + 1 + 2 * math.isqrt(p) + 2]
    assert multiples == [1], "Hasse interval multiplicity error"

    # Find the first 10 odd Atkin primes ell (Delta = t^2 - 4p nonsquare mod ell).
    atkin = []
    ell = 3
    while len(atkin) < 10:
        if is_prime(ell) and ell != 2 and ell != p:
            delta = (t * t - 4 * p) % ell
            if delta != 0 and legendre(delta, ell) == -1:
                atkin.append(ell)
        ell += 2

    rows = []
    all_ok = True
    for ell in atkin:
        delta = (t * t - 4 * p) % ell
        assert legendre(delta, ell) == -1
        # Quadratic non-residue d for F_{ell^2} = F_ell[sqrt(d)].
        d = 2
        while legendre(d, ell) != -1:
            d += 1
        # omega = q*sqrt(d) with omega^2 = delta.
        ratio = (delta * pow(d, ell - 2, ell)) % ell
        qroot = None
        for q in range(ell):
            if (q * q) % ell == ratio:
                qroot = q
                break
        assert qroot is not None
        omega = (0, qroot)
        assert f2_mul(omega, omega, d, ell) == (delta, 0), "sqrt(delta) failed"
        inv2 = (ell + 1) // 2
        lam1 = ((t * inv2) % ell, (qroot * inv2) % ell)
        lam2 = ((t * inv2) % ell, (-qroot * inv2) % ell)
        p_el = p % ell
        t_el = t % ell
        # Conjugacy / Vieta.
        assert f2_add(lam1, lam2, ell) == (t_el, 0)
        assert f2_mul(lam1, lam2, d, ell) == (p_el, 0)
        assert f2_conj(lam1, ell) == lam2 and f2_conj(lam2, ell) == lam1
        # Characteristic polynomial roots.
        lam1_sq = f2_mul(lam1, lam1, d, ell)
        lam2_sq = f2_mul(lam2, lam2, d, ell)
        # Exact characteristic-polynomial root checks: lam^2 - t*lam + p = 0.
        for lam, lam_sq in ((lam1, lam1_sq), (lam2, lam2_sq)):
            poly_val = f2_add(
                f2_sub(lam_sq, f2_scale(t_el, lam, ell), ell),
                (p_el, 0),
                ell,
            )
            assert poly_val == (0, 0), "characteristic polynomial root check failed"
        # Three H3 trace identities over F_{ell^2} (elements are (scalar, 0)).
        s1 = f2_add(lam1_sq, lam2_sq, ell)
        assert s1 == ((t_el * t_el - 2 * p_el) % ell, 0), "H3(1) failed"
        diff = f2_sub(lam1, lam2, ell)
        d2 = f2_mul(diff, diff, d, ell)
        assert d2 == ((t_el * t_el - 4 * p_el) % ell, 0), "H3(2) failed"
        assert (t_el * t_el) % ell == (s1[0] + 2 * p_el) % ell, "H3(3) failed"
        # Ratio zeta = lam1 / lam2 and Atkin trace identity.
        zeta = f2_mul(lam1, f2_inv(lam2, d, ell), d, ell)
        zeta_inv = f2_inv(zeta, d, ell)
        assert f2_mul(zeta, zeta_inv, d, ell) == (1, 0)
        assert f2_conj(zeta, ell) == zeta_inv
        # Norm-1: zeta^(ell+1) = zeta * conj(zeta) = 1.
        assert f2_mul(zeta, f2_conj(zeta, ell), d, ell) == (1, 0), "norm != 1"
        rhs_inner = f2_add(f2_add(zeta, zeta_inv, ell), (2 % ell, 0), ell)
        rhs = f2_scale(p_el, rhs_inner, ell)
        lhs = (t_el * t_el % ell, 0)
        ok = (rhs == lhs)
        all_ok = all_ok and ok
        assert ok, "t^2 = p(zeta + zeta^-1 + 2) failed mod %d" % ell
        rows.append({
            "ell": ell,
            "delta": delta,
            "d_nonsquare": d,
            "t_mod_ell": t_el,
            "p_mod_ell": p_el,
            "sqrt_delta": omega,
            "lambda1": list(lam1),
            "lambda2": list(lam2),
            "zeta": list(zeta),
            "zeta_inv": list(zeta_inv),
            "rhs_atkin": list(rhs),
            "identity_holds": True,
        })

    result = {
        "ok": bool(all_ok),
        "curve": {"p": p, "a": a, "b": b, "r": r, "trace_t": t, "G": list(G)},
        "atkin_prime_count": len(atkin),
        "atkin_primes": atkin,
        "all_identities_verified": bool(all_ok),
        "identities_per_prime": 7,
        "rows": rows,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))

if __name__ == "__main__":
    main()
