#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7550 (Miller-loop Tate pairing MOV solver, k=2).

Supersingular curve E: y^2 = x^3 + x over the inline 24-bit prime
    p = 8388923 (p = 3 mod 4),  #E(F_p) = p+1 = 12 * r,
    r = 699077 (20-bit prime), generator G = (369568, 3440690) of order r.

Implements F_{p^2} = F_p[i]/(i^2+1) arithmetic, Miller loop for the reduced
Tate pairing e_r(P,Q) = f_{r,P}(Q)^{(p^2-1)/r}, distortion point
T = phi(G) = (-G.x, i*G.y) of order r, verifies non-degeneracy and 20
bilinearity checks, then solves 25 deterministic ECDLP instances Q=[k]G by
solving e_r(Q,T) = e_r(G,T)^k in mu_r via BSGS in F_{p^2}^*, verifying
[k]G = Q for all 25.

Emits one structured ECDLP_RESULT_JSON line.
"""
from __future__ import annotations

import hashlib
import json
import math
import time

P = 8388923
R = 699077
COFACTOR = 12
G = (369568, 3440690)
TRIALS = 25
BILINEAR_CHECKS = 20


def is_prime64(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod_p3(a: int, p: int = P):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    y = pow(a, (p + 1) // 4, p)
    assert y * y % p == a
    return y


# ----------------------- E(F_p) affine arithmetic -----------------------
def ec_add_fp(Pt, Qt, p: int = P):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def ec_mul_fp(k: int, Pt, p: int = P):
    Rr = None
    Q = Pt
    while k:
        if k & 1:
            Rr = ec_add_fp(Rr, Q, p)
        Q = ec_add_fp(Q, Q, p)
        k >>= 1
    return Rr


# ----------------------- F_{p^2} = F_p[i]/(i^2+1) -----------------------
F2_ZERO = (0, 0)
F2_ONE = (1, 0)


def f2_add(u, v, p: int = P):
    return (u[0] + v[0]) % p, (u[1] + v[1]) % p


def f2_sub(u, v, p: int = P):
    return (u[0] - v[0]) % p, (u[1] - v[1]) % p


def f2_neg(u, p: int = P):
    return (-u[0]) % p, (-u[1]) % p


def f2_mul(u, v, p: int = P):
    a, b = u
    c, d = v
    return (a * c - b * d) % p, (a * d + b * c) % p


def f2_sq(u, p: int = P):
    return f2_mul(u, u, p)


def f2_inv(u, p: int = P):
    a, b = u
    n = (a * a + b * b) % p
    assert n != 0
    ni = pow(n, -1, p)
    return a * ni % p, (-b * ni) % p


def f2_pow(u, e: int, p: int = P):
    Rr = F2_ONE
    B = u
    while e:
        if e & 1:
            Rr = f2_mul(Rr, B, p)
        B = f2_sq(B, p)
        e >>= 1
    return Rr


def ec_add_fp2(Pt, Qt, p: int = P):
    """Affine group law on E: y^2 = x^3 + x over F_{p^2}."""
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if f2_add(y1, y2, p) == F2_ZERO:
            return None
        num = f2_add(f2_mul((3, 0), f2_sq(x1, p), p), F2_ONE, p)
        den = f2_mul((2, 0), y1, p)
        lam = f2_mul(num, f2_inv(den, p), p)
    else:
        lam = f2_mul(f2_sub(y2, y1, p), f2_inv(f2_sub(x2, x1, p), p), p)
    x3 = f2_sub(f2_sub(f2_sq(lam, p), x1, p), x2, p)
    y3 = f2_sub(f2_mul(lam, f2_sub(x1, x3, p), p), y1, p)
    return x3, y3


def ec_mul_fp2(k: int, Pt, p: int = P):
    Rr = None
    Q = Pt
    while k:
        if k & 1:
            Rr = ec_add_fp2(Rr, Q, p)
        Q = ec_add_fp2(Q, Q, p)
        k >>= 1
    return Rr


# --------------------------- Miller / Tate pairing ---------------------------
def line_eval_fp(R1, R2, Q):
    """Evaluate line through R1,R2 (R_i in E(F_p)) at Q in E(F_{p^2}).

    Denominators (vertical lines) lie in F_p^* and are killed by the final
    exponentiation (p^2-1)/r, so only line numerators are accumulated.
    """
    x1, y1 = R1
    x2, y2 = R2
    xQ, yQ = Q
    if x1 == x2:
        if (y1 + y2) % P == 0:
            # vertical line: its evaluation lies in F_p and vanishes under
            # the final exponentiation; ignore safely.
            return F2_ONE
        lam = (3 * x1 * x1 + 1) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    # l(x,y) = y - y1 - lam*(x - x1)
    term_x = f2_sub(xQ, (x1, 0), P)
    term_y = f2_sub(yQ, (y1, 0), P)
    return f2_sub(term_y, f2_mul((lam, 0), term_x, P), P)


def tate_pairing(Pt, Qt, r: int = R, p: int = P):
    """Reduced Tate pairing e_r(Pt, Qt) in mu_r subset F_{p^2}^*."""
    bits = bin(r)[2:]
    Rcur = Pt
    f = F2_ONE
    for bit in bits[1:]:
        # double Rcur
        l = line_eval_fp(Rcur, Rcur, Qt)
        f = f2_mul(f2_sq(f, p), l, p)
        Rcur = ec_add_fp(Rcur, Rcur, p)
        if bit == "1":
            l = line_eval_fp(Rcur, Pt, Qt)
            f = f2_mul(f, l, p)
            Rcur = ec_add_fp(Rcur, Pt, p)
    assert Rcur is None  # r * Pt = O
    exp = (p * p - 1) // r
    return f2_pow(f, exp, p)


def main() -> None:
    t0 = time.time()
    assert P == 8388923 and P.bit_length() == 24 and P % 4 == 3
    assert is_prime64(P)
    assert R == 699077 and R.bit_length() == 20 and is_prime64(R)
    assert P + 1 == COFACTOR * R
    assert (G[1] * G[1] - (G[0] ** 3 + G[0])) % P == 0
    assert ec_mul_fp(R, G) is None  # G exact order r

    # Distortion point T = phi(G) = (-x_G, i*y_G) in E(F_{p^2})[r].
    T = (((-G[0]) % P, 0), (0, G[1] % P))
    assert ec_mul_fp2(R, T) is None
    assert T is not None

    eGT = tate_pairing(G, T)
    assert eGT != F2_ONE
    assert f2_pow(eGT, R) == F2_ONE

    # 20 deterministic bilinearity checks: e_r([a]G,[b]T)=e_r(G,T)^{ab}.
    seed = hashlib.sha256(b"ECDLP-R334-T7550").digest()
    bilinear_ok = 0
    for i in range(BILINEAR_CHECKS):
        h1 = hashlib.sha256(seed + b"-a" + i.to_bytes(4, "big")).digest()
        h2 = hashlib.sha256(seed + b"-b" + i.to_bytes(4, "big")).digest()
        a = int.from_bytes(h1, "big") % (R - 1) + 1
        b = int.from_bytes(h2, "big") % (R - 1) + 1
        lhs = tate_pairing(ec_mul_fp(a, G), ec_mul_fp2(b, T))
        rhs = f2_pow(eGT, (a * b) % R)
        assert lhs == rhs
        bilinear_ok += 1
    assert bilinear_ok == BILINEAR_CHECKS

    # BSGS in mu_r subset F_{p^2}^* for discrete logs to base eGT.
    m = math.isqrt(R) + 1
    baby = {}
    cur = F2_ONE
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = f2_mul(cur, eGT)
    factor = f2_pow(f2_inv(eGT), m)  # eGT^{-m}

    def dlog_mu(target):
        gamma = target
        for i in range(m + 1):
            j = baby.get(gamma)
            if j is not None:
                k = (i * m + j) % R
                if f2_pow(eGT, k) == target:
                    return k
            gamma = f2_mul(gamma, factor)
        raise RuntimeError("FFDLP not found")

    recovered = 0
    for trial in range(TRIALS):
        h = hashlib.sha256(seed + b"-k" + trial.to_bytes(4, "big")).digest()
        k_true = int.from_bytes(h, "big") % (R - 1) + 1
        Q = ec_mul_fp(k_true, G)
        assert Q is not None
        eQT = tate_pairing(Q, T)
        assert eQT == f2_pow(eGT, k_true)
        k_rec = dlog_mu(eQT)
        assert k_rec == k_true
        assert ec_mul_fp(k_rec, G) == Q
        recovered += 1
    assert recovered == TRIALS
    assert time.time() - t0 < 45.0

    result = {
        "ok": True,
        "p": P,
        "p_bits": P.bit_length(),
        "p_mod_4": P % 4,
        "r": R,
        "r_bits": R.bit_length(),
        "cofactor": COFACTOR,
        "p_plus_1_equals_c_r": True,
        "curve": "y^2 = x^3 + x",
        "curve_order_p_plus_1": P + 1,
        "G": list(G),
        "distortion_T_fp2": [list(T[0]), list(T[1])],
        "nondegenerate_eGT_neq_1": True,
        "eGT_pow_r_eq_1": True,
        "bilinearity_checks": bilinear_ok,
        "all_20_bilinear": True,
        "ecdlp_instances": TRIALS,
        "recovered_from_mu_r": recovered,
        "all_25_recovered_and_kG_eq_Q": True,
        "ffdlp_group": "mu_r subset F_{p^2}^*",
        "final_exponent": (P * P - 1) // R,
        "final_exponent_equals_p_minus_1_times_cofactor": (
            (P * P - 1) // R == (P - 1) * COFACTOR
        ),
        "no_general_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
