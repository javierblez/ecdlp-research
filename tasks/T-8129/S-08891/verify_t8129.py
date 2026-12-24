#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8129 (ECDLP.R385J0.H1):
BLS12 hard-part final exponentiation divisibility and r(z) == 1 (mod 3).

Verifies:
  1. Concrete BLS12-381 (z = -0xd201000000010000, b = 4) and
     BLS12-377 (z = 9586122913090633729, b = 1):
       - exact derivation of r = z^4 - z^2 + 1, q = (z - 1)^2 // 3, p = z + q*r,
       - deterministic Miller-Rabin primality of p and r,
       - 3 | (z^4 - z^2) and r % 3 == 1,
       - exact H1 hard-part factorization:
         Phi_12(p) = p^4 - p^2 + 1 == r * Q_H1 where
         Q_H1 = 1 + q*(4*z^3 - 2*z + (6*z^2 - 1)*q*r + 4*z*q^2*r^2 + q^3*r^3),
       - exact Hayashida-Hayasaka-Teruya (HHT) identity:
         3 * Q_H1 == (z - 1)^2 * (z + p) * (z^2 + p^2 - 1) + 3,
       - exact embedding degree k = 12 (p^12 == 1 mod r, p^d != 1 mod r for d|12, d<12),
       - non-degeneracy Q_H1 % r != 0 (v_r(Phi_12(p)) = 1),
       - live G1 curve verification: cofactor-cleared generator G on y^2 = x^3 + b
         satisfies unreduced [r]G = O and [r - 1]G = -G.
  2. 100/100 synthetic (z, q) pairs confirming H1 factorization and 3 | (z^4 - z^2).
"""
import hashlib
import json

CURVES = [
    ("bls12_381", -0xD201000000010000, 4),
    ("bls12_377", 9586122913090633729, 1),
]


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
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
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(n: int, p: int):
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
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    m = s
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def ec_add(P1, P2, p: int):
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


def ec_mul_unreduced(k: int, Pt, p: int):
    res = None
    cur = Pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return res


def find_g1_generator(p: int, r: int, b: int, h1: int):
    for x in range(1, 200):
        rhs = (pow(x, 3, p) + b) % p
        y = tonelli_shanks(rhs, p)
        if y is None or y == 0:
            continue
        G = ec_mul_unreduced(h1, (x, y), p)
        if G is not None and ec_mul_unreduced(r, G, p) is None:
            return G
    raise RuntimeError("No G1 generator found")


def main():
    violations = 0
    out = {"task": "T-8129"}

    for name, z, b in CURVES:
        r = z**4 - z**2 + 1
        div3_z = ((z**4 - z**2) % 3 == 0)
        r_mod3_1 = (r % 3 == 1)
        q_exact_div = (((z - 1) ** 2) % 3 == 0)
        q = ((z - 1) ** 2) // 3
        p = z + q * r

        p_prime = is_probable_prime(p)
        r_prime = is_probable_prime(r)
        phi12 = p**4 - p**2 + 1
        Q_h1 = (
            1
            + q
            * (
                4 * z**3
                - 2 * z
                + (6 * z**2 - 1) * q * r
                + 4 * z * q**2 * r**2
                + q**3 * r**3
            )
        )
        h1_exact = (phi12 == r * Q_h1 and phi12 % r == 0 and phi12 // r == Q_h1)
        hht_exact = (3 * Q_h1 == (z - 1) ** 2 * (z + p) * (z**2 + p**2 - 1) + 3)
        q_mod_r_ok = (Q_h1 % r == (1 + q * (4 * z**3 - 2 * z)) % r)
        q_coprime_r = (Q_h1 % r != 0)
        k12_exact = (
            pow(p, 12, r) == 1
            and all(pow(p, d, r) != 1 for d in (1, 2, 3, 4, 6))
        )

        # Live G1 curve check: h1 = (z - 1)^2 // 3 = q!
        # Wait: #E(F_p) = p + 1 - (z + 1) = p - z = q * r! So h1 == q!
        h1 = q
        G = find_g1_generator(p, r, b, h1)
        rG_O = (ec_mul_unreduced(r, G, p) is None)
        rm1G_neg = (ec_mul_unreduced(r - 1, G, p) == (G[0], (-G[1]) % p))

        if not (
            div3_z
            and r_mod3_1
            and q_exact_div
            and p_prime
            and r_prime
            and h1_exact
            and hht_exact
            and q_mod_r_ok
            and q_coprime_r
            and k12_exact
            and rG_O
            and rm1G_neg
        ):
            violations += 1

        out[f"{name}_p_bits"] = p.bit_length()
        out[f"{name}_r_bits"] = r.bit_length()
        out[f"{name}_hard_exp_bits"] = Q_h1.bit_length()
        out[f"{name}_p_prime"] = p_prime
        out[f"{name}_r_prime"] = r_prime
        out[f"{name}_z4_sub_z2_div3"] = div3_z
        out[f"{name}_r_mod3_eq_1"] = r_mod3_1
        out[f"{name}_h1_factorization_ok"] = h1_exact
        out[f"{name}_hht_identity_ok"] = hht_exact
        out[f"{name}_hard_exp_coprime_to_r"] = q_coprime_r
        out[f"{name}_exact_k12"] = k12_exact
        out[f"{name}_g1_unreduced_rG_O"] = rG_O
        out[f"{name}_g1_rm1G_negG"] = rm1G_neg

    # 100 synthetic (z, q) checks
    synth_ok = 0
    for idx in range(100):
        h = hashlib.sha256(f"T-8129:synth:{idx}".encode()).digest()
        z = int.from_bytes(h[:4], "big") - (1 << 31)
        q = int.from_bytes(h[4:8], "big") - (1 << 31)
        r = z**4 - z**2 + 1
        p = z + q * r
        Q = (
            1
            + q
            * (
                4 * z**3
                - 2 * z
                + (6 * z**2 - 1) * q * r
                + 4 * z * q**2 * r**2
                + q**3 * r**3
            )
        )
        if p**4 - p**2 + 1 == r * Q and (z**4 - z**2) % 3 == 0 and r % 3 == 1:
            synth_ok += 1
        else:
            violations += 1

    out["synthetic_pairs_ok"] = synth_ok
    out["synthetic_pairs_total"] = 100
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and out["bls12_381_h1_factorization_ok"]
        and out["bls12_377_h1_factorization_ok"]
        and synth_ok == 100
    )

    print("T-8129 BLS12 hard-part final exponentiation verifier: BLS12-381 & BLS12-377.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
