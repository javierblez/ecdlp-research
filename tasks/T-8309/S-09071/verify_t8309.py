#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8309 (ECDLP.R399J0.H1):
k = 9 j = 0 (BLS9) integrality 3 * r_9(u) = x^6 + x^3 + 1 and Cornacchia CM norm.

Searches positive seeds u >= 1 in ascending order for the first 5 concrete
BLS9 prime pairs (p_9(u), r_9(u)) where:
  x = 3*u + 1
  r_9(u) = (x^6 + x^3 + 1) // 3 = 243*u^6 + 486*u^5 + 405*u^4 + 189*u^3 + 54*u^2 + 9*u + 1
  t_9(u) = x + 1
  y_9(u) = u * (2 * x^3 + 1)
  p_9(u) = 9 * u^2 * r_9(u) + x

For each of the 5 concrete BLS9 prime pairs, verifies:
  1. Exact H1 identities: 3 * r_9(u) == x^6 + x^3 + 1 and
     4 * p_9(u) - t_9(u)^2 == 3 * y_9(u)^2;
  2. 20-base Miller-Rabin primality of both p_9(u) and r_9(u), p_9(u) == 1 mod 3,
     and gcd(r_9(u), 9*u^2) == 1;
  3. Exact embedding degree k = 9: p_9^9 == 1 mod r_9, Phi_9(p_9) == 0 mod r_9,
     and p_9^3 != 1 mod r_9;
  4. Concrete j = 0 elliptic curve E_b: y^2 = x^3 + b over F_{p_9} with exact
     subgroup order r_9(u) and cofactor h_1 = 9*u^2, certifying a nontrivial
     prime-order generator G with genuinely unreduced [r_9]G = O and [r_9 - 1]G = -G.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json
import math

TARGET_PAIRS = 5


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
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
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def bls9_params(u: int):
    x = 3 * u + 1
    r = 243 * u**6 + 486 * u**5 + 405 * u**4 + 189 * u**3 + 54 * u**2 + 9 * u + 1
    t = x + 1
    y = u * (2 * x**3 + 1)
    p = 9 * u * u * r + x
    return x, r, t, y, p


def tonelli_shanks(n: int, p: int):
    """Square root of n mod prime p (returns None if non-residue)."""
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
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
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


def ec_mul_unreduced(k: int, pt, p: int):
    """Unreduced binary double-and-add (NO k %= r)."""
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return acc


def find_bls9_curve_generator(p: int, r: int, h1: int):
    """Find smallest b >= 1 such that E_b: y^2 = x^3 + b over F_p has order h1 * r,
    and return (b, G) where G = [h1]P is a nontrivial generator of order r."""
    order = h1 * r
    for b in range(1, 100):
        for x in range(1, 50):
            rhs = (x * x * x + b) % p
            y = tonelli_shanks(rhs, p)
            if y is None or y == 0:
                continue
            pt = (x, y)
            if ec_mul_unreduced(order, pt, p) is None:
                G = ec_mul_unreduced(h1, pt, p)
                if G is not None:
                    return b, G
            else:
                break
    return None, None


def main():
    violations = 0
    found = []
    u = 1
    while len(found) < TARGET_PAIRS:
        x, r, t, y, p = bls9_params(u)
        if is_probable_prime(r) and is_probable_prime(p):
            found.append((u, x, r, t, y, p))
        u += 1

    h1_integrality_ok = 0
    cornacchia_ok = 0
    emb9_ok = 0
    curve_gen_ok = 0

    out = {
        "task_id": "T-8309",
        "theorem": "ECDLP.R399J0.H1",
        "target_prime_pairs": TARGET_PAIRS,
        "found_prime_pairs": len(found),
    }

    for idx, (u_val, x, r, t, y, p) in enumerate(found):
        h1 = 9 * u_val * u_val
        id_r = (3 * r == x**6 + x**3 + 1)
        id_cm = (4 * p - t * t == 3 * y * y)
        p_mod3 = (p % 3 == 1)
        coprime = (math.gcd(r, h1) == 1)
        ord_eq = (p + 1 - t == h1 * r)
        if id_r and p_mod3 and coprime and ord_eq:
            h1_integrality_ok += 1
        else:
            violations += 1
        if id_cm:
            cornacchia_ok += 1
        else:
            violations += 1

        phi9_div = ((pow(p, 6, r) + pow(p, 3, r) + 1) % r == 0)
        p9_eq_1 = (pow(p, 9, r) == 1)
        p3_ne_1 = (pow(p, 3, r) != 1)
        p1_ne_1 = (p % r != 1)
        if phi9_div and p9_eq_1 and p3_ne_1 and p1_ne_1:
            emb9_ok += 1
        else:
            violations += 1

        b, G = find_bls9_curve_generator(p, r, h1)
        gen_ok = False
        if b is not None and G is not None:
            on_c = ((G[1] * G[1] - (G[0] ** 3 + b)) % p == 0)
            rG_O = (ec_mul_unreduced(r, G, p) is None)
            rm1G_negG = (ec_mul_unreduced(r - 1, G, p) == (G[0], (-G[1]) % p))
            gen_ok = on_c and rG_O and rm1G_negG
        if gen_ok:
            curve_gen_ok += 1
        else:
            violations += 1

        pfx = f"pair{idx}_"
        out[pfx + "u"] = u_val
        out[pfx + "p_bits"] = p.bit_length()
        out[pfx + "r_bits"] = r.bit_length()
        out[pfx + "p_str"] = str(p)
        out[pfx + "r_str"] = str(r)
        out[pfx + "curve_b"] = b if b is not None else -1
        out[pfx + "cornacchia_ok"] = id_cm
        out[pfx + "emb_deg_9_ok"] = phi9_div and p9_eq_1 and p3_ne_1
        out[pfx + "unreduced_rG_O_ok"] = gen_ok

    out["h1_integrality_ok"] = h1_integrality_ok
    out["cornacchia_ok"] = cornacchia_ok
    out["emb_deg_9_ok"] = emb9_ok
    out["curve_generator_ok"] = curve_gen_ok
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and len(found) == TARGET_PAIRS
        and h1_integrality_ok == TARGET_PAIRS
        and cornacchia_ok == TARGET_PAIRS
        and emb9_ok == TARGET_PAIRS
        and curve_gen_ok == TARGET_PAIRS
    )
    seeds_str = ",".join(str(row[0]) for row in found)
    print(
        f"T-8309 BLS9 verifier: found {len(found)}/{TARGET_PAIRS} prime pairs "
        f"(u={seeds_str}), Cornacchia={cornacchia_ok}/{TARGET_PAIRS}, "
        f"emb9={emb9_ok}/{TARGET_PAIRS}, curves={curve_gen_ok}/{TARGET_PAIRS}, violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
