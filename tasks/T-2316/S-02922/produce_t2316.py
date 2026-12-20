#!/usr/bin/env python3
"""Fresh stdlib-only producer for T-2316 (p=211, A=2226k, k=4,5).

Certifies Rabin-irreducible F_{211^2} moduli, explicit primitive A-th roots,
mu_A powers/inverses/closure, close2/close3 enumeration via Montgomery batch
inversion, Hensel lifts mod 211^2 (and mod 211^3 cross-check), U_A orbit
catalogs, Frobenius closure, and split-prime CRT exact integer resultants
R = Res(Phi_A(X), X^a + X^b + 1) = base_R^4 on all over-lift pairs.
"""

from collections import Counter
import hashlib
import json
import math
from pathlib import Path

P = 211
BASE_A = 2226
K_VALUES = (4, 5)
C_AUX = 1365412786431592494097694437757215201
SQRT_BASE_R = (P ** 2) * C_AUX
BASE_R = SQRT_BASE_R ** 2
TARGET_R = BASE_R ** 4

# Base A_0 = 2226 over-lift pairs (relative to canonical base root g^k)
MODULUS_COEFFS = [1, 0, 1]  # x^2 + 1 over F_211


def factorize(n: int) -> dict[int, int]:
    facs: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs[n] = facs.get(n, 0) + 1
    return facs


def euler_phi(n: int) -> int:
    res = n
    for q in factorize(n):
        res = res // q * (q - 1)
    return res


def mult_order(a: int, m: int) -> int:
    if math.gcd(a, m) != 1:
        raise ValueError("gcd(a, m) != 1")
    order = euler_phi(m)
    for q in factorize(order):
        while order % q == 0 and pow(a, order // q, m) == 1:
            order //= q
    return order


# --- General F_p[x] polynomial arithmetic for Rabin irreducibility ---
def poly_trim(a: list[int], p: int) -> list[int]:
    out = [c % p for c in a]
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out, p)


def poly_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out, p)


def poly_mod(a: list[int], mod: list[int], p: int) -> list[int]:
    rem = poly_trim(a, p)
    mod = poly_trim(mod, p)
    deg_m = len(mod) - 1
    inv_lc = pow(mod[-1], p - 2, p)
    while len(rem) - 1 >= deg_m:
        shift = len(rem) - 1 - deg_m
        factor = (rem[-1] * inv_lc) % p
        for i in range(deg_m + 1):
            rem[shift + i] = (rem[shift + i] - factor * mod[i]) % p
        rem = poly_trim(rem, p)
    return rem


def poly_powmod(base: list[int], exp: int, mod: list[int], p: int) -> list[int]:
    res = [1]
    b = poly_mod(base, mod, p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, b, p), mod, p)
        b = poly_mod(poly_mul(b, b, p), mod, p)
        e >>= 1
    return res


def poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    x = poly_trim(a, p)
    y = poly_trim(b, p)
    while y:
        x, y = y, poly_mod(x, y, p)
    if x:
        inv_lc = pow(x[-1], p - 2, p)
        x = [(c * inv_lc) % p for c in x]
    return x


def certify_rabin_irreducible(f: list[int], p: int, d: int) -> bool:
    f = poly_trim(f, p)
    if len(f) - 1 != d or f[-1] != 1:
        return False
    x_poly = [0, 1]
    # Check x^(p^d) == x mod f
    if poly_powmod(x_poly, p ** d, f, p) != x_poly:
        return False
    # For every prime q | d, check gcd(x^(p^(d/q)) - x, f) == 1
    for q in factorize(d):
        xp = poly_powmod(x_poly, p ** (d // q), f, p)
        g = poly_gcd(poly_sub(xp, x_poly, p), f, p)
        if g != [1]:
            return False
    return True


# --- Ring (Z/M Z)[x]/(x^2 + 1) arithmetic ---
def r2_mul(a: tuple[int, int], b: tuple[int, int], mod: int) -> tuple[int, int]:
    return ((a[0] * b[0] - a[1] * b[1]) % mod, (a[0] * b[1] + a[1] * b[0]) % mod)


def r2_add(a: tuple[int, int], b: tuple[int, int], mod: int) -> tuple[int, int]:
    return ((a[0] + b[0]) % mod, (a[1] + b[1]) % mod)


def r2_sub(a: tuple[int, int], b: tuple[int, int], mod: int) -> tuple[int, int]:
    return ((a[0] - b[0]) % mod, (a[1] - b[1]) % mod)


def r2_pow(a: tuple[int, int], exp: int, mod: int) -> tuple[int, int]:
    res = (1, 0)
    b = (a[0] % mod, a[1] % mod)
    e = exp
    while e > 0:
        if e & 1:
            res = r2_mul(res, b, mod)
        b = r2_mul(b, b, mod)
        e >>= 1
    return res


def f2_inv(a: tuple[int, int], p: int) -> tuple[int, int]:
    norm = (a[0] * a[0] + a[1] * a[1]) % p
    if norm == 0:
        raise ZeroDivisionError("zero element in F_{p^2}")
    inv_n = pow(norm, p - 2, p)
    return ((a[0] * inv_n) % p, (-a[1] * inv_n) % p)


def f2_batch_inv(elems: list[tuple[int, int]], p: int) -> list[tuple[int, int]]:
    n = len(elems)
    if n == 0:
        return []
    prefix = [(0, 0)] * n
    acc = (1, 0)
    for i, e in enumerate(elems):
        acc = r2_mul(acc, e, p)
        prefix[i] = acc
    inv_acc = f2_inv(acc, p)
    out = [(0, 0)] * n
    for i in range(n - 1, 0, -1):
        out[i] = r2_mul(inv_acc, prefix[i - 1], p)
        inv_acc = r2_mul(inv_acc, elems[i], p)
    out[0] = inv_acc
    return out


def find_primitive_f2_root(p: int) -> tuple[int, int]:
    order_full = p * p - 1
    facs = list(factorize(order_full).keys())
    for c1 in range(1, p):
        for c0 in range(1, p):
            cand = (c0, c1)
            if all(r2_pow(cand, order_full // q, p) != (1, 0) for q in facs):
                return cand
    raise RuntimeError("No primitive root found in F_{p^2}^*")


def hensel_lift_root(g: tuple[int, int], A: int, p: int, target_power: int) -> tuple[int, int]:
    cur = g
    mod = p
    for _ in range(1, target_power):
        next_mod = mod * p
        gA = r2_pow(cur, A, next_mod)
        diff = r2_sub(gA, (1, 0), next_mod)
        assert diff[0] % mod == 0 and diff[1] % mod == 0
        invA = pow(A, -1, next_mod)
        corr = r2_mul(cur, diff, next_mod)
        corr = ((corr[0] * invA) % next_mod, (corr[1] * invA) % next_mod)
        cur = r2_sub(cur, corr, next_mod)
        assert r2_pow(cur, A, next_mod) == (1, 0)
        mod = next_mod
    return cur


# --- Deterministic Miller-Rabin for n < 3.3e24 ---
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime_det(n: int) -> bool:
    if n < 2:
        return False
    for q in MR_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
        if a >= n:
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


def find_prim_A_root_mod_q(q: int, A: int, fac_A: list[int]) -> int:
    assert (q - 1) % A == 0
    exp = (q - 1) // A
    for base in range(2, q):
        w = pow(base, exp, q)
        if w != 1 and all(pow(w, A // l, q) != 1 for l in fac_A):
            assert pow(w, A, q) == 1
            return w
    raise RuntimeError(f"No primitive {A}-th root mod {q}")


def eval_res_mod_q(q: int, w: int, A: int, U_A: list[int], pairs: list[tuple[int, int]]) -> list[int]:
    pw = [1] * A
    cur = 1
    for i in range(1, A):
        cur = (cur * w) % q
        pw[i] = cur
    out = []
    for a, b in pairs:
        prod = 1
        for u in U_A:
            val = (pw[(u * a) % A] + pw[(u * b) % A] + 1) % q
            prod = (prod * val) % q
        out.append(prod)
    return out


def build_cell(k: int, prim_full: tuple[int, int]) -> dict:
    A = BASE_A * k
    d = mult_order(P, A)
    assert d == 2
    assert certify_rabin_irreducible(MODULUS_COEFFS, P, d)

    phi = euler_phi(A)
    K = phi // 624
    fac_A = sorted(factorize(A).keys())
    order_full = P * P - 1
    assert order_full % A == 0
    g = r2_pow(prim_full, order_full // A, P)
    assert r2_pow(g, A, P) == (1, 0)
    assert all(r2_pow(g, A // l, P) != (1, 0) for l in fac_A)

    # Powers of g (mu_A)
    mu = [(1, 0)] * A
    cur = (1, 0)
    for i in range(1, A):
        cur = r2_mul(cur, g, P)
        mu[i] = cur
    assert r2_mul(mu[-1], g, P) == (1, 0)
    assert len(set(mu)) == A
    pow_to_exp = {val: i for i, val in enumerate(mu)}

    # Batch-inverted inverses & closure check
    inv_mu = f2_batch_inv(mu, P)
    for i in range(A):
        assert inv_mu[i] == mu[(A - i) % A]
        assert r2_mul(mu[i], inv_mu[i], P) == (1, 0)
    neg1 = (P - 1, 0)
    assert pow_to_exp.get(neg1) == A // 2
    c2_pairs = [a for a in range(A) if mu[a] == neg1]
    assert c2_pairs == [A // 2]

    # Enumerate close3 via Montgomery batch inversion of (g^a + 1) for a != A/2
    a_indices = [a for a in range(A) if a != A // 2]
    vals = [r2_add(mu[a], (1, 0), P) for a in a_indices]
    inv_vals = f2_batch_inv(vals, P)
    close3: list[tuple[int, int]] = []
    for a, iv in zip(a_indices, inv_vals):
        neg_iv = ((-iv[0]) % P, (-iv[1]) % P)
        if neg_iv in pow_to_exp:
            b = (A - pow_to_exp[neg_iv]) % A
            assert r2_add(r2_add(mu[a], mu[b], P), (1, 0), P) == (0, 0)
            close3.append((a, b))
    close3.sort()

    univ = [(A // 3, 2 * A // 3), (2 * A // 3, A // 3)]
    assert all(u in close3 for u in univ)
    univ_set = set(univ)
    extra = [pair for pair in close3 if pair not in univ_set]
    extra_set = set(extra)

    # Hensel lifts mod p^2 and mod p^3
    p2 = P * P
    p3 = p2 * P
    g2 = hensel_lift_root(g, A, P, 2)
    g3 = hensel_lift_root(g, A, P, 3)
    assert (g2[0] % P, g2[1] % P) == g
    assert (g3[0] % p2, g3[1] % p2) == g2

    mu2 = [(1, 0)] * A
    mu3 = [(1, 0)] * A
    for i in range(1, A):
        mu2[i] = r2_mul(mu2[i - 1], g2, p2)
        mu3[i] = r2_mul(mu3[i - 1], g3, p3)
    assert r2_mul(mu2[-1], g2, p2) == (1, 0)
    assert r2_mul(mu3[-1], g3, p3) == (1, 0)

    flags: dict[tuple[int, int], int] = {}
    mod_p3_zero: dict[tuple[int, int], int] = {}
    for a, b in extra:
        s2 = r2_add(r2_add(mu2[a], mu2[b], p2), (1, 0), p2)
        assert s2[0] % P == 0 and s2[1] % P == 0
        flags[(a, b)] = 1 if s2 == (0, 0) else 0
        if flags[(a, b)] == 1:
            s3 = r2_add(r2_add(mu3[a], mu3[b], p3), (1, 0), p3)
            mod_p3_zero[(a, b)] = 1 if s3 == (0, 0) else 0
        else:
            mod_p3_zero[(a, b)] = 0

    # U_A orbits of extra
    U_A = [u for u in range(1, A) if math.gcd(u, A) == 1]
    assert len(U_A) == phi

    visited: set[tuple[int, int]] = set()
    orbits = []
    pair_to_oid: dict[tuple[int, int], int] = {}
    pair_dg: dict[tuple[int, int], int] = {}
    ol_orbit_records = []

    for pair in extra:
        if pair in visited:
            continue
        a, b = pair
        orb = {((u * a) % A, (u * b) % A) for u in U_A}
        inter = sorted(orb & extra_set)
        oid = len(orbits)
        size = len(orb)
        assert size == euler_phi(A // math.gcd(a, b, A))
        dg = len(inter) * (phi // size)
        # Direct primitive-root evaluation check
        dg_direct = sum(
            1
            for u in U_A
            if r2_add(r2_add(mu[(u * a) % A], mu[(u * b) % A], P), (1, 0), P) == (0, 0)
        )
        assert dg == dg_direct
        fl_cnt = sum(flags[pr] for pr in inter)
        rep = inter[0]
        orbits.append([oid, rep[0], rep[1], size, len(inter), dg, fl_cnt])
        for pr in inter:
            visited.add(pr)
            pair_to_oid[pr] = oid
            pair_dg[pr] = dg
        if fl_cnt > 0:
            # Find explicit unit u_from_rep for each actual pair and one non-actual translate
            u_map = {}
            for u in U_A:
                tr = ((u * rep[0]) % A, (u * rep[1]) % A)
                if tr in inter and tr not in u_map:
                    u_map[tr] = u
            non_actual = None
            for u in U_A:
                tr = ((u * rep[0]) % A, (u * rep[1]) % A)
                if tr not in extra_set:
                    non_actual = (u, tr[0], tr[1])
                    break
            assert non_actual is not None
            ol_orbit_records.append((oid, rep, inter, u_map, non_actual))

    size_hist = {str(sz): cnt for sz, cnt in sorted(Counter(o[3] for o in orbits).items())}
    inter_hist = {str(it): cnt for it, cnt in sorted(Counter(o[4] for o in orbits).items())}
    union_size = sum(o[3] for o in orbits)

    # Check universal orbit disjointness
    univ_orb = {((u * univ[0][0]) % A, (u * univ[0][1]) % A) for u in U_A}
    assert univ_orb == univ_set
    pos_gcd_total = union_size + len(univ_orb)

    ol_pairs = sorted(pr for _, _, inter, _, _ in ol_orbit_records for pr in inter)
    ol_set = set(ol_pairs)
    frob_extra = all(((P * a) % A, (P * b) % A) in extra_set for a, b in extra)
    frob_ol = all(((P * a) % A, (P * b) % A) in ol_set for a, b in ol_pairs)

    # Split CRT primes q == 1 (mod A) near 2^60 with prod(q) > 2 * 3^phi(A)
    bound = 2 * (3 ** phi)
    crt_primes: list[list[int]] = []
    M = 1
    t_cur = (1 << 60) // A + 1
    while M <= bound:
        q = t_cur * A + 1
        if is_prime_det(q):
            w = find_prim_A_root_mod_q(q, A, fac_A)
            crt_primes.append([q, w])
            M *= q
        t_cur += 1
    # Independent extra verification prime
    while True:
        q = t_cur * A + 1
        t_cur += 1
        if is_prime_det(q):
            extra_crt_prime = [q, find_prim_A_root_mod_q(q, A, fac_A)]
            break

    # CRT reconstruction on ALL actual over-lift pairs + 1 non-actual translate per OL orbit
    non_actual_list = [(oid, rep, na) for oid, rep, _, _, na in ol_orbit_records]
    eval_pairs = list(ol_pairs) + [(na[1], na[2]) for _, _, na in non_actual_list]
    crt_acc = [0] * len(eval_pairs)
    crt_M = 1
    for q, w in crt_primes:
        vals_q = eval_res_mod_q(q, w, A, U_A, eval_pairs)
        inv_M = pow(crt_M % q, q - 2, q)
        for idx, r_q in enumerate(vals_q):
            delta = ((r_q - crt_acc[idx]) * inv_M) % q
            crt_acc[idx] += crt_M * delta
        crt_M *= q

    half_M = crt_M // 2
    exact_Rs = [val - crt_M if val > half_M else val for val in crt_acc]

    # Check independent extra prime
    ex_vals = eval_res_mod_q(extra_crt_prime[0], extra_crt_prime[1], A, U_A, eval_pairs)
    for r_val, ex_v in zip(exact_Rs, ex_vals):
        assert r_val % extra_crt_prime[0] == ex_v

    ol_pair_entries = []
    pair_to_ol_meta = {}
    for oid, rep, inter, u_map, _ in ol_orbit_records:
        for pr in inter:
            pair_to_ol_meta[pr] = (oid, rep, u_map[pr])

    for idx, pr in enumerate(ol_pairs):
        R_val = exact_Rs[idx]
        assert R_val == TARGET_R
        tmp = R_val
        v_p = 0
        while tmp % P == 0:
            tmp //= P
            v_p += 1
        assert v_p == 16 and tmp == C_AUX ** 8
        oid, rep, u_from_rep = pair_to_ol_meta[pr]
        assert pr[0] % k == 0 and pr[1] % k == 0
        dg = pair_dg[pr]
        ol_pair_entries.append({
            "a": pr[0],
            "b": pr[1],
            "orbit_id": oid,
            "rep": [rep[0], rep[1]],
            "u_from_rep": u_from_rep,
            "base_a0": pr[0] // k,
            "base_b0": pr[1] // k,
            "lift_flag": flags[pr],
            "mod_p3_zero": mod_p3_zero[pr],
            "dg": dg,
            "v_211": v_p,
            "e": v_p - dg,
            "R": str(R_val),
        })

    ol_translate_entries = []
    for offset, (oid, rep, (u_tr, ta, tb)) in enumerate(non_actual_list):
        R_val = exact_Rs[len(ol_pairs) + offset]
        assert R_val == TARGET_R
        ol_translate_entries.append({
            "orbit_id": oid,
            "rep": [rep[0], rep[1]],
            "u_from_rep": u_tr,
            "a": ta,
            "b": tb,
            "R": str(R_val),
        })

    extra_rows = [[a, b, flags[(a, b)], pair_dg[(a, b)], pair_to_oid[(a, b)]] for a, b in extra]

    return {
        "k": k,
        "A": A,
        "d": d,
        "phi": phi,
        "K": K,
        "modulus_coeffs": MODULUS_COEFFS,
        "g": [g[0], g[1]],
        "g2": [g2[0], g2[1]],
        "g3": [g3[0], g3[1]],
        "c2": len(c2_pairs),
        "c3": len(close3),
        "univ": [[u[0], u[1]] for u in univ],
        "extra_count": len(extra),
        "orbit_count": len(orbits),
        "union_size": union_size,
        "pos_gcd_total": pos_gcd_total,
        "size_hist": size_hist,
        "inter_hist": inter_hist,
        "frob_extra": frob_extra,
        "frob_ol": frob_ol,
        "crt_primes": crt_primes,
        "crt_modulus_bits": crt_M.bit_length(),
        "extra_crt_prime": extra_crt_prime,
        "overlift_pairs": ol_pair_entries,
        "overlift_non_actual_translates": ol_translate_entries,
        "orbit_cols": ["orbit_id", "rep_a", "rep_b", "size", "inter", "dg", "flagged_cnt"],
        "orbits": orbits,
        "extra_cols": ["a", "b", "lift_flag", "dg", "orbit_id"],
        "extra_rows": extra_rows,
    }


def main() -> None:
    assert certify_rabin_irreducible(MODULUS_COEFFS, P, 2)
    prim_full = find_primitive_f2_root(P)
    cells = [build_cell(k, prim_full) for k in K_VALUES]

    payload = {
        "task": "T-2316",
        "p": P,
        "base_A": BASE_A,
        "C_aux": str(C_AUX),
        "sqrt_base_R": str(SQRT_BASE_R),
        "base_R": str(BASE_R),
        "target_R": str(TARGET_R),
        "cells": cells,
    }

    out_path = Path(__file__).resolve().parent / "rows_t2316.json"
    text = json.dumps(payload, separators=(",", ":")) + "\n"
    assert "\r" not in text
    out_path.write_bytes(text.encode("utf-8"))
    sha = hashlib.sha256(out_path.read_bytes()).hexdigest()
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes, sha256={sha})")


if __name__ == "__main__":
    main()
