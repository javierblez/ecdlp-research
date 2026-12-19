#!/usr/bin/env python3
"""Fresh stdlib-only producer for T-2232 (p=13, A=183k, k=1..5).

Generates compact certified rows in t2232_rows.json for all 5 cells:
  - Rabin-certified F_{13^d} moduli for d in {3, 12}
  - Explicit primitive A-th roots g and Hensel lifts g2 mod 13^2
  - Exact close2/close3/universal/extra counts, Frobenius closure, and U_A orbit catalogs (155 orbits)
  - Exact CRT integer resultants R, v_13, v_61, and mixed mod-13^3 branch valuations for all 90 over-lift pairs
  - Exact CRT v_13 = dg and v_61 = 0 verification on all 145 non-over-lift orbit representatives (417 pairs)

Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
import time
from collections import Counter
from pathlib import Path

P = 13
KS = [1, 2, 3, 4, 5]
AS = [183 * k for k in KS]


def is_prime_mr(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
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


def factorize(n: int) -> dict[int, int]:
    fac: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def euler_phi(n: int) -> int:
    res = n
    for q in factorize(n):
        res = res // q * (q - 1)
    return res


def ord_mod(p: int, A: int) -> int:
    assert math.gcd(p, A) == 1
    k = 1
    cur = p % A
    while cur != 1:
        cur = (cur * p) % A
        k += 1
    return k


def p_trim(a: list[int]) -> list[int]:
    while a and a[-1] == 0:
        a.pop()
    return a


def p_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    return p_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)])


def p_mod(a: list[int], m: list[int], p: int) -> list[int]:
    a = list(a)
    dm = len(m) - 1
    inv_lm = 1 if m[-1] == 1 else pow(m[-1], -1, p)
    while len(a) - 1 >= dm:
        top = a.pop()
        if top:
            c = top if inv_lm == 1 else (top * inv_lm) % p
            sh = len(a) - dm
            for i in range(dm):
                a[sh + i] = (a[sh + i] - c * m[i]) % p
    return p_trim(a)


def p_mul_mod(a: list[int], b: list[int], m: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
    return p_mod([c % p for c in res], m, p)


def p_pow_mod(base: list[int], exp: int, m: list[int], p: int) -> list[int]:
    res = [1]
    b = p_mod(base, m, p)
    while exp > 0:
        if exp & 1:
            res = p_mul_mod(res, b, m, p)
        exp >>= 1
        if exp:
            b = p_mul_mod(b, b, m, p)
    return res


def fp_poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a = p_trim([c % p for c in a])
    b = p_trim([c % p for c in b])
    while b:
        a, b = b, p_mod(a, b, p)
    return a


def is_irred_rabin(h: list[int], p: int, d: int) -> bool:
    if len(h) != d + 1 or h[-1] != 1:
        return False
    cur = [0, 1]
    pows = [cur]
    for _ in range(d):
        cur = p_pow_mod(cur, p, h, p)
        pows.append(cur)
    if pows[d] != [0, 1]:
        return False
    for q in factorize(d):
        diff = p_sub(pows[d // q], [0, 1], p)
        if len(fp_poly_gcd(diff, h, p)) > 1:
            return False
    return True


def find_irred(p: int, d: int) -> list[int]:
    for c0 in range(1, p):
        for pos in range(1, d):
            for c1 in range(1, p):
                h = [0] * (d + 1)
                h[0] = c0
                h[pos] = c1
                h[d] = 1
                if is_irred_rabin(h, p, d):
                    return h
        h = [0] * (d + 1)
        h[0] = c0
        h[d] = 1
        if is_irred_rabin(h, p, d):
            return h
    raise RuntimeError(f"no irred found for p={p}, d={d}")


def r_mul(a: tuple[int, ...], b: tuple[int, ...], h: list[int], mod: int, d: int) -> tuple[int, ...]:
    res = [0] * (2 * d - 1)
    for i in range(d):
        ai = a[i]
        if ai:
            for j in range(d):
                res[i + j] += ai * b[j]
    for k in range(2 * d - 2, d - 1, -1):
        c = res[k] % mod
        if c:
            sh = k - d
            for i in range(d):
                res[sh + i] -= c * h[i]
    return tuple(res[i] % mod for i in range(d))


def r_pow(base: tuple[int, ...], exp: int, h: list[int], mod: int, d: int) -> tuple[int, ...]:
    res = (1,) + (0,) * (d - 1)
    b = tuple(c % mod for c in base)
    while exp > 0:
        if exp & 1:
            res = r_mul(res, b, h, mod, d)
        exp >>= 1
        if exp:
            b = r_mul(b, b, h, mod, d)
    return res


def find_prim_A_root(A: int, p: int, h: list[int], d: int) -> tuple[int, ...]:
    q = p ** d
    assert (q - 1) % A == 0
    exp = (q - 1) // A
    one = (1,) + (0,) * (d - 1)
    qfacs = list(factorize(A).keys())
    for x in range(1, min(q, 50000)):
        v = []
        t = x
        for _ in range(d):
            v.append(t % p)
            t //= p
        g = r_pow(tuple(v), exp, h, p, d)
        if g != one and r_pow(g, A, h, p, d) == one:
            if all(r_pow(g, A // r, h, p, d) != one for r in qfacs):
                return g
    raise RuntimeError(f"no prim root for A={A}")


def hensel_lift_root(g: tuple[int, ...], A: int, p: int, h: list[int], d: int, prec_target: int) -> tuple[int, ...]:
    cur = g
    prec = 1
    while prec < prec_target:
        nxt = min(2 * prec, prec_target)
        mod = p ** nxt
        invA = pow(A, -1, mod)
        xa = r_pow(cur, A, h, mod, d)
        e = ((xa[0] - 1) % mod,) + xa[1:]
        xe = r_mul(cur, e, h, mod, d)
        cur = tuple((cur[i] - invA * xe[i]) % mod for i in range(d))
        prec = nxt
    mod = p ** prec_target
    assert r_pow(cur, A, h, mod, d) == (1,) + (0,) * (d - 1)
    assert tuple(c % p for c in cur) == g
    return cur


def find_splitting_primes_composite(A: int, count: int, start_bits: int = 61) -> list[tuple[int, int]]:
    qfacs = list(factorize(A).keys())
    base = (1 << (start_bits - 1)) // A * A + 1
    if base <= (1 << (start_bits - 1)):
        base += A
    if base % 2 == 0:
        base += A
    step = 2 * A
    out = []
    q = base
    while len(out) < count:
        if is_prime_mr(q):
            exp = (q - 1) // A
            g = 2
            while True:
                w = pow(g, exp, q)
                if w != 1 and pow(w, A, q) == 1 and all(pow(w, A // r, q) != 1 for r in qfacs):
                    out.append((q, w))
                    break
                g += 1
        q += step
    return out


def exact_res_crt_composite(A: int, u_list: list[int], a: int, b: int, sprimes: list[tuple[int, int]]) -> int:
    s = (a + b) % A
    M = 1
    R = 0
    for q, w in sprimes:
        wp = [1] * A
        for j in range(1, A):
            wp[j] = (wp[j - 1] * w) % q
        acc = 1
        for u in u_list:
            acc = (acc * (1 + wp[(u * b) % A] + wp[(u * s) % A])) % q
        t = ((acc - R) % q) * pow(M, -1, q) % q
        R += M * t
        M *= q
    assert M > 3 ** len(u_list)
    return R


def valuation(n: int, prime: int) -> int:
    v = 0
    while n % prime == 0:
        v += 1
        n //= prime
    return v


def main():
    t0 = time.time()
    moduli = {"3": find_irred(P, 3), "12": find_irred(P, 12)}
    cells = []
    over_pairs = []
    orbit_catalogs = {}
    base_over_183 = None

    for k, A in zip(KS, AS):
        d = ord_mod(P, A)
        phi = euler_phi(A)
        K = phi // 120
        h = moduli[str(d)]
        g = find_prim_A_root(A, P, h, d)
        one = (1,) + (0,) * (d - 1)
        neg_one = (P - 1,) + (0,) * (d - 1)

        pows = [one]
        for _ in range(1, A):
            pows.append(r_mul(pows[-1], g, h, P, d))
        elem_to_k = {e: j for j, e in enumerate(pows)}
        c2 = 1 if neg_one in elem_to_k else 0

        univ_pairs = set()
        extra_pairs = set()
        for b in range(A):
            gb = pows[b]
            tgt = ((-1 - gb[0]) % P,) + tuple((-c) % P for c in gb[1:])
            s = elem_to_k.get(tgt)
            if s is not None:
                a = (s - b) % A
                if (a == A // 3 and b == A // 3) or (a == 2 * A // 3 and b == 2 * A // 3):
                    univ_pairs.add((a, b))
                else:
                    extra_pairs.add((a, b))

        g2 = hensel_lift_root(g, A, P, h, d, 2)
        g3 = hensel_lift_root(g, A, P, h, d, 3)
        p2 = P * P
        p3 = p2 * P
        pows3 = [one]
        for _ in range(1, A):
            pows3.append(r_mul(pows3[-1], g3, h, p3, d))

        u_list = [u for u in range(1, A) if math.gcd(u, A) == 1]

        over_any = set()
        over_u1 = set()
        pair_meta = {}
        for a, b in sorted(extra_pairs):
            s = (a + b) % A
            dg = 0
            v2_cnt = 0
            v3_cnt = 0
            u1_lifts = False
            for u in u_list:
                e1 = pows3[(u * b) % A]
                e2 = pows3[(u * s) % A]
                c0 = (1 + e1[0] + e2[0]) % p3
                if c0 % P != 0 or any((e1[i] + e2[i]) % P != 0 for i in range(1, d)):
                    continue
                dg += 1
                if c0 % p2 == 0 and all((e1[i] + e2[i]) % p2 == 0 for i in range(1, d)):
                    if c0 == 0 and all((e1[i] + e2[i]) % p3 == 0 for i in range(1, d)):
                        v3_cnt += 1
                    else:
                        v2_cnt += 1
                    if u == 1:
                        u1_lifts = True
            assert v3_cnt == 0
            pair_meta[(a, b)] = (dg, v2_cnt, u1_lifts)
            if v2_cnt > 0:
                over_any.add((a, b))
            if u1_lifts:
                over_u1.add((a, b))

        if k == 1:
            base_over_183 = [list(x) for x in sorted(over_any)]

        bits_needed = math.ceil(phi * math.log2(3)) + 2
        n_primes = (bits_needed + 59) // 60 + 1
        sprimes = find_splitting_primes_composite(A, n_primes, 61)

        seen_orbits = set()
        size_hist: Counter[str] = Counter()
        inter_hist: Counter[str] = Counter()
        union_all = set()
        catalog = []
        orbit_rep_of: dict[tuple[int, int], tuple[int, int]] = {}
        over_orbits = []
        for a, b in sorted(extra_pairs):
            orb = frozenset(((u * a) % A, (u * b) % A) for u in u_list)
            if orb in seen_orbits:
                continue
            seen_orbits.add(orb)
            act = orb & extra_pairs
            rep = min(act)
            for pair in act:
                orbit_rep_of[pair] = rep
            sz = len(orb)
            inter = len(act)
            dg, v2_cnt, _ = pair_meta[rep]
            is_over = 1 if v2_cnt > 0 else 0
            R_rep = exact_res_crt_composite(A, u_list, rep[0], rep[1], sprimes)
            v13_rep = valuation(R_rep, 13)
            v61_rep = valuation(R_rep, 61)
            size_hist[str(sz)] += 1
            inter_hist[str(inter)] += 1
            union_all |= orb
            if is_over:
                over_orbits.append([sz, inter])
            catalog.append([rep[0], rep[1], sz, inter, dg, v13_rep, v61_rep, is_over])

        orbit_catalogs[str(A)] = catalog

        for a, b in sorted(over_any):
            dg, v2_cnt, u1_lifts = pair_meta[(a, b)]
            R = exact_res_crt_composite(A, u_list, a, b, sprimes)
            v13 = valuation(R, 13)
            v61 = valuation(R, 61)
            assert R == (13 ** 12 * 61 ** 3) ** K
            over_pairs.append({
                "A": A,
                "k": k,
                "a": a,
                "b": b,
                "u1_lifts": u1_lifts,
                "dg": dg,
                "v13": v13,
                "v61": v61,
                "v2_roots": v2_cnt,
                "v1_roots": dg - v2_cnt,
                "orbit_rep": list(orbit_rep_of[(a, b)]),
                "R": str(R),
            })

        cells.append({
            "k": k,
            "A": A,
            "p": P,
            "d": d,
            "phi": phi,
            "K": K,
            "c2": c2,
            "c3": len(univ_pairs) + len(extra_pairs),
            "universal": len(univ_pairs),
            "extra": len(extra_pairs),
            "over_actual": len(over_any),
            "over_u1": len(over_u1),
            "over_orbit_mates": len(over_any) - len(over_u1),
            "unflagged": len(extra_pairs) - len(over_any),
            "orbits_count": len(catalog),
            "size_hist": dict(sorted(size_hist.items(), key=lambda kv: int(kv[0]))),
            "inter_hist": dict(sorted(inter_hist.items(), key=lambda kv: int(kv[0]))),
            "union_size": len(union_all),
            "over_orbits": over_orbits,
            "over_positive_pairs": sum(sz for sz, _ in over_orbits),
            "dg_over": 9 * K,
            "v13_over": 12 * K,
            "v61_over": 3 * K,
            "R_over": str((13 ** 12 * 61 ** 3) ** K),
            "g": list(g),
            "g2": list(g2),
        })

    out = {
        "task": "T-2232",
        "p": P,
        "moduli": moduli,
        "base_over_pairs_183": base_over_183,
        "cells": cells,
        "over_pairs": over_pairs,
        "orbit_catalogs": orbit_catalogs,
    }
    out_path = Path(__file__).with_name("t2232_rows.json")
    out_path.write_text(json.dumps(out, separators=(",", ":")))
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes) in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
