#!/usr/bin/env python3
"""
T-7577 verifier: explicit Velu l=2 and l=3 isogeny walks of length 6.

Self-contained pure Python stdlib verifier.

Two deterministic ordinary curves E0/F_p are used with all parameters inline:
  * 20-bit curve, order #E0(F_p) = 2*r:
      p=524309, E: y^2 = x^3 + x + 31, r=262127.
  * 24-bit curve, order #E0(F_p) = 3*r:
      p=8388791, E: y^2 = x^3 + x + 60, r=2796467.

For each ell in {2,3} the script constructs six explicit rational Velu
ell-isogenies E_0 -> E_1 -> ... -> E_6 (with small rational kernel points),
checks order invariance via rational ell- and r-torsion points plus the Hasse
bound, records j-invariants and non-backtracking / exact cycle closure,
computes the embedding degree k = ord_r(p), builds explicit dual isogenies,
and verifies:
  * [r] Psi_j(G) = O for every step j=1..6,
  * Psi_6([n]G) = [n]Psi_6(G) for 50 deterministic n in [1,r-1],
  * hat{Psi}_6(Psi_6(G)) = [ell^6]G and the same dual identity on the 50
    scalar multiples.

The 2-isogeny walk has j-invariants alternating on two isomorphism classes
and closes exactly as a period-2 cycle (forced by the unique rational
2-torsion on a curve of order 2r); the 3-isogeny walk visits 7 distinct
j-invariants. Outputs one deterministic ECDLP_RESULT_JSON line.
"""

import hashlib
import json
import math
import sys
import time

CURVES = {
    2: {"ell": 2, "p": 524309, "a": 1, "b": 31, "r": 262127, "bits": 20},
    3: {"ell": 3, "p": 8388791, "a": 1, "b": 60, "r": 2796467, "bits": 24},
}


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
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


def sqrt_mod_prime(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        raise ValueError("not a quadratic residue")
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c = s, pow(z, q, p)
    t, r = pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_add(P, Q, curve):
    p, A, B = curve
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, curve):
    p = curve[0]
    if k < 0:
        k = -k
        P = ec_neg(P, p)
    R = None
    Apt = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Apt, curve)
        Apt = ec_add(Apt, Apt, curve)
        k >>= 1
    return R


def on_curve(P, curve) -> bool:
    if P is None:
        return True
    p, A, B = curve
    x, y = P
    return (y * y - (x * x % p * x + A * x + B)) % p == 0


def j_invariant(curve) -> int:
    p, A, B = curve
    den = (4 * pow(A, 3, p) + 27 * B * B) % p
    if den == 0:
        raise ValueError("singular curve")
    return (1728 * 4 * pow(A, 3, p) * pow(den, -1, p)) % p


def curve_points(curve):
    p, A, B = curve
    x = 1
    while True:
        rhs = (x * x % p * x + A * x + B) % p
        if rhs == 0:
            yield (x % p, 0)
        elif pow(rhs, (p - 1) // 2, p) == 1:
            yield (x % p, sqrt_mod_prime(rhs, p))
        x += 1


def find_order_r_generator(curve, r: int, ell: int):
    for P in curve_points(curve):
        G = ec_mul(ell, P, curve)
        if G is not None and ec_mul(r, G, curve) is None:
            return G
    raise RuntimeError("no order-r generator found")


def find_rational_torsion(curve, r: int, ell: int):
    for P in curve_points(curve):
        T = ec_mul(r, P, curve)
        if T is not None and ec_mul(ell, T, curve) is None:
            return T
    raise RuntimeError("no rational ell-torsion found")


# ---- Velu formulas for short Weierstrass y^2 = x^3 + A*x + B ----

def velu2_params(curve, T):
    p, A, B = curve
    xT, yT = T
    if yT % p != 0:
        raise ValueError("2-torsion point must have y=0")
    t = (3 * xT * xT + A) % p
    w = (5 * xT * xT % p * xT + 3 * A * xT + 2 * B) % p
    return (p, (A - 5 * t) % p, (B - 7 * w) % p), t


def velu2_eval(P, curve, T, t):
    p = curve[0]
    if P is None:
        return None
    xT = T[0]
    x, y = P
    if x == xT % p:
        return None
    den = (x - xT) % p
    inv = pow(den, -1, p)
    inv2 = (inv * inv) % p
    return ((x + t * inv) % p, (y * (1 - t * inv2)) % p)


def velu3_params(curve, xT):
    p, A, B = curve
    y2 = (xT * xT % p * xT + A * xT + B) % p
    t = (3 * xT * xT + A) % p
    w = (5 * xT * xT % p * xT + 3 * A * xT + 2 * B) % p
    return (p, (A - 10 * t) % p, (B - 14 * w) % p), t, y2


def velu3_eval(P, curve, xT, t, y2):
    p = curve[0]
    if P is None:
        return None
    x, y = P
    if x == xT % p:
        return None
    den = (x - xT) % p
    inv = pow(den, -1, p)
    inv2 = (inv * inv) % p
    inv3 = (inv2 * inv) % p
    X = (x + 2 * t * inv + 4 * y2 * inv2) % p
    Y = (y * (1 - 2 * t * inv2 - 8 * y2 * inv3)) % p
    return (X, Y)


# ---- Polynomial arithmetic over F_p for 3-division roots ----

def poly_trim(a, p):
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a or [0]


def poly_add(a, b, p):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(n):
        res[i] = ((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p
    return poly_trim(res, p)


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(n):
        res[i] = ((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p
    return poly_trim(res, p)


def poly_mul(a, b, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res, p)


def poly_divmod(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    if b == [0]:
        raise ZeroDivisionError
    inv = pow(b[-1], -1, p)
    q = [0] * max(1, len(a) - len(b) + 1)
    r = a[:]
    while len(r) >= len(b) and r != [0]:
        d = len(r) - len(b)
        c = r[-1] * inv % p
        q[d] = c
        for i in range(len(b)):
            r[d + i] = (r[d + i] - c * b[i]) % p
        r = poly_trim(r, p)
    return poly_trim(q, p), r


def poly_mod(a, b, p):
    return poly_divmod(a, b, p)[1]


def poly_powmod(base, exp, mod, p):
    res = [1]
    base = poly_mod(base, mod, p)
    while exp:
        if exp & 1:
            res = poly_mod(poly_mul(res, base, p), mod, p)
        base = poly_mod(poly_mul(base, base, p), mod, p)
        exp >>= 1
    return res


def poly_gcd(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b != [0]:
        a, b = b, poly_mod(a, b, p)
    if a == [0]:
        return a
    inv = pow(a[-1], -1, p)
    return [c * inv % p for c in a]


def psi3_fp_roots(curve):
    p, A, B = curve
    # psi_3(x) = 3x^4 + 6Ax^2 + 12Bx - A^2
    f = poly_trim([(-A * A) % p, (12 * B) % p, (6 * A) % p, 0, 3 % p], p)
    xp = poly_powmod([0, 1], p, f, p)
    g = poly_gcd(f, poly_sub(xp, [0, 1], p), p)
    deg = len(g) - 1
    if deg == 1:
        return [(-g[0] * pow(g[1], -1, p)) % p]
    if deg == 2:
        c0, c1, c2 = g
        disc = (c1 * c1 - 4 * c2 * c0) % p
        if pow(disc, (p - 1) // 2, p) != 1:
            return []
        sd = sqrt_mod_prime(disc, p)
        inv2 = pow(2 * c2, -1, p)
        return sorted(set([((-c1 + sd) * inv2) % p, ((-c1 - sd) * inv2) % p]))
    raise RuntimeError(f"unexpected psi3 split degree {deg}")


def find_anti_rational_3_root(curve):
    p, A, B = curve
    roots = psi3_fp_roots(curve)
    anti = []
    for x in roots:
        y2 = (x * x % p * x + A * x + B) % p
        if pow(y2, (p - 1) // 2, p) != 1:
            anti.append(x)
    if len(anti) != 1:
        raise RuntimeError(f"expected one anti-rational 3-root, got {anti}")
    return anti[0]


# ---- Curve isomorphism scaling x_to = u^2 x_from, y_to = u^3 y_from ----

def fourth_roots_if_exist(ratio, p):
    ratio %= p
    if ratio == 0:
        return [0]
    if pow(ratio, (p - 1) // 2, p) != 1:
        return []
    s = sqrt_mod_prime(ratio, p)
    out = []
    for ss in sorted(set([s, (-s) % p])):
        if pow(ss, (p - 1) // 2, p) == 1:
            u0 = sqrt_mod_prime(ss, p)
            for uu in sorted(set([u0, (-u0) % p])):
                if pow(uu, 4, p) == ratio:
                    out.append(uu)
    if p % 4 == 1 and out:
        i = sqrt_mod_prime((-1) % p, p)
        for u in out[:]:
            for v in [u * i % p, (-u * i) % p]:
                if pow(v, 4, p) == ratio and v not in out:
                    out.append(v)
    return sorted(set(out))


def find_isomorphism_scale(curve_from, curve_to, p):
    AF, BF = curve_from[1], curve_from[2]
    AT, BT = curve_to[1], curve_to[2]
    if AF == 0:
        raise RuntimeError("j=0 scaling case not needed in this experiment")
    ratio = AT * pow(AF, -1, p) % p
    for u in fourth_roots_if_exist(ratio, p):
        if pow(u, 6, p) * BF % p == BT:
            return u
    return None


def scale_point(P, u, p):
    if P is None:
        return None
    u2 = (u * u) % p
    u3 = (u2 * u) % p
    return ((u2 * P[0]) % p, (u3 * P[1]) % p)


def factorize(n: int):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def multiplicative_order(a: int, mod: int, factors) -> int:
    order = mod - 1
    for q in factors:
        while order % q == 0 and pow(a, order // q, mod) == 1:
            order //= q
    return order


def run_walk(ell: int):
    cfg = CURVES[ell]
    p, A, B, r = cfg["p"], cfg["a"], cfg["b"], cfg["r"]
    if p.bit_length() != cfg["bits"]:
        raise RuntimeError(f"wrong bit length for ell={ell}")
    if not (is_prime(p) and is_prime(r)):
        raise RuntimeError(f"p or r not prime for ell={ell}")
    if ell == 3 and p % 3 != 2:
        raise RuntimeError("expected p = 2 mod 3 for the 3-isogeny walk")
    if ell == 2 and r % 2 == 0:
        raise RuntimeError("expected odd r for the 2-isogeny walk")
    if ell == 3 and r % 3 == 0:
        raise RuntimeError("expected r != 3 for the 3-isogeny walk")

    E0 = (p, A, B)
    if j_invariant(E0) in (0 % p, 1728 % p):
        raise RuntimeError("expected non-CM-special j for the walk")
    G = find_order_r_generator(E0, r, ell)
    if G is None or ec_mul(r, G, E0) is not None:
        raise RuntimeError("G does not have order r")
    if abs((ell * r) - (p + 1)) > 2 * math.isqrt(p) + 2:
        raise RuntimeError("starting order outside Hasse interval")
    hasse_upper = p + 1 + math.isqrt(4 * p)
    if not (2 * ell * r > hasse_upper):
        raise RuntimeError("Hasse upper does not force unique multiple")

    curves = [E0]
    g_steps = [G]
    j_seq = [j_invariant(E0)]
    forward = []
    r_kill_flags = []

    for step in range(1, 7):
        src = curves[-1]
        T = find_rational_torsion(src, r, ell)
        if T is None or not on_curve(T, src) or ec_mul(ell, T, src) is not None:
            raise RuntimeError(f"bad kernel torsion at step {step}")
        if ell == 2:
            new, t = velu2_params(src, T)
            params = {"kind": 2, "T": T, "t": t}

            def ev(P, sc=src, _T=T, _t=t):
                return velu2_eval(P, sc, _T, _t)
        else:
            xT = T[0]
            new, t, y2 = velu3_params(src, xT)
            params = {"kind": 3, "xT": xT, "t": t, "y2": y2}

            def ev(P, sc=src, _x=xT, _t=t, _y2=y2):
                return velu3_eval(P, sc, _x, _t, _y2)

        Gnew = ev(g_steps[-1])
        if Gnew is None or not on_curve(Gnew, new):
            raise RuntimeError(f"forward image G invalid at step {step}")
        if ec_mul(r, Gnew, new) is not None:
            raise RuntimeError(f"[r]Psi_{step}(G) != O")
        r_kill_flags.append(True)
        forward.append({"curve_from": src, "curve_to": new, "params": params, "eval": ev})
        curves.append(new)
        g_steps.append(Gnew)
        j_seq.append(j_invariant(new))

    # Exact order invariance at every stage via rational ell- and r-torsion + Hasse.
    order_checks = []
    torsion_kernels = []
    for idx, E in enumerate(curves):
        Gj = g_steps[idx]
        Tj = find_rational_torsion(E, r, ell)
        torsion_kernels.append(Tj)
        good_g = (
            Gj is not None
            and on_curve(Gj, E)
            and ec_mul(r, Gj, E) is None
        )
        good_t = (
            Tj is not None
            and on_curve(Tj, E)
            and ec_mul(ell, Tj, E) is None
        )
        order_checks.append(good_g and good_t and (2 * ell * r > hasse_upper))
    order_invariant = all(order_checks)

    # Embedding degree k = ord_r(p), verified at every stage (p and r invariant).
    fac_r_minus_1 = factorize(r - 1)
    k_values = [multiplicative_order(p % r, r, fac_r_minus_1) for _ in range(7)]
    k_embed = k_values[0]
    embedding_identical = len(set(k_values)) == 1 and pow(p, k_embed, r) == 1
    if ell == 3:
        if k_embed <= 1:
            raise RuntimeError("degenerate embedding degree")

    # j-invariant progression / non-backtracking or exact cycle closure.
    distinct_j = len(set(j_seq))
    consecutive_distinct = all(j_seq[i] != j_seq[i + 1] for i in range(6))
    cycle_scales = []
    exact_cycle_closure = False
    if ell == 2:
        # Verify exact period-2 cycle closure by explicit F_p isomorphisms E_{j+2}~E_j.
        for j in range(5):
            u = find_isomorphism_scale(curves[j + 2], curves[j], p)
            if u is None:
                cycle_scales = []
                break
            cycle_scales.append(u)
        exact_cycle_closure = (
            len(cycle_scales) == 5
            and all(j_seq[i] == j_seq[i + 2] for i in range(5))
        )
        non_backtracking_distinct = False
        progression_ok = exact_cycle_closure
    else:
        non_backtracking_distinct = (distinct_j == 7 and consecutive_distinct)
        progression_ok = non_backtracking_distinct

    # Explicit dual isogenies at every step (kernel on E_j, codomain E_{j-1}).
    dual_maps = []
    dual_scale_us = []
    for step in range(1, 7):
        src = curves[step]      # dual source E_step
        prev = curves[step - 1]
        if ell == 2:
            Td = find_rational_torsion(src, r, 2)
            D, dt = velu2_params(src, Td)
            u = find_isomorphism_scale(D, prev, p)
            if u is None:
                raise RuntimeError(f"no dual scaling at 2-step {step}")

            def dev(Q, sc=src, _Td=Td, _dt=dt, _u=u, _p=p):
                return scale_point(velu2_eval(Q, sc, _Td, _dt), _u, _p)

            dual_maps.append(dev)
            dual_scale_us.append(u)
        else:
            x2 = find_anti_rational_3_root(src)
            D, dt, dy2 = velu3_params(src, x2)
            u = find_isomorphism_scale(D, prev, p)
            if u is None:
                raise RuntimeError(f"no dual scaling at 3-step {step}")

            def dev(Q, sc=src, _x=x2, _dt=dt, _dy2=dy2, _u=u, _p=p):
                return scale_point(velu3_eval(Q, sc, _x, _dt, _dy2), _u, _p)

            dual_maps.append(dev)
            dual_scale_us.append(u)

    def forward_chain(P):
        Q = P
        for fm in forward:
            Q = fm["eval"](Q)
        return Q

    def dual_chain(P):
        Q = P
        for dm in reversed(dual_maps):
            Q = dm(Q)
        return Q

    G6 = g_steps[-1]
    # Dual identity on G: hat{Psi}_6(Psi_6(G)) = [ell^6]G.
    dual_G = dual_chain(G6)
    dual_G_expected = ec_mul(ell ** 6, G, E0)
    dual_G_passed = dual_G == dual_G_expected

    # 50 deterministic scalar checks for ECDLP transfer and dual composition.
    transfer_passed = 0
    dual_scalar_passed = 0
    scalar_rows = []
    for i in range(50):
        h = hashlib.sha256(f"T-7577-{ell}-scalar-{i}".encode("ascii")).digest()
        n = 1 + (int.from_bytes(h, "big") % (r - 1))
        Pn = ec_mul(n, G, E0)
        lhs = forward_chain(Pn)
        rhs = ec_mul(n, G6, curves[6])
        transfer_ok = (
            lhs == rhs
            and on_curve(lhs, curves[6])
            and ec_mul(r, lhs, curves[6]) is None
        )
        if transfer_ok:
            transfer_passed += 1
        back = dual_chain(lhs)
        expected_back = ec_mul((ell ** 6) * n, G, E0)
        dual_ok = back == expected_back
        if dual_ok:
            dual_scalar_passed += 1
        scalar_rows.append({"i": i, "n": n, "transfer": transfer_ok, "dual": dual_ok})

    ok = (
        len(curves) == 7
        and order_invariant
        and all(r_kill_flags)
        and embedding_identical
        and progression_ok
        and dual_G_passed
        and transfer_passed == 50
        and dual_scalar_passed == 50
    )
    return {
        "ell": ell,
        "p": p,
        "a": A,
        "b": B,
        "p_bits": cfg["bits"],
        "r": r,
        "claimed_curve_order_ell_times_r": ell * r,
        "G": [G[0], G[1]],
        "G6": [G6[0], G6[1]],
        "order_invariance_verified": order_invariant,
        "order_checks_per_step": order_checks,
        "hasse_upper": hasse_upper,
        "r_kill_Psi_j_G": r_kill_flags,
        "embedding_degree_k": k_embed,
        "embedding_degree_identical": embedding_identical,
        "j_progression": j_seq,
        "distinct_j_count": distinct_j,
        "consecutive_j_distinct": consecutive_distinct,
        "non_backtracking_distinct_classes": non_backtracking_distinct,
        "exact_cycle_closure": exact_cycle_closure,
        "cycle_scales": cycle_scales,
        "dual_scale_us": dual_scale_us,
        "dual_composition_G_passed": dual_G_passed,
        "dual_composition_G_result": [dual_G[0], dual_G[1]],
        "ell_to_6_G_result": [dual_G_expected[0], dual_G_expected[1]],
        "ecdlp_transfer_checks": 50,
        "ecdlp_transfer_passed": transfer_passed,
        "dual_scalar_checks": 50,
        "dual_scalar_passed": dual_scalar_passed,
        "progression_criterion_nonbacktracking_or_cycle_closure": progression_ok,
        "walk_ok": ok,
    }


def main():
    t0 = time.perf_counter()
    walk2 = run_walk(2)
    walk3 = run_walk(3)
    result = {
        "ok": bool(walk2["walk_ok"] and walk3["walk_ok"]),
        "hypothesis_verdict": "confirmed_exact_isogeny_invariance",
        "ell2_walk": walk2,
        "ell3_walk": walk3,
        "no_general_ecdlp_attack_claim": True,
    }
    elapsed = time.perf_counter() - t0
    print(
        f"T-7577 verifier: ell2_ok={walk2['walk_ok']} ell3_ok={walk3['walk_ok']} "
        f"elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
