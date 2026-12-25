#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9073:
Ramified 3-isogeny volcano depth h = v_3(y) from E_16 : y^2 = x^3 + 16
with 4p = t^2 + 3 y^2.

For the first 15 primes p = 1 (mod 3), p >= 1009 such that Cornacchia
gives 4p = t^2 + 3 y^2 with v_3(y) >= 1 (plus supplemental primes with
v_3(y) >= 3 to cover the parenthetical v_3=1,2,>=3 examples):
  - Certifies p prime, 4p = t^2+3y^2, sqrt(-3) mod p, and the initial
    descending Velu 3-isogeny from E_16 : y^2=x^3+16 along kernel
    <(-4 beta^i, 4 sqrt(-3))> to j = -12288000 (mod p).
  - At each curve, computes psi_3(x) = 3x^4 + 6Ax^2 + 12Bx - A^2,
    extracts the rational 3-torsion x-roots via
    gcd(x^p - x mod psi_3, psi_3) over F_p, and computes the Velu
    3-isogeny codomain coefficients A' = A - 10 t_Q, B' = B - 14 w_Q
    for each rational root x_Q (t_Q=3x_Q^2+A, u_Q=2 y_Q^2,
    w_Q=u_Q+x_Q t_Q).
  - Advances along a non-backtracking root (codomain j != previous j)
    and stops at the floor where psi_3 has exactly 1 rational root
    (the ascending dual).  Counts exact descent steps and checks
    observed steps == v_3(y).
  - Verifies #E'(F_p)=#E_16(F_p) at every step by direct Legendre
    point counting, and codomain nonsingularity.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic experiment only; no ECDLP complexity/security claim.
"""
import json
import math
import sys
import time

SEED_NOTE = "deterministic, no RNG"
P_MIN = 1009
PRIMARY_COUNT = 15
SUPPLEMENTAL_V3_GE3_COUNT = 3


def is_prime_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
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


def cornacchia_4p_d3(p):
    r0 = sqrt_mod(-3, p)
    if r0 is None:
        return None
    if r0 % 2 == 0:
        r0 = p - r0
    r0 %= 2 * p
    if r0 % 2 == 0:
        r0 = 2 * p - r0
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    if rem <= 0 or rem % 3 != 0:
        return None
    y2 = rem // 3
    y = math.isqrt(y2)
    if y * y != y2:
        return None
    return b, y


def v3(n):
    c = 0
    while n % 3 == 0:
        n //= 3
        c += 1
    return c


# ---------- polynomial arithmetic over F_p (low-to-high coeffs) ----------
def poly_trim(f, p):
    f = [c % p for c in f]
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def poly_is_zero(f):
    return len(f) == 1 and f[0] == 0


def poly_mod(f, g, p):
    f = poly_trim(f, p)
    g = poly_trim(g, p)
    inv = pow(g[-1], -1, p)
    while len(f) >= len(g) and not poly_is_zero(f):
        d = len(f) - len(g)
        coef = f[-1] * inv % p
        if coef:
            for i in range(len(g)):
                f[d + i] = (f[d + i] - coef * g[i]) % p
        f = poly_trim(f, p)
    return f


def poly_mul_mod(f, g, modp, p):
    h = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i + j] = (h[i + j] + a * b) % p
    return poly_mod(h, modp, p)


def poly_pow_mod(base, e, modp, p):
    res = [1]
    base = poly_mod(base, modp, p)
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, base, modp, p)
        base = poly_mul_mod(base, base, modp, p)
        e >>= 1
    return res


def poly_gcd(f, g, p):
    f = poly_trim(f, p)
    g = poly_trim(g, p)
    while not poly_is_zero(g):
        f, g = g, poly_mod(f, g, p)
    return f


def psi3_poly(A, B, p):
    return poly_trim([(-A * A) % p, (12 * B) % p,
                      (6 * A) % p, 0, 3], p)


def rational_3_roots(A, B, p):
    """Return (roots, gcd_degree, g_poly) for psi_3(x) rational roots.
    Computes gcd(x^p - x mod psi_3, psi_3) exactly, then extracts its
    roots in F_p (degree <= 4) by direct evaluation."""
    psi = psi3_poly(A, B, p)
    xp = poly_pow_mod([0, 1], p, psi, p)
    # diff = xp - x mod psi; xp already reduced mod psi
    diff = list(xp)
    if len(diff) < 2:
        diff += [0] * (2 - len(diff))
    diff[1] = (diff[1] - 1) % p
    diff = poly_trim(diff, p)
    g = poly_gcd(psi, diff, p)
    deg = len(g) - 1
    roots = []
    for x in range(p):
        v = 0
        for c in reversed(g):
            v = (v * x + c) % p
        if v == 0:
            roots.append(x)
    return roots, deg, psi


def j_invariant(A, B, p):
    disc = (4 * A * A * A + 27 * B * B) % p
    if disc == 0:
        return None
    return (6912 * pow(A, 3, p) * pow(disc, -1, p)) % p


def velu3_codomain(A, B, x0, p):
    rhs = (pow(x0, 3, p) + A * x0 + B) % p
    tq = (3 * x0 * x0 + A) % p
    uq = (2 * rhs) % p
    wq = (uq + x0 * tq) % p
    Ap = (A - 10 * tq) % p
    Bp = (B - 14 * wq) % p
    return Ap, Bp, rhs


def curve_order_legendre(A, B, p):
    exp = (p - 1) // 2
    s = 0
    for x in range(p):
        rhs = (pow(x, 3, p) + A * x + B) % p
        if rhs != 0:
            s += 1 if pow(rhs, exp, p) == 1 else -1
    return p + 1 + s


def run_descent(p, t_val, y_val):
    """Run descent from E_16: y^2=x^3+16.  Returns dict and checks."""
    A, B = 0, 16
    beta = None
    base = 2
    while base < p:
        cand = pow(base, (p - 1) // 3, p)
        if cand != 1:
            beta = cand
            break
        base += 1
    beta_ok = (beta is not None and pow(beta, 3, p) == 1
               and beta != 1)
    sqrt_m3 = sqrt_mod(-3, p)
    sqrt_m3_ok = (sqrt_m3 is not None
                  and (sqrt_m3 * sqrt_m3) % p == p - 3)
    # First descending kernel x0 = -4 (i=0), point (-4, 4 sqrt(-3)).
    x0 = (-4) % p
    y0_sq = (pow(x0, 3, p) + A * x0 + B) % p
    y0_expected = (4 * (sqrt_m3 if sqrt_m3 is not None else 0)) % p
    first_kernel_ok = (y0_sq == (y0_expected * y0_expected) % p
                       and (16 * (-3)) % p == y0_sq)
    roots0, deg0, psi0 = rational_3_roots(A, B, p)
    x0_root_ok = (x0 in roots0
                  and (3 * pow(x0, 4, p) + 12 * B * x0) % p == 0)
    A1, B1, rhs0 = velu3_codomain(A, B, x0, p)
    j0 = j_invariant(A, B, p)
    j1 = j_invariant(A1, B1, p)
    target_j = (-12288000) % p
    first_j_ok = (j1 == target_j)
    disc1_ok = ((4 * A1 * A1 * A1 + 27 * B1 * B1) % p != 0)
    order0 = curve_order_legendre(A, B, p)
    order1 = curve_order_legendre(A1, B1, p)
    order_ok = (order0 == order1)
    j_path = [j0, j1]
    root_counts = [len(roots0)]
    # Continue non-backtracking descent from E1 until floor (1 root).
    curA, curB = A1, B1
    prev_j = j0
    steps = 1
    floor_roots = None
    all_nonsing_ok = disc1_ok
    all_order_ok = order_ok
    all_gcd_ok = (len(roots0) == deg0)
    all_root_psi_ok = True
    max_steps = 20
    while steps < max_steps:
        roots, deg, psi_cur = rational_3_roots(curA, curB, p)
        root_counts.append(len(roots))
        if len(roots) != deg:
            all_gcd_ok = False
        for xr in roots:
            val = 0
            for c in reversed(psi_cur):
                val = (val * xr + c) % p
            if val != 0:
                all_root_psi_ok = False
        if len(roots) == 1:
            floor_roots = len(roots)
            break
        cur_j = j_invariant(curA, curB, p)
        chosen = None
        for xr in roots:
            Ar, Br, rhsr = velu3_codomain(curA, curB, xr, p)
            if rhsr == 0:
                all_root_psi_ok = False
            jr = j_invariant(Ar, Br, p)
            if jr is None:
                all_nonsing_ok = False
                continue
            if jr != prev_j:
                chosen = (xr, Ar, Br, jr)
                break
        if chosen is None:
            break
        _xr, curA, curB, jr = chosen
        prev_j = cur_j
        steps += 1
        j_path.append(jr)
        ord_cur = curve_order_legendre(curA, curB, p)
        if ord_cur != order0:
            all_order_ok = False
            order_ok = False
        else:
            order_ok = order_ok and True
    if floor_roots is None:
        floor_roots = len(root_counts) - 1
    h = v3(y_val)
    steps_match = (steps == h)
    floor_root_count = root_counts[-1]
    floor_only_ascending_ok = (floor_root_count == 1)
    ok = (beta_ok and sqrt_m3_ok and first_kernel_ok and x0_root_ok
          and first_j_ok and all_nonsing_ok and all_order_ok
          and all_gcd_ok and all_root_psi_ok and steps_match
          and floor_only_ascending_ok)
    return {
        "p": p, "t": t_val, "y": y_val, "v3y": h,
        "observed_steps": steps, "steps_match": steps_match,
        "j_path": ";".join(str(j) for j in j_path),
        "root_counts": ";".join(str(c) for c in root_counts),
        "order_E16": order0,
        "order_preserved": all_order_ok,
        "floor_root_count": floor_root_count,
        "first_j_minus_12288000_ok": first_j_ok,
        "beta_ok": beta_ok,
        "sqrt_m3_ok": sqrt_m3_ok,
        "first_kernel_ok": first_kernel_ok,
        "gcd_degree_ok": all_gcd_ok,
        "root_psi_ok": all_root_psi_ok,
        "nonsingular_ok": all_nonsing_ok,
        "ok": ok,
    }


def main():
    t0 = time.perf_counter()
    violations = 0
    # Find first 15 primes with v3(y)>=1 and supplemental v3>=3 primes.
    primary = []
    supplemental = []
    p = P_MIN if P_MIN % 2 == 1 else P_MIN + 1
    while len(primary) < PRIMARY_COUNT or len(supplemental) < SUPPLEMENTAL_V3_GE3_COUNT:
        if p % 3 == 1 and is_prime_trial(p):
            rep = cornacchia_4p_d3(p)
            if rep is not None:
                t_val, y_val = rep
                if y_val % 3 == 0:
                    if len(primary) < PRIMARY_COUNT:
                        primary.append((p, t_val, y_val))
                    elif v3(y_val) >= 3 and len(supplemental) < SUPPLEMENTAL_V3_GE3_COUNT:
                        supplemental.append((p, t_val, y_val))
        p += 2

    out = {
        "task": "T-9073",
        "search_start_p": P_MIN,
        "primary_count": PRIMARY_COUNT,
        "supplemental_v3_ge3_count": SUPPLEMENTAL_V3_GE3_COUNT,
        "supplemental_purpose": "parenthetical v3(y)>=3 examples beyond literal first 15",
        "all_primary_math_ok": True,
        "all_primary_exact_steps_ok": True,
        "all_primary_order_preserved_ok": True,
        "all_primary_floor_single_root_ok": True,
        "all_primary_first_j_ok": True,
        "primary_v3_1_count": 0,
        "primary_v3_2_count": 0,
        "primary_v3_ge3_count": 0,
        "supplemental_all_ok": True,
        "parenthetical_v3_ge3_in_first15_present": False,
        "supplemental_v3_ge3_exact_ok": False,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| kind | p | t | y | v3(y) | steps | j-path | roots | "
        "order(E16) | order ok | ok |",
        file=sys.stderr)
    print(
        "|---|---:|---:|---:|---:|---:|---|---|---:|---|---|",
        file=sys.stderr)

    all_ok = True
    for kind, rows in (("primary", primary), ("supplemental", supplemental)):
        for idx, (pval, t_val, y_val) in enumerate(rows):
            res = run_descent(pval, t_val, y_val)
            if kind == "primary":
                out.update({
                    f"p{idx}": res["p"],
                    f"t{idx}": res["t"],
                    f"y{idx}": res["y"],
                    f"v3y{idx}": res["v3y"],
                    f"steps{idx}": res["observed_steps"],
                    f"steps_match{idx}": res["steps_match"],
                    f"jpath{idx}": res["j_path"],
                    f"root_counts{idx}": res["root_counts"],
                    f"order{idx}": res["order_E16"],
                    f"order_preserved{idx}": res["order_preserved"],
                    f"floor_root_count{idx}": res["floor_root_count"],
                    f"first_j_ok{idx}": res["first_j_minus_12288000_ok"],
                    f"gcd_degree_ok{idx}": res["gcd_degree_ok"],
                    f"root_psi_ok{idx}": res["root_psi_ok"],
                    f"nonsingular_ok{idx}": res["nonsingular_ok"],
                    f"ok{idx}": res["ok"],
                })
                if res["v3y"] == 1:
                    out["primary_v3_1_count"] += 1
                elif res["v3y"] == 2:
                    out["primary_v3_2_count"] += 1
                elif res["v3y"] >= 3:
                    out["primary_v3_ge3_count"] += 1
                if not res["ok"]:
                    all_ok = False
                    out["all_primary_math_ok"] = False
                if not res["steps_match"]:
                    all_ok = False
                    out["all_primary_exact_steps_ok"] = False
                if not res["order_preserved"]:
                    all_ok = False
                    out["all_primary_order_preserved_ok"] = False
                if res["floor_root_count"] != 1:
                    all_ok = False
                    out["all_primary_floor_single_root_ok"] = False
                if not res["first_j_minus_12288000_ok"]:
                    all_ok = False
                    out["all_primary_first_j_ok"] = False
            else:
                sidx = idx + PRIMARY_COUNT
                out.update({
                    f"p{sidx}": res["p"],
                    f"t{sidx}": res["t"],
                    f"y{sidx}": res["y"],
                    f"v3y{sidx}": res["v3y"],
                    f"steps{sidx}": res["observed_steps"],
                    f"steps_match{sidx}": res["steps_match"],
                    f"jpath{sidx}": res["j_path"],
                    f"root_counts{sidx}": res["root_counts"],
                    f"order{sidx}": res["order_E16"],
                    f"order_preserved{sidx}": res["order_preserved"],
                    f"floor_root_count{sidx}": res["floor_root_count"],
                    f"ok{sidx}": res["ok"],
                })
                if not res["ok"]:
                    all_ok = False
                    out["supplemental_all_ok"] = False
            if not res["ok"]:
                violations += 1
            print(
                f"| {kind} | {res['p']} | {res['t']} | {res['y']} | "
                f"{res['v3y']} | {res['observed_steps']} | "
                f"{res['j_path']} | {res['root_counts']} | "
                f"{res['order_E16']} | {res['order_preserved']} | "
                f"{res['ok']} |", file=sys.stderr)

    out["parenthetical_v3_ge3_in_first15_present"] = (
        out["primary_v3_ge3_count"] > 0)
    all_supp_ok = all(
        out[f"ok{i}"] for i in range(PRIMARY_COUNT,
                                     PRIMARY_COUNT + SUPPLEMENTAL_V3_GE3_COUNT)
    )
    out["supplemental_v3_ge3_exact_ok"] = all_supp_ok
    # Core hypothesis: exact steps and order preservation on all 15 primary.
    core_ok = (violations == 0
               and out["all_primary_math_ok"]
               and out["all_primary_exact_steps_ok"]
               and out["all_primary_order_preserved_ok"]
               and out["all_primary_floor_single_root_ok"]
               and out["all_primary_first_j_ok"]
               and all(out[f"ok{i}"] for i in range(PRIMARY_COUNT)))
    out.update({
        "core_hypothesis_ok": core_ok,
        "hypothesis_verdict": "verified" if core_ok else "falsified",
        "computation_ok": violations == 0,
        "violations": violations,
        "ok": core_ok and all_supp_ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9073 in {elapsed:.3f}s; primary={PRIMARY_COUNT}, "
        f"v3_counts(1,2,>=3)="
        f"{out['primary_v3_1_count']}/{out['primary_v3_2_count']}/"
        f"{out['primary_v3_ge3_count']}, "
        f"supplemental_v3_ge3={SUPPLEMENTAL_V3_GE3_COUNT} "
        f"(all_ok={all_supp_ok}), "
        f"core_ok={core_ok}, verdict={out['hypothesis_verdict']}, "
        f"violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if out["ok"] or core_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
