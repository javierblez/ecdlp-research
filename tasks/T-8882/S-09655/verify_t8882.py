#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8882 (ECDLP.R414J0.H3):
BLS24 D = -3 CM norm and G1 cofactor validation.

Verifies 5 explicit prime-pair BLS24 curves E_b : y^2 = x^3 + b:
  u=-5, p=4680007, r=390001, h1=12, b=1
  u=10, p=2699730037, r=99990001, h1=27, b=3
  u=46, p=13532135234274721, r=20047607754481, h1=675, b=2
  u=49, p=25522886250087217, r=33232924804801, h1=768, b=1
  u=-68, p=725518027397665519, r=457163218272001, h1=1587, b=9

For each curve:
  - computes r(u)=u^8-u^4+1, p=(u-1)^2*r/3+u, t=u+1, h1=(u-1)^2/3,
    y=(u-1)(2u^4-1)/3;
  - certifies p and r with deterministic 64-bit Miller-Rabin bases,
    exact p/r identities, h1*r = p+1-t, and CM norm 4p-t^2 = 3y^2 and
    4(3p)-3(u+1)^2 = ((u-1)(2u^4-1))^2;
  - verifies P=(x,y) on E_b, G=[h1]P is nonzero, unreduced [r]G=O and
    [r-1]G=-G, and Hasse interval uniqueness (r > 4*sqrt(p)+4), which
    proves #E_b = h1*r exactly.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import sys
import time

# (u, b, Px, Py)
CURVES = (
    (-5, 1, 1, 318282),
    (10, 3, 1, 2699730035),
    (46, 2, 1, 6827503198503088),
    (49, 1, 1, 9777691917766226),
    (-68, 9, 1, 484016143646301873),
)

MR64_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime64(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR64_BASES:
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


def bls24_r(u):
    return u ** 8 - u ** 4 + 1


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    if k < 0:
        P = None if P is None else (P[0], (-P[1]) % p)
        k = -k
    res = None
    cur = P
    n = k
    while n:
        if n & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        n >>= 1
    return res


def on_curve(P, p, b):
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def json_safe_int(x):
    return x if x <= (1 << 53) - 1 else str(x)


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8882",
        "theorem": "ECDLP.R414J0.H3",
        "curves_total": len(CURVES),
        "curves_ok": 0,
        "primality_ok": 0,
        "identities_ok": 0,
        "cm_norm_ok": 0,
        "point_on_curve_ok": 0,
        "g1_subgroup_order_ok": 0,
        "hasse_unique_multiple_ok": 0,
        "no_ecdlp_security_claim": True,
    }
    print("| u | p | r | h1 | t | b | CM norm | G1 order r | Hasse |",
          file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---:|---|---|---|", file=sys.stderr)
    for idx, (u, b, px, py) in enumerate(CURVES):
        r = bls24_r(u)
        p = (u - 1) ** 2 * r // 3 + u
        t = u + 1
        h1 = (u - 1) ** 2 // 3
        y_num = (u - 1) * (2 * u ** 4 - 1)
        y = y_num // 3
        N = h1 * r
        p_prime = is_prime64(p)
        r_prime = is_prime64(r)
        if p_prime and r_prime:
            out["primality_ok"] += 1
        ident_ok = (
            u % 3 == 1 and (u - 1) % 3 == 0 and y_num % 3 == 0
            and 3 * p == (u - 1) ** 2 * r + 3 * u
            and h1 * r == p + 1 - t
            and N == p + 1 - t
        )
        if ident_ok:
            out["identities_ok"] += 1
        cm_ok = (
            4 * p - t * t == 3 * y * y
            and 4 * (3 * p) - 3 * t * t == y_num * y_num
            and t * t <= 4 * p
        )
        if cm_ok:
            out["cm_norm_ok"] += 1
        P = (px, py)
        P_on = on_curve(P, p, b)
        if P_on:
            out["point_on_curve_ok"] += 1
        G = ec_mul(h1, P, p)
        g_rG = ec_mul(r, G, p) if G is not None else None
        g_rm1G = ec_mul(r - 1, G, p) if G is not None else None
        sub_ok = (
            G is not None and P_on and g_rG is None
            and g_rm1G == (G[0], (-G[1]) % p)
            and on_curve(G, p, b)
        )
        if sub_ok:
            out["g1_subgroup_order_ok"] += 1
        hasse_ok = (r > 4 * math.isqrt(p) + 4 and t * t <= 4 * p)
        if hasse_ok:
            out["hasse_unique_multiple_ok"] += 1
        row_ok = all([p_prime, r_prime, ident_ok, cm_ok, P_on, sub_ok, hasse_ok])
        if row_ok:
            out["curves_ok"] += 1
        else:
            violations += 1
        out.update({
            f"c{idx}_u": u,
            f"c{idx}_p": json_safe_int(p),
            f"c{idx}_r": json_safe_int(r),
            f"c{idx}_h1": json_safe_int(h1),
            f"c{idx}_t": json_safe_int(t),
            f"c{idx}_b": b,
            f"c{idx}_N": json_safe_int(N),
            f"c{idx}_p_prime_ok": p_prime,
            f"c{idx}_r_prime_ok": r_prime,
            f"c{idx}_identities_ok": ident_ok,
            f"c{idx}_cm_norm_ok": cm_ok,
            f"c{idx}_point_on_curve_ok": P_on,
            f"c{idx}_g1_subgroup_r_ok": sub_ok,
            f"c{idx}_hasse_unique_multiple_ok": hasse_ok,
            f"c{idx}_row_ok": row_ok,
        })
        print(
            f"| {u} | {p} | {r} | {h1} | {t} | {b} | {cm_ok} | {sub_ok} | "
            f"{hasse_ok} |",
            file=sys.stderr,
        )

    n = len(CURVES)
    supported = (
        violations == 0
        and out["curves_ok"] == n
        and out["primality_ok"] == n
        and out["identities_ok"] == n
        and out["cm_norm_ok"] == n
        and out["point_on_curve_ok"] == n
        and out["g1_subgroup_order_ok"] == n
        and out["hasse_unique_multiple_ok"] == n
    )
    out.update({
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(
        f"Completed T-8882 verification in {time.perf_counter() - t0:.4f}s; "
        f"curves={out['curves_ok']}/{n}; violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
