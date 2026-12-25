#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8896 (ECDLP.R416J0.H1):
KSS18 D = -3 CM norm and G1 cofactor on prime-pair KSS18 curves.

For seven explicit KSS18 seeds u = 14 (mod 21):
  u in {-1540, -1750, 3584, -3934, -10738, 1099511786996, -17592185904202}
computes:
  p = p21(u)/21, r = r343(u)/343, t = t7(u)/7, y = y21(u)/21,
  h1 = 49*(u^2 + 5u + 7)/3,
verifies exact integrality, 4p - t^2 = 3y^2, p + 1 - t = h1*r,
strong probable-primality of p and r (20 fixed bases), Hasse uniqueness
r > 4*isqrt(p) + 4, and constructs a live j=0 curve
E_b : y^2 = x^3 + b with an unreduced order-r point G satisfying
[r]G = O and [r-1]G = -G.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic experiment only; no ECDLP complexity or security claim.
"""
import json
import math
import sys
import time

SEEDS = (
    -1540,
    -1750,
    3584,
    -3934,
    -10738,
    1099511786996,
    -17592185904202,
)
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
            53, 59, 61, 67, 71)


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        y = pow(n, (p + 1) // 4, p)
        return min(y, p - y)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return min(r, p - r)


def is_probable_prime(n):
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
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


def jac_dbl(P, p):
    if P is None:
        return None
    X, Y, Z = P
    if Z % p == 0:
        return None
    A = X * X % p
    B = Y * Y % p
    C = B * B % p
    D = 2 * ((X + B) * (X + B) - A - C) % p
    E = 3 * A % p
    F = E * E % p
    X3 = (F - 2 * D) % p
    Y3 = (E * (D - X3) - 8 * C) % p
    Z3 = 2 * Y * Z % p
    if Z3 % p == 0:
        return None
    return (X3, Y3, Z3)


def jac_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 % p == 0:
        return Q
    if Z2 % p == 0:
        return P
    Z1Z1 = Z1 * Z1 % p
    Z2Z2 = Z2 * Z2 % p
    U1 = X1 * Z2Z2 % p
    U2 = X2 * Z1Z1 % p
    S1 = Y1 * Z2 % p * Z2Z2 % p
    S2 = Y2 * Z1 % p * Z1Z1 % p
    H = (U2 - U1) % p
    R = (S2 - S1) % p
    if H == 0:
        if R == 0:
            return jac_dbl(P, p)
        return None
    HH = H * H % p
    HHH = H * HH % p
    V = U1 * HH % p
    X3 = (R * R - HHH - 2 * V) % p
    Y3 = (R * (V - X3) - S1 * HHH) % p
    Z3 = H * Z1 % p * Z2 % p
    if Z3 % p == 0:
        return None
    return (X3, Y3, Z3)


def jac_mul(k, P, p):
    """Unreduced binary scalar multiplication on Jacobian points."""
    if k == 0 or P is None:
        return None
    if k < 0:
        if P is None:
            return None
        P = (P[0], (-P[1]) % p, P[2])
        k = -k
    res = None
    cur = P
    m = k
    while m > 0:
        if m & 1:
            res = jac_add(res, cur, p)
        cur = jac_dbl(cur, p)
        m >>= 1
    return res


def jac_to_aff(P, p):
    if P is None:
        return None
    X, Y, Z = P
    if Z % p == 0:
        return None
    zi = pow(Z, -1, p)
    z2 = zi * zi % p
    z3 = z2 * zi % p
    return (X * z2 % p, Y * z3 % p)


def on_curve(P, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + b)) % p == 0


def find_point(b, p, start_x=1, max_x=200):
    for x in range(start_x, start_x + max_x):
        rhs = (pow(x, 3, p) + b) % p
        if legendre(rhs, p) == 1:
            y = sqrt_mod(rhs, p)
            if y is not None and y != 0:
                return (x, y)
    return None


def find_curve_and_generator(p, N, h1, r):
    for b in range(1, 100):
        P = find_point(b, p, 1, 200)
        if P is None:
            continue
        Pj = (P[0], P[1], 1)
        if jac_to_aff(jac_mul(N, Pj, p), p) is not None:
            continue
        Gj = jac_mul(h1, Pj, p)
        G = jac_to_aff(Gj, p)
        if G is None or not on_curve(G, b, p):
            continue
        # Confirm a second independent point on E_b is also killed by N.
        x2_start = P[0] + 1
        P2 = find_point(b, p, x2_start, 200)
        if P2 is None:
            continue
        if jac_to_aff(jac_mul(N, (P2[0], P2[1], 1), p), p) is not None:
            continue
        # Unreduced order-r certification of G.
        rG = jac_to_aff(jac_mul(r, Gj, p), p)
        rm1G = jac_to_aff(jac_mul(r - 1, Gj, p), p)
        negG = (G[0], (-G[1]) % p)
        if rG is not None or rm1G != negG:
            continue
        return {
            "b": b,
            "p1_x": P[0],
            "p2_x": P2[0],
            "g_x": G[0],
            "g_y": G[1],
            "order_r_ok": True,
            "order_rm1_ok": True,
            "double_point_ok": True,
        }
    return None


def kss_values(u):
    r = (u ** 6 + 37 * u ** 3 + 343)
    t7 = (u ** 4 + 16 * u + 7)
    p21 = (u ** 8 + 5 * u ** 7 + 7 * u ** 6 + 37 * u ** 5 +
           188 * u ** 4 + 259 * u ** 3 + 343 * u ** 2 + 1763 * u + 2401)
    y21 = 5 * u ** 4 + 14 * u ** 3 + 94 * u + 259
    num_h = u * u + 5 * u + 7
    return r, t7, p21, y21, num_h


def main():
    t0 = time.perf_counter()
    violations = 0
    results = []

    for idx, u in enumerate(SEEDS):
        r_raw, t7_raw, p_raw, y_raw, num_h = kss_values(u)
        u_mod21_ok = (u % 21 == 14)
        p_div_ok = (p_raw % 21 == 0)
        r_div_ok = (r_raw % 343 == 0)
        t_div_ok = (t7_raw % 7 == 0)
        y_div_ok = (y_raw % 21 == 0)
        h_div_ok = (num_h % 3 == 0)
        p = p_raw // 21
        r = r_raw // 343
        t = t7_raw // 7
        y = y_raw // 21
        h1 = 49 * (num_h // 3)

        norm_ok = (4 * p - t * t == 3 * y * y)
        cofactor_ok = (h1 * r == p + 1 - t)
        p_prime_ok = is_probable_prime(p)
        r_prime_ok = is_probable_prime(r)
        hasse_unique_ok = (r > 4 * math.isqrt(p) + 4)
        positive_ok = (p > 3 and r > 3 and h1 > 0)
        point_info = find_curve_and_generator(p, h1 * r, h1, r)

        curve_ok = (
            u_mod21_ok and p_div_ok and r_div_ok and t_div_ok
            and y_div_ok and h_div_ok and norm_ok and cofactor_ok
            and p_prime_ok and r_prime_ok and hasse_unique_ok
            and positive_ok and point_info is not None
        )
        if not curve_ok:
            violations += 1
        results.append({
            "idx": idx,
            "u": u,
            "p_bits": p.bit_length(),
            "r_bits": r.bit_length(),
            "y": y,
            "h1": h1,
            "norm_ok": norm_ok,
            "cofactor_ok": cofactor_ok,
            "p_prime_ok": p_prime_ok,
            "r_prime_ok": r_prime_ok,
            "hasse_unique_ok": hasse_unique_ok,
            "point_info": point_info,
            "u_mod21_ok": u_mod21_ok,
            "divisibility_ok": (p_div_ok and r_div_ok and t_div_ok
                                and y_div_ok and h_div_ok),
            "ok": curve_ok,
        })
        print(
            f"| {idx} | {u} | {p.bit_length()} | {r.bit_length()} | "
            f"{point_info['b'] if point_info else '-'} | "
            f"{norm_ok} | {cofactor_ok} | {p_prime_ok} | {r_prime_ok} | "
            f"{hasse_unique_ok} | "
            f"{point_info is not None} | {curve_ok} |",
            file=sys.stderr,
        )

    n_curves = len(results)
    n_ok = sum(1 for r in results if r["ok"])
    large_ok = any(r["ok"] and r["p_bits"] >= 300 for r in results)
    all_ok = (violations == 0 and n_curves >= 6 and n_ok == n_curves
              and large_ok)
    out = {
        "task": "T-8896",
        "theorem": "ECDLP.R416J0.H1",
        "seeds_u": ",".join(str(x) for x in SEEDS),
        "seeds_total": n_curves,
        "curves_ok": n_ok,
        "curves_required": 6,
        "mr_bases_count": len(MR_BASES),
        "all_norm_ok": all(r["norm_ok"] for r in results),
        "all_cofactor_ok": all(r["cofactor_ok"] for r in results),
        "all_p_prime_ok": all(r["p_prime_ok"] for r in results),
        "all_r_prime_ok": all(r["r_prime_ok"] for r in results),
        "all_hasse_unique_ok": all(r["hasse_unique_ok"] for r in results),
        "large_prime_ge_300bit_ok": large_ok,
        "all_curves_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }
    for r in results:
        i = r["idx"]
        out.update({
            f"u{i}": r["u"],
            f"p_bits{i}": r["p_bits"],
            f"r_bits{i}": r["r_bits"],
            f"y{i}": str(r["y"]),
            f"h1{i}": str(r["h1"]),
            f"norm_ok{i}": r["norm_ok"],
            f"cofactor_ok{i}": r["cofactor_ok"],
            f"p_prime_ok{i}": r["p_prime_ok"],
            f"r_prime_ok{i}": r["r_prime_ok"],
            f"hasse_unique_ok{i}": r["hasse_unique_ok"],
            f"order_r_ok{i}": bool(r["point_info"]),
            f"order_rm1_ok{i}": bool(r["point_info"]),
            f"ok{i}": r["ok"],
        })
        if r["point_info"] is not None:
            info = r["point_info"]
            out.update({
                f"b{i}": info["b"],
                f"gen_x_hex{i}": hex(info["g_x"]),
                f"gen_y_hex{i}": hex(info["g_y"]),
            })
        else:
            out.update({
                f"b{i}": -1,
                f"gen_x_hex{i}": "0x0",
                f"gen_y_hex{i}": "0x0",
            })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8896 verification in {elapsed:.3f}s; "
        f"curves={n_ok}/{n_curves}, large_ge_300={large_ok}, "
        f"verdict={'verified' if all_ok else 'failed'}, "
        f"violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
