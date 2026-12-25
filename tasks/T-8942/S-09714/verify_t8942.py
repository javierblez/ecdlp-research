#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8942:
Exact 2-isogeny volcano descent depth h = v2(y) from E_1 : y^2 = x^3 + 1
for the first 20 primes p = 1 (mod 3), p >= 1009, with v2(y) >= 1.

For each prime p:
  - solves p = A^2 + 3 B^2 via Cornacchia and forms t = 2A, y = 2B
    satisfying 4p = t^2 + 3 y^2, with v2(y) >= 1 (canonical even
    representation; all p = 1 mod 3 have such a representation);
  - verifies E_1 : y^2 = x^3 + 1 has full rational 2-torsion (3 distinct
    roots of x^3 + 1) and 4 | #E_1(F_p);
  - repeatedly factors the cubic RHS mod p to count rational 2-torsion
    points, selects a non-backtracking kernel root (excluding the dual
    kernel x = 0), applies Velu's 2-isogeny
        y^2 = x^3 + A x^2 + B x
        -> y^2 = x^3 - 2A x^2 + (A^2 - 4B) x,
    records the j-invariant path, and stops at the floor curve with
    exactly 1 rational 2-torsion point;
  - checks observed descent steps == v2(y), every step preserves the
    exact group order #E'(F_p) = #E_1(F_p) by direct Legendre point
    counting, and adjacent j-invariants differ.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic experiment only; no ECDLP complexity or security claim.
"""
import json
import math
import sys
import time


def is_prime(n):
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


def sqrt_minus_3_mod_p(p):
    exp = (p - 1) // 3
    for z in range(2, p):
        omega = pow(z, exp, p)
        if omega != 1:
            r = (2 * omega + 1) % p
            if (r * r) % p == (p - 3) % p:
                return r
    return None


def cornacchia_p(p):
    r = sqrt_minus_3_mod_p(p)
    if r is None:
        return None
    r = min(r, p - r)
    a, b = p, r
    lim = math.isqrt(p)
    while b > lim:
        a, b = b, a % b
    rem = p - b * b
    if rem < 0 or rem % 3 != 0:
        return None
    B = math.isqrt(rem // 3)
    if b * b + 3 * B * B != p:
        return None
    return b, B


def v2_int(n):
    v = 0
    while n > 0 and n % 2 == 0:
        v += 1
        n //= 2
    return v


def poly_eval_cubic(A, B, C, x, p):
    return (pow(x, 3, p) + A * x * x + B * x + C) % p


def cubic_roots(A, B, C, p):
    """Return sorted roots of x^3 + A x^2 + B x + C in F_p."""
    return [x for x in range(p) if poly_eval_cubic(A, B, C, x, p) == 0]


def point_count_general(A, B, C, p):
    exp = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = poly_eval_cubic(A, B, C, x, p)
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def j_invariant_general(A, B, C, p):
    inv3 = pow(3, -1, p)
    inv27 = pow(27, -1, p)
    sa = (B - A * A * inv3) % p
    sb = (2 * pow(A, 3, p) * inv27 - A * B * inv3 + C) % p
    den = (4 * pow(sa, 3, p) + 27 * sb * sb) % p
    if den == 0:
        return None
    num = 1728 * 4 * pow(sa, 3, p) % p
    return num * pow(den, -1, p) % p


def isogeny_from_root(A, B, C, r, p):
    """Translate root r to 0 and apply Velu 2-isogeny with kernel (0,0)."""
    At = (A + 3 * r) % p
    Bt = (B + 2 * A * r + 3 * r * r) % p
    Ct = (pow(r, 3, p) + A * r * r + B * r + C) % p
    if Ct != 0:
        return None
    A2 = (-2 * At) % p
    B2 = (At * At - 4 * Bt) % p
    return (A2, B2, 0)


def main():
    t0 = time.perf_counter()
    violations = 0

    primes = []
    p = 1009
    while len(primes) < 20:
        if p % 3 == 1 and is_prime(p):
            primes.append(p)
        p += 2
    if len(primes) != 20 or primes[0] != 1009:
        violations += 1

    out = {
        "task": "T-8942",
        "primes_total": len(primes),
        "first_prime": primes[0] if primes else 0,
        "last_prime": primes[-1] if primes else 0,
        "total_steps": 0,
        "v2_1_count": 0,
        "v2_2_count": 0,
        "v2_3_count": 0,
        "v2_ge4_count": 0,
        "all_cornacchia_4p_ok": True,
        "all_v2_ge1_ok": True,
        "all_e1_full_2torsion_ok": True,
        "all_e1_order_div4_ok": True,
        "all_depth_matches_v2_ok": True,
        "all_order_preserved_ok": True,
        "all_floor_one_2torsion_ok": True,
        "all_j_paths_nonbacktracking_ok": True,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| p | t | y | v2(y) | steps | #E1 | j-invariant path |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|---|", file=sys.stderr)

    for idx, prime in enumerate(primes):
        AB = cornacchia_p(prime)
        if AB is None:
            violations += 1
            out["all_cornacchia_4p_ok"] = False
            continue
        A0, B0 = AB
        t_val = 2 * A0
        y_val = 2 * B0
        v2 = v2_int(y_val)
        corn_ok = (t_val * t_val + 3 * y_val * y_val == 4 * prime)
        if not corn_ok:
            out["all_cornacchia_4p_ok"] = False
            violations += 1
        if v2 < 1:
            out["all_v2_ge1_ok"] = False
            violations += 1
        if v2 == 1:
            out["v2_1_count"] += 1
        elif v2 == 2:
            out["v2_2_count"] += 1
        elif v2 == 3:
            out["v2_3_count"] += 1
        else:
            out["v2_ge4_count"] += 1

        # Start from E1 : y^2 = x^3 + 1.
        A, B, C = 0, 0, 1
        roots0 = cubic_roots(A, B, C, prime)
        full_torsion = (len(roots0) == 3 and len(set(roots0)) == 3)
        if not full_torsion:
            out["all_e1_full_2torsion_ok"] = False
            violations += 1
        order0 = point_count_general(A, B, C, prime)
        if order0 % 4 != 0:
            out["all_e1_order_div4_ok"] = False
            violations += 1

        j0 = j_invariant_general(A, B, C, prime)
        j_path = [j0]
        steps = 0
        order_ok = True
        path_nonbacktracking = True
        prev_j = j0
        # Initial isogeny from a rational 2-torsion root of E1.
        kernel_root = roots0[0] if roots0 else None
        if kernel_root is None:
            violations += 1
            order_ok = False
        else:
            nxt = isogeny_from_root(A, B, C, kernel_root, prime)
            if nxt is None:
                violations += 1
                order_ok = False
            else:
                A, B, C = nxt
                steps += 1
                if point_count_general(A, B, C, prime) != order0:
                    order_ok = False
                j_new = j_invariant_general(A, B, C, prime)
                j_path.append(j_new)
                if j_new is None or j_new == prev_j:
                    path_nonbacktracking = False
                prev_j = j_new

        # Non-backtracking descent: on the current curve the dual kernel is
        # at x = 0 in the translated coordinates; choose a nonzero root.
        while True:
            roots = cubic_roots(A, B, C, prime)
            tors_count = len(roots)  # rational 2-torsion roots (x, 0)
            if tors_count == 1:
                break
            nonzero_roots = [r for r in roots if r != 0]
            if len(nonzero_roots) != 2:
                violations += 1
                order_ok = False
                break
            r = nonzero_roots[0]
            nxt = isogeny_from_root(A, B, C, r, prime)
            if nxt is None:
                violations += 1
                order_ok = False
                break
            A, B, C = nxt
            steps += 1
            if point_count_general(A, B, C, prime) != order0:
                order_ok = False
            j_new = j_invariant_general(A, B, C, prime)
            j_path.append(j_new)
            if j_new is None or j_new == prev_j:
                path_nonbacktracking = False
            prev_j = j_new
            if steps > 20:
                violations += 1
                order_ok = False
                break

        final_roots = cubic_roots(A, B, C, prime)
        floor_one = (len(final_roots) == 1)
        if not floor_one:
            out["all_floor_one_2torsion_ok"] = False
            violations += 1
        if steps != v2:
            out["all_depth_matches_v2_ok"] = False
            violations += 1
        if not order_ok:
            out["all_order_preserved_ok"] = False
            violations += 1
        if not path_nonbacktracking:
            out["all_j_paths_nonbacktracking_ok"] = False
            violations += 1
        if not (corn_ok and full_torsion and order0 % 4 == 0 and floor_one
                and steps == v2 and order_ok and path_nonbacktracking):
            violations += 0  # specific violations already counted above
        out["total_steps"] += steps
        out.update({
            f"p{idx}": prime,
            f"p{idx}_t": t_val,
            f"p{idx}_y": y_val,
            f"p{idx}_v2": v2,
            f"p{idx}_steps": steps,
            f"p{idx}_order": order0,
            f"p{idx}_j_path": ",".join(str(j) for j in j_path),
            f"p{idx}_ok": (corn_ok and full_torsion and order0 % 4 == 0
                           and floor_one and steps == v2 and order_ok
                           and path_nonbacktracking),
        })
        print(
            f"| {prime} | {t_val} | {y_val} | {v2} | {steps} | {order0} | "
            f"{','.join(str(j) for j in j_path)} |",
            file=sys.stderr,
        )

    supported = (
        violations == 0
        and len(primes) == 20
        and out["all_cornacchia_4p_ok"]
        and out["all_v2_ge1_ok"]
        and out["all_e1_full_2torsion_ok"]
        and out["all_e1_order_div4_ok"]
        and out["all_depth_matches_v2_ok"]
        and out["all_order_preserved_ok"]
        and out["all_floor_one_2torsion_ok"]
        and out["all_j_paths_nonbacktracking_ok"]
    )
    out.update({
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8942 verification in {elapsed:.3f}s; "
        f"primes={len(primes)}, total_steps={out['total_steps']}, "
        f"depth_match={out['all_depth_matches_v2_ok']}, "
        f"orders={out['all_order_preserved_ok']}, "
        f"floor={out['all_floor_one_2torsion_ok']}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
