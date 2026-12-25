#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9113 (ECDLP.R389.H1):
SSWU homogenized twist-pairing G(X2, W) = Z^3 u^6 G(X1, W), closed form
G(X1, W) = -B(B^2(D+1)^3 + A^3 D^2), and exhaustive 100% on-curve RFC 9380
SSWU mapping across 5 prime-field curves (AB != 0, Z non-square, g(B/(ZA)) square).

Emits flat timing-free scalar ECDLP_RESULT_JSON on the last stdout line.
"""
import json
import sys
import time


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(n: int, p: int):
    """Return canonical square root y in [0, (p-1)//2] with y^2 == n (mod p), or None."""
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return min(r, p - r)
    # Factor p - 1 = q * 2^s
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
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
        t2i = (t * t) % p
        while t2i != 1:
            t2i = (t2i * t2i) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return min(r, p - r)


def eval_g(A: int, B: int, x: int, p: int) -> int:
    return (pow(x, 3, p) + A * x + B) % p


def eval_G(A: int, B: int, X: int, W: int, p: int) -> int:
    return (pow(X, 3, p) + A * X * W * W + B * pow(W, 3, p)) % p


def find_admissible_Z(A: int, B: int, p: int) -> int:
    """RFC 9380 §8.1 deterministic smallest-magnitude admissible Z:
    Z non-square, Z != -1 mod p, g(B/(Z*A)) square in F_p, and g(x)-Z has no F_p roots."""
    for mag in range(1, p):
        for Z_raw in (mag, -mag):
            Z = Z_raw % p
            if Z == 0 or Z == p - 1:
                continue
            if legendre(Z, p) != -1:
                continue
            x_exc = (B * pow((Z * A) % p, -1, p)) % p
            if legendre(eval_g(A, B, x_exc, p), p) != 1:
                continue
            # Also prefer RFC 9380 irreducibility: g(x) - Z != 0 for all x in F_p
            if all((eval_g(A, B, x, p) - Z) % p != 0 for x in range(p)):
                return Z
    raise RuntimeError(f"No admissible Z found for p={p}, A={A}, B={B}")


# 5 prime-field curves (AB != 0, 4A^3+27B^2 != 0), mixing p = 3 mod 4 (3 exceptional u)
# and p = 1 mod 4 (1 exceptional u, exercising Tonelli-Shanks).
CURVE_SPECS = (
    (1009, 3, 7),    # p = 1 mod 4
    (1019, 5, 11),   # p = 3 mod 4
    (1031, -3, 17),  # p = 3 mod 4 (P-256-like A=-3)
    (1061, 7, 13),   # p = 1 mod 4
    (1103, -3, 29),  # p = 3 mod 4
)


def main() -> int:
    t0 = time.perf_counter()
    violations = 0

    total_u = 0
    total_on_curve = 0
    total_twist_ok = 0
    total_closed_ok = 0
    total_x1_hits = 0
    total_x2_hits = 0
    total_exc_hits = 0
    total_distinct_pts = 0
    total_curve_order = 0

    out = {
        "task": "T-9113",
        "curves_total": len(CURVE_SPECS),
        "no_ecdlp_security_claim": True,
    }

    rows = []
    for idx, (p, A_raw, B_raw) in enumerate(CURVE_SPECS):
        A = A_raw % p
        B = B_raw % p
        if not is_prime_trial(p):
            violations += 1
        if A == 0 or B == 0:
            violations += 1
        disc = (4 * pow(A, 3, p) + 27 * B * B) % p
        if disc == 0:
            violations += 1

        Z = find_admissible_Z(A, B, p)
        if legendre(Z, p) != -1:
            violations += 1

        # Exact curve order #E(F_p) via Legendre symbol sum
        order = 1 + sum(1 + legendre(eval_g(A, B, x, p), p) for x in range(p))

        on_curve = 0
        twist_ok = 0
        closed_ok = 0
        x1_hits = 0
        x2_hits = 0
        exc_hits = 0
        img_pts = set()

        for u in range(p):
            u2 = (u * u) % p
            Zu2 = (Z * u2) % p
            D = (Zu2 * Zu2 + Zu2) % p
            X1 = (-B * (D + 1)) % p
            X2 = (Zu2 * X1) % p
            W = (A * D) % p

            # 1. Verify homogenized twist-pairing G(X2, W) == Z^3 u^6 G(X1, W)
            G1 = eval_G(A, B, X1, W, p)
            G2 = eval_G(A, B, X2, W, p)
            Zu2_3 = pow(Zu2, 3, p)
            if G2 == (Zu2_3 * G1) % p:
                twist_ok += 1
            else:
                violations += 1

            # 2. Verify closed form G(X1, W) == -B(B^2(D+1)^3 + A^3 D^2)
            rhs_closed = (-B * (B * B * pow(D + 1, 3, p) + pow(A, 3, p) * D * D)) % p
            if G1 == rhs_closed:
                closed_ok += 1
            else:
                violations += 1

            # 3. Full RFC 9380 §6.6.2 SSWU mapping with canonical sign parity sgn0(y) == sgn0(u)
            if D == 0:
                exc_hits += 1
                x1 = (B * pow((Z * A) % p, -1, p)) % p
                gx1 = eval_g(A, B, x1, p)
                y = tonelli_shanks(gx1, p)
                if y is None:
                    violations += 1
                    continue
                x_out = x1
                x1_hits += 1
            else:
                invW = pow(W, -1, p)
                x1 = (X1 * invW) % p
                x2 = (X2 * invW) % p
                gx1 = eval_g(A, B, x1, p)
                gx2 = eval_g(A, B, x2, p)
                # Affine twist-pairing consistency check
                if gx2 != (Zu2_3 * gx1) % p:
                    violations += 1
                y1 = tonelli_shanks(gx1, p)
                if y1 is not None:
                    x_out, y = x1, y1
                    x1_hits += 1
                else:
                    y2 = tonelli_shanks(gx2, p)
                    if y2 is None:
                        violations += 1
                        continue
                    x_out, y = x2, y2
                    x2_hits += 1

            # RFC 9380 §6.6.2 sign tie-breaking: sgn0(y) == sgn0(u) (LSB parity)
            if (y & 1) != (u & 1):
                y = (-y) % p

            # Verify (x_out, y) lies on E: y^2 = x^3 + Ax + B
            if (y * y) % p == eval_g(A, B, x_out, p):
                on_curve += 1
                img_pts.add((x_out, y))
            else:
                violations += 1

        # Verify expected exceptional count: 3 if p = 3 mod 4 (since -1/Z is square), 1 if p = 1 mod 4
        expected_exc = 3 if (p % 4 == 3) else 1
        if exc_hits != expected_exc:
            violations += 1

        local_ok = (
            on_curve == p
            and twist_ok == p
            and closed_ok == p
            and exc_hits == expected_exc
        )
        if not local_ok:
            violations += 1

        total_u += p
        total_on_curve += on_curve
        total_twist_ok += twist_ok
        total_closed_ok += closed_ok
        total_x1_hits += x1_hits
        total_x2_hits += x2_hits
        total_exc_hits += exc_hits
        total_distinct_pts += len(img_pts)
        total_curve_order += order

        out.update({
            f"p{idx}": p,
            f"A{idx}": A,
            f"B{idx}": B,
            f"Z{idx}": Z,
            f"order{idx}": order,
            f"on_curve{idx}": on_curve,
            f"twist_ok{idx}": twist_ok,
            f"closed_ok{idx}": closed_ok,
            f"x1_hits{idx}": x1_hits,
            f"x2_hits{idx}": x2_hits,
            f"exc_hits{idx}": exc_hits,
            f"distinct_pts{idx}": len(img_pts),
            f"ok{idx}": local_ok,
        })
        rows.append((p, A, B, Z, order, on_curve, x1_hits, x2_hits, exc_hits, len(img_pts), local_ok))

    ok_all = (
        violations == 0
        and total_on_curve == total_u
        and total_twist_ok == total_u
        and total_closed_ok == total_u
    )
    out.update({
        "total_u_swept": total_u,
        "total_on_curve": total_on_curve,
        "total_twist_ok": total_twist_ok,
        "total_closed_ok": total_closed_ok,
        "total_x1_hits": total_x1_hits,
        "total_x2_hits": total_x2_hits,
        "total_exc_hits": total_exc_hits,
        "total_distinct_pts": total_distinct_pts,
        "total_curve_order": total_curve_order,
        "all_on_curve_100pct": total_on_curve == total_u,
        "all_twist_identities_ok": total_twist_ok == total_u,
        "all_closed_forms_ok": total_closed_ok == total_u,
        "violations": violations,
        "ok": ok_all,
    })

    elapsed = time.perf_counter() - t0
    print("| p | A | B | Z | #E(F_p) | on-curve | x1 | x2 | exc | distinct | ok |", file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|", file=sys.stderr)
    for p, A, B, Z, order, oc, x1h, x2h, exch, dpts, lok in rows:
        print(f"| {p} | {A} | {B} | {Z} | {order} | {oc}/{p} | {x1h} | {x2h} | {exch} | {dpts} | {lok} |", file=sys.stderr)
    print(
        f"Completed T-9113 in {elapsed:.4f}s: {total_on_curve}/{total_u} on-curve "
        f"(x1={total_x1_hits}, x2={total_x2_hits}, exc={total_exc_hits}), "
        f"distinct={total_distinct_pts}/{total_curve_order}, violations={violations}",
        file=sys.stderr,
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON: {compact}")
    return 0 if ok_all else 1


if __name__ == "__main__":
    raise SystemExit(main())
