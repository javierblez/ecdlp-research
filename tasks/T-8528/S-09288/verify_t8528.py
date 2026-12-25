#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8528 (ECDLP.R1028.H3):
Vieta 2-descent square-character subgroup membership, forward 2-isogeny
homomorphism pairs, and lossless odd-prime-order ECDLP transfer.

For each (p, A, B, r) in {(1009, 11, 13, 491), (2029, 1, 2, 1031),
(4099, 1, 12, 2053)}:
  (a) exhaustively over all non-T affine points P on E_{A,B}, verifies
      P in E[r] \\ {O}  iff  Legendre(x(P), p) = +1;
  (b) verifies phi(P+Q) = phi(P) + phi(Q) on 300 deterministic pairs;
  (c) performs 30 deterministic lossless ECDLP transfers E[r] -> E'[r]:
      choose G in E[r]\\{O}, k, Q=[k]G; map G'=phi(G), Q'=phi(Q);
      solve k' from Q'=k'G' on E' by BSGS; verify k'=k and [k']G=Q.

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only;
no ECDLP complexity or cryptographic security claim.
"""
import hashlib
import json
import math

CURVES = ((1009, 11, 13, 491), (2029, 1, 2, 1031), (4099, 1, 12, 2053))
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def is_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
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


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def rhs(x, A, B, p):
    return (pow(x, 3, p) + A * x * x + B * x) % p


def enumerate_points(A, B, p):
    pts = [None]
    for x in range(p):
        y = sqrt_mod(rhs(x, A, B, p), p)
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (-y) % p))
    return pts


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, A, B, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 2 * A * x1 + B) % p
        lam = lam * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, P, A, B, p):
    if k == 0 or P is None:
        return None
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, A, B, p)
        cur = ec_add(cur, cur, A, B, p)
        k >>= 1
    return res


def legendre(x, p):
    x %= p
    if x == 0:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1


def phi(P, A, B, p):
    if P is None:
        return None
    x, y = P
    if x % p == 0:
        return None
    invx2 = pow((x * x) % p, -1, p)
    X = (y * y % p) * invx2 % p
    Y = y * (x * x - B) % p * invx2 % p
    return (X, Y)


def bsgs(base, target, order, A, B, p):
    m = math.isqrt(order)
    if m * m < order:
        m += 1
    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, base, A, B, p)
    step = ec_neg(cur, p)
    gamma = target
    for i in range(m + 2):
        if gamma in baby:
            d = i * m + baby[gamma]
            if 0 <= d < order and ec_mul_unreduced(d, base, A, B, p) == target:
                return d
        gamma = ec_add(gamma, step, A, B, p)
    return None


def det_mod(tag, ctr, mod):
    h = hashlib.sha256(tag + ctr.to_bytes(8, "big")).digest()
    return int.from_bytes(h[:8], "big") % mod


def main():
    violations = 0
    all_prime_ok = True
    all_order_ok = True
    all_membership_ok = True
    all_hom_ok = True
    all_transfer_ok = True
    total_non_t = 0
    total_membership_ok = 0
    total_hom_checked = 0
    total_hom_ok = 0
    total_transfers = 0
    total_transfers_ok = 0
    out = {
        "task": "T-8528",
        "theorem": "ECDLP.R1028.H3",
        "no_security_claim": True,
    }

    for p, A, B, r in CURVES:
        Ap = (-2 * A) % p
        Bp = (A * A - 4 * B) % p
        p_ok = is_prime(p) and is_prime(r)
        if not p_ok:
            all_prime_ok = False
            violations += 1
        pts = enumerate_points(A, B, p)
        pts_p = enumerate_points(Ap, Bp, p)
        order_ok = len(pts) == 2 * r and len(pts_p) == 2 * r
        if not order_ok:
            all_order_ok = False
            violations += 1

        non_t = [P for P in pts if P is not None and P[0] % p != 0]
        mem_ok = 0
        for P in non_t:
            leg = legendre(P[0], p)
            in_r = ec_mul_unreduced(r, P, A, B, p) is None
            if (leg == 1) == in_r:
                mem_ok += 1
                total_membership_ok += 1
            else:
                all_membership_ok = False
                violations += 1
        total_non_t += len(non_t)

        hom_ok = 0
        for t in range(300):
            i1 = det_mod(b"T-8528-hom-" + str(p).encode() + b"-a", t, len(pts))
            i2 = det_mod(b"T-8528-hom-" + str(p).encode() + b"-b", t, len(pts))
            P = pts[i1]
            Q = pts[i2]
            lhs = phi(ec_add(P, Q, A, B, p), A, B, p)
            rp = ec_add(phi(P, A, B, p), phi(Q, A, B, p), Ap, Bp, p)
            total_hom_checked += 1
            if lhs == rp:
                hom_ok += 1
                total_hom_ok += 1
            else:
                all_hom_ok = False
                violations += 1

        # Base in E[r] \ {O}: first non-T point with Legendre +1.
        G = next(P for P in non_t if legendre(P[0], p) == 1)
        G1 = phi(G, A, B, p)
        base_ok = (
            ec_mul_unreduced(r, G, A, B, p) is None
            and G1 is not None
            and ec_mul_unreduced(r, G1, Ap, Bp, p) is None
        )
        if not base_ok:
            violations += 1

        tr_ok = 0
        for t in range(30):
            tag = b"T-8528-transfer-" + str(p).encode() + b"-" + str(t).encode()
            k = 1 + det_mod(tag, 0, r - 1)
            Q = ec_mul_unreduced(k, G, A, B, p)
            Q1 = phi(Q, A, B, p)
            krec = bsgs(G1, Q1, r, Ap, Bp, p)
            total_transfers += 1
            good = (
                krec is not None
                and krec == k % r
                and ec_mul_unreduced(krec, G1, Ap, Bp, p) == Q1
                and ec_mul_unreduced(krec, G, A, B, p) == Q
                and phi(ec_mul_unreduced(krec, G, A, B, p), A, B, p) == Q1
            )
            if good:
                tr_ok += 1
                total_transfers_ok += 1
            else:
                all_transfer_ok = False
                violations += 1

        prefix = f"p{p}"
        out[f"{prefix}_prime_ok"] = p_ok
        out[f"{prefix}_order_E"] = len(pts)
        out[f"{prefix}_order_E_prime"] = len(pts_p)
        out[f"{prefix}_order_2r_ok"] = order_ok
        out[f"{prefix}_non_T_points"] = len(non_t)
        out[f"{prefix}_legendre_membership_ok"] = mem_ok
        out[f"{prefix}_hom_pairs_ok"] = hom_ok
        out[f"{prefix}_transfers_ok"] = tr_ok

    out["all_primes_ok"] = all_prime_ok
    out["all_order_2r_checks_ok"] = all_order_ok
    out["all_legendre_membership_checks_ok"] = all_membership_ok
    out["all_homomorphism_pairs_ok"] = all_hom_ok
    out["all_lossless_transfers_ok"] = all_transfer_ok
    out["total_non_T_points"] = total_non_t
    out["total_legendre_membership_ok"] = total_membership_ok
    out["total_hom_pairs_checked"] = total_hom_checked
    out["total_hom_pairs_ok"] = total_hom_ok
    out["total_transfers"] = total_transfers
    out["total_transfers_ok"] = total_transfers_ok
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and all_prime_ok
        and all_order_ok
        and all_membership_ok
        and all_hom_ok
        and all_transfer_ok
        and total_non_t == 7144
        and total_membership_ok == total_non_t
        and total_hom_checked == 900
        and total_hom_ok == total_hom_checked
        and total_transfers == 90
        and total_transfers_ok == total_transfers
    )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8528 2-descent square-character and lossless transfer verifier.")
    print(
        f"non_T={total_non_t}, membership={total_membership_ok}, "
        f"hom={total_hom_ok}/{total_hom_checked}, "
        f"transfers={total_transfers_ok}/{total_transfers}, violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
