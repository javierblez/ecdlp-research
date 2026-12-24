#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7829: Frobenius endomorphism phi_p
on short Weierstrass curves over F_{p^2} = F_p[delta]/(delta^2 - d), exact
eigenspace group isomorphisms ker(phi_p - 1) = E(F_p) and ker(phi_p + 1) = E^d(F_p),
intersection = E[2](F_p), and 2*Q decomposition over primes p in [5..19].

Emits flat timing-free scalar ECDLP_RESULT_JSON. Pure arithmetic geometry;
no named cryptographic curves and no ECDLP complexity or security claim.
"""
import json


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


# F_{p^2} = F_p[delta] / (delta^2 - d), elements represented as pairs (u, v) = u + v*delta
def f2_add(x, y, p):
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)


def f2_sub(x, y, p):
    return ((x[0] - y[0]) % p, (x[1] - y[1]) % p)


def f2_neg(x, p):
    return ((-x[0]) % p, (-x[1]) % p)


def f2_mul(x, y, d, p):
    return ((x[0] * y[0] + d * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)


def f2_inv(x, d, p):
    norm = (x[0] * x[0] - d * x[1] * x[1]) % p
    inv_n = pow(norm, -1, p)
    return ((x[0] * inv_n) % p, ((-x[1]) * inv_n) % p)


def f2_pow(x, e, d, p):
    res = (1, 0)
    base = x
    while e > 0:
        if e & 1:
            res = f2_mul(res, base, d, p)
        base = f2_mul(base, base, d, p)
        e >>= 1
    return res


def fp_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        L = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        L = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (L * L - x1 - x2) % p
    y3 = (L * (x1 - x3) - y1) % p
    return (x3, y3)


def f2_ec_add(P, Q, a, d, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if f2_add(y1, y2, p) == (0, 0):
            return None
        num = f2_add(f2_mul((3 % p, 0), f2_mul(x1, x1, d, p), d, p), (a, 0), p)
        den = f2_mul((2 % p, 0), y1, d, p)
        L = f2_mul(num, f2_inv(den, d, p), d, p)
    else:
        L = f2_mul(f2_sub(y2, y1, p), f2_inv(f2_sub(x2, x1, p), d, p), d, p)
    x3 = f2_sub(f2_sub(f2_mul(L, L, d, p), x1, p), x2, p)
    y3 = f2_sub(f2_mul(L, f2_sub(x1, x3, p), d, p), y1, p)
    return (x3, y3)


def f2_ec_neg(P, p):
    if P is None:
        return None
    return (P[0], f2_neg(P[1], p))


def f2_ec_frob(P, d, p):
    if P is None:
        return None
    return (f2_pow(P[0], p, d, p), f2_pow(P[1], p, d, p))


def fp_curve_pts(a, b, p):
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y))
    return pts


def main() -> None:
    primes = [p for p in range(5, 20) if is_prime(p)]
    violations = 0

    curves_checked = 0
    f2_points_checked = 0
    pos_eig_checks = 0
    neg_eig_checks = 0
    inter_checks = 0
    decomp_checks = 0
    frob_hom_pair_checks = 0

    for p in primes:
        sqs = {(x * x) % p for x in range(1, p)}
        d = next(x for x in range(2, p) if x not in sqs)
        # Verify Euler criterion & delta^p = -delta
        if pow(d, (p - 1) // 2, p) != p - 1:
            violations += 1
        if f2_pow((0, 1), p, d, p) != (0, p - 1):
            violations += 1

        # Precompute F_{p^2} square roots lookup for fast point enumeration
        sq_map = {}
        for u in range(p):
            for v in range(p):
                sq = f2_mul((u, v), (u, v), d, p)
                sq_map.setdefault(sq, []).append((u, v))

        # Test 2 deterministic nonsingular curves per prime (a, b)
        chosen = []
        for a in range(p):
            for b in range(1, p):
                if (4 * pow(a, 3, p) + 27 * b * b) % p != 0:
                    chosen.append((a, b))
                    break
            if len(chosen) == 2:
                break

        d_inv = pow(d, -1, p)
        for a, b in chosen:
            curves_checked += 1
            ad = (d * d * a) % p
            bd = (d * d * d * b) % p

            e_fp = fp_curve_pts(a, b, p)
            ed_fp = fp_curve_pts(ad, bd, p)

            # Enumerate E(F_{p^2})
            e_f2 = [None]
            for u in range(p):
                for v in range(p):
                    X = (u, v)
                    X2 = f2_mul(X, X, d, p)
                    X3 = f2_mul(X2, X, d, p)
                    rhs = f2_add(f2_add(X3, f2_mul((a, 0), X, d, p), p), (b, 0), p)
                    for Y in sq_map.get(rhs, []):
                        e_f2.append((X, Y))

            pos_eig = set()
            neg_eig = set()
            for Q in e_f2:
                f2_points_checked += 1
                fQ = f2_ec_frob(Q, d, p)
                ffQ = f2_ec_frob(fQ, d, p)
                if ffQ != Q:
                    violations += 1
                if fQ == Q:
                    pos_eig.add(Q)
                if fQ == f2_ec_neg(Q, p):
                    neg_eig.add(Q)
                # 2*Q = (Q + phi Q) + (Q - phi Q) decomposition
                decomp_checks += 1
                q_plus = f2_ec_add(Q, fQ, a, d, p)
                q_minus = f2_ec_add(Q, f2_ec_neg(fQ, p), a, d, p)
                if f2_ec_frob(q_plus, d, p) != q_plus:
                    violations += 1
                if f2_ec_frob(q_minus, d, p) != f2_ec_neg(q_minus, p):
                    violations += 1
                if f2_ec_add(Q, Q, a, d, p) != f2_ec_add(q_plus, q_minus, a, d, p):
                    violations += 1

            # Check +1 eigenspace == embed(E(F_p))
            def emb(P):
                if P is None:
                    return None
                return ((P[0], 0), (P[1], 0))

            emb_set = {emb(P) for P in e_fp}
            if pos_eig != emb_set:
                violations += 1
            pos_eig_checks += len(e_fp)

            # Check -1 eigenspace == twistEmbed(E^d(F_p)) and AddEquiv homomorphism
            # (x, y) |-> (x / d, (y / d^2) * delta) since delta^(-3) = delta / d^2
            d2_inv = (d_inv * d_inv) % p

            def twist_emb(P):
                if P is None:
                    return None
                return (((P[0] * d_inv) % p, 0), (0, (P[1] * d2_inv) % p))

            tw_set = {twist_emb(P) for P in ed_fp}
            if neg_eig != tw_set:
                violations += 1
            neg_eig_checks += len(ed_fp)

            # Check twist_emb preserves group law on all pairs in E^d(F_p)
            for P in ed_fp:
                tP = twist_emb(P)
                for Q in ed_fp:
                    if twist_emb(fp_add(P, Q, ad, p)) != f2_ec_add(tP, twist_emb(Q), a, d, p):
                        violations += 1

            # Check intersection == E[2](F_p)
            e2_fp = {emb(P) for P in e_fp if fp_add(P, P, a, p) is None}
            inter_checks += 1
            if (pos_eig & neg_eig) != e2_fp:
                violations += 1

            # Check frobEndo homomorphism on deterministic sample of 16 points in E(F_{p^2})
            sample = e_f2[:16]
            for P in sample:
                fP = f2_ec_frob(P, d, p)
                for Q in sample:
                    frob_hom_pair_checks += 1
                    if f2_ec_frob(f2_ec_add(P, Q, a, d, p), d, p) != f2_ec_add(fP, f2_ec_frob(Q, d, p), a, d, p):
                        violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "curves_checked": curves_checked,
        "f2_points_checked": f2_points_checked,
        "pos_eig_checks": pos_eig_checks,
        "neg_eig_checks": neg_eig_checks,
        "inter_checks": inter_checks,
        "decomp_checks": decomp_checks,
        "frob_hom_pair_checks": frob_hom_pair_checks,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print("T-7829 Frobenius eigenspace verifier: F_{p^2} (p in [5..19]).")
    print(
        f"curves={curves_checked} f2_pts={f2_points_checked} pos={pos_eig_checks} "
        f"neg={neg_eig_checks} frob_hom_pairs={frob_hom_pair_checks} violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
