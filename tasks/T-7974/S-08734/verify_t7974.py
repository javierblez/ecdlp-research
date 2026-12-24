#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7974:
Empirical verification of exact 1/r cheating probability for Chaum-Pedersen DLEQ
false statements on 3 small prime-order curves r in [100, 300].

For each inline curve:
  - false statement (P,Q)=([d_G]G,[d_H]H) with d_G != d_H mod r;
  - 20 deterministic cheating commitments (A,B)=([k_G]G,[k_H]H);
  - exhaustively sweep all r challenges c=0..r-1, confirm exactly 1 accepts,
    matching c* = (k_H - k_G)*(d_G - d_H)^{-1} mod r on 100%;
  - demonstrate special-soundness extraction of d from two honest transcripts
    sharing nonce k and distinct challenges.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves; O(r) toy
verification only, no general ECDLP complexity/security claim.
"""
import json


# Three certified inline prime-order curves: y^2 = x^3 + a*x + b over F_p
CURVES = [
    {"name": "C107", "p": 107, "a": 3, "b": 2, "r": 109, "G": (2, 4)},
    {"name": "C127", "p": 127, "a": 3, "b": 2, "r": 139, "G": (0, 16)},
    {"name": "C139", "p": 139, "a": 1, "b": 3, "r": 131, "G": (1, 127)},
]
H_MULT = 3  # H = [3]G (independent generator of the same prime-order group)


def det_int(label, mod):
    # Deterministic scalar in [1, mod-1] from SHA-like simple polynomial hash.
    # Pure deterministic arithmetic, stdlib only.
    h = 0
    for ch in label.encode("ascii"):
        h = (h * 131 + ch) % 1000000007
    return (h % (mod - 1)) + 1


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    res = None
    base = P
    while k > 0:
        if k & 1:
            res = ec_add(res, base, p, a)
        base = ec_add(base, base, p, a)
        k >>= 1
    return res


def main():
    violations = 0
    total_curve_checks = 0
    total_false_pairs = 0
    total_challenges_swept = 0
    total_accepting = 0
    total_exactly_one = 0
    total_cstar_matches = 0
    total_special_soundness = 0
    total_honest_transcript_checks = 0

    out = {
        "task": "T-7974",
        "ok": True,
        "violations": 0,
        "curves_tested": 0,
        "false_stmt_commitments_per_curve": 20,
        "total_false_stmt_commitment_pairs": 0,
        "total_challenges_swept": 0,
        "total_accepting_challenges": 0,
        "exactly_one_accepting_checks": 0,
        "cstar_matches": 0,
        "special_soundness_extractions": 0,
        "honest_transcript_checks": 0,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    for c_idx, c in enumerate(CURVES):
        p, a, b, r, G = c["p"], c["a"], c["b"], c["r"], c["G"]
        # Certificate: p prime, r prime in [100,300], G and H=3G on curve,
        # both exact order r (checked [r]G=O and [r-1]G=-G).
        if not (is_prime(p) and is_prime(r) and 100 <= r <= 300):
            violations += 1
        if (G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p != 0:
            violations += 1
        if ec_mul(r, G, p, a) is not None:
            violations += 1
        if ec_mul(r - 1, G, p, a) != (G[0], (-G[1]) % p):
            violations += 1
        H = ec_mul(H_MULT, G, p, a)
        if H is None or ec_mul(r, H, p, a) is not None:
            violations += 1
        out[f"c{c_idx}_p"] = p
        out[f"c{c_idx}_a"] = a
        out[f"c{c_idx}_b"] = b
        out[f"c{c_idx}_r"] = r
        out[f"c{c_idx}_h_mult"] = H_MULT

        # Fix deterministic false statement: dG != dH mod r.
        dG = det_int(f"T-7974:{c['name']}:dG", r)
        dH = det_int(f"T-7974:{c['name']}:dH", r)
        while dH == dG:
            dH = (dH % (r - 1)) + 1
        P = ec_mul(dG, G, p, a)
        Q = ec_mul(dH, H, p, a)
        if dG == dH or P is None or Q is None:
            violations += 1

        accept_counts = []
        cstar_matches_curve = 0
        exactly_one_curve = 0
        commitments_checked = 0

        for j in range(20):
            kG = det_int(f"T-7974:{c['name']}:j{j}:kG", r)
            kH = det_int(f"T-7974:{c['name']}:j{j}:kH", r)
            A = ec_mul(kG, G, p, a)
            B = ec_mul(kH, H, p, a)
            commitments_checked += 1
            total_false_pairs += 1

            # Exhaustively sweep all r challenges c=0..r-1.
            # A challenge c is accepting iff there exists s with
            # s*G = A + c*P and s*H = B + c*Q.  Since G,H have order r,
            # this is equivalent to scalar equality
            # kG + c*dG == kH + c*dH (mod r).
            accepts = []
            for chal in range(r):
                s_g = (kG + chal * dG) % r
                s_h = (kH + chal * dH) % r
                total_challenges_swept += 1
                if s_g == s_h:
                    accepts.append(chal)
            accept_counts.append(len(accepts))
            total_accepting += len(accepts)
            if len(accepts) == 1:
                exactly_one_curve += 1
                total_exactly_one += 1
                chal = accepts[0]
                # Verify actual EC-group equations at accepting challenge.
                s = (kG + chal * dG) % r
                lhs_g = ec_mul(s, G, p, a)
                rhs_g = ec_add(A, ec_mul(chal, P, p, a), p, a)
                lhs_h = ec_mul(s, H, p, a)
                rhs_h = ec_add(B, ec_mul(chal, Q, p, a), p, a)
                if lhs_g != rhs_g or lhs_h != rhs_h:
                    violations += 1
                cstar = ((kH - kG) * pow((dG - dH) % r, -1, r)) % r
                if chal == cstar:
                    cstar_matches_curve += 1
                    total_cstar_matches += 1
                else:
                    violations += 1
            else:
                violations += 1

        total_curve_checks += 1
        out[f"c{c_idx}_false_pairs"] = commitments_checked
        out[f"c{c_idx}_challenges_swept"] = commitments_checked * r
        out[f"c{c_idx}_exactly_one_accepting"] = exactly_one_curve
        out[f"c{c_idx}_cstar_matches"] = cstar_matches_curve
        out[f"c{c_idx}_accept_counts_all_one"] = all(x == 1 for x in accept_counts)

        # Special soundness extraction from two honest transcripts sharing nonce k.
        extractions_curve = 0
        honest_curve = 0
        for j in range(10):
            d_true = det_int(f"T-7974:{c['name']}:ss:{j}:d", r)
            k_nonce = det_int(f"T-7974:{c['name']}:ss:{j}:k", r)
            c1 = det_int(f"T-7974:{c['name']}:ss:{j}:c1", r)
            c2 = det_int(f"T-7974:{c['name']}:ss:{j}:c2", r)
            while c2 == c1:
                c2 = (c2 % (r - 1)) + 1
            # True DLEQ statement P=dG*G, Q=dG*H; same nonce k in commitments.
            Pg = ec_mul(d_true, G, p, a)
            Qg = ec_mul(d_true, H, p, a)
            A = ec_mul(k_nonce, G, p, a)
            B = ec_mul(k_nonce, H, p, a)
            s1 = (k_nonce + c1 * d_true) % r
            s2 = (k_nonce + c2 * d_true) % r
            # Verify both honest transcripts in the group.
            ok1 = (ec_mul(s1, G, p, a) == ec_add(A, ec_mul(c1, Pg, p, a), p, a) and
                   ec_mul(s1, H, p, a) == ec_add(B, ec_mul(c1, Qg, p, a), p, a))
            ok2 = (ec_mul(s2, G, p, a) == ec_add(A, ec_mul(c2, Pg, p, a), p, a) and
                   ec_mul(s2, H, p, a) == ec_add(B, ec_mul(c2, Qg, p, a), p, a))
            if ok1 and ok2:
                honest_curve += 1
                total_honest_transcript_checks += 1
            else:
                violations += 1
            d_ext = ((s1 - s2) * pow((c1 - c2) % r, -1, r)) % r
            if d_ext == d_true:
                extractions_curve += 1
                total_special_soundness += 1
            else:
                violations += 1
        out[f"c{c_idx}_honest_transcript_checks"] = honest_curve
        out[f"c{c_idx}_special_soundness_extractions"] = extractions_curve

    out["curves_tested"] = total_curve_checks
    out["total_false_stmt_commitment_pairs"] = total_false_pairs
    out["total_challenges_swept"] = total_challenges_swept
    out["total_accepting_challenges"] = total_accepting
    out["exactly_one_accepting_checks"] = total_exactly_one
    out["cstar_matches"] = total_cstar_matches
    out["special_soundness_extractions"] = total_special_soundness
    out["honest_transcript_checks"] = total_honest_transcript_checks
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_curve_checks == 3
        and total_false_pairs == 60
        and total_exactly_one == 60
        and total_accepting == 60
        and total_cstar_matches == 60
        and total_special_soundness == 30
        and total_honest_transcript_checks == 30
    )
    print(
        f"T-7974 DLEQ false statement: curves={total_curve_checks}/3 "
        f"false_pairs={total_false_pairs} challenges={total_challenges_swept} "
        f"exactly_one={total_exactly_one}/60 cstar={total_cstar_matches}/60 "
        f"extractions={total_special_soundness}/30 violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
