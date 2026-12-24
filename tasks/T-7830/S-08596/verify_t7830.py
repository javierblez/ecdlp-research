#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for ECDLP.R985.H1.

Part 1: exhaustively checks Stinson's cyclic split-window theorem for all
even-cardinality subsets of {0..2m-1} for m = 1..7 (all t = 0..m), including
exact t/t split and bitVal additivity.
Part 2: checks MITM collision identities on two inline synthetic prime-order
curves and runs deterministic cyclic-window MITM recovery for all weight-4
8-bit secrets (70 per curve), verifying 100% recovery [s]P = Q.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json
import math


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def ec_add(P, Q, a, p):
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


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def bit_val_subset(subset):
    return sum(1 << i for i in subset)


def cyclic_window_bits(m, j):
    return set(range(j, j + m))


def main():
    violations = 0

    # ---------- Part 1: exhaustive Stinson cyclic split-window check ----------
    combin_subsets_checked = 0
    combin_split_witnesses = 0
    combin_m_max = 7
    for m in range(1, combin_m_max + 1):
        universe = list(range(2 * m))
        for mask in range(1 << (2 * m)):
            subset = {i for i in range(2 * m) if (mask >> i) & 1}
            if len(subset) % 2 != 0:
                continue
            combin_subsets_checked += 1
            t = len(subset) // 2
            found = False
            for j in range(m + 1):
                W = cyclic_window_bits(m, j)
                inter = subset & W
                diff = subset - W
                if len(inter) == t and len(diff) == t and \
                        bit_val_subset(subset) == bit_val_subset(inter) + bit_val_subset(diff):
                    found = True
                    break
            if found:
                combin_split_witnesses += 1
            else:
                violations += 1

    # ---------- Part 2: synthetic curves, MITM identity & recovery ----------
    curves = [
        # (p, a, b, r, P) inline synthetic prime-order subgroups
        (1009, 1, 8, 251, (1, 162)),
        (1013, 1, 3, 257, (6, 998)),
    ]
    curves_checked = 0
    mitm_identity_checks = 0
    mitm_recovery_checks = 0
    mitm_recoveries = 0
    all_mitm_identity_ok = True
    all_mitm_recovery_ok = True

    for p, a, b, r, P in curves:
        if not is_prime(p) or not is_prime(r):
            violations += 1
        if (4 * a * a * a + 27 * b * b) % p == 0:
            violations += 1
        if (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p != 0:
            violations += 1
        if ec_mul(r, P, a, p) is not None:
            violations += 1
        curves_checked += 1

        # MITM collision identity on all subsets of Fin 4 for windows of m=2.
        n = 4
        m = n // 2
        for mask in range(1 << n):
            S = {i for i in range(n) if (mask >> i) & 1}
            Q = ec_mul(bit_val_subset(S), P, a, p)
            for j in range(m + 1):
                W = cyclic_window_bits(m, j)
                inter = S & W
                diff = S - W
                mitm_identity_checks += 1
                lhs = ec_add(Q, ec_mul(bit_val_subset(diff), (P[0], (-P[1]) % p), a, p), a, p)
                rhs = ec_mul(bit_val_subset(inter), P, a, p)
                if lhs != rhs:
                    violations += 1
                    all_mitm_identity_ok = False

        # Actual deterministic cyclic-window MITM recovery for weight-4
        # 8-bit secrets s in [0, r): n=8, m=4, t=2, scan j=0..m and match
        # Q - bitVal(R)P against bitVal(L)P with |L|=|R|=2 in W_j/complement.
        n8 = 8
        m4 = n8 // 2
        secrets = [bit_val_subset(S) for mask in range(1 << n8)
                   if mask.bit_count() == 4
                   for S in [{i for i in range(n8) if (mask >> i) & 1}]
                   if bit_val_subset(S) < r]
        secrets.sort()
        for s in secrets:
            Q = ec_mul(s, P, a, p)
            recovered = None
            for j in range(m4 + 1):
                W = cyclic_window_bits(m4, j)
                comp = set(range(n8)) - W
                Wlist = sorted(W)
                Clist = sorted(comp)
                table = {}
                from itertools import combinations
                for L in combinations(Wlist, 2):
                    valL = bit_val_subset(L)
                    table[ec_mul(valL, P, a, p)] = valL
                for R in combinations(Clist, 2):
                    valR = bit_val_subset(R)
                    neg_valR = ec_mul(valR, (P[0], (-P[1]) % p), a, p)
                    target = ec_add(Q, neg_valR, a, p)
                    if target in table:
                        cand = table[target] + valR
                        if cand < r and ec_mul(cand, P, a, p) == Q:
                            recovered = cand
                            break
                if recovered is not None:
                    break
            mitm_recovery_checks += 1
            if recovered == s:
                mitm_recoveries += 1
            else:
                violations += 1
                all_mitm_recovery_ok = False

    out = {
        "ok": violations == 0,
        "violations": violations,
        "combin_m_max": combin_m_max,
        "combin_subsets_checked": combin_subsets_checked,
        "combin_split_witnesses": combin_split_witnesses,
        "curves_checked": curves_checked,
        "mitm_identity_checks": mitm_identity_checks,
        "mitm_recovery_checks": mitm_recovery_checks,
        "mitm_recoveries": mitm_recoveries,
        "all_mitm_identity_ok": all_mitm_identity_ok,
        "all_mitm_recovery_ok": all_mitm_recovery_ok,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-7830 H1 verifier: Stinson cyclic split windows and MITM calibration.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
