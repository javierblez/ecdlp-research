#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8434:
BSGS space-time trade-off T*M=N and optimal table multiplier alpha*=1/sqrt(2).

Explicit inline prime-order j=0 curves E: y^2 = x^3 + B over F_p:
  1. p=257989,  N=258631  (~2^18), B=10, G=(3,95873)
  2. p=1448449, N=1446043 (~2^20), B=13, G=(1,97737)
  3. p=3607447, N=3609469 (~2^22), B=5,  G=(2,2897078)
The verifier certifies p,N prime (deterministic 64-bit Miller-Rabin), G on
curve, and unreduced [N]G=O, [N-1]G=-G.

For each curve and each alpha in {0.25, 0.5, 1/sqrt(2), 1.0, 2.0, 4.0}:
  M = ceil(alpha * sqrt(N)), precompute baby table {jG: j=0..M-1}, giant
  step -M G, and for 600 deterministic SHA-256 seeded random ECDLP instances
  Q=[k]G count exact group additions M (baby steps) + g (giant steps until
  collision), verify recovered k equals k and kG=Q, and compare the mean
  operation count to theoretical (alpha + 1/(2*alpha))*sqrt(N).  (600 trials
  per curve/alpha exceeds the >=60 minimum to reduce Monte Carlo error.)

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only;
no ECDLP complexity or cryptographic security claim beyond finite BSGS
operation counts.
"""
import hashlib
import json
import math

CURVES = [
    (1, 257989, 258631, 10, (3, 95873)),
    (2, 1448449, 1446043, 13, (1, 97737)),
    (3, 3607447, 3609469, 5, (2, 2897078)),
]
ALPHAS = [0.25, 0.5, 1.0 / math.sqrt(2.0), 1.0, 2.0, 4.0]
ALPHA_LABELS = ["0.25", "0.5", "inv_sqrt2", "1.0", "2.0", "4.0"]
TRIALS = 600
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def is_prime_64(n):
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


def ec_neg_mod(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p, B):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, B):
    acc = None
    cur = P
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, p, B)
        cur = ec_add(cur, cur, p, B)
        k >>= 1
    return acc


def main():
    violations = 0
    out = {
        "task_id": "T-8434",
        "curves_tested": len(CURVES),
        "trials_per_curve_alpha": TRIALS,
        "alphas_str": ",".join(ALPHA_LABELS),
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    all_curve_certs_ok = True
    all_trials_verified = True
    all_errors_within_5pct = True
    total_trials = 0
    total_verified = 0
    total_additions = 0
    for cidx, (cid, p, N, B, G) in enumerate(CURVES):
        p_ok = is_prime_64(p)
        N_ok = is_prime_64(N)
        g_on = (G[1] * G[1] - (pow(G[0], 3, p) + B)) % p == 0
        nG_O = ec_mul(N, G, p, B) is None
        nm1 = ec_mul(N - 1, G, p, B) == ec_neg_mod(G, p)
        hasse_ok = 2 * N > p + 1 + 2 * math.isqrt(p)
        cert_ok = p_ok and N_ok and g_on and nG_O and nm1 and hasse_ok
        if not cert_ok:
            all_curve_certs_ok = False
            violations += 1
        sqrtN = math.sqrt(N)
        ks = [
            1 + (int.from_bytes(
                hashlib.sha256(f"T-8434:c{cid}:{i}".encode("ascii")).digest(),
                "big",
            ) % (N - 1))
            for i in range(TRIALS)
        ]
        Qs = [ec_mul(k, G, p, B) for k in ks]
        out[f"c{cidx}_p"] = p
        out[f"c{cidx}_N"] = N
        out[f"c{cidx}_B"] = B
        out[f"c{cidx}_cert_ok"] = cert_ok
        curve_errors_ok = True
        means_for_alpha = {}
        for aidx, (alpha, label) in enumerate(zip(ALPHAS, ALPHA_LABELS)):
            M = max(1, int(math.ceil(alpha * sqrtN)))
            table = {None: 0}
            cur = G
            for j in range(1, M):
                table[cur] = j
                cur = ec_add(cur, G, p, B)
            MG = ec_mul(M, G, p, B)
            step = ec_neg_mod(MG, p)
            giant_sum = 0
            verified = 0
            for k, Q in zip(ks, Qs):
                cur = Q
                g = 0
                while cur not in table:
                    cur = ec_add(cur, step, p, B)
                    g += 1
                j = table[cur]
                krec = (j + M * g) % N
                if krec == k and ec_mul(krec, G, p, B) == Q:
                    verified += 1
                else:
                    all_trials_verified = False
                    violations += 1
                giant_sum += g
                total_trials += 1
                total_verified += 1 if (krec == k and ec_mul(krec, G, p, B) == Q) else 0
                total_additions += M + g
            mean_ops = M + giant_sum / TRIALS
            theo_ops = (alpha + 1.0 / (2.0 * alpha)) * sqrtN
            rel_err = mean_ops / theo_ops - 1.0
            if abs(rel_err) > 0.05:
                all_errors_within_5pct = False
                curve_errors_ok = False
            means_for_alpha[label] = mean_ops
            prefix = f"c{cidx}_a{aidx}"
            out[f"{prefix}_alpha_label"] = label
            out[f"{prefix}_M"] = M
            out[f"{prefix}_verified_ok"] = verified
            out[f"{prefix}_mean_ops"] = round(mean_ops, 4)
            out[f"{prefix}_theoretical_ops"] = round(theo_ops, 4)
            out[f"{prefix}_relative_error_pct"] = round(rel_err * 100.0, 4)
        out[f"c{cidx}_all_alpha_errors_within_5pct_ok"] = curve_errors_ok
        # Find measured minimum and alpha* vs alpha=1 savings.
        min_label = min(means_for_alpha, key=lambda lab: means_for_alpha[lab])
        savings = 1.0 - means_for_alpha["inv_sqrt2"] / means_for_alpha["1.0"]
        out[f"c{cidx}_measured_min_alpha_label"] = min_label
        out[f"c{cidx}_alpha_star_beats_alpha1_savings_pct"] = round(savings * 100.0, 4)
        out[f"c{cidx}_alpha_star_strictly_better_ok"] = (
            means_for_alpha["inv_sqrt2"] < means_for_alpha["1.0"]
            and min_label == "inv_sqrt2"
        )

    out["all_curve_certificates_ok"] = all_curve_certs_ok
    out["all_trials_verified_ok"] = all_trials_verified
    out["total_trials"] = total_trials
    out["total_trials_verified"] = total_verified
    out["total_counted_additions"] = total_additions
    out["all_alpha_errors_within_5pct_ok"] = all_errors_within_5pct
    out["all_alpha_star_strictly_minimum_ok"] = all(
        out[f"c{cidx}_alpha_star_strictly_better_ok"] for cidx in range(len(CURVES))
    )
    out["hypothesis_supported"] = (
        violations == 0
        and all_curve_certs_ok
        and all_trials_verified
        and all_errors_within_5pct
        and out["all_alpha_star_strictly_minimum_ok"]
    )
    out["violations"] = violations
    out["ok"] = violations == 0
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8434 BSGS space-time trade-off verifier: 3 prime-order curves x 6 alphas x 600 trials.")
    for cidx, (cid, p, N, B, G) in enumerate(CURVES):
        print(
            f"c{cidx} N={N}: alpha* savings vs alpha=1 = "
            f"{out[f'c{cidx}_alpha_star_beats_alpha1_savings_pct']}%, "
            f"errors_ok={out[f'c{cidx}_all_alpha_errors_within_5pct_ok']}"
        )
    print(f"total verified={total_verified}/{total_trials}, hypothesis_supported={out['hypothesis_supported']}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
