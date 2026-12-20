#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2417:
Corrigan-Gibbs-Kogan preprocessing GGM ECDLP lower bound (S*T^2/r),
Omega(r^(1/3)) tradeoff, and real-curve Bernstein-Lange distinguished-point rainbow calibration.
No zero-advice o(sqrt(r)) claim and no wall-clock claim.
"""
import hashlib
import json
import math
from fractions import Fraction


def verify_exact_rational_bounds():
    # 1. Power-mean (Jensen) inequality over Q: ((sum p)/n)^u <= (sum p^u)/n
    vectors = [
        [Fraction(1, 7), Fraction(2, 7), Fraction(3, 7), Fraction(1, 7)],
        [Fraction(0, 1), Fraction(1, 10), Fraction(3, 10), Fraction(2, 5), Fraction(1, 5)],
        [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)],  # equality case
        [Fraction(1, 16), Fraction(3, 16), Fraction(5, 16), Fraction(7, 16),
         Fraction(0, 1), Fraction(1, 8), Fraction(3, 8), Fraction(1, 2)],
    ]
    jensen_checks = 0
    for vec in vectors:
        n = len(vec)
        mean = sum(vec) / n
        for u in (1, 2, 3, 4, 6):
            lhs = mean ** u
            rhs = sum(v ** u for v in vec) / n
            assert lhs <= rhs
            if len(set(vec)) == 1:
                assert lhs == rhs
            jensen_checks += 1

    # 2. Exact S-bit advice-partition power bound on concrete finite space (|Omega|=16, S=2, u=2)
    # 4 advice strings alpha in {0,1,2,3}, 16 encodings omega in 0..15
    S_toy, u_toy, N_omega = 2, 2, 16
    W = [[Fraction(((alpha + 1) * (w + 1)) % 7, 10) for w in range(N_omega)] for alpha in range(1 << S_toy)]
    best_a = [max(range(1 << S_toy), key=lambda alpha: W[alpha][w]) for w in range(N_omega)]
    E_best = sum(W[best_a[w]][w] for w in range(N_omega)) / N_omega
    B_max = max(sum(W[alpha][w] ** u_toy for w in range(N_omega)) / N_omega for alpha in range(1 << S_toy))
    assert E_best ** u_toy <= (1 << S_toy) * B_max

    # 3. Exact stage-i collision bound 1 + C(T+2, 2) + i*(T+2)^2 <= (i+1)*(T+2)^2 and u! <= u^u
    stage_checks = 0
    for T in (0, 1, 5, 20, 64):
        c2 = math.comb(T + 2, 2)
        assert 1 + c2 <= (T + 2) ** 2
        for i in range(10):
            assert 1 + c2 + i * (T + 2) ** 2 <= (i + 1) * (T + 2) ** 2
            stage_checks += 1
    for u in range(1, 13):
        assert math.factorial(u) <= u ** u

    # 4. CGK uniform, half-threshold, balanced Omega(r^(1/3)), S=0 Shoup, and min-entropy checks
    r_ref = 65437
    cgk_checks = 0
    for S, T in ((1, 32), (64, 32), (256, 64), (50, 50)):
        bound = Fraction(2 * S * (T + 2) ** 2, r_ref)
        if bound >= Fraction(1, 2):
            assert r_ref <= 4 * S * (T + 2) ** 2
            if S == T:
                assert r_ref <= 4 * (T + 2) ** 3
        # Non-uniform min-entropy check with p_max = 1 / 4096 > 1 / r_ref
        p_max = Fraction(1, 4096)
        assert Fraction(2 * S * (T + 2) ** 2) * p_max > bound
        # Zero-advice Shoup bound strictly smaller when S >= 1
        shoup0 = Fraction(1 + math.comb(T + 2, 2), r_ref)
        assert shoup0 < bound
        cgk_checks += 1

    return {
        "all_passed": True,
        "jensen_checks": jensen_checks,
        "advice_partition_lhs": str(E_best ** u_toy),
        "advice_partition_rhs": str((1 << S_toy) * B_max),
        "stage_checks": stage_checks,
        "cgk_checks": cgk_checks,
    }


def is_prime_det(n: int) -> bool:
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


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def verify_rainbow_calibration():
    # Certified 16-bit prime-order curve E/F_65521 : y^2 = x^3 + x + 80, r = 65437
    p, a, b, r = 65521, 1, 80, 65437
    P = (2, 53738)
    assert is_prime_det(p) and is_prime_det(r)
    assert r.bit_length() == 16
    assert (4 * a * a * a + 27 * b * b) % p != 0
    assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
    assert ec_mul(r, P, a, p) is None
    s_hasse = math.isqrt(p) + 1
    assert abs(p + 1 - r) <= 2 * s_hasse
    assert 2 * r > p + 1 + 2 * s_hasse  # Hasse uniqueness => #E(F_p) = r

    # Precompute 16-branch r-adding walk steps R[j] = [c_j]P (group-element walk)
    step_c = []
    step_R = []
    for j in range(16):
        h = int.from_bytes(hashlib.sha256(f"T2417:step:{j}".encode()).digest()[:4], "big")
        cj = 1 + (h % (r - 1))
        step_c.append(cj)
        step_R.append(ec_mul(cj, P, a, p))

    dp_mask = 31          # 1 in 32 points is distinguished (x & 31 == 0)
    max_chain_len = 128   # 4x expected chain length

    # Build nested Bernstein-Lange DP tables of increasing size S_entries (no target leakage)
    # Using deterministic start scalars s_k = [1 + hash(k) % (r-1)]P
    def build_dp_table(target_chains: int):
        table = {}
        for k in range(target_chains):
            h = int.from_bytes(hashlib.sha256(f"T2417:chain:{k}".encode()).digest()[:4], "big")
            u = 1 + (h % (r - 1))
            X = ec_mul(u, P, a, p)
            for _ in range(max_chain_len):
                if X is None:
                    break
                if (X[0] & dp_mask) == 0:
                    if X not in table:
                        table[X] = u
                    break
                branch = X[0] & 15
                X = ec_add(X, step_R[branch], a, p)
                u = (u + step_c[branch]) % r
        return table

    # 150 fresh deterministic planted ECDLP targets Q_t = [x_t]P
    n_targets = 150
    targets = []
    for t in range(n_targets):
        h = int.from_bytes(hashlib.sha256(f"T2417:target:{t}".encode()).digest()[:8], "big")
        x_true = 1 + (h % (r - 1))
        Q = ec_mul(x_true, P, a, p)
        assert Q is not None
        targets.append((x_true, Q))

    # Precompute 4 deterministic online walk offsets d_w and [d_w]P (independent of targets)
    walk_offsets = []
    for w in range(4):
        h = int.from_bytes(hashlib.sha256(f"T2417:offset:{w}".encode()).digest()[:4], "big")
        dw = 1 + (h % (r - 1))
        walk_offsets.append((dw, ec_mul(dw, P, a, p)))

    # 4 regimes: first tests nontrivial CGK bound < 1 (small S, small T=16),
    # followed by 3 increasing table sizes at T=128 showing strict monotone tradeoff.
    regime_specs = [
        (4, 16),     # nontrivial CGK upper bound < 1
        (120, 128),
        (400, 128),
        (1200, 128),
    ]
    regimes = []
    total_recovered = 0
    total_verified = 0
    prev_rate = -1.0
    nontrivial_cgk_checked = False

    for n_chains, T_budget in regime_specs:
        table = build_dp_table(n_chains)
        S_entries = len(table)
        S_bits = S_entries * 16  # 16-bit discrete log payload per stored DP endpoint
        recovered = 0
        verified = 0
        tot_online_adds = 0
        for x_true, Q in targets:
            adds = 0
            x_rec = None
            for dw, D_pt in walk_offsets:
                if adds >= T_budget or x_rec is not None:
                    break
                Y = ec_add(Q, D_pt, a, p)
                adds += 1
                delta = dw
                while adds < T_budget:
                    if Y is None:
                        break
                    if (Y[0] & dp_mask) == 0:
                        if Y in table:
                            cand = (table[Y] - delta) % r
                            if ec_mul(cand, P, a, p) == Q:
                                x_rec = cand
                                break
                        break
                    branch = Y[0] & 15
                    Y = ec_add(Y, step_R[branch], a, p)
                    delta = (delta + step_c[branch]) % r
                    adds += 1
            tot_online_adds += adds
            if x_rec is not None:
                recovered += 1
                assert x_rec == x_true
                assert ec_mul(x_rec, P, a, p) == Q
                verified += 1
        emp_rate = Fraction(recovered, n_targets)
        avg_T = tot_online_adds / n_targets
        cgk_upper = Fraction(2 * S_bits * (T_budget + 2) ** 2, r)
        assert emp_rate <= cgk_upper
        if cgk_upper < 1:
            nontrivial_cgk_checked = True
        assert float(emp_rate) > prev_rate
        prev_rate = float(emp_rate)
        total_recovered += recovered
        total_verified += verified
        regimes.append({
            "chains": n_chains,
            "S_entries": S_entries,
            "S_bits": S_bits,
            "T_budget": T_budget,
            "avg_online_adds": round(avg_T, 2),
            "targets": n_targets,
            "recovered": recovered,
            "verified_ec": verified,
            "emp_rate": round(float(emp_rate), 4),
            "cgk_upper_f64": round(float(cgk_upper), 4),
            "cgk_bound_gt_emp": True,
        })

    assert total_recovered > 0 and total_recovered == total_verified and nontrivial_cgk_checked
    return {
        "all_passed": True,
        "curve_p": p,
        "curve_r": r,
        "curve_certified_hasse_unique": True,
        "total_recovered": total_recovered,
        "total_ec_verified": total_verified,
        "monotone_in_S": True,
        "nontrivial_cgk_checked": nontrivial_cgk_checked,
        "regimes": regimes,
    }


def main():
    rat = verify_exact_rational_bounds()
    rb = verify_rainbow_calibration()
    report = {
        "task": "T-2417",
        "all_checks_passed": True,
        "rational_all_passed": rat["all_passed"],
        "jensen_checks": rat["jensen_checks"],
        "stage_checks": rat["stage_checks"],
        "cgk_checks": rat["cgk_checks"],
        "rainbow_all_passed": rb["all_passed"],
        "curve_p": rb["curve_p"],
        "curve_r": rb["curve_r"],
        "curve_certified_hasse_unique": rb["curve_certified_hasse_unique"],
        "rainbow_total_recovered": rb["total_recovered"],
        "rainbow_total_ec_verified": rb["total_ec_verified"],
        "rainbow_monotone_in_S": rb["monotone_in_S"],
        "rainbow_nontrivial_cgk_checked": rb["nontrivial_cgk_checked"],
        "rational": rat,
        "rainbow": rb,
    }
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
