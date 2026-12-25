#!/usr/bin/env python3
"""Pure-stdlib deterministic benchmark for T-9003:
ECDSA LSB vs. MSB l-bit nonce leakage equivalence in Kannan-embedded HNP LLL
recovery over prime group order r = 2^64 - 59 = 18446744073709551557.

Uses exact integral LLL (de Weger / Cohen Algorithm 2.6.7 with delta = 99/100,
zero floating-point drift) on the centered (m + 2)-dimensional Kannan-embedded
HNP lattice for l in {8, 12, 16} with m = ceil(1.35 * 64 / l) in {11, 8, 6},
running 20 seeded trials each of MSB leakage and LSB leakage reduced via
2^{-l} mod r.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON on stdout and full
summary table + timings on stderr.
"""
import json
import math
import random
import sys
import time

SEED = 9003
R = (1 << 64) - 59  # 18446744073709551557
N_BITS = 64
N_TRIALS = 20
L_VALUES = (8, 12, 16)
DELTA_NUM = 99
DELTA_DEN = 100


def is_prime_deterministic_64(n):
    """Deterministic Miller-Rabin for all 64-bit integers (12 prime bases)."""
    if n < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in bases:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in bases:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def dot(u, v):
    total = 0
    for a, b in zip(u, v):
        total += a * b
    return total


def round_div(num, den):
    """Exact nearest-integer division (half away from zero/ties to nearest)."""
    if den < 0:
        num = -num
        den = -den
    q, rem = divmod(abs(num), den)
    if 2 * rem >= den:
        q += 1
    return -q if num < 0 else q


def lll_integral(basis, delta_num=DELTA_NUM, delta_den=DELTA_DEN):
    """Exact integral LLL reduction (de Weger 1987 / Cohen Alg. 2.6.7).

    Maintains Gram-Schmidt determinants d[0..n] (d[0]=1) and scaled
    projections lam[i][j] = d[j+1] * mu_{i,j} as exact Python integers.
    Zero floating-point arithmetic, 100% deterministic.
    """
    n = len(basis)
    b = [list(row) for row in basis]
    m = len(b[0])

    d = [1] * (n + 1)
    lam = [[0] * n for _ in range(n)]

    # Incremental Gram-Schmidt initialization
    for i in range(n):
        for j in range(i + 1):
            u = dot(b[i], b[j])
            for k in range(j):
                u = (d[k + 1] * u - lam[i][k] * lam[j][k]) // d[k]
            if j < i:
                lam[i][j] = u
            else:
                d[i + 1] = u

    def red(k, l):
        if 2 * abs(lam[k][l]) > d[l + 1]:
            q = round_div(lam[k][l], d[l + 1])
            bk = b[k]
            bl = b[l]
            for c in range(m):
                bk[c] -= q * bl[c]
            lam[k][l] -= q * d[l + 1]
            for i in range(l):
                lam[k][i] -= q * lam[l][i]

    def swap(k):
        b[k], b[k - 1] = b[k - 1], b[k]
        for j in range(k - 1):
            lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
        l_val = lam[k][k - 1]
        B_val = (d[k - 1] * d[k + 1] + l_val * l_val) // d[k]
        for i in range(k + 1, n):
            t = lam[i][k]
            lam[i][k] = (d[k + 1] * lam[i][k - 1] - l_val * t) // d[k]
            lam[i][k - 1] = (B_val * t + l_val * lam[i][k]) // d[k + 1]
        d[k] = B_val

    k = 1
    while k < n:
        red(k, k - 1)
        # Lovasz condition: delta * d[k]^2 <= d[k-1]*d[k+1] + lam[k][k-1]^2
        lhs = delta_num * d[k] * d[k]
        rhs = delta_den * (d[k - 1] * d[k + 1] + lam[k][k - 1] * lam[k][k - 1])
        if lhs > rhs:
            swap(k)
            k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                red(k, l)
            k += 1

    return b


def build_kannan_hnp_basis(T_list, A_list, r, half_bound):
    """Build exact integer (m + 2)-dimensional centered Kannan HNP basis.

    Equations: T_i * alpha - A_i == e_i (mod r), with |e_i| <= half_bound = K.
    Target vector (scaled by r to stay all-integer):
      v = (r*e_0, ..., r*e_{m-1}, alpha*K, r*K)
    with every entry bounded in magnitude by r*K.
    """
    m = len(T_list)
    dim = m + 2
    r2 = r * r
    basis = []
    for i in range(m):
        row = [0] * dim
        row[i] = r2
        basis.append(row)
    row_t = [r * t for t in T_list] + [half_bound, 0]
    row_a = [(-r * a) for a in A_list] + [0, r * half_bound]
    basis.append(row_t)
    basis.append(row_a)
    return basis


def solve_hnp_kannan(T_list, A_list, r, l_bits, sigs_check):
    """Run exact integral LLL (delta=0.99) and recover candidate alpha in [1, r-1]."""
    half_bound = 1 << (N_BITS - l_bits - 1)
    basis = build_kannan_hnp_basis(T_list, A_list, r, half_bound)
    red_basis = lll_integral(basis, DELTA_NUM, DELTA_DEN)

    target_last = r * half_bound
    m = len(T_list)
    for vec in red_basis:
        last = vec[m + 1]
        if last == target_last or last == -target_last:
            sign = 1 if last == target_last else -1
            if vec[m] % half_bound == 0:
                cand = (sign * (vec[m] // half_bound)) % r
                if cand != 0 and sigs_check(cand):
                    return cand
    return None


def sample_ecdsa_instance(rng, r, m):
    """Generate private key alpha and m ECDSA signature tuples (h_i, r_i, s_i, k_i)."""
    alpha = rng.randrange(1, r)
    sigs = []
    for _ in range(m):
        while True:
            k = rng.randrange(1, r)
            h = rng.randrange(1, r)
            r_sig = rng.randrange(1, r)
            s = (pow(k, -1, r) * (h + r_sig * alpha)) % r
            if s != 0:
                sigs.append((h, r_sig, s, k))
                break
    return alpha, sigs


def run_msb_trial(alpha, sigs, r, l_bits):
    """l-bit MSB nonce leakage: k_i = a_i + k_tilde_i, 0 <= k_tilde_i < 2^(64-l)."""
    shift = N_BITS - l_bits
    half_bound = 1 << (shift - 1)
    bound = 1 << shift
    T_list = []
    A_list = []
    a_known = []
    for h, r_sig, s, k in sigs:
        inv_s = pow(s, -1, r)
        t_i = (inv_s * r_sig) % r
        u_i = (-inv_s * h) % r
        a_i = (k >> shift) << shift
        a_known.append((t_i, u_i, a_i))
        T_list.append(t_i)
        A_list.append((u_i + a_i + half_bound) % r)

    def check_alpha(cand):
        for t_i, u_i, a_i in a_known:
            k_rec = (t_i * cand - u_i) % r
            if not (0 <= k_rec - a_i < bound):
                return False
        return True

    rec = solve_hnp_kannan(T_list, A_list, r, l_bits, check_alpha)
    return rec == alpha


def run_lsb_trial(alpha, sigs, r, l_bits):
    """l-bit LSB nonce leakage: k_i = 2^l * k'_i + c_i, reduced via 2^{-l} mod r."""
    shift = N_BITS - l_bits
    mask = (1 << l_bits) - 1
    inv_2l = pow(1 << l_bits, -1, r)
    half_bound = 1 << (shift - 1)
    bound = 1 << shift
    T_list = []
    A_list = []
    c_known = []
    for h, r_sig, s, k in sigs:
        inv_s = pow(s, -1, r)
        t_i = (inv_s * r_sig) % r
        u_i = (-inv_s * h) % r
        c_i = k & mask
        c_known.append((t_i, u_i, c_i))
        T_i = (inv_2l * t_i) % r
        A_i = (inv_2l * (u_i + c_i) + half_bound) % r
        T_list.append(T_i)
        A_list.append(A_i)

    def check_alpha(cand):
        for t_i, u_i, c_i in c_known:
            k_rec = (t_i * cand - u_i) % r
            if (k_rec & mask) != c_i or (k_rec >> l_bits) >= bound:
                return False
        return True

    rec = solve_hnp_kannan(T_list, A_list, r, l_bits, check_alpha)
    return rec == alpha


def main():
    t0 = time.perf_counter()
    violations = 0

    r_prime = is_prime_deterministic_64(R)
    r_exact = (R == 18446744073709551557 and R == (1 << 64) - 59)
    if not (r_prime and r_exact):
        violations += 1

    out = {
        "task": "T-9003",
        "seed": SEED,
        "r_str": str(R),
        "r_prime_ok": r_prime,
        "r_exact_ok": r_exact,
        "lll_delta_num": DELTA_NUM,
        "lll_delta_den": DELTA_DEN,
        "trials_per_mode": N_TRIALS,
        "all_msb_ge_85pct_ok": True,
        "all_lsb_ge_85pct_ok": True,
        "all_parity_within_10pct_ok": True,
        "no_general_ecdlp_security_claim": True,
    }

    print(
        "| l | m | dim | MSB recovered | MSB rate | LSB recovered | LSB rate | |MSB-LSB| | time (s) | pass |",
        file=sys.stderr,
    )
    print(
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
        file=sys.stderr,
    )

    total_msb_ok = 0
    total_lsb_ok = 0
    total_trials_each = 0

    for l_bits in L_VALUES:
        tl = time.perf_counter()
        # Exact ceiling of 1.35 * 64 / l = (135 * 64) / (100 * l)
        m_sigs = (135 * N_BITS + 100 * l_bits - 1) // (100 * l_bits)
        dim = m_sigs + 2

        rng_msb = random.Random(SEED * 100 + l_bits * 2 + 0)
        rng_lsb = random.Random(SEED * 100 + l_bits * 2 + 1)

        msb_ok = 0
        for _ in range(N_TRIALS):
            alpha, sigs = sample_ecdsa_instance(rng_msb, R, m_sigs)
            if run_msb_trial(alpha, sigs, R, l_bits):
                msb_ok += 1

        lsb_ok = 0
        for _ in range(N_TRIALS):
            alpha, sigs = sample_ecdsa_instance(rng_lsb, R, m_sigs)
            if run_lsb_trial(alpha, sigs, R, l_bits):
                lsb_ok += 1

        msb_rate = round(msb_ok / N_TRIALS, 4)
        lsb_rate = round(lsb_ok / N_TRIALS, 4)
        diff_rate = round(abs(msb_rate - lsb_rate), 4)
        msb_pass = (msb_ok * 100 >= 85 * N_TRIALS)
        lsb_pass = (lsb_ok * 100 >= 85 * N_TRIALS)
        parity_pass = (abs(msb_ok - lsb_ok) * 100 <= 10 * N_TRIALS)
        level_ok = msb_pass and lsb_pass and parity_pass

        if not msb_pass:
            out["all_msb_ge_85pct_ok"] = False
            violations += 1
        if not lsb_pass:
            out["all_lsb_ge_85pct_ok"] = False
            violations += 1
        if not parity_pass:
            out["all_parity_within_10pct_ok"] = False
            violations += 1

        total_msb_ok += msb_ok
        total_lsb_ok += lsb_ok
        total_trials_each += N_TRIALS

        out.update({
            f"l{l_bits}_m": m_sigs,
            f"l{l_bits}_dim": dim,
            f"l{l_bits}_msb_ok": msb_ok,
            f"l{l_bits}_lsb_ok": lsb_ok,
            f"l{l_bits}_msb_rate": msb_rate,
            f"l{l_bits}_lsb_rate": lsb_rate,
            f"l{l_bits}_abs_diff": diff_rate,
            f"l{l_bits}_parity_ok": parity_pass,
            f"l{l_bits}_ok": level_ok,
        })
        elapsed_l = time.perf_counter() - tl
        print(
            f"| {l_bits} | {m_sigs} | {dim} | {msb_ok}/{N_TRIALS} | {msb_rate*100:.1f}% | "
            f"{lsb_ok}/{N_TRIALS} | {lsb_rate*100:.1f}% | {diff_rate*100:.1f}% | "
            f"{elapsed_l:.3f} | {level_ok} |",
            file=sys.stderr,
        )

    ok = (
        violations == 0
        and r_prime
        and r_exact
        and out["all_msb_ge_85pct_ok"]
        and out["all_lsb_ge_85pct_ok"]
        and out["all_parity_within_10pct_ok"]
    )
    out.update({
        "total_msb_recovered": total_msb_ok,
        "total_lsb_recovered": total_lsb_ok,
        "total_trials_per_mode": total_trials_each,
        "overall_msb_rate": round(total_msb_ok / total_trials_each, 4),
        "overall_lsb_rate": round(total_lsb_ok / total_trials_each, 4),
        "hypothesis_verdict": "verified" if ok else "falsified",
        "violations": violations,
        "ok": ok,
    })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9003 in {elapsed:.3f}s; MSB={total_msb_ok}/{total_trials_each}, "
        f"LSB={total_lsb_ok}/{total_trials_each}, verdict={out['hypothesis_verdict']}, "
        f"violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
