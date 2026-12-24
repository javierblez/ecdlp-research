#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8414:
ECDSA biased-nonce LLL/CVP lattice recovery threshold vs. d-bit leakage and
signature count m on an explicit 64-bit prime-order curve.

Explicit curve (all parameters inline):
  p = 11930344961966883721 (64-bit prime)
  n = 11930344965350747191 (64-bit prime, exact group order)
  E: y^2 = x^3 + 7 over F_p
  G = (1, 7421969405832323120), order n.
Exact order certificate: p prime, n prime, E smooth, G on E(nonzero),
unreduced [n]G = O and [n-1]G = -G; n > p? Here #E lies in
[p+1-2sqrt(p), p+1+2sqrt(p)] and n divides #E (G has prime order n) with
2n above Hasse bound, so #E=n.  Also n > 2*sqrt(p)+? checked; no 2*(p+1+2sqrt p)<2n? #E<2n by bound.

For leakage levels l in {4,6,8}, pairs (l,m) test both sides of the
information-theoretic threshold in log2(n) (~63.371 bits):
  below: m*l <= 0.85*log2(n): (4,13),(6,8),(8,6) -> 52,48,48 bits;
  above: m*l >= 1.35*log2(n): (4,22),(6,15),(8,11) -> 88,90,88 bits.
For each (l,m) pair, 20 deterministic seeded trials generate a fresh secret
d in [1,n-1], public key Q=[d]G, and m valid ECDSA signatures
(r_i,s_i,h_i) whose nonces satisfy 0 < k_i < n/2^l (top l bits zero):
  k_i = s_i^{-1}(h_i + d r_i) mod n,
  r_i = x([k_i]G) mod n.
Every signature is independently verified via
  [s_i^{-1} h_i]G + [s_i^{-1} r_i]Q = [k_i]G and x-coordinate = r_i.

Hidden Number Problem equations:
  t_i = s_i^{-1} r_i mod n,  u_i = s_i^{-1} h_i mod n,
  k_i = t_i d + u_i - q_i n with 0 < k_i < B = n//2^l.
Center y_i = k_i - B//2, so |y_i| ~ B/2.  Build the (m+2)-dimensional
Kannan-embedded HNP basis with S=2^l, W=(n//S)*S:
  m rows:   (n*S e_i, 0, 0)
  row m:    (t_1*S,...,t_m*S, 1, 0)
  row m+1:  ((u_1-C)*S,...,(u_m-C)*S, 0, W),  C=B//2.
Run exact rational/integer LLL with delta=99/100 (exact Fraction
Gram-Schmidt and incremental size reduction/swaps; no floating point in
LLL).  A reduced row with last coordinate +/-W and coordinate m equal +/-d
(or its negative) yields candidate d = (a*c) mod n; accept only if
[candidate]G = Q.  Exact reduced-basis size/Lovasz conditions are
rechecked independently by rational Gram-Schmidt for every trial.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental finite test
only; does not prove a general o(sqrt(n)) ECDLP or security claim.
"""
import hashlib
import json
import math
from fractions import Fraction

P = 11930344961966883721
N = 11930344965350747191
B_CURVE = 7
G = (1, 7421969405832323120)
TRIALS = 20
DELTA = Fraction(99, 100)
TEST_PAIRS = [(4, 13), (4, 22), (6, 8), (6, 15), (8, 6), (8, 11)]


def is_prime_64(n):
    """Deterministic Miller-Rabin for n < 2^64."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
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


def ec_add(Pt, Qt, p=P):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, Pt, p=P):
    acc = None
    cur = Pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return acc


def det_scalar(label, mod):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (mod - 1))


def nearest_int(q):
    num, den = q.numerator, q.denominator
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((2 * (-num) + den) // (2 * den))


def initial_gs(B):
    n = len(B)
    m = len(B[0])
    bstar = []
    mu = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    Bn = [Fraction(0) for _ in range(n)]
    for i in range(n):
        row = [Fraction(x) for x in B[i]]
        v = row[:]
        for j in range(i):
            num = sum(row[k] * bstar[j][k] for k in range(m))
            mu[i][j] = num / Bn[j]
            for k in range(m):
                v[k] -= mu[i][j] * bstar[j][k]
        bstar.append(v)
        Bn[i] = sum(x * x for x in v)
    return mu, Bn


def lll_reduce(B, delta=DELTA):
    n = len(B)
    m = len(B[0])
    b = [list(map(int, row)) for row in B]
    mu, Bn = initial_gs(b)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = nearest_int(mu[k][j])
                if q:
                    for idx in range(m):
                        b[k][idx] -= q * b[j][idx]
                    for l in range(j):
                        mu[k][l] -= q * mu[j][l]
                    mu[k][j] -= q
        if Bn[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * Bn[k - 1]:
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            for j in range(k - 1):
                mu[k][j], mu[k - 1][j] = mu[k - 1][j], mu[k][j]
            nu = mu[k][k - 1]
            Bk = Bn[k]
            Bkm1 = Bn[k - 1]
            Bnew = Bk + nu * nu * Bkm1
            mu_new = nu * Bkm1 / Bnew
            mu[k][k - 1] = mu_new
            Bn[k] = Bkm1 * Bk / Bnew
            Bn[k - 1] = Bnew
            for l in range(k + 1, n):
                a = mu[l][k - 1]
                c = mu[l][k]
                mu[l][k - 1] = a * mu_new + c * (1 - nu * mu_new)
                mu[l][k] = a - c * nu
            k = max(k - 1, 1)
    return b


def lll_reduced_ok(B, delta=DELTA):
    mu, Bn = initial_gs(B)
    n = len(B)
    for i in range(n):
        if Bn[i] <= 0:
            return False
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                return False
        if i >= 1:
            if Bn[i] < (delta - mu[i][i - 1] * mu[i][i - 1]) * Bn[i - 1]:
                return False
    return True


def build_basis(ts, us, l, n=N):
    S = 1 << l
    m = len(ts)
    B = n // S
    center = B // 2
    W = B * S
    basis = []
    for i in range(m):
        row = [0] * (m + 2)
        row[i] = n * S
        basis.append(row)
    row_t = [ts[i] * S for i in range(m)] + [1, 0]
    row_u = [(us[i] - center) * S for i in range(m)] + [0, W]
    basis.append(row_t)
    basis.append(row_u)
    return basis, W


def gen_trial(l, m, trial):
    S = 1 << l
    B = N // S
    d = det_scalar(f"T-8414:d:{l}:{m}:{trial}", N)
    Q = ec_mul(d, G)
    hs = []
    ks = []
    rs = []
    ss = []
    ts = []
    us = []
    ctr = 0
    while len(ts) < m:
        h = int.from_bytes(
            hashlib.sha256(f"T-8414:h:{l}:{m}:{trial}:{ctr}".encode("ascii")).digest(),
            "big",
        ) % N
        k = 1 + (
            int.from_bytes(
                hashlib.sha256(f"T-8414:k:{l}:{m}:{trial}:{ctr}".encode("ascii")).digest(),
                "big",
            ) % (B - 1)
        )
        ctr += 1
        if k >= B:
            continue
        R = ec_mul(k, G)
        if R is None:
            continue
        r = R[0] % N
        if r == 0:
            continue
        s = (pow(k, -1, N) * (h + d * r)) % N
        if s == 0:
            continue
        inv_s = pow(s, -1, N)
        t = (inv_s * r) % N
        u = (inv_s * h) % N
        hs.append(h)
        ks.append(k)
        rs.append(r)
        ss.append(s)
        ts.append(t)
        us.append(u)
    # Verify HNP/scalar relations and all ECDSA signatures via public Q.
    hnp_ok = all(
        (d * ts[i] + us[i] - ks[i]) % N == 0 for i in range(m)
    )
    nonce_bound_ok = all(k * S < N for k in ks)
    sig_valid = 0
    for i in range(m):
        w = pow(ss[i], -1, N)
        u1 = (w * hs[i]) % N
        u2 = (w * rs[i]) % N
        Rcheck = ec_add(ec_mul(u1, G), ec_mul(u2, Q))
        if Rcheck is not None and (Rcheck[0] % N) == rs[i]:
            sig_valid += 1
    secret_pub_ok = (Q is not None and ec_mul(d, G) == Q)
    return d, Q, ts, us, hnp_ok, nonce_bound_ok, sig_valid, secret_pub_ok


def solve_trial(ts, us, l, Q):
    basis, W = build_basis(ts, us, l, N)
    red = lll_reduce(basis, DELTA)
    reduced_ok = lll_reduced_ok(red, DELTA)
    found = []
    m = len(ts)
    for row in red:
        last = row[-1]
        if last == 0 or last % W != 0:
            continue
        c = last // W
        if c not in (1, -1):
            continue
        a = row[m]
        cand = (a * c) % N
        if 0 < cand < N and ec_mul(cand, G) == Q:
            found.append(cand)
    return found, reduced_ok


def main():
    violations = 0
    log2_n = math.log2(N)
    below_limit = 0.85 * log2_n
    above_limit = 1.35 * log2_n

    p_prime = is_prime_64(P)
    n_prime = is_prime_64(N)
    disc = (27 * B_CURVE * B_CURVE) % P
    g_on = (G[1] * G[1] - (G[0] ** 3 + B_CURVE)) % P == 0
    g_nonzero = G != (0, 1) and True
    nG_O = ec_mul(N, G) is None
    nm1G_negG = ec_mul(N - 1, G) == (G[0], (-G[1]) % P)
    hasse_ok = N > P + 1 and 2 * N > P + 1 + 2 * math.isqrt(P)
    curve_ok = (
        p_prime and n_prime and disc != 0 and g_on
        and nG_O and nm1G_negG and hasse_ok
    )
    if not curve_ok:
        violations += 1

    out = {
        "task_id": "T-8414",
        "p_hex": hex(P),
        "n_hex": hex(N),
        "b_curve": B_CURVE,
        "Gx_hex": hex(G[0]),
        "Gy_hex": hex(G[1]),
        "p_bits": P.bit_length(),
        "n_bits": N.bit_length(),
        "log2_n": round(log2_n, 6),
        "below_limit_bits": round(below_limit, 4),
        "above_limit_bits": round(above_limit, 4),
        "p_prime_64bit_ok": p_prime,
        "n_prime_64bit_ok": n_prime,
        "curve_discriminant_nonzero": disc != 0,
        "G_on_curve": g_on,
        "unreduced_nG_eq_O": nG_O,
        "unreduced_nm1G_eq_negG": nm1G_negG,
        "hasse_unique_order_n_ok": hasse_ok,
        "exact_prime_group_order_ok": curve_ok,
        "trials_per_pair": TRIALS,
        "pairs_tested": len(TEST_PAIRS),
        "total_trials": len(TEST_PAIRS) * TRIALS,
        "lll_delta": "99/100",
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }

    below_trials = 0
    below_recoveries = 0
    above_trials = 0
    above_recoveries = 0
    all_lll_reduced_ok = True
    all_hnp_ok = True
    all_nonce_bound_ok = True
    all_sig_ok = True
    all_secret_pub_ok = True
    total_sig_valid = 0
    total_sig_count = 0
    recovered_dG_Q_checks_ok = 0
    total_recoveries = 0

    for l, m in TEST_PAIRS:
        ok_count = 0
        lll_ok_count = 0
        hnp_ok_count = 0
        nonce_ok_count = 0
        sig_valid_pair = 0
        sig_total_pair = 0
        secret_pub_pair = 0
        pair_recoveries = 0
        for trial in range(TRIALS):
            (
                d, Q, ts, us, hnp_ok, nonce_ok,
                sig_valid, secret_pub_ok,
            ) = gen_trial(l, m, trial)
            found, reduced_ok = solve_trial(ts, us, l, Q)
            if reduced_ok:
                lll_ok_count += 1
            else:
                all_lll_reduced_ok = False
                violations += 1
            if hnp_ok:
                hnp_ok_count += 1
            else:
                all_hnp_ok = False
                violations += 1
            if nonce_ok:
                nonce_ok_count += 1
            else:
                all_nonce_bound_ok = False
                violations += 1
            if sig_valid == m:
                sig_valid_pair += sig_valid
            else:
                all_sig_ok = False
                violations += 1
            sig_valid_pair += 0
            sig_total_pair += m
            total_sig_valid += sig_valid
            total_sig_count += m
            if secret_pub_ok:
                secret_pub_pair += 1
            else:
                all_secret_pub_ok = False
                violations += 1
            if found:
                recovered = True
                # Every accepted candidate was verified by ec_mul(cand,G)==Q
                # inside solve_trial; count that check once for this trial.
                recovered_dG_Q_checks_ok += 1
                total_recoveries += 1
                pair_recoveries += 1
                ok_count += 1
            else:
                recovered = False
        # Pair-level signature count: each trial's m signatures all verified.
        pair_sig_all_ok = (sig_valid_pair == sig_total_pair and sig_total_pair == TRIALS * m)
        if not pair_sig_all_ok:
            all_sig_ok = False
            violations += 1
        rate = ok_count / TRIALS
        ml = l * m
        is_below = ml <= below_limit
        is_above = ml >= above_limit
        if is_below:
            below_trials += TRIALS
            below_recoveries += ok_count
        if is_above:
            above_trials += TRIALS
            above_recoveries += ok_count
        prefix = f"l{l}m{m}"
        out[f"{prefix}_l"] = l
        out[f"{prefix}_m"] = m
        out[f"{prefix}_ml_bits"] = ml
        out[f"{prefix}_below_0.85_ok"] = is_below
        out[f"{prefix}_above_1.35_ok"] = is_above
        out[f"{prefix}_trials"] = TRIALS
        out[f"{prefix}_recoveries"] = ok_count
        out[f"{prefix}_recovery_rate"] = round(rate, 6)
        out[f"{prefix}_lll_reduced_ok"] = lll_ok_count
        out[f"{prefix}_hnp_eq_ok"] = hnp_ok_count
        out[f"{prefix}_nonce_top_bits_zero_ok"] = nonce_ok_count
        out[f"{prefix}_signatures_verified_ok"] = sig_valid_pair
        out[f"{prefix}_signatures_total"] = sig_total_pair
        out[f"{prefix}_secret_pubkey_ok"] = secret_pub_pair

    below_rate = below_recoveries / below_trials if below_trials else 0.0
    above_rate = above_recoveries / above_trials if above_trials else 0.0
    out["below_trials"] = below_trials
    out["below_recoveries"] = below_recoveries
    out["below_recovery_rate"] = round(below_rate, 6)
    out["above_trials"] = above_trials
    out["above_recoveries"] = above_recoveries
    out["above_recovery_rate"] = round(above_rate, 6)
    out["above_recovery_ge_90pct_ok"] = above_rate >= 0.90
    out["below_recovery_le_10pct_ok"] = below_rate <= 0.10
    out["signatures_total"] = total_sig_count
    out["signatures_verified_ok"] = total_sig_valid
    out["all_signatures_valid_ok"] = all_sig_ok
    out["all_lll_reduced_checks_ok"] = all_lll_reduced_ok
    out["all_hnp_equations_ok"] = all_hnp_ok
    out["all_nonces_top_bits_zero_ok"] = all_nonce_bound_ok
    out["all_secret_public_keys_ok"] = all_secret_pub_ok
    out["recovered_keys_dG_eq_Q_checks_ok"] = recovered_dG_Q_checks_ok
    out["total_recoveries"] = total_recoveries
    # Expect 3 below pairs (60 trials) and 3 above pairs (60 trials).
    pairing_ok = (
        below_trials == 3 * TRIALS
        and above_trials == 3 * TRIALS
        and below_trials + above_trials == len(TEST_PAIRS) * TRIALS
    )
    if not pairing_ok:
        violations += 1
    hypothesis_supported = (
        pairing_ok
        and curve_ok
        and all_lll_reduced_ok
        and all_hnp_ok
        and all_nonce_bound_ok
        and all_sig_ok
        and all_secret_pub_ok
        and above_rate >= 0.90
        and below_rate <= 0.10
        and violations == 0
    )
    out["pairing_threshold_ok"] = pairing_ok
    out["hypothesis_supported"] = hypothesis_supported
    out["phase_transition_sharp_ok"] = (
        above_rate >= 0.90 and below_rate <= 0.10
    )
    out["violations"] = violations
    out["ok"] = violations == 0

    print("T-8414 ECDSA biased-nonce HNP exact LLL verifier: 64-bit prime-order curve.")
    print(f"p={P}, n={N}, E: y^2=x^3+{B_CURVE}, G={G}")
    print(f"log2(n)={log2_n:.6f}, below<= {below_limit:.4f} bits, above>= {above_limit:.4f} bits")
    for l, m in TEST_PAIRS:
        prefix = f"l{l}m{m}"
        print(
            f"pair l={l} m={m} ml={l*m} bits: "
            f"{out[prefix + '_recoveries']}/{TRIALS} recovered, "
            f"rate={out[prefix + '_recovery_rate']:.3f}, "
            f"below={out[prefix + '_below_0.85_ok']}, above={out[prefix + '_above_1.35_ok']}"
        )
    print(
        f"below rate={below_rate:.4f} ({below_recoveries}/{below_trials}), "
        f"above rate={above_rate:.4f} ({above_recoveries}/{above_trials}), "
        f"hypothesis_supported={hypothesis_supported}"
    )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
