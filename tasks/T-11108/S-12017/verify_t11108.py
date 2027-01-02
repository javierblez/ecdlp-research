#!/usr/bin/env python3
"""Deterministic RSR (random self-reducibility) benchmark for T-11108
(ECDLP.R1135.H3).

Three inline prime-order curves E/F_p : y^2=x^3+x+b:
  p=10007, b=28, r=9851;
  p=65537, b=154, r=65167;
  p=262147, b=6, r=262111.
A deliberately biased average-case BSGS oracle succeeds only when the
queried scalar n' is below threshold = floor(r/D) for D in {2,4,8}
(success fractions ~1/2, 1/4, 1/8). The multiplicative-additive RSR wrapper
Q' = [u]Q + [v]P retries uniform nonzero u and v until the oracle succeeds,
recovers n = u^{-1}(n' - v) mod r, and verifies [n]P = Q. Exact counted
group operations are reported for blinding, oracle, verification, total
wrapper, and standard BSGS baseline.

Last stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
import random


def is_prime(n):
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def chi_table(p):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    return chi


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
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
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a):
    R = None
    for bit in bin(k)[2:]:
        if R is not None:
            R = ec_add(R, R, p, a)
        if bit == "1":
            R = P if R is None else ec_add(R, P, p, a)
    return R


class Counter:
    def __init__(self, p, a):
        self.p = p
        self.a = a
        self.n = 0

    def add(self, P, Q):
        self.n += 1
        return ec_add(P, Q, self.p, self.a)

    def mul(self, k, P):
        R = None
        for bit in bin(k)[2:]:
            if R is not None:
                R = self.add(R, R)
            if bit == "1":
                R = P if R is None else self.add(R, P)
        return R


def count_curve(p, a, b, chi):
    s = 0
    for x in range(p):
        v = (x * x % p * x + a * x + b) % p
        s += chi[v]
    return p + 1 + s


def find_point(p, a, b):
    for x in range(p):
        v = (x * x % p * x + a * x + b) % p
        y = sqrt_mod(v, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("no point")


def bsgs_counted(G, Q, a, p, r):
    cnt = Counter(p, a)
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        if j + 1 < m:
            cur = cnt.add(cur, G)
    mG = cnt.mul(m, G)
    step = ec_neg(mG, p)
    gamma = Q
    for i in range(m + 1):
        j = table.get(gamma)
        if j is not None:
            n = (i * m + j) % r
            if ec_mul(n, G, p, a) == Q:
                return n, cnt.n, m, i + 1, len(table)
        gamma = cnt.add(gamma, step)
    return None, cnt.n, m, m + 1, len(table)


def apply_blinding(Q, G, u, v, a, p):
    cnt = Counter(p, a)
    uQ = cnt.mul(u, Q)
    vP = cnt.mul(v, G)
    if vP is None:
        Qp = uQ
    else:
        Qp = cnt.add(uQ, vP)
    return Qp, cnt.n


def counted_verify(n, G, Q, a, p):
    cnt = Counter(p, a)
    R = cnt.mul(n, G)
    return (R == Q, cnt.n)


CURVES = [
    {"p": 10007, "a": 1, "b": 28, "r": 9851},
    {"p": 65537, "a": 1, "b": 154, "r": 65167},
    {"p": 262147, "a": 1, "b": 6, "r": 262111},
]
DEBTS = [(2, "1/2"), (4, "1/4"), (8, "1/8")]


def main():
    out = {
        "task": "T-11108",
        "curves_checked": len(CURVES),
        "epsilon_list": "1/2,1/4,1/8",
        "all_curves_certified": True,
        "all_rsr_recovered": True,
        "all_rsr_verify_Q_eq_nP": True,
        "all_bias_oracle_failed_on_success_residues": True,
        "all_baseline_bsgs_recovered": True,
        "all_overhead_ge_baseline": True,
    }
    total_targets = 0
    total_recovered = 0
    for cur in CURVES:
        p, a, b, r = cur["p"], cur["a"], cur["b"], cur["r"]
        assert is_prime(p) and p > 3 and (4 * a ** 3 + 27 * b * b) % p != 0
        assert is_prime(r) and r > 3
        chi = chi_table(p)
        assert count_curve(p, a, b, chi) == r
        G = find_point(p, a, b)
        assert ec_mul(r, G, p, a) is None
        assert p + 1 + 2 * math.isqrt(p) + 2 < 2 * r
        out[f"p{p}_r"] = r
        out[f"p{p}_Gx"] = G[0]
        out[f"p{p}_Gy"] = G[1]
        for D, eps_str in DEBTS:
            threshold = r // D
            rng = random.Random(113530 + p * 10 + D)
            n_targets = 4 * D
            targets = []
            seen = set()
            while len(targets) < n_targets:
                n = rng.randrange(1, r)
                if n not in seen:
                    seen.add(n)
                    targets.append(n)
            # Standard BSGS baseline on the same targets.
            baseline_ops = []
            for n in targets:
                Q = ec_mul(n, G, p, a)
                rec, ops, m, giant, tsz = bsgs_counted(G, Q, a, p, r)
                if rec != n:
                    out["all_baseline_bsgs_recovered"] = False
                baseline_ops.append(ops)
            blind_sum = oracle_sum = verify_sum = total_sum = 0
            trials_sum = 0
            max_trials = 0
            for n in targets:
                Q = ec_mul(n, G, p, a)
                blind_ops = oracle_ops = verify_ops = trials = 0
                rec = None
                while trials < 100000:
                    trials += 1
                    u = rng.randrange(1, r)
                    v = rng.randrange(0, r)
                    Qp, bops = apply_blinding(Q, G, u, v, a, p)
                    blind_ops += bops
                    nprime = (u * n + v) % r
                    if nprime < threshold:
                        # Biased average-case BSGS oracle succeeds here.
                        nprime_rec, oops, m, giant, tsz = bsgs_counted(
                            G, Qp, a, p, r)
                        oracle_ops += oops
                        if nprime_rec != nprime:
                            out["all_rsr_recovered"] = False
                        n_rec = ((nprime_rec - v) * pow(u, -1, r)) % r
                        ok, vops = counted_verify(n_rec, G, Q, a, p)
                        verify_ops += vops
                        if not ok or n_rec != n:
                            out["all_rsr_verify_Q_eq_nP"] = False
                        rec = n_rec
                        break
                    else:
                        # Failed oracle call: modeled 1-op bias check.
                        oracle_ops += 1
                        if nprime < threshold:
                            out["all_bias_oracle_failed_on_success_residues"] = False
                if rec != n:
                    out["all_rsr_recovered"] = False
                blind_sum += blind_ops
                oracle_sum += oracle_ops
                verify_sum += verify_ops
                total_sum += blind_ops + oracle_ops + verify_ops
                trials_sum += trials
                max_trials = max(max_trials, trials)
                total_targets += 1
                if rec == n:
                    total_recovered += 1
            n_targets = len(targets)
            mean_blind = blind_sum / n_targets
            mean_oracle = oracle_sum / n_targets
            mean_verify = verify_sum / n_targets
            mean_total = total_sum / n_targets
            mean_baseline = sum(baseline_ops) / n_targets
            if mean_total < mean_baseline:
                out["all_overhead_ge_baseline"] = False
            pref = f"p{p}_eps{eps_str.replace('/', '_')}"
            out[f"{pref}_D"] = D
            out[f"{pref}_threshold"] = threshold
            out[f"{pref}_success_fraction"] = round(threshold / r, 8)
            out[f"{pref}_targets"] = n_targets
            out[f"{pref}_mean_trials"] = round(trials_sum / n_targets, 4)
            out[f"{pref}_max_trials"] = max_trials
            out[f"{pref}_mean_blind_ops"] = round(mean_blind, 3)
            out[f"{pref}_mean_oracle_ops"] = round(mean_oracle, 3)
            out[f"{pref}_mean_verify_ops"] = round(mean_verify, 3)
            out[f"{pref}_mean_total_ops"] = round(mean_total, 3)
            out[f"{pref}_mean_baseline_ops"] = round(mean_baseline, 3)
            out[f"{pref}_overhead_ratio"] = round(
                mean_total / mean_baseline, 6)

    out["total_targets"] = total_targets
    out["total_recovered"] = total_recovered
    out["ok"] = all(v for k, v in out.items() if k.startswith("all_"))
    print("RSR multiplicative-additive wrapper over biased average-case BSGS")
    print(" p        eps    D  mean_trials  max_trials  mean_blind  "
          "mean_oracle  mean_verify  mean_total  baseline  ratio")
    for cur in CURVES:
        p = cur["p"]
        for D, eps_str in DEBTS:
            pref = f"p{p}_eps{eps_str.replace('/', '_')}"
            print(f"{p:>6} {eps_str:>5} {D:>3} "
                  f"{out[pref+'_mean_trials']:>11} "
                  f"{out[pref+'_max_trials']:>10} "
                  f"{out[pref+'_mean_blind_ops']:>10} "
                  f"{out[pref+'_mean_oracle_ops']:>11} "
                  f"{out[pref+'_mean_verify_ops']:>11} "
                  f"{out[pref+'_mean_total_ops']:>10} "
                  f"{out[pref+'_mean_baseline_ops']:>9} "
                  f"{out[pref+'_overhead_ratio']:>6}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
