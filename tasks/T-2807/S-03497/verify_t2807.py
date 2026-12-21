#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2807: Solinas (2000) Koblitz Z[tau] & TNAF."""
import json
import random


def ztau_mul(x, y, mu):
    a, b = x
    c, d = y
    return (a * c - 2 * b * d, a * d + b * c + mu * b * d)


def ztau_norm(x, mu):
    a, b = x
    return a * a + mu * a * b + 2 * b * b


def ztau_div_tau(x, mu):
    a, b = x
    assert a % 2 == 0
    k = a // 2
    q = (b + mu * k, -k)
    assert ztau_mul((0, 1), q, mu) == x
    return q


def tnaf(x, mu):
    """Compute TNAF(x) in Z[tau] with digits in {-1, 0, 1}, least-significant first."""
    a, b = x
    digits = []
    while a != 0 or b != 0:
        if a % 2 != 0:
            u = 2 - ((a - 2 * b) % 4)
            a -= u
        else:
            u = 0
        digits.append(u)
        k = a // 2
        a, b = b + mu * k, -k
    return digits


def tnaf_eval(digits, mu):
    """Reconstruct element of Z[tau] from TNAF digits."""
    acc = (0, 0)
    tau_pow = (1, 0)
    for u in digits:
        if u != 0:
            acc = (acc[0] + u * tau_pow[0], acc[1] + u * tau_pow[1])
        tau_pow = ztau_mul(tau_pow, (0, 1), mu)
    return acc


def solinas_round_rational(num0, num1, den, mu):
    """Exact Solinas (2000) Round(num0/den, num1/den) using exact integer arithmetic."""
    # f_i = round(num_i / den)
    def nearest_int(num, d):
        # nearest integer to num/d
        q, r = divmod(num, d)
        return q + (1 if 2 * r >= d else 0)

    f0 = nearest_int(num0, den)
    f1 = nearest_int(num1, den)
    # eta_i = (num_i - f_i * den) / den, scale by den
    e0 = num0 - f0 * den
    e1 = num1 - f1 * den
    eta = 2 * e0 + mu * e1
    h0 = h1 = 0
    if eta >= den:
        if e0 - 3 * mu * e1 < -den:
            h1 = mu
        else:
            h0 = 1
    else:
        if e0 + 4 * mu * e1 >= 2 * den:
            h1 = mu
    if eta < -den:
        if e0 - 3 * mu * e1 >= den:
            h1 = -mu
        else:
            h0 = -1
    else:
        if e0 + 4 * mu * e1 < -2 * den:
            h1 = -mu
    q0, q1 = f0 + h0, f1 + h1
    d0, d1 = num0 - q0 * den, num1 - q1 * den
    norm_num = d0 * d0 + mu * d0 * d1 + 2 * d1 * d1
    norm_den = den * den
    assert 7 * norm_num <= 4 * norm_den, f"Rounding bound violated: {norm_num}/{norm_den}"
    return (q0, q1), norm_num / norm_den


def lucas_v(m, mu):
    """Lucas sequence V_m for tau^2 - mu*tau + 2 = 0: V_0=2, V_1=mu, V_k = mu*V_{k-1} - 2*V_{k-2}."""
    v0, v1 = 2, mu
    for _ in range(m):
        v0, v1 = v1, mu * v1 - 2 * v0
    return v0


def tau_pow(m, mu):
    res = (1, 0)
    base = (0, 1)
    e = m
    while e > 0:
        if e & 1:
            res = ztau_mul(res, base, mu)
        base = ztau_mul(base, base, mu)
        e >>= 1
    return res


def main():
    rng = random.Random(2807)

    # 1. Exhaustive / random Z[tau] ring + norm + Solinas rounding checks
    max_round_norm = 0.0
    round_checks = 0
    for mu in (-1, 1):
        for _ in range(200):
            den = rng.randint(2, 200)
            num0 = rng.randint(-5000, 5000)
            num1 = rng.randint(-5000, 5000)
            _, rn = solinas_round_rational(num0, num1, den, mu)
            if rn > max_round_norm:
                max_round_norm = rn
            round_checks += 1

    # 2. K-163 (m=163, a=1 => mu=1) and K-233 (m=233, a=0 => mu=-1) Solinas reduction + TNAF
    curve_results = []
    for name, m, mu in [("K-163", 163, 1), ("K-233", 233, -1)]:
        # delta = (tau^m - 1) / (tau - 1), N(tau^m - 1) = 2^m + 1 - V_m
        tm = tau_pow(m, mu)
        delta_num = (tm[0] - 1, tm[1])  # tau^m - 1
        # Exact norm N(tau^m - 1) = 2^m + 1 - V_m
        n_tm1 = ztau_norm(delta_num, mu)
        assert n_tm1 == (1 << m) + 1 - lucas_v(m, mu)
        # Group order of E_a(F_{2^m}) is N(tau^m - 1), cofactor h = 2 (mu=1) or 4 (mu=-1)
        h = 2 if mu == 1 else 4
        r = n_tm1 // h
        assert r * h == n_tm1

        # Exact reduction mod delta = tau^m - 1: k * conj(delta) / N(delta)
        conj_d = (delta_num[0] + mu * delta_num[1], -delta_num[1])
        lengths = []
        densities = []
        for _ in range(30):
            k = rng.randrange(1, r)
            # Round k / delta = k * conj(delta) / N(delta)
            q, _ = solinas_round_rational(k * conj_d[0], k * conj_d[1], n_tm1, mu)
            qd = ztau_mul(q, delta_num, mu)
            rho = (k - qd[0], -qd[1])
            # Verify rho === k (mod tau^m - 1) and N(rho) <= (4/7) * N(tau^m - 1)
            assert 7 * ztau_norm(rho, mu) <= 4 * n_tm1
            digits = tnaf(rho, mu)
            # Verify non-adjacency
            for i in range(len(digits) - 1):
                assert digits[i] == 0 or digits[i + 1] == 0
            # Verify exact reconstruction
            assert tnaf_eval(digits, mu) == rho
            lengths.append(len(digits))
            nz = sum(1 for d in digits if d != 0)
            densities.append(nz / len(digits))

        curve_results.append({
            "curve": name,
            "m": m,
            "mu": mu,
            "trials": len(lengths),
            "max_tnaf_len": max(lengths),
            "mean_tnaf_len": round(sum(lengths) / len(lengths), 2),
            "mean_nonzero_density": round(sum(densities) / len(densities), 4),
            "all_nonadjacent_and_exact": True,
        })

    out = {
        "task": "T-2807",
        "round_checks": round_checks,
        "max_rounding_norm": round(max_round_norm, 6),
        "theoretical_bound_4_over_7": round(4 / 7, 6),
        "curves": curve_results,
        "all_passed": True,
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
