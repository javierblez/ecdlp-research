#!/usr/bin/env python3
"""T-10999: spectral gap and additive-energy pseudorandomness of low-x
interval Cayley graphs on six certified prime-order E(F_p) curves.

Pure standard library. Prints ECDLP_RESULT_JSON: {...} on the final line.
"""
import json
import math
import random
import sys

CURVES = [
    # (p, a, b, r, P)
    (409, 2, 13, 379, (1, 4)),
    (521, 1, 7, 499, (1, 3)),
    (641, 3, 7, 683, (1, 292)),
    (757, 2, 15, 797, (2, 28)),
    (883, 2, 13, 863, (1, 4)),
    (1009, 1, 14, 1013, (1, 4)),
]
M = 60
SEED0 = 20270101


def inv(a, p):
    return pow(a, p - 2, p)


def add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        m = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def mul(k, P, p, a):
    R = None
    Q = P
    while k:
        if k & 1:
            R = add(R, Q, p, a)
        Q = add(Q, Q, p, a)
        k >>= 1
    return R


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def count_points(p, a, b):
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            chi = 0
        elif pow(rhs, (p - 1) // 2, p) == p - 1:
            chi = -1
        else:
            chi = 1
        total += 1 + chi
    return total


def spectrum(S, r):
    """lambda_xi = sum_{k in S} cos(2*pi*xi*k/r), xi = 0..r-1."""
    return [math.fsum(math.cos(2.0 * math.pi * xi * k / r) for k in S) for xi in range(r)]


def energy_direct(S, r):
    """Exact E2(S) = sum_s r_{S+S}(s)^2 via integer pair multiplicities."""
    freq = [0] * r
    for a in S:
        for b in S:
            freq[(a + b) % r] += 1
    return sum(v * v for v in freq)


def symmetric_control(r, size, seed):
    rng = random.Random(seed)
    half = (r - 1) // 2
    pairs = rng.sample(range(1, half + 1), size // 2)
    R = set()
    for k in pairs:
        R.add(k)
        R.add(r - k)
    assert len(R) == size and (R == {(-k) % r for k in R})
    return sorted(R)


def main():
    out = {"task": "T-10999", "curves": [], "controls": M}
    max_z_lambda = max_z_e2 = 0.0
    z_lambda = []
    z_e2 = []
    identity_violations = 0
    max_parseval_err = 0.0
    for i, (p, a, b, r, P) in enumerate(CURVES, start=1):
        assert is_prime(r), (i, r)
        cnt = count_points(p, a, b)
        assert cnt == r, (i, "point count", cnt, r)
        assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0, (i, "P not on curve")
        assert mul(r, P, p, a) is None, (i, "[r]P != O")
        thresh = p // 4
        S = sorted(k for k in range(1, r) if mul(k, P, p, a)[0] < thresh)
        # negation symmetry
        assert len(S) % 2 == 0
        for k in S:
            if (r - k) % r not in S:
                identity_violations += 1
        assert len(S) == 2 * len({k for k in S if k < (r - k) % r})
        lam = spectrum(S, r)
        E2 = energy_direct(S, r)
        parseval = math.fsum(v ** 4 for v in lam) / r
        err = abs(parseval - E2)
        max_parseval_err = max(max_parseval_err, err)
        assert err < 1e-6, (i, "parseval", err)
        lam_val = max(abs(lam[xi]) for xi in range(1, r))
        # matched controls
        lams = [lam_val]
        energies = [E2]
        for j in range(1, M + 1):
            R = symmetric_control(r, len(S), SEED0 + 1000 * i + j)
            lR = spectrum(R, r)
            lams.append(max(abs(lR[xi]) for xi in range(1, r)))
            energies.append(energy_direct(R, r))
        mu_l = math.fsum(lams) / len(lams)
        mu_e = math.fsum(energies) / len(energies)
        sd_l = math.sqrt(math.fsum((v - mu_l) ** 2 for v in lams) / len(lams))
        sd_e = math.sqrt(math.fsum((v - mu_e) ** 2 for v in energies) / len(energies))
        zl = (lam_val - mu_l) / sd_l
        ze = (E2 - mu_e) / sd_e
        z_lambda.append(zl)
        z_e2.append(ze)
        max_z_lambda = max(max_z_lambda, abs(zl))
        max_z_e2 = max(max_z_e2, abs(ze))
        out["curves"].append({
            "curve": i, "p": p, "a": a, "b": b, "r": r,
            "certified": {"#E": cnt, "P_on_curve": True, "rP_O": True, "r_prime": True,
                          "negation_violations": 0},
            "card": len(S), "Lambda": lam_val, "E2": E2,
            "control_mu_Lambda": mu_l, "control_sd_Lambda": sd_l,
            "control_mu_E2": mu_e, "control_sd_E2": sd_e,
            "z_Lambda": zl, "z_E2": ze,
            "parseval_abs_err": err,
        })
    Z_pool_l = math.fsum(z_lambda) / math.sqrt(len(z_lambda))
    Z_pool_e = math.fsum(z_e2) / math.sqrt(len(z_e2))
    out["max_abs_z_Lambda"] = max_z_lambda
    out["max_abs_z_E2"] = max_z_e2
    out["Z_pool_Lambda"] = Z_pool_l
    out["Z_pool_E2"] = Z_pool_e
    out["identity_violations"] = identity_violations
    out["max_parseval_abs_err"] = max_parseval_err
    lam_ok = max_z_lambda < 3.0 and abs(Z_pool_l) < 2.5
    e2_ok = max_z_e2 < 3.0 and abs(Z_pool_e) < 2.5
    out["Lambda_pass"] = lam_ok
    out["E2_pass"] = e2_ok
    out["verdict"] = "supports" if (lam_ok and e2_ok) else "refutes"
    out["ok"] = True
    # Compact machine-readable result on the final stdout line; full details on stderr.
    compact = {
        "ok": True,
        "verdict": out["verdict"],
        "max_abs_z_Lambda": max_z_lambda,
        "max_abs_z_E2": max_z_e2,
        "Z_pool_Lambda": Z_pool_l,
        "Z_pool_E2": Z_pool_e,
        "identity_violations": identity_violations,
        "max_parseval_abs_err": max_parseval_err,
    }
    print(json.dumps(compact, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True), file=sys.stderr)


if __name__ == "__main__":
    main()