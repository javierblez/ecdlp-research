#!/usr/bin/env python3
"""Pure-stdlib verifier for sharp hexagonal Voronoi GLV decomposition on j=0 curves."""
import json


def e_mul(a, b, c, d):
    return (a * c - b * d, a * d + b * c - b * d)


def e_norm(x, y):
    return x * x - x * y + y * y


def round_div(num, den):
    # nearest integer to num/den for den > 0 (Python // is floor)
    return (2 * num + den) // (2 * den)


def voronoi_div(a, b, c, d):
    N = e_norm(c, d)
    num1 = (c - d) * a + d * b
    num2 = -d * a + c * b
    q1 = round_div(num1, N)
    q2 = round_div(num2, N)
    best = None
    best_n = None
    for d1 in (-1, 0, 1):
        for d2 in (-1, 0, 1):
            p = e_mul(q1 + d1, q2 + d2, c, d)
            r = (a - p[0], b - p[1])
            rn = e_norm(r[0], r[1])
            if best_n is None or rn < best_n:
                best_n = rn
                best = (q1 + d1, q2 + d2, r)
    return best


def babai_round(a, b, c, d):
    N = e_norm(c, d)
    q1 = round_div((c - d) * a + d * b, N)
    q2 = round_div(-d * a + c * b, N)
    p = e_mul(q1, q2, c, d)
    return (a - p[0], b - p[1])


def e_gcd(z, w):
    while w != (0, 0):
        q1, q2, r = voronoi_div(z[0], z[1], w[0], w[1])
        z, w = w, r
    return z


def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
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
    # deterministic-ish Miller-Rabin bases sufficient for these fixed synthetic values
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    if k < 0:
        return ec_mul(-k, (P[0], (-P[1]) % p), p)
    R = None
    while k > 0:
        if k & 1:
            R = ec_add(R, P, p)
        P = ec_add(P, P, p)
        k >>= 1
    return R


def check_curve(bits, p, b, x, r, beta, lam, seed):
    violations = 0
    y = pow((x * x * x + b) % p, (p + 1) // 4, p)
    if y * y % p != (x * x * x + b) % p:
        violations += 1
    P = (x, y)
    if P is None or ec_mul(r, P, p) is not None:
        violations += 1
    if not (is_prime(p) and is_prime(r)):
        violations += 1
    if p % 3 != 1 or r % 3 != 1 or (beta * beta * beta) % p != 1 or beta == 1:
        violations += 1
    if (lam * lam + lam + 1) % r != 0:
        violations += 1
    phiP = (beta * x % p, y)
    if ec_mul(lam, P, p) != phiP:
        violations += 1
    # Hasse/prime-order check for the synthetic curve
    floor_sqrt = int(p ** 0.5)
    while (floor_sqrt + 1) ** 2 <= p:
        floor_sqrt += 1
    while floor_sqrt ** 2 > p:
        floor_sqrt -= 1
    if abs(p + 1 - r) > 2 * floor_sqrt + 1:
        violations += 1
    if 2 * r <= p + 1 + 2 * floor_sqrt + 1:
        violations += 1
    # Eisenstein generator gamma of kernel of (a,b) -> a + b*lam mod r
    gamma = e_gcd((r, 0), ((-lam) % r, 1))
    if e_norm(gamma[0], gamma[1]) != r or (gamma[0] + gamma[1] * lam) % r != 0:
        violations += 1
    c, d = gamma
    state = seed + 17 * p
    mask = (1 << bits) - 1
    total_vor = 0.0
    total_babai = 0.0
    trials = 200
    vor_ok = True
    for _ in range(trials):
        state = (state * 6364136223846793005 + 1442695040888963407) & mask
        k = state % r
        q1, q2, rvec = voronoi_div(k, 0, c, d)
        k1, k2 = rvec
        if 3 * e_norm(k1, k2) > r or (k - (k1 + k2 * lam)) % r != 0:
            violations += 1
            vor_ok = False
        # check group relation [k1]P + [k2]phi(P) = [k]P
        lhs = ec_add(ec_mul(k1, P, p), ec_mul(k2, phiP, p), p)
        rhs = ec_mul(k, P, p)
        if lhs != rhs:
            violations += 1
        total_vor += e_norm(k1, k2) / r
        br = babai_round(k, 0, c, d)
        total_babai += e_norm(br[0], br[1]) / r
    return {
        "bits": bits,
        "p": p,
        "b": b,
        "r": r,
        "lambda_ok": (lam * lam + lam + 1) % r == 0,
        "gamma": [c, d],
        "gamma_norm": e_norm(c, d),
        "trials": trials,
        "voronoi_mean_norm_ratio": round(total_vor / trials, 6),
        "babai_mean_norm_ratio": round(total_babai / trials, 6),
        "voronoi_bound_ok": vor_ok,
        "violations": violations,
    }


def main():
    # Synthetic pseudo-Mersenne j=0 curves y^2 = x^3 + b (no named curves).
    specs = [
        (64, 18446744073709551163, 2, 2,
         18446744066322874501, 10681889614539239580,
         6712423610641242158, 0x64A9),
        (128, 340282366920938463463374607431768190279, 7, 1,
         340282366920938463498126277824022297351,
         198003279828561778581260323145740031447,
         168556131659252379445252166096946822528, 0x128C5),
    ]
    results = [check_curve(*spec) for spec in specs]
    violations = sum(x["violations"] for x in results)
    out = {
        "ok": violations == 0,
        "violations": violations,
        "curves_checked": len(results),
        "all_voronoi_bounds_ok": all(x["voronoi_bound_ok"] for x in results),
        "all_lambda_ok": all(x["lambda_ok"] for x in results),
        "named_curve_parameters_used": False,
    }
    for x in results:
        tag = f"{x['bits']}bit"
        out[f"{tag}_p"] = hex(x["p"])
        out[f"{tag}_b"] = x["b"]
        out[f"{tag}_r"] = hex(x["r"])
        out[f"{tag}_gamma_norm"] = hex(x["gamma_norm"])
        out[f"{tag}_trials"] = x["trials"]
        out[f"{tag}_voronoi_mean_norm_ratio"] = x["voronoi_mean_norm_ratio"]
        out[f"{tag}_babai_mean_norm_ratio"] = x["babai_mean_norm_ratio"]
        out[f"{tag}_voronoi_bound_ok"] = x["voronoi_bound_ok"]
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
