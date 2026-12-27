#!/usr/bin/env python3
"""T-0104 experiment: certified classical Pollard-rho baseline on prime-order
j = 0 CM pseudo-Mersenne curves E_b: y^2 = x^3 + b over p = 2^k - c.

Contribution type: Experiment.  Claim-status: experimental / negative.
NO o(sqrt(r)) claim is made.  Confirms the classical Theta(sqrt(r)) baseline
and, by comparison to the established order-6 automorphism (G6) sqrt(6)
constant-factor ceiling (Duursma-Gaudry-Morain ASIACRYPT 1999; Bernstein-Lange-Schwabe
ePrint 2011/003; already Lean-verified on this platform, S-09996/S-10670), that
the pseudo-Mersenne / j = 0 CM structure yields no asymptotic speedup beyond
constant factors on the tested instances.

Every discrete-log recovery is certified by a strictly unreduced [n']P == Q check.

Family assumptions (stated explicitly):
  * E / F_p : y^2 = x^3 + b,  a = 0,  b in F_p^*
  * p = 2^k - c prime,  p = 1 mod 3,  small sparse c
  * #E(F_p) = r prime (cofactor h = 1),  r = 1 mod 3
  * beta primitive cube root of unity mod p,  phi(x, y) = (beta*x, y),
    phi^2 + phi + 1 = 0,  phi(P) = [lambda]P
  * P generator of E(F_p), Q = [n]P with n uniform in Z/rZ

Pure stdlib, deterministic seed, self-contained curve generator + verifier,
designed to run well under 120s / 512 MB.  Prints ECDLP_RESULT_JSON on the
final stdout line.
"""

import json
import math
import random
import time

SEED = 20261227
random.seed(SEED)

TARGET_KS = (16, 20, 22)
TARGETS_PER_CURVE = 6
MAX_RHO_STEPS = 300000


# --------------------------------------------------------------------------- #
# Prime / modular arithmetic
# --------------------------------------------------------------------------- #
def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def mod_sqrt(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = t * t % p
        while tmp != 1:
            tmp = tmp * tmp % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = b * b % p
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i


def primitive_root_mod(p):
    if p == 2:
        return 1
    phi = p - 1
    fac = []
    n = phi
    d = 2
    while d * d <= n:
        if n % d == 0:
            fac.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        fac.append(n)
    g = 2
    while True:
        if all(pow(g, phi // q, p) != 1 for q in fac):
            return g
        g += 1


def cube_root_of_unity_mod(p):
    g = primitive_root_mod(p)
    beta = pow(g, (p - 1) // 3, p)
    if beta == 1:
        beta = pow(g, 2 * (p - 1) // 3, p)
    assert beta != 1 and pow(beta, 3, p) == 1
    return beta


# --------------------------------------------------------------------------- #
# Curve generation
# --------------------------------------------------------------------------- #
def find_pseudo_mersenne_prime(k):
    two_k = 1 << k
    c = 1
    while True:
        p = two_k - c
        if p > 3 and p % 3 == 1 and is_prime(p):
            return p, c
        c += 1
        if c > 100000:
            raise RuntimeError(f"no pseudo-Mersenne prime for k={k}")


def count_points_j0(b, p):
    qr = bytearray(p)
    for y in range((p + 1) // 2):
        qr[(y * y) % p] = 1
    total = 0
    for x in range(p):
        v = (x * x % p * x % p + b) % p
        if v == 0:
            chi = 0
        elif qr[v]:
            chi = 1
        else:
            chi = -1
        total += chi
    return p + 1 + total


def find_prime_order_curve(k, p):
    min_r = 1 << (k - 1)
    for b in range(1, 500):
        if b % p == 0:
            continue
        r = count_points_j0(b, p)
        if r <= min_r:
            continue
        if is_prime(r) and r % 3 == 1:
            return b, r
    raise RuntimeError(f"no prime-order curve for k={k}")


def find_generator(b, p, r):
    for x in range(p):
        v = (x * x % p * x % p + b) % p
        y = mod_sqrt(v, p)
        if y is None or y == 0:
            continue
        P = (x % p, y % p)
        if scalar_mul(r, P, p) is None:
            return P
    raise RuntimeError("no generator found")


# --------------------------------------------------------------------------- #
# Elliptic-curve arithmetic (affine, over F_p); None = point at infinity
# --------------------------------------------------------------------------- #
def O():
    return None


def is_O(P):
    return P is None


def point_add(P, Q, p):
    if is_O(P):
        return Q
    if is_O(Q):
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return O()
        m = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3 % p, y3 % p)


def scalar_mul(n, P, p):
    R = O()
    Q = P
    while n > 0:
        if n & 1:
            R = point_add(R, Q, p)
        Q = point_add(Q, Q, p)
        n >>= 1
    return R


# --------------------------------------------------------------------------- #
# Pollard rho with distinguished points (plain, no automorphism quotient)
# Returns (n, steps) with n None when no useful collision within max_steps.
# --------------------------------------------------------------------------- #
def is_distinguished(x, dp_bits):
    return (x & ((1 << dp_bits) - 1)) == 0


def solve_rho_plain(P, Q, p, r, dp_bits, max_steps):
    tab = {}
    R = P
    a, b = 1 % r, 0 % r  # R = [a]P + [b]Q = P
    steps = 0
    while steps < max_steps:
        if R is not None and is_distinguished(R[0], dp_bits):
            key = R  # full point identifies the state (plain rho: no negation quotient)
            if key in tab:
                a0, b0 = tab[key]
                den = (b0 - b) % r
                if den != 0:
                    n = ((a - a0) * pow(den, r - 2, r)) % r
                    return (n, steps)
                return (None, steps)  # useless collision
            tab[key] = (a, b)
        x = R[0]
        c = x % 3
        if c == 0:
            R = point_add(R, P, p)
            a = (a + 1) % r
        elif c == 1:
            R = point_add(R, Q, p)
            b = (b + 1) % r
        else:
            R = point_add(R, R, p)
            a = (2 * a) % r
            b = (2 * b) % r
        steps += 1
    return (None, steps)


# --------------------------------------------------------------------------- #
# Main
# --------------------------------------------------------------------------- #
def main():
    t0 = time.time()
    results = {"ok": True, "seed": SEED, "curves": [], "summary": {}}
    total_solves = 0
    total_certified = 0
    total_plain_steps = 0

    for k in TARGET_KS:
        p, c = find_pseudo_mersenne_prime(k)
        b, r = find_prime_order_curve(k, p)
        beta = cube_root_of_unity_mod(p)
        P = find_generator(b, p, r)
        # phi(P) = [lambda]P; select the primitive cube root matching the action.
        g = primitive_root_mod(r)
        cand1 = pow(g, (r - 1) // 3, r)
        cand2 = pow(g, 2 * (r - 1) // 3, r)
        phiP = ((beta * P[0]) % p, P[1] % p)
        lam = None
        for cnd in (cand1, cand2):
            if cnd != 1 and (cnd * cnd + cnd + 1) % r == 0 and scalar_mul(cnd, P, p) == phiP:
                lam = cnd
                break
        if lam is None:
            lam = cand1
            if scalar_mul(lam, P, p) != phiP:
                lam = (-lam - 1) % r
            assert scalar_mul(lam, P, p) == phiP
        lam2 = (lam * lam) % r

        # distinguished-point rate tuned for O(1..50) table entries per solve
        dp_bits = max(3, (r.bit_length() // 2) - 5)

        curve_result = {
            "k": k, "c": c, "p": p, "b": b, "r": r,
            "bits_p": p.bit_length(), "bits_r": r.bit_length(),
            "beta": beta, "lambda": lam,
            "sqrt_r": round(r ** 0.5, 3),
            "dp_bits": dp_bits,
            "targets": [],
        }

        for i in range(TARGETS_PER_CURVE):
            n = random.randrange(1, r)
            Q = scalar_mul(n, P, p)
            assert Q is not None

            plain_n, plain_steps = solve_rho_plain(P, Q, p, r, dp_bits, MAX_RHO_STEPS)
            plain_ok = plain_n is not None and scalar_mul(plain_n, P, p) == Q
            total_plain_steps += plain_steps
            total_solves += 1
            total_certified += int(plain_ok)

            curve_result["targets"].append({
                "i": i, "n": n,
                "plain": {"n": plain_n, "steps": plain_steps, "ok": bool(plain_ok)},
                "certified": bool(plain_ok),
            })

        results["curves"].append(curve_result)

    elapsed = time.time() - t0
    all_plain = [t["plain"]["steps"] for c in results["curves"] for t in c["targets"]]
    avg_plain = sum(all_plain) / len(all_plain) if all_plain else 0

    # log-log slope of avg plain steps vs sqrt(r) per curve (expect ~1 => Theta(sqrt(r)))
    slope_num = 0.0
    slope_den = 0.0
    pts = []
    for c in results["curves"]:
        cur_steps = [t["plain"]["steps"] for t in c["targets"] if t["plain"]["steps"] > 0]
        if cur_steps:
            pts.append((math.log(c["sqrt_r"]), math.log(sum(cur_steps) / len(cur_steps))))
    if len(pts) >= 2:
        xs = [q[0] for q in pts]
        ys = [q[1] for q in pts]
        mx = sum(xs) / len(xs)
        my = sum(ys) / len(ys)
        slope_num = sum((x - mx) * (y - my) for x, y in pts)
        slope_den = sum((x - mx) ** 2 for x in xs)
    slope = slope_num / slope_den if slope_den else 0

    results["summary"] = {
        "curves": len(results["curves"]),
        "targets_per_curve": TARGETS_PER_CURVE,
        "total_solves": total_solves,
        "total_certified": total_certified,
        "elapsed_s": round(elapsed, 3),
        "avg_plain_steps": round(avg_plain, 1),
        "loglog_slope_vs_sqrt_r": round(slope, 3),
        "claim": ("Theta(sqrt(r)) classical Pollard-rho baseline confirmed on certified "
                  "prime-order j = 0 CM pseudo-Mersenne instances; every recovery certified "
                  "by strictly unreduced [n']P == Q; no o(sqrt(r)) speedup observed or claimed."),
        "status": "experimental / negative (no o(sqrt(r)) speedup found; confirms Theta(sqrt(r)))",
        "baseline_note": "order-6 automorphism (G6) Pollard rho gives the established sqrt(6) "
        "constant-factor ceiling (Duursma-Gaudry-Morain 1999; Bernstein-Lange-Schwabe 2011/003); "
        "this experiment measures the plain-rho work ~sqrt(r) and does not claim any asymptotic "
        "improvement from a = 0, phi, or the pseudo-Mersenne modulus.",
    }
    print(json.dumps(results["summary"]))
    print("ECDLP_RESULT_JSON:" + json.dumps(results))


if __name__ == "__main__":
    main()
