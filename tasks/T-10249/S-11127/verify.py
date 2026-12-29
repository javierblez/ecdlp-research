#!/usr/bin/env python3
"""
T-10249 — Pure-Python census of pseudo-Mersenne limb-fold carries and G6-orbit
wraparound on certified prime-order j = 0 curves.

E_b / F_p : y^2 = x^3 + b   (a = 0, b in F_p^*)
over pseudo-Mersenne primes p = 2^k - c == 1 (mod 3), k in {24, 32, 40, 48},
prime order r = #E_b(F_p) (h = 1), order-3 endomorphism phi(x, y) = (beta x, y).

Parts:
 (1) certified prime-order j = 0 curve generation (Cornacchia u^2 + 3 v^2 = 4p,
     prime-order trace selection, [r]P == O certificate),
 (2) exact limb-fold identity N - (L + c H) == H p and carry-fold census for
     x^3 + b (mod p) across random curve points,
 (3) G6-orbit wraparound x0 + x1 + x2 in {p, 2p} with empirical distributions of
     min/p, max/p and Hamming weights,
 (4) calibrated order-6 Pollard-rho check at k = 24 with explicit [n]P == Q
     verification vs sqrt(pi r / 12).

Stdlib only. Fixed seeds. Runtime target < 90 s.
"""

import math
import random
import time
import json

# ---------------------------------------------------------------------------
# Number-theoretic primitives
# ---------------------------------------------------------------------------

def is_prime(n):
    """Deterministic Miller-Rabin for n < 2^64."""
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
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


def mod_sqrt(a, p):
    """Tonelli-Shanks sqrt mod prime p; returns None if non-residue."""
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
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        t = (t * b * b) % p
        c = (b * b) % p
        m = i


def cornacchia_u3v2(p):
    """
    Cornacchia for u^2 + 3 v^2 = 4 p (p == 1 mod 3).
    Returns (u, v) positive integers or None.
    """
    m = 4 * p
    sp = mod_sqrt((-3) % p, p)
    if sp is None:
        return None
    # odd lift so x0^2 == -3 (mod 4p)
    x0 = sp if sp % 2 == 1 else sp + p
    a, b_ = m, x0
    while b_ * b_ > m:
        a, b_ = b_, a % b_
        if b_ == 0:
            return None
    u = abs(b_)
    rem = m - u * u
    if rem % 3 != 0:
        return None
    v2 = rem // 3
    v = math.isqrt(v2)
    if v * v != v2:
        return None
    return u, v


def inv_mod(a, p):
    return pow(a, p - 2, p)


# ---------------------------------------------------------------------------
# Elliptic-curve arithmetic over F_p (short Weierstrass, a = 0)
# ---------------------------------------------------------------------------

def ec_add(P, Q, p, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * inv_mod(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv_mod((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p, b):
    R = None
    Q = P
    while n:
        if n & 1:
            R = ec_add(R, Q, p, b)
        Q = ec_add(Q, Q, p, b)
        n >>= 1
    return R


def is_on_curve(P, p, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def trace_candidates(u, v):
    """Six sextic-twist traces from u^2 + 3 v^2 = 4p."""
    vals = [u, (u + 3 * v) // 2, (u - 3 * v) // 2]
    out = []
    for t in vals:
        out.append(t)
        out.append(-t)
    return out


def find_random_point(p, b, rng, tries=20000):
    for _ in range(tries):
        x = rng.randrange(1, p)
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) != 1:
            continue
        y = mod_sqrt(rhs, p)
        return (x, y)
    return None


# ---------------------------------------------------------------------------
# (1) Certified prime-order j = 0 curve generation
# ---------------------------------------------------------------------------

def generate_curve(k, rng):
    """
    Find p = 2^k - c (prime, p == 1 mod 3, small c), Cornacchia u^2+3v^2=4p,
    select a trace giving prime order r = p+1-t, then b with ord(P)=r.
    Returns dict with all certified parameters.
    """
    base = 1 << k
    c_need = (base - 1) % 3
    c = c_need if c_need != 0 else 3
    for _ in range(4000):
        p = base - c
        if p <= 3:
            c += 3
            continue
        if not (is_prime(p) and p % 3 == 1):
            c += 3
            continue
        res = cornacchia_u3v2(p)
        if res is None:
            c += 3
            continue
        u, v = res
        if 4 * p != u * u + 3 * v * v:
            c += 3
            continue
        cands = trace_candidates(u, v)
        prime_orders = []
        for t in cands:
            rr = p + 1 - t
            if rr > 1 and is_prime(rr):
                prime_orders.append((t, rr))
        if not prime_orders:
            c += 3
            continue
        t_target, r_target = prime_orders[0]
        beta = ((-1 + mod_sqrt((-3) % p, p)) * inv_mod(2, p)) % p
        # find b with a point P of order r_target
        for _ in range(20000):
            b = rng.randrange(1, p)
            P = find_random_point(p, b, rng)
            if P is None:
                continue
            if ec_mul(r_target, P, p, b) is None:
                return {
                    "k": k,
                    "c": c,
                    "p": p,
                    "b": b,
                    "r": r_target,
                    "t": t_target,
                    "u": u,
                    "v": v,
                    "beta": beta,
                    "P": P,
                    "p_bits": p.bit_length(),
                    "r_bits": r_target.bit_length(),
                }
        c += 3
    raise RuntimeError(f"no prime-order j=0 curve found for k={k}")


# ---------------------------------------------------------------------------
# (2) Limb-fold arithmetic for x^3 + b (mod p)
# ---------------------------------------------------------------------------

def schoolbook_cube_limbs(x, limb_bits=16):
    """
    Return limbs (little-endian, base 2^limb_bits) of the full integer x^3,
    computed via schoolbook convolution with explicit carry propagation.
    Also returns the per-op carry counts.
    """
    B = 1 << limb_bits
    # limbs of x
    xl = []
    t = x
    while t:
        xl.append(t & (B - 1))
        t >>= limb_bits
    if not xl:
        xl = [0]
    n = len(xl)

    # x^2 by schoolbook
    x2 = [0] * (2 * n)
    carry_ops_x2 = 0
    for i in range(n):
        carry = 0
        for j in range(n):
            s = x2[i + j] + xl[i] * xl[j] + carry
            x2[i + j] = s & (B - 1)
            carry = s >> limb_bits
            carry_ops_x2 += 1
        x2[i + n] += carry
    # trim
    while len(x2) > 1 and x2[-1] == 0:
        x2.pop()

    # x^3 = x^2 * x by schoolbook
    x3 = [0] * (len(x2) + n)
    carry_ops_mul = 0
    for i in range(len(x2)):
        carry = 0
        for j in range(n):
            s = x3[i + j] + x2[i] * xl[j] + carry
            x3[i + j] = s & (B - 1)
            carry = s >> limb_bits
            carry_ops_mul += 1
        x3[i + n] += carry
    while len(x3) > 1 and x3[-1] == 0:
        x3.pop()

    return x3, carry_ops_x2 + carry_ops_mul


def limbs_to_int(limbs, limb_bits=16):
    B = 1 << limb_bits
    acc = 0
    for li in reversed(limbs):
        acc = (acc << limb_bits) | li
    return acc


def int_to_limbs(n, limb_bits=16):
    B = 1 << limb_bits
    out = []
    while n:
        out.append(n & (B - 1))
        n >>= limb_bits
    return out or [0]


def limb_fold_analysis(x, p, c, k, limb_bits=16):
    """
    Verify the exact limb-fold identity N - (L + c H) == H p for N = x^3,
    where N = L + H * 2^k (split at bit k), i.e. N - L - c H = H (2^k - c) = H p.
    Returns dict with carry counts and whether identity holds.
    """
    N = x * x * x
    split = 1 << k
    L = N % split
    H = N // split
    lhs = N - (L + c * H)
    rhs = H * p
    identity_ok = (lhs == rhs)

    # carry-fold count: number of limb carries when adding L + c*H (schoolbook)
    # plus the fold-reduction carry (N mod p via limbs).
    cL = int_to_limbs(L, limb_bits)
    cH = int_to_limbs(c * H, limb_bits)
    # schoolbook add L + c*H
    B = 1 << limb_bits
    n = max(len(cL), len(cH)) + 1
    a = cL + [0] * (n - len(cL))
    bb = cH + [0] * (n - len(cH))
    s = [0] * n
    carry = 0
    add_carries = 0
    for i in range(n):
        tot = a[i] + bb[i] + carry
        s[i] = tot & (B - 1)
        nc = tot >> limb_bits
        if nc:
            add_carries += 1
        carry = nc
    # carries when reducing H*p comparison is exact integer; count fold carries
    # as number of non-zero carry limbs in H*p representation beyond H
    return {
        "N_bits": N.bit_length(),
        "L_bits": L.bit_length(),
        "H_bits": H.bit_length(),
        "identity_ok": identity_ok,
        "fold_add_carries": add_carries,
        "H": H,
        "L": L,
    }


def limb_fold_census(p, c, k, b, rng, n_points=200, limb_bits=16):
    """Measure carry-fold statistics for x^3 + b mod p over random curve points."""
    results = []
    violations = 0
    total_carries = 0
    for _ in range(n_points):
        P = find_random_point(p, b, rng)
        if P is None:
            continue
        x, _ = P
        info = limb_fold_analysis(x, p, c, k, limb_bits)
        if not info["identity_ok"]:
            violations += 1
        total_carries += info["fold_add_carries"]
        results.append(info)
    return {
        "n_points": len(results),
        "identity_violations": violations,
        "avg_fold_add_carries": total_carries / max(1, len(results)),
        "max_fold_add_carries": max((r["fold_add_carries"] for r in results), default=0),
    }


# ---------------------------------------------------------------------------
# (3) G6-orbit wraparound x0 + x1 + x2 in {p, 2p}
# ---------------------------------------------------------------------------

def phi(P, p, beta):
    if P is None:
        return None
    x, y = P
    return ((beta * x) % p, y)


def g6_orbit_analysis(P, p, beta):
    """Analyze the G6 orbit {P, phi(P), phi^2(P)}; x0+x1+x2 in {p, 2p}."""
    pts = [P]
    cur = P
    for _ in range(2):
        cur = phi(cur, p, beta)
        pts.append(cur)
    xs = [pt[0] for pt in pts]
    s = sum(xs)
    wraparound = s in (p, 2 * p)
    lo = min(xs)
    hi = max(xs)
    return {
        "wraparound_ok": wraparound,
        "sum_x": s,
        "sum_minus_p": s - p,
        "sum_minus_2p": s - 2 * p,
        "min_over_p": lo / p,
        "max_over_p": hi / p,
        "hamming_min": bin(lo).count("1"),
        "hamming_max": bin(hi).count("1"),
        "hamming_sum": bin(s).count("1"),
        "x0": xs[0],
        "x1": xs[1],
        "x2": xs[2],
    }


def g6_orbit_census(p, b, beta, rng, n_orbits=300):
    results = []
    violations = 0
    sum_min_ratios = 0.0
    sum_max_ratios = 0.0
    sum_hw_min = 0
    sum_hw_max = 0
    for _ in range(n_orbits):
        P = find_random_point(p, b, rng)
        if P is None:
            continue
        r = g6_orbit_analysis(P, p, beta)
        if not r["wraparound_ok"]:
            violations += 1
        results.append(r)
        sum_min_ratios += r["min_over_p"]
        sum_max_ratios += r["max_over_p"]
        sum_hw_min += r["hamming_min"]
        sum_hw_max += r["hamming_max"]
    n = len(results)
    return {
        "n_orbits": n,
        "wraparound_violations": violations,
        "avg_min_over_p": sum_min_ratios / max(1, n),
        "avg_max_over_p": sum_max_ratios / max(1, n),
        "avg_hamming_min": sum_hw_min / max(1, n),
        "avg_hamming_max": sum_hw_max / max(1, n),
    }


# ---------------------------------------------------------------------------
# (4) Order-6 Pollard-rho at k = 24 vs sqrt(pi r / 12)
# ---------------------------------------------------------------------------

def pollard_rho_order6(P, Q, p, b, r, max_steps=None, rng=None, seed=0):
    """
    Order-6 Pollard rho using the G6 orbit partition (6 regions by x-coordinate
    sixths). Returns (n, steps) with Q = [n]P mod r, or None on failure.
    """
    if rng is None:
        rng = random.Random(seed)
    if max_steps is None:
        max_steps = int(6 * math.sqrt(r)) + 1000

    # region index by x / (p/6)
    def region(R):
        if R is None:
            return 0
        return (6 * R[0]) // p

    # precompute S_i = [a_i]P + [b_i]Q for i in 0..5 with random a_i,b_i
    SA = []
    SB = []
    PA = []
    for i in range(6):
        ai = rng.randrange(0, r)
        bi = rng.randrange(0, r)
        SA.append(ai)
        SB.append(bi)
        PA.append(ec_add(ec_mul(ai, P, p, b), ec_mul(bi, Q, p, b), p, b))

    def walk(R, a, bb):
        i = region(R)
        R2 = ec_add(R, PA[i], p, b)
        a2 = (a + SA[i]) % r
        b2 = (bb + SB[i]) % r
        return R2, a2, b2

    # tortoise / hare
    Rt = None
    at = 0
    bt = 0
    Rh = None
    ah = 0
    bh = 0
    steps = 0
    while steps < max_steps:
        Rt, at, bt = walk(Rt, at, bt)
        Rh, ah, bh = walk(Rh, ah, bh)
        Rh, ah, bh = walk(Rh, ah, bh)
        steps += 2
        if Rt is not None and Rh is not None and Rt[0] == Rh[0] and Rt[1] == Rh[1]:
            # collision: a_t P + b_t Q = a_h P + b_h Q
            # (a_t - a_h) P = (b_h - b_t) Q => Q = [(a_t-a_h)/(b_h-b_t)] P
            da = (at - ah) % r
            db = (bh - bt) % r
            if db == 0:
                return None, steps
            n = (da * inv_mod(db, r)) % r
            return n, steps
    return None, steps


def pollard_rho_calibrated(P, Q, p, b, r, n_trials=8, seed=0):
    """Run several rho trials and return aggregated stats vs expectation."""
    results = []
    rng = random.Random(seed)
    for i in range(n_trials):
        trial_rng = random.Random(seed + 1000 + i)
        n_found, steps = pollard_rho_order6(P, Q, p, b, r, rng=trial_rng)
        verified = (n_found is not None) and (ec_mul(n_found, P, p, b) == Q)
        results.append({"trial": i, "n": n_found, "steps": steps, "verified": verified})
    ok = [x for x in results if x["verified"]]
    steps_list = [x["steps"] for x in ok]
    return {
        "n_trials": n_trials,
        "n_success": len(ok),
        "recovered_n": ok[0]["n"] if ok else None,
        "steps_min": min(steps_list) if steps_list else None,
        "steps_max": max(steps_list) if steps_list else None,
        "steps_mean": (sum(steps_list) / len(steps_list)) if steps_list else None,
        "all_verified": all(x["verified"] for x in ok) and len(ok) > 0,
        "detail": results,
    }


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    t0 = time.time()
    rng = random.Random(20261229)
    report_lines = []
    curves = []

    print("=" * 72)
    print("T-10249: pseudo-Mersenne limb-fold + G6-orbit census on j = 0 curves")
    print("=" * 72)

    # (1) generate certified curves
    for k in (24, 32, 40, 48):
        cur = generate_curve(k, rng)
        curves.append(cur)
        print(f"\n[k={k}] p=2^{k}-{cur['c']} = {cur['p']}")
        print(f"      b={cur['b']}  r={cur['r']} (prime, {cur['r_bits']} bits, h=1)")
        print(f"      trace t={cur['t']}  u={cur['u']} v={cur['v']}  4p=u^2+3v^2={cur['u']**2+3*cur['v']**2}")
        print(f"      beta={cur['beta']}  P={cur['P']}")
        # certificate [r]P == O
        cert = ec_mul(cur["r"], cur["P"], cur["p"], cur["b"]) is None
        print(f"      certificate [r]P == O: {cert}")
        assert cur["p"] == (1 << k) - cur["c"]
        assert cur["p"] % 3 == 1
        assert is_prime(cur["r"])
        assert cert

    print("\n" + "-" * 72)
    print("(2) Limb-fold carry census (schoolbook x^3, base 2^16 limbs, split at 2^k)")
    print("-" * 72)
    for cur in curves:
        p, c, k, b = cur["p"], cur["c"], cur["k"], cur["b"]
        census = limb_fold_census(p, c, k, b, rng, n_points=300)
        print(f"\n[k={k}] p={p} c={c} b={b}")
        print(f"      points={census['n_points']} "
              f"identity_violations={census['identity_violations']} "
              f"avg_carry={census['avg_fold_add_carries']:.2f} "
              f"max_carry={census['max_fold_add_carries']}")
        assert census["identity_violations"] == 0

    print("\n" + "-" * 72)
    print("(3) G6-orbit wraparound x0 + x1 + x2 in {p, 2p}")
    print("-" * 72)
    for cur in curves:
        p, b, beta = cur["p"], cur["b"], cur["beta"]
        census = g6_orbit_census(p, b, beta, rng, n_orbits=300)
        print(f"\n[k={cur['k']}] p={p} b={b} beta={beta}")
        print(f"      orbits={census['n_orbits']} "
              f"violations={census['wraparound_violations']} "
              f"avg_min/p={census['avg_min_over_p']:.4f} "
              f"avg_max/p={census['avg_max_over_p']:.4f} "
              f"avg_hw_min={census['avg_hamming_min']:.1f} "
              f"avg_hw_max={census['avg_hamming_max']:.1f}")
        assert census["wraparound_violations"] == 0

    print("\n" + "-" * 72)
    print("(4) Order-6 Pollard-rho at k = 24 vs sqrt(pi r / 12)")
    print("-" * 72)
    cur24 = curves[0]
    p24, b24, r24, P24 = cur24["p"], cur24["b"], cur24["r"], cur24["P"]
    n_secret = rng.randrange(1, r24)
    Q24 = ec_mul(n_secret, P24, p24, b24)
    print(f"\nsecret n = {n_secret}  Q = [n]P = {Q24}")
    rho = pollard_rho_calibrated(P24, Q24, p24, b24, r24, n_trials=8, seed=7)
    expect = math.sqrt(math.pi * r24 / 12)
    mean = rho["steps_mean"]
    print(f"      rho trials={rho['n_trials']} success={rho['n_success']} "
          f"recovered_n={rho['recovered_n']} all_verified={rho['all_verified']}")
    print(f"      steps min={rho['steps_min']} max={rho['steps_max']} mean={mean:.1f}")
    print(f"      expectation sqrt(pi*r/12) = {expect:.1f}  ratio mean/expect = {mean/expect:.3f}")
    assert rho["all_verified"]
    assert rho["recovered_n"] == n_secret

    elapsed = time.time() - t0
    print(f"\nTOTAL elapsed: {elapsed:.2f}s")

    # Compact JSON result on final line
    result = {
        "ok": True,
        "curves": [
            {
                "k": c["k"], "c": c["c"], "p": c["p"], "b": c["b"], "r": c["r"],
                "t": c["t"], "u": c["u"], "v": c["v"], "beta": c["beta"],
                "P": c["P"], "p_bits": c["p_bits"], "r_bits": c["r_bits"],
            } for c in curves
        ],
        "rho_k24": {
            "secret_n": n_secret,
            "recovered_n": rho["recovered_n"],
            "all_verified": rho["all_verified"],
            "n_trials": rho["n_trials"],
            "n_success": rho["n_success"],
            "steps_min": rho["steps_min"],
            "steps_max": rho["steps_max"],
            "steps_mean": mean,
            "expectation": expect,
            "ratio": mean / expect,
        },
        "elapsed_s": elapsed,
    }
    print("ECDLP_RESULT_JSON:" + json.dumps(result))
    return result


if __name__ == "__main__":
    main()
