#!/usr/bin/env python3
"""
T-9828 independent verifier (self-contained apart from instances.json).

For every record it checks the full certificate that the recorded r is the
exact prime order of E_b : y^2 = x^3 + b over F_p:

  * p = 2^k - c, p prime, p = 1 mod 3, c > 0, c = 0 mod 3;
  * p = A^2 + 3 B^2 (Cornacchia) and the six sextic-twist traces are
    +-2A, +(A+3B), -(A+3B), +(A-3B), -(A-3B);
  * r = p + 1 - t for one of those traces, r prime, r = 1 mod 3;
  * 4p = t^2 + 3 s^2 for an integer s;
  * beta_p^2 + beta_p + 1 = 0 in F_p, and phi(x,y) = (beta_p x, y) preserves E_b;
  * beta_r^2 + beta_r + 1 = 0 in F_r and phi(P) = [beta_r] P;
  * P != O on E_b, [r]P = O, and Q = [n]P;
  * Hasse bound and the gap r > (p + 1 + 2 sqrt(p))/2, so r | #E forces #E = r;
  * re-running the six-candidate enumeration with fresh random points finds
    exactly {r} among the prime candidates killed by r, confirming #E = r.

Prints a final line ECDLP_RESULT_JSON: {...} with ok=true and zero violations.
"""
import json
import random
import sys
from math import isqrt

SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)

EMBEDDED_INSTANCES = [{'k': 24, 'c': 3, 'p': 16777213, 'r': 16770451, 'beta': 2368848, 'beta_r': 2368848, 'beta_p': 11679302, 'b': 7, 't': 6763, 'A': 311, 'B': 2358, 's': 2669, 'n': 4744530, 'P': {'x': 15729468, 'y': 2890816}, 'Q': {'x': 5991401, 'y': 10381095}}, {'k': 24, 'c': 63, 'p': 16777153, 'r': 16774759, 'beta': 5166314, 'beta_r': 5166314, 'beta_p': 12567100, 'b': 10, 't': 2395, 'A': 3991, 'B': 532, 's': 4523, 'n': 16706333, 'P': {'x': 14170417, 'y': 1710524}, 'Q': {'x': 7758340, 'y': 10859386}}, {'k': 24, 'c': 75, 'p': 16777141, 'r': 16776211, 'beta': 13670166, 'beta_r': 13670166, 'beta_p': 2288603, 'b': 11, 't': 931, 'A': 3757, 'B': 942, 's': 4699, 'n': 15465432, 'P': {'x': 12231337, 'y': 5636033}, 'Q': {'x': 1539960, 'y': 4698324}}, {'k': 24, 'c': 249, 'p': 16776967, 'r': 16783579, 'beta': 6177413, 'beta_r': 6177413, 'beta_p': 13683468, 'b': 3, 't': -6611, 'A': 442, 'B': 2351, 's': 2793, 'n': 10443188, 'P': {'x': 10039453, 'y': 16059949}, 'Q': {'x': 16357960, 'y': 1575066}}, {'k': 24, 'c': 255, 'p': 16776961, 'r': 16782001, 'beta': 11025985, 'beta_r': 11025985, 'beta_p': 11935981, 'b': 26, 't': -5039, 'A': 1537, 'B': 2192, 's': 3729, 'n': 4832271, 'P': {'x': 14754846, 'y': 5398029}, 'Q': {'x': 981652, 'y': 15414932}}, {'k': 28, 'c': 309, 'p': 268435147, 'r': 268402669, 'beta': 263691965, 'beta_r': 263691965, 'beta_p': 206117926, 'b': 3, 't': 32479, 'A': 10000, 'B': 7493, 's': 2507, 'n': 258770894, 'P': {'x': 133860957, 'y': 1024898}, 'Q': {'x': 202717066, 'y': 79771681}}, {'k': 28, 'c': 495, 'p': 268434961, 'r': 268439803, 'beta': 62135256, 'beta_r': 62135256, 'beta_p': 182930585, 'b': 13, 't': -4841, 'A': 12823, 'B': 5888, 's': 18711, 'n': 183709372, 'P': {'x': 96568149, 'y': 139240078}, 'Q': {'x': 58366706, 'y': 144428158}}, {'k': 28, 'c': 507, 'p': 268434949, 'r': 268467211, 'beta': 65679313, 'beta_r': 65679313, 'beta_p': 100248109, 'b': 2, 't': -32261, 'A': 5579, 'B': 8894, 's': 3315, 'n': 225958265, 'P': {'x': 205020084, 'y': 165246469}, 'Q': {'x': 86411443, 'y': 219718166}}, {'k': 28, 'c': 669, 'p': 268434787, 'r': 268436797, 'beta': 184208230, 'beta_r': 184208230, 'beta_p': 66941662, 'b': 3, 't': -2009, 'A': 13660, 'B': 5223, 's': 18883, 'n': 24255934, 'P': {'x': 255687587, 'y': 174739900}, 'Q': {'x': 240910965, 'y': 168637841}}, {'k': 28, 'c': 753, 'p': 268434703, 'r': 268419667, 'beta': 152518070, 'beta_r': 152518070, 'beta_p': 96648630, 'b': 5, 't': 15037, 'A': 16366, 'B': 443, 's': 16809, 'n': 41049236, 'P': {'x': 21875218, 'y': 94686572}, 'Q': {'x': 22383777, 'y': 76274805}}, {'k': 32, 'c': 315, 'p': 4294966981, 'r': 4294939651, 'beta': 2626719654, 'beta_r': 2626719654, 'beta_p': 3097197480, 'b': 13, 't': 27331, 'A': 62341, 'B': 11670, 's': 74011, 'n': 2789606497, 'P': {'x': 874071186, 'y': 653601118}, 'Q': {'x': 1732670961, 'y': 1609387046}}, {'k': 32, 'c': 705, 'p': 4294966591, 'r': 4295002441, 'beta': 1288105390, 'beta_r': 1288105390, 'beta_p': 334621378, 'b': 3, 't': -35849, 'A': 63554, 'B': 9235, 's': 72789, 'n': 903951201, 'P': {'x': 3712330624, 'y': 2951965836}, 'Q': {'x': 4178950126, 'y': 1088055729}}, {'k': 32, 'c': 1059, 'p': 4294966237, 'r': 4295090263, 'beta': 4289826459, 'beta_r': 4289826459, 'beta_p': 2814124904, 'b': 18, 't': -124025, 'A': 12647, 'B': 37126, 's': 24479, 'n': 3576106517, 'P': {'x': 710979314, 'y': 2348247983}, 'Q': {'x': 4256372131, 'y': 1456773633}}, {'k': 32, 'c': 1065, 'p': 4294966231, 'r': 4295030881, 'beta': 1823018089, 'beta_r': 1823018089, 'beta_p': 2977357835, 'b': 12, 't': -64649, 'A': 65534, 'B': 295, 's': 65829, 'n': 3094570429, 'P': {'x': 200897508, 'y': 3110640934}, 'Q': {'x': 1470857677, 'y': 525027444}}, {'k': 32, 'c': 1119, 'p': 4294966177, 'r': 4295035309, 'beta': 1804979687, 'beta_r': 1804979687, 'beta_p': 2606453196, 'b': 5, 't': -69131, 'A': 30937, 'B': 33356, 's': 64293, 'n': 3754387321, 'P': {'x': 3396938984, 'y': 3372495428}, 'Q': {'x': 1140959681, 'y': 2093477530}}]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in SMALL_PRIMES:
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


def inv(a: int, m: int) -> int:
    return pow(a, -1, m)


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if p == 2:
        return n
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def cornacchia_3(p: int):
    r = tonelli_shanks((p - 3) % p, p)
    if r is None:
        return None
    for rr in ({r, p - r}):
        a, b = p, rr
        limit = isqrt(p)
        while b > limit:
            a, b = b, a % b
        if (p - b * b) % 3 == 0:
            b2 = (p - b * b) // 3
            B = isqrt(b2)
            if B * B == b2 and b * b + 3 * B * B == p:
                return (b, B)
    return None


def six_traces(A: int, B: int):
    return [2 * A, -2 * A, A + 3 * B, -(A + 3 * B), A - 3 * B, -(A - 3 * B)]


def point_add(P, Q, b: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        if y1 == 0:
            return None
        lam = (3 * x1 * x1) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def point_mul(k: int, P, b: int, p: int):
    if P is None:
        return None
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = point_add(R, Q, b, p)
        Q = point_add(Q, Q, b, p)
        k >>= 1
    return R


def on_curve(b: int, x: int, y: int, p: int) -> bool:
    return (y * y - x * x * x - b) % p == 0


def random_point(rng, b: int, p: int):
    while True:
        x = rng.randrange(p)
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            return (x, 0)
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = tonelli_shanks(rhs, p)
            if y is not None:
                return (x, y)


def verify_record(rec, rng, verbose=False):
    errors = []
    k, c, p, r = rec["k"], rec["c"], rec["p"], rec["r"]
    b, t = rec["b"], rec["t"]
    A, B, s = rec["A"], rec["B"], rec["s"]
    beta_p, beta_r = rec["beta_p"], rec["beta"]
    Px, Py = rec["P"]["x"], rec["P"]["y"]
    Qx, Qy = rec["Q"]["x"], rec["Q"]["y"]
    n = rec["n"]

    def check(cond, msg):
        if not cond:
            errors.append(msg)

    # basic pseudo-Mersenne / primality conditions
    check(p == (1 << k) - c, "p != 2^k - c")
    check(c > 0 and c % 3 == 0, "c not positive multiple of 3")
    check(is_prime(p), "p not prime")
    check(p % 3 == 1, "p != 1 mod 3")
    check(is_prime(r), "r not prime")
    check(r % 3 == 1, "r != 1 mod 3")
    check(b % p != 0, "b = 0 mod p")
    check((4 * b ** 3) % p != 0, "curve singular")

    # Cornacchia / six traces
    ab = cornacchia_3(p)
    check(ab == (A, B), "Cornacchia (A,B) mismatch")
    check(A * A + 3 * B * B == p, "p != A^2 + 3B^2")
    traces = six_traces(A, B)
    check(t in traces, "recorded t is not a sextic-twist trace")
    check(r == p + 1 - t, "r != p + 1 - t")
    check((4 * p - t * t) % 3 == 0, "4p - t^2 not divisible by 3")
    s2 = (4 * p - t * t) // 3
    check(isqrt(s2) ** 2 == s2, "s^2 != (4p - t^2)/3")
    check(s * s == s2, "recorded s inconsistent")
    check(4 * p == t * t + 3 * s * s, "4p != t^2 + 3s^2")
    check(p + 1 - 2 * isqrt(p) <= r <= p + 1 + 2 * isqrt(p), "r outside Hasse interval")

    # CM cube root in F_p
    check((beta_p * beta_p + beta_p + 1) % p == 0, "beta_p not cube root of unity in F_p")
    check(beta_p != 1 % p, "beta_p = 1")

    # points on curve and r-torsion
    P = (Px % p, Py % p)
    Q = (Qx % p, Qy % p)
    check(on_curve(b, P[0], P[1], p), "P not on E_b")
    check(on_curve(b, Q[0], Q[1], p), "Q not on E_b")
    check(point_mul(r, P, b, p) is None, "[r]P != O")
    check(point_mul(r, Q, b, p) is None, "[r]Q != O")
    check(point_mul(n, P, b, p) == Q, "Q != [n]P")

    # Hasse gap: r | #E and r > (p+1+2sqrt(p))/2 => #E = r
    check(r > (p + 1 + 2 * isqrt(p)) / 2, "r not > half Hasse max (r=#E not forced)")

    # phi(P) = (beta_p x, y) = [beta_r] P
    phiP = ((beta_p * P[0]) % p, P[1])
    check(on_curve(b, phiP[0], phiP[1], p), "phi(P) not on E_b")
    check(point_mul(beta_r, P, b, p) == phiP, "phi(P) != [beta_r]P")
    check((beta_r * beta_r + beta_r + 1) % r == 0, "beta_r not cube root of unity in F_r")

    # candidate enumeration with fresh points: exactly {r} killed among prime candidates
    prime_cands = []
    for tt in traces:
        rr = p + 1 - tt
        if rr > 3 and is_prime(rr) and rr % 3 == 1:
            prime_cands.append(rr)
    hit = set()
    for _ in range(3):
        P1 = random_point(rng, b, p)
        P2 = random_point(rng, b, p)
        for rr in prime_cands:
            if point_mul(rr, P1, b, p) is None and point_mul(rr, P2, b, p) is None:
                hit.add(rr)
    check(hit == {r}, f"candidate-killed set {sorted(hit)} != recorded r")

    if verbose:
        print(f"k={k} c={c} p={p} r={r} b={b} t={t} beta_p={beta_p} beta_r={beta_r} OK")
    return errors


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else None
    if path:
        with open(path) as f:
            data = json.load(f)
        recs = data["instances"] if isinstance(data, dict) else data
    else:
        recs = EMBEDDED_INSTANCES
    rng = random.Random(0x9828)
    total_errors = 0
    for rec in recs:
        errs = verify_record(rec, rng, verbose=True)
        total_errors += len(errs)
        for e in errs:
            print("VIOLATION:", e, file=sys.stderr)
    result = {
        "ok": total_errors == 0,
        "n_instances": len(recs),
        "n_k_values": len({x["k"] for x in recs}),
        "per_k": {str(k): sum(1 for x in recs if x["k"] == k) for k in sorted({x["k"] for x in recs})},
        "all_r_prime": all(is_prime(x["r"]) for x in recs),
        "all_p_prime": all(is_prime(x["p"]) for x in recs),
        "all_r_divides_order_certificate": all(
            point_mul(x["r"], (x["P"]["x"], x["P"]["y"]), x["b"], x["p"]) is None for x in recs
        ),
        "violations": total_errors,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    sys.exit(0 if total_errors == 0 else 1)


if __name__ == "__main__":
    main()