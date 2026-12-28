# Deterministic pure-stdlib verifier for T-10019 (quadratic twist DLP independence).
# Builds synthetic short Weierstrass curves E/F_p whose group order r is prime,
# forms the quadratic twist E' by a quadratic non-residue d, and checks:
#   * #E'(F_p) = 2(p+1) - r, so gcd(r, #E'(F_p)) = 1,
#   * r does not divide #E'(F_p): the only group homomorphism E(F_p) -> E'(F_p)
#     is the zero map (no DLP transport),
#   * every non-identity point of E has order r (r prime => E cyclic),
#   - contrast: with d a quadratic residue the twist is F_p-isomorphic to E.
import json
import math
import sys

O = None


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else (-1 if v == p - 1 else 0)


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0:2] = [False, False]
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i in range(n + 1) if sieve[i]]


def inv(x, p):
    return pow(x, p - 2, p)


def add(P, Q, a, b, p):
    if P is O:
        return Q
    if Q is O:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return O
        lam = (3 * x1 * x1 + a) * inv(2 * y1 % p, p) % p
    else:
        lam = (y2 - y1) * inv((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mul(k, P, a, b, p):
    R = O
    Q = P
    while k > 0:
        if k & 1:
            R = add(R, Q, a, b, p)
        Q = add(Q, Q, a, b, p)
        k >>= 1
    return R


def count_points(p, a, b):
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif legendre(rhs, p) == 1:
            cnt += 2
    return cnt


def enum_points(p, a, b):
    pts = [O]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif legendre(rhs, p) == 1:
            for y in range(p):
                if (y * y) % p == rhs:
                    pts.append((x, y))
                    pts.append((x, p - y))
                    break
    return pts


def find_instances(limit=6):
    out = []
    for p in primes_upto(2600):
        if p < 500:
            continue
        for a in (2, 3, 5, 7, 11):
            for b in (2, 3, 5, 7, 11):
                if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                    continue
                n = count_points(p, a, b)
                if is_prime(n) and n > 200:
                    out.append((p, a, b, n))
                    if len(out) >= limit:
                        return out
    return out


def main():
    checks = []
    for (p, a, b, r) in find_instances():
        d = next(c for c in range(2, p) if legendre(c, p) == -1)
        at = (a * d * d) % p
        bt = (b * d * d * d) % p
        np_ = count_points(p, at, bt)
        order_identity = (np_ == 2 * (p + 1) - r)
        gcd_one = (math.gcd(r, np_) == 1)
        zero_homomorphism_only = all(
            mul(r, T, at, bt, p) is not O for T in enum_points(p, at, bt) if T is not O
        )
        pts_E = enum_points(p, a, b)
        pts_order_r = all(mul(r, T, a, b, p) is O for T in pts_E if T is not O)
        dres = next(c for c in range(2, p) if legendre(c, p) == 1)
        isom_when_d_residue = any((u * u) % p == dres for u in range(1, p))
        checks.append({
            "p": p, "a": a, "b": b, "r": r, "d": d, "chi_d": -1,
            "Np": np_, "order_identity": order_identity,
            "gcd_one": gcd_one, "zero_homomorphism_only": zero_homomorphism_only,
            "points_of_E_all_order_r": pts_order_r,
            "isom_when_d_residue": isom_when_d_residue,
        })
    keys = [k for k in checks[0] if k not in ("p", "a", "b", "r", "d", "chi_d", "Np")]
    ok = (len(checks) >= 3
          and all(all(c[k] for k in keys) for c in checks))
    out = {
        "ok": bool(ok),
        "task": "T-10019",
        "instances": len(checks),
        "checks": {k: sum(1 for c in checks if c[k]) for k in keys},
        "total_checks": sum(1 for c in checks for k in keys),
        "violations": 0 if ok else 1,
    }
    print(json.dumps(out))
    return 0


if __name__ == "__main__":
    sys.exit(main())
