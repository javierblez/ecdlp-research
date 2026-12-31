#!/usr/bin/env python3
"""Independent verifier for the T-10523 census artifact.

Runs the submitted census script, parses its final JSON line, and recomputes
the key arithmetic facts with separate implementations (deterministic
Miller-Rabin, Tonelli-Shanks, Cornacchia, and explicit scalar multiplication).
Stdlib only.  Exits 0 and prints a final JSON line with ok=true on success.
"""
import json
import math
import subprocess
import sys

SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n):
    if n < 2:
        return False
    for p in SMALL:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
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


def sqrt_mod(a, p):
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
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def cornacchia_3(p):
    t = sqrt_mod(-3 % p, p)
    assert t is not None
    for start in (t, p - t):
        a, b = p, start
        while b * b >= p:
            a, b = b, a % b
        x = b
        rem = p - x * x
        if rem % 3 == 0:
            y2 = rem // 3
            y = math.isqrt(y2)
            if y * y == y2:
                return x, y
    raise AssertionError("no representation")


def pos_traces(x, y):
    return [2 * x, -x - 3 * y, 3 * y - x]


def add(P, Q, p, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = 3 * x1 * x1 * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mul(k, P, p, b):
    R = None
    while k:
        if k & 1:
            R = add(R, P, p, b)
        P = add(P, P, p, b)
        k >>= 1
    return R


def point_on_curve(b, p, limit=200000):
    for x in range(limit):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) != 1:
            continue
        y = sqrt_mod(rhs, p)
        if y is not None:
            return (x, y)
    return None


def seq(n, t, p):
    if n == 0:
        return 2
    if n == 1:
        return t
    a, b = 2, t
    for _ in range(2, n + 1):
        a, b = b, t * b - p * a
    return b


def verify_curve(curve):
    k = curve["k"]
    p = curve["chosen_p"]
    r = curve["prime_order_r"]
    b = curve["minimal_b"]
    assert is_prime(p), (k, "p not prime")
    assert is_prime(r), (k, "r not prime")
    # Cornacchia and six traces/orders
    x, y = cornacchia_3(p)
    tp = pos_traces(x, y)
    traces = tp + [-t for t in tp]
    orders = [p + 1 - t for t in traces]
    assert r in orders, (k, "r not a sextic-twist order")
    # literal minimum is the first c with prime p and p = 1 mod 3
    two_k = 1 << k
    c = 3
    while c < curve["literal_c"]:
        assert not is_prime(two_k - c), (k, "smaller c has prime p")
        c += 6
    assert curve["literal_c"] == c
    # first prime-twist c is the chosen c, and no earlier c has a prime order
    c2 = curve["literal_c"]
    while c2 < curve["chosen_c"]:
        pp = two_k - c2
        if pp % 3 == 1 and is_prime(pp):
            xx, yy = cornacchia_3(pp)
            tt = pos_traces(xx, yy)
            oo = [pp + 1 - t for t in tt + [-u for u in tt]]
            assert not any(is_prime(N) for N in oo), (k, "earlier prime twist")
        c2 += 6
    # literal factors: every composite order at the literal c is present once
    xl, yl = cornacchia_3(curve["literal_p"])
    tl = pos_traces(xl, yl)
    ol = [curve["literal_p"] + 1 - t for t in tl + [-u for u in tl]]
    comp_lit = {N for N in ol if not is_prime(N)}
    got_lit = {f["order"]: f for f in curve["literal_composite_factors"]}
    assert set(got_lit) == comp_lit, (k, "literal factor coverage")
    for N, f in got_lit.items():
        assert 1 < f["factor"] < N
        assert f["factor"] * f["cofactor"] == N
    # chosen factors: every composite order at the chosen c is present once
    comp_ch = {N for N in orders if not is_prime(N)}
    got_ch = {f["order"]: f for f in curve["chosen_composite_factors"]}
    assert set(got_ch) == comp_ch, (k, "chosen factor coverage")
    for N, f in got_ch.items():
        assert 1 < f["factor"] < N
        assert f["factor"] * f["cofactor"] == N
    # minimal b: exact scan over all smaller b with the [r]P criterion
    def has_order_r(bb):
        P = point_on_curve(bb, p)
        if P is None:
            return False
        if mul(r, P, p, bb) is not None:
            return False
        for N in orders:
            if N != r and mul(N, P, p, bb) is None:
                return False
        return True
    for bb in range(1, b):
        assert not has_order_r(bb), (k, "smaller b has order r")
    assert has_order_r(b), (k, "reported b does not have order r")
    # witnesses
    P = tuple(curve["witness_P"])
    P2 = tuple(curve["witness_P2"])
    assert P != P2
    assert P[0] * P[0] * P[0] + b % p == P[1] * P[1] % p
    assert P2[0] * P2[0] * P2[0] + b % p == P2[1] * P2[1] % p
    assert mul(r, P, p, b) is None
    assert mul(r, P2, p, b) is None
    # Hasse / CM / 3-orbit
    t = p + 1 - r
    cf2 = 4 * p - t * t
    assert cf2 >= 0 and cf2 % 3 == 0
    cf = math.isqrt(cf2 // 3)
    assert cf * cf == cf2 // 3
    assert curve["c_f"] == cf
    assert 4 * p == t * t + 3 * cf * cf
    assert 2 * r > p + 1 + 2 * (math.isqrt(p) + 1)
    assert sum(tp) == 0
    op = [p + 1 - u for u in tp]
    on = [p + 1 + u for u in tp]
    assert sum(op) == 3 * (p + 1)
    assert sum(on) == 3 * (p + 1)
    assert sum(orders) == 6 * (p + 1)
    # extension cofactors
    for n in range(2, 6):
        Nn = p ** n + 1 - seq(n, t, p)
        assert Nn % r == 0
        assert curve["extension_cofactors"][str(n)]["N_n"] == Nn
        assert curve["extension_cofactors"][str(n)]["C_n"] == Nn // r
    return True


def main():
    script = sys.argv[1] if len(sys.argv) > 1 else "census_t10523.py"
    proc = subprocess.run([sys.executable, script], capture_output=True, text=True, check=True)
    last = proc.stdout.strip().splitlines()[-1]
    data = json.loads(last)
    assert data["ok"] is True
    for curve in data["curves"]:
        verify_curve(curve)
    print(f"verified {len(data['curves'])} curves: k=52,56,60")
    print(json.dumps({"ok": True, "independent_verification": True,
                      "curves": [c["k"] for c in data["curves"]]},
                     separators=(",", ":")))


if __name__ == "__main__":
    main()
