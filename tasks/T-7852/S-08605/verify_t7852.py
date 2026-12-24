#!/usr/bin/env python3
"""Pure-stdlib deterministic census for T-7852: six sextic-twist orders of
j=0 curves y^2 = x^3 + b over pseudo-Mersenne prime fields p = 2^k - c.

For each k in {16,20,24,28,32}, deterministically searches small c with
p = 2^k - c prime and p = 1 mod 3, runs Cornacchia on 4p = t^2 + 3v^2 with
t = 1 mod 3, forms the six unit-orbit traces, selects the unique twist class
b whose order r = p+1 - t_prime is prime, certifies beta^2+beta+1 = 0 mod p,
lambda^2+lambda+1 = 0 mod r, phi(P) = [lambda]P, [r]P = O, and compares the
trace-formula orders against direct point counting (k=16) or independent BSGS
order computation (k>16).

Note on the mod-3 pattern: for p = 1 mod 3 the six unit-orbit traces have
residues {t,t,t,-t,-t,-t} mod 3, so the six orders p+1-trace always contain
three orders congruent 1 mod 3 (coprime to 3) and three divisible by 3 when
t != 0 mod 3 (or six coprime if t = 0 mod 3).  The script records the actual
counts and refutes the task text's claimed one-vs-five pattern.
"""
import json
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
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
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def factor_distinct(n: int):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out.append(n)
    return out


def primitive_root(p: int) -> int:
    facs = factor_distinct(p - 1)
    g = 2
    while True:
        if all(pow(g, (p - 1) // q, p) != 1 for q in facs):
            return g
        g += 1


def cornacchia_4p(p: int):
    """Find (t, v) with 4p = t^2 + 3v^2 and t = 1 mod 3."""
    r0 = tonelli_shanks((-3) % p, p)
    if r0 is None:
        raise ValueError("p not 1 mod 3")
    for root in (r0, p - r0):
        a0, a1 = p, root
        while a1 * a1 > p:
            a0, a1 = a1, a0 % a1
        rem = p - a1 * a1
        if rem % 3 != 0:
            continue
        b2 = rem // 3
        b = math.isqrt(b2)
        if b * b != b2:
            continue
        t = 2 * a1
        if t % 3 != 1:
            t = -t
        v = 2 * b
        if t % 3 == 1 and 4 * p == t * t + 3 * v * v:
            return t, v
    raise RuntimeError("Cornacchia representation not found")


def trace_set(t: int, v: int):
    return [t, -t, (t + 3 * v) // 2, (-t + 3 * v) // 2,
            (t - 3 * v) // 2, (-t - 3 * v) // 2]


def ec_add(P, Q, b: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, b: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, b, p)
        Q = ec_add(Q, Q, b, p)
        k >>= 1
    return R


def find_point(b: int, p: int, start: int = 1):
    for x in range(start, p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            continue
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            return (x, y)
    return None


def direct_order(b: int, p: int) -> int:
    s = 0
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            continue
        leg = pow(rhs, exp, p)
        s += 1 if leg == 1 else -1
    return p + 1 + s


def bsgs_order(b: int, p: int) -> int:
    lo = p + 1 - 2 * math.isqrt(p) - 2
    hi = p + 1 + 2 * math.isqrt(p) + 2
    width = hi - lo
    m = math.isqrt(width) + 1
    inter = None
    for x in range(1, p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            continue
        y = tonelli_shanks(rhs, p)
        if y is None or y == 0:
            continue
        P = (x, y)
        # Baby table j*P for j=0..m-1; duplicate means point order < m,
        # in which case the collision candidate set is incomplete, so skip.
        baby = {}
        cur = None
        complete = True
        for j in range(m):
            if cur in baby:
                complete = False
                break
            baby[cur] = j
            cur = ec_add(cur, P, b, p)
        if not complete:
            continue
        step = ec_mul(m, P, b, p)
        cur = ec_mul(lo, P, b, p)
        cands = set()
        for i in range(m + 2):
            if cur in baby:
                N = lo + i * m - baby[cur]
                if lo <= N <= hi:
                    cands.add(N)
            neg_cur = ec_neg(cur, p)
            if neg_cur in baby:
                N = lo + i * m + baby[neg_cur]
                if lo <= N <= hi:
                    cands.add(N)
            cur = ec_add(cur, step, b, p)
        inter = cands if inter is None else (inter & cands)
        if len(inter) == 1:
            N = next(iter(inter))
            if lo <= N <= hi:
                return N
    raise RuntimeError("BSGS order did not narrow to unique value")


def certify_instance(k: int, c: int, p: int):
    t, v = cornacchia_4p(p)
    traces = trace_set(t, v)
    expected_orders = [p + 1 - tr for tr in traces]
    primes = [o for o in expected_orders if is_prime(o)]
    prime_trace = [tr for tr in traces if is_prime(p + 1 - tr)]
    r = p + 1 - prime_trace[0]
    g = primitive_root(p)
    bs = [pow(g, j, p) for j in range(6)]
    direct_vs_bsgs = []
    if k <= 16:
        computed = [direct_order(b, p) for b in bs]
    else:
        computed = [bsgs_order(b, p) for b in bs]
    if sorted(computed) != sorted(expected_orders):
        raise RuntimeError(("order mismatch", k, c, p, computed, expected_orders))
    # Map selected b with order r
    selected_idx = computed.index(r)
    b = bs[selected_idx]
    # CM beta, lambda and point certification
    beta = pow(g, (p - 1) // 3, p)
    if not (beta != 1 and (beta * beta + beta + 1) % p == 0):
        raise RuntimeError("beta certification failed")
    # lambda root of lambda^2 + lambda + 1 = 0 mod r
    sroot = tonelli_shanks((-3) % r, r)
    if sroot is None:
        raise RuntimeError("sqrt(-3) mod r failed")
    inv2 = pow(2, -1, r)
    roots = [((-1 + sroot) * inv2) % r, ((-1 - sroot) * inv2) % r]
    P = find_point(b, p)
    if P is None:
        raise RuntimeError("no affine point")
    if ec_mul(r, P, b, p) is not None:
        raise RuntimeError("P order not r")
    phiP = ((beta * P[0]) % p, P[1])
    if not (phiP[1] * phiP[1] - (phiP[0] ** 3 + b)) % p == 0:
        raise RuntimeError("phi(P) not on curve")
    matched_lambda = None
    for lam in roots:
        if ec_mul(lam, P, b, p) == phiP:
            matched_lambda = lam
            break
    if matched_lambda is None:
        raise RuntimeError("phi(P) != [lambda]P")
    lam = matched_lambda
    if (lam * lam + lam + 1) % r != 0:
        raise RuntimeError("lambda relation failed")
    coprime_count = sum(1 for o in computed if o % 3 != 0)
    return {
        "k": k,
        "c": c,
        "p": p,
        "p_bits": p.bit_length(),
        "t": t,
        "v": v,
        "prime_trace": prime_trace[0],
        "r": r,
        "twist_orders_trace_formula": expected_orders,
        "twist_orders_independent": computed,
        "orders_match": sorted(computed) == sorted(expected_orders),
        "unique_prime_order": len(primes) == 1,
        "coprime_to_3_count": coprime_count,
        "selected_b": b,
        "selected_idx": selected_idx,
        "beta": beta,
        "lambda": lam,
        "phiP_x": phiP[0],
        "phiP_y": phiP[1],
    }


def main():
    results = []
    violations = 0
    for k in (16, 20, 24, 28, 32):
        chosen = None
        for c in range(1, 1000):
            p = (1 << k) - c
            if p % 3 != 1 or not is_prime(p):
                continue
            t, v = cornacchia_4p(p)
            traces = trace_set(t, v)
            orders = [p + 1 - tr for tr in traces]
            if sum(1 for o in orders if is_prime(o)) == 1:
                chosen = (c, p)
                break
        if chosen is None:
            violations += 1
            continue
        c, p = chosen
        inst = certify_instance(k, c, p)
        results.append(inst)

    # Flatten per-instance fields into scalar JSON keys (no nested containers).
    out = {
        "ok": violations == 0 and len(results) == 5 and all(
            x["orders_match"] and x["unique_prime_order"] for x in results),
        "violations": violations,
        "instances_certified": len(results),
        "all_six_order_matches": all(x["orders_match"] for x in results),
        "all_unique_prime_order": all(x["unique_prime_order"] for x in results),
        "all_mod3_coprime_count_three": all(x["coprime_to_3_count"] == 3 for x in results),
        "mod3_one_coprime_task_claim_refuted": all(x["coprime_to_3_count"] == 3 for x in results),
        "named_curve_parameters_used": False,
    }
    for i, x in enumerate(results):
        pre = f"i{i}_"
        out[pre + "k"] = x["k"]
        out[pre + "c"] = x["c"]
        out[pre + "p"] = x["p"]
        out[pre + "p_bits"] = x["p_bits"]
        out[pre + "t"] = x["t"]
        out[pre + "v"] = x["v"]
        out[pre + "prime_trace"] = x["prime_trace"]
        out[pre + "r"] = x["r"]
        out[pre + "selected_b"] = x["selected_b"]
        out[pre + "selected_idx"] = x["selected_idx"]
        out[pre + "beta"] = x["beta"]
        out[pre + "lambda"] = x["lambda"]
        out[pre + "phiP_x"] = x["phiP_x"]
        out[pre + "phiP_y"] = x["phiP_y"]
        out[pre + "coprime_to_3_count"] = x["coprime_to_3_count"]
        out[pre + "unique_prime_order"] = x["unique_prime_order"]
        out[pre + "orders_match"] = x["orders_match"]
        for j, o in enumerate(x["twist_orders_independent"]):
            out[pre + f"order{j}"] = o
            out[pre + f"trace_order{j}"] = x["twist_orders_trace_formula"][j]
    print("T-7852 six-twist-order census: synthetic pseudo-Mersenne j=0 curves.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
