import hashlib
import json
import math


def H(s):
    return int.from_bytes(hashlib.sha256(s.encode()).digest()[:8], "big")


def inv(a, m):
    return pow(a, -1, m)


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k, P, a, p):
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def primes_in(lo, hi):
    s = bytearray([1]) * (hi + 1)
    s[0] = s[1] = 0
    for i in range(2, int(hi ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(lo, hi + 1) if s[i]]


def build_curves(n_curves=10, lo=32771, hi=65521):
    ps = primes_in(lo, hi)
    step = len(ps) // n_curves
    chosen = [ps[i * step + step // 2] for i in range(n_curves)]
    curves = []
    for p in chosen:
        root = [0] * p
        for y in range(1, p):
            root[y * y % p] = y
        isqr = bytearray(p)
        for y in range(1, p):
            isqr[y * y % p] = 1
        a = 1
        for b in range(1, 200):
            if (4 * a ** 3 + 27 * b * b) % p == 0:
                continue
            order = p + 1
            for x in range(p):
                rhs = (x * x * x + a * x + b) % p
                if rhs and isqr[rhs]:
                    order += 1
                elif rhs:
                    order -= 1
            if order == p or order <= 30000 or not is_prime(order):
                continue
            P = None
            for x in range(2, p):
                rhs = (x * x * x + a * x + b) % p
                if rhs and isqr[rhs]:
                    P = (x, root[rhs])
                    break
            assert P is not None and ec_mul(order, P, a, p) is None
            curves.append((p, a, b, order, P))
            break
    assert len(curves) == n_curves
    return curves


def solve(p, a, r, P, Q, steps, d, seed, nonce_bits=5):
    mask = (1 << d) - 1
    cap = 20 * (1 << d)
    table = {}
    ops = 0
    trails = []
    caps = 0
    useless = 0
    j = 0
    while True:
        j += 1
        s0 = H(f"{seed}:start:{j}")
        a0 = s0 % r
        b0 = (s0 >> 24) % r
        X = ec_add(ec_mul(a0, P, a, p), ec_mul(b0, Q, a, p), a, p)
        ca, cb = a0, b0
        n = 0
        while True:
            if X is None:
                caps += 1
                break
            if (X[0] & mask) == 0:
                trails.append(n)
                if X in table:
                    pa, pb = table[X]
                    if pb != cb:
                        k = (ca - pa) * inv((pb - cb) % r, r) % r
                        if ec_mul(k, P, a, p) == Q:
                            return k, ops, len(table), trails, caps, useless
                    useless += 1
                else:
                    table[X] = (ca, cb)
                break
            if n >= cap:
                caps += 1
                break
            u, v, S = steps[(X[0] >> nonce_bits) & 15]
            X = ec_add(X, S, a, p)
            ca = (ca + u) % r
            cb = (cb + v) % r
            n += 1
            ops += 1
        if ops > 400 * math.isqrt(r):
            raise RuntimeError("runaway")


def mean(v):
    return sum(v) / len(v)


def sd(v):
    m = mean(v)
    return math.sqrt(sum((x - m) ** 2 for x in v) / (len(v) - 1))


def main():
    curves = build_curves()
    T975 = 2.262
    res = {3: [], 4: [], 5: []}
    trail_all = {3: [], 4: [], 5: []}
    stored_all = {3: [], 4: [], 5: []}
    caps_all = {3: 0, 4: 0, 5: 0}
    useless_all = {3: 0, 4: 0, 5: 0}
    verified = 0
    per_curve = {3: [], 4: [], 5: []}
    for ci, (p, a, b, r, P) in enumerate(curves):
        for d in (3, 4, 5):
            per_curve[d].append([])
        for ti in range(20):
            k_true = H(f"target:{ci}:{ti}") % (r - 2) + 2
            Q = ec_mul(k_true, P, a, p)
            steps = []
            for i in range(16):
                u = H(f"c{ci}:t{ti}:u{i}") % r
                v = H(f"c{ci}:t{ti}:v{i}") % r
                S = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
                steps.append((u, v, S))
            for d in (3, 4, 5):
                k, ops, stored, trails, caps, useless = solve(p, a, r, P, Q, steps, d, f"c{ci}:t{ti}")
                assert k == k_true and ec_mul(k, P, a, p) == Q
                verified += 1
                x = ops / math.sqrt(r)
                res[d].append(x)
                per_curve[d][ci].append(x)
                trail_all[d].extend(trails)
                stored_all[d].append(stored)
                caps_all[d] += caps
                useless_all[d] += useless
    out = {"ok": True, "curves_certified": len(curves), "instances_verified": verified // 3,
           "solves_verified": verified,
           "p_range": [min(c[0] for c in curves), max(c[0] for c in curves)]}
    per_d = {}
    base_curve = [mean(v) for v in per_curve[3]]
    base_ops = mean(res[3])
    base_stored = mean(stored_all[3])
    for d in (3, 4, 5):
        cm = [mean(v) for v in per_curve[d]]
        ratios = [cm[i] / base_curve[i] - 1.0 for i in range(len(cm))]
        half = T975 * sd(ratios) / math.sqrt(len(ratios))
        tl = trail_all[d]
        per_d[str(d)] = {
            "mean_ops_over_sqrt_r": round(mean(res[d]), 4),
            "instance_cv_ops": round(sd(res[d]) / mean(res[d]), 4),
            "trail_len_mean": round(mean(tl), 2),
            "trail_len_cv": round(sd(tl) / mean(tl), 4),
            "mean_stored_dps_table": round(mean(stored_all[d]), 2),
            "op_overhead_vs_d3": round(mean(res[d]) / base_ops - 1.0, 4),
            "op_overhead_ci95_curve_paired": [round(mean(ratios) - half, 4), round(mean(ratios) + half, 4)],
            "storage_reduction_vs_d3": round(base_stored / mean(stored_all[d]), 4),
            "cap_restarts_per_solve": round(caps_all[d] / 200, 4),
            "useless_collisions_per_solve": round(useless_all[d] / 200, 4),
        }
    out["per_d"] = per_d
    red5 = per_d["5"]["storage_reduction_vs_d3"]
    ovh5 = per_d["5"]["op_overhead_vs_d3"]
    out["verdict"] = "supports" if (red5 >= 3.5 and ovh5 < 0.15) else "refutes"
    out["no_sub_sqrt_claim"] = True
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
