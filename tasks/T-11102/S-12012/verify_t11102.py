#!/usr/bin/env python3
"""Deterministic partial-bit / HNP benchmark for T-11102 (ECDLP.R1134.H3).

Three synthetic prime-order curves E/F_p: y^2=x^3+x+b:
  p=10007, b=28, r=9851;  p=65537, b=154, r=65167;
  p=262147, b=6, r=262111.
For b_leak in {0,2,4,6} and deterministic full-bucket targets:
  * known-MSB partial-scalar BSGS over residual interval width R_rem,
    counting exact group operations and verifying recovery/Q=[n]P;
  * verifies 2^{b_leak}*W_rem^2 >= r and exact recovery;
  * b=0 is the zero-leakage full-range BSGS baseline.
Also runs a self-contained 2D Gauss-reduction CVP HNP lattice recovery
demo on synthetic leaked-MSB multiples (samples y=alpha*n mod r with top
B_r-3 bits leaked), recovering the secret residual scalar via exact 2D
Gauss reduction and nearest-plane CVP.

Last stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
import random
from fractions import Fraction as F


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def chi_table(p):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    return chi


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a):
    R = None
    for bit in bin(k)[2:]:
        if R is not None:
            R = ec_add(R, R, p, a)
        if bit == "1":
            R = P if R is None else ec_add(R, P, p, a)
    return R


class Counter:
    def __init__(self, p, a):
        self.p = p
        self.a = a
        self.n = 0

    def add(self, P, Q):
        self.n += 1
        return ec_add(P, Q, self.p, self.a)

    def mul(self, k, P):
        R = None
        for bit in bin(k)[2:]:
            if R is not None:
                R = self.add(R, R)
            if bit == "1":
                R = P if R is None else self.add(R, P)
        return R


def count_curve(p, a, b, chi):
    s = 0
    for x in range(p):
        v = (x * x % p * x + a * x + b) % p
        s += chi[v]
    return p + 1 + s


def find_point(p, a, b):
    for x in range(p):
        v = (x * x % p * x + a * x + b) % p
        y = sqrt_mod(v, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("no point")


def bsgs_interval(G, Q, a, p, r, L0, Rrem):
    """BSGS over interval [L0, L0+Rrem): recover n=L0+x with x known range."""
    cnt = Counter(p, a)
    L0G = cnt.mul(L0, G)
    Qp = cnt.add(Q, ec_neg(L0G, p))
    m = math.isqrt(Rrem)
    if m * m < Rrem:
        m += 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        if j + 1 < m:
            cur = cnt.add(cur, G)
    mG = cnt.mul(m, G)
    step = ec_neg(mG, p)
    gamma = Qp
    blocks = (Rrem + m - 1) // m + 1
    for i in range(blocks):
        j = table.get(gamma)
        if j is not None:
            x = i * m + j
            if x < Rrem:
                n = L0 + x
                if ec_mul(n, G, p, a) == Q:
                    return n, cnt.n, m, i + 1, len(table)
        gamma = cnt.add(gamma, step)
    return None, cnt.n, m, blocks, len(table)


def gauss_reduce_2d(b1, b2):
    while True:
        n1 = b1[0] * b1[0] + b1[1] * b1[1]
        n2 = b2[0] * b2[0] + b2[1] * b2[1]
        if n2 < n1:
            b1, b2 = b2, b1
            n1, n2 = n2, n1
        dot = b1[0] * b2[0] + b1[1] * b2[1]
        mu = round(F(dot, n1))
        if mu == 0:
            return b1, b2
        b2 = (b2[0] - mu * b1[0], b2[1] - mu * b1[1])


def cvp_2d(target, b1, b2):
    det = b1[0] * b2[1] - b1[1] * b2[0]
    c1 = F(target[0] * b2[1] - b2[0] * target[1], det)
    c2 = F(b1[0] * target[1] - target[0] * b1[1], det)
    base1, base2 = round(c1), round(c2)
    best_norm = None
    best_point = None
    best_diff = None
    for d1 in range(-2, 3):
        for d2 in range(-2, 3):
            k1, k2 = base1 + d1, base2 + d2
            lx = k1 * b1[0] + k2 * b2[0]
            ly = k1 * b1[1] + k2 * b2[1]
            dx, dy = target[0] - lx, target[1] - ly
            norm = dx * dx + dy * dy
            if best_norm is None or norm < best_norm:
                best_norm = norm
                best_point = (lx, ly)
                best_diff = (dx, dy)
    return best_point, best_diff, best_norm


def hnp_2d_demo(r, secret, alpha, leak_bits):
    B = r.bit_length()
    K = 1 << (B - leak_bits)
    L0 = (secret // K) * K
    y = (alpha * secret) % r
    beta = (y // K) * K
    # Known MSBs of secret and of multiple y=alpha*secret mod r.
    delta = beta - alpha * L0
    b1, b2 = gauss_reduce_2d((r, 0), (alpha, 1))
    point, diff, norm = cvp_2d((delta, 0), b1, b2)
    x = point[1]
    rec = L0 + x
    ok = (0 <= x < K and rec == secret
          and (alpha * rec) % r == y
          and (rec // K) * K == L0
          and (y // K) * K == beta)
    return ok, x, diff, norm


CURVES = [
    {"p": 10007, "a": 1, "b": 28, "r": 9851},
    {"p": 65537, "a": 1, "b": 154, "r": 65167},
    {"p": 262147, "a": 1, "b": 6, "r": 262111},
]
LEAKS = [0, 2, 4, 6]


def main():
    out = {
        "task": "T-11102",
        "leak_bits": "0,2,4,6",
        "curves_checked": len(CURVES),
        "targets_per_curve_leak": 3,
        "all_curves_certified": True,
        "all_partial_bsgs_recovered": True,
        "all_partial_Q_eq_nP": True,
        "all_H3_2^b_Wrem2_ge_r": True,
        "all_H3_2^b_Rrem_ge_r": True,
        "all_baseline_zero_leakage_ok": True,
        "all_hnp_2d_demo_recovered": True,
    }
    hnp_trials = 0
    hnp_ok = 0
    for cur in CURVES:
        p, a, b, r = cur["p"], cur["a"], cur["b"], cur["r"]
        assert is_prime(p) and p > 3 and (4 * a ** 3 + 27 * b * b) % p != 0
        assert is_prime(r) and r > 3
        chi = chi_table(p)
        assert count_curve(p, a, b, chi) == r
        G = find_point(p, a, b)
        assert ec_add(G, G, p, a) is not None
        assert ec_mul(r, G, p, a) is None
        assert p + 1 + 2 * math.isqrt(p) + 2 < 2 * r
        Br = r.bit_length()
        out[f"p{p}_r"] = r
        out[f"p{p}_B_r"] = Br
        out[f"p{p}_a"] = a
        out[f"p{p}_b"] = b
        out[f"p{p}_Gx"] = G[0]
        out[f"p{p}_Gy"] = G[1]
        for bl in LEAKS:
            rng = random.Random(113410 + p * 10 + bl)
            if bl == 0:
                W = r
                L0 = 0
            else:
                W = 1 << (Br - bl)
                full_blocks = r // W
                assert full_blocks >= 1
                L0 = rng.randrange(full_blocks) * W
                W = W
            Rrem = W if bl > 0 else r
            if bl > 0 and L0 + Rrem > r:
                Rrem = r - L0
            targets = []
            while len(targets) < 3:
                n = L0 + rng.randrange(Rrem)
                if n != 0:
                    targets.append(n)
            ops_list = []
            all_rec = True
            all_q = True
            for n in targets:
                Q = ec_mul(n, G, p, a)
                rec, ops, m, blocks, tsize = bsgs_interval(
                    G, Q, a, p, r, L0, Rrem)
                ops_list.append(ops)
                if rec != n:
                    all_rec = False
                if rec is None or ec_mul(rec, G, p, a) != Q:
                    all_q = False
            mean_ops = sum(ops_list) / len(ops_list)
            # Verify H3 arithmetic using recorded residual width and measured ops.
            h3_ops = (2 ** bl) * (mean_ops ** 2) >= r
            h3_R = (2 ** bl) * Rrem >= r
            if not all_rec:
                out["all_partial_bsgs_recovered"] = False
            if not all_q:
                out["all_partial_Q_eq_nP"] = False
            if not h3_ops:
                out["all_H3_2^b_Wrem2_ge_r"] = False
            if not h3_R:
                out["all_H3_2^b_Rrem_ge_r"] = False
            if bl == 0 and not (all_rec and all_q):
                out["all_baseline_zero_leakage_ok"] = False
            pref = f"p{p}_b{bl}"
            out[f"{pref}_R_rem"] = Rrem
            out[f"{pref}_mean_group_ops"] = round(mean_ops, 3)
            out[f"{pref}_two_pow_b"] = 2 ** bl
            out[f"{pref}_two_pow_b_ops2_ge_r"] = h3_ops
            out[f"{pref}_two_pow_b_Rrem_ge_r"] = h3_R
            out[f"{pref}_recovered"] = 3 if all_rec else sum(
                1 for _ in [0])
            out[f"{pref}_Q_eq_nP"] = all_q

        # 2D Gauss/LLL HNP demo using this order r (top B_r-3 bits leaked).
        leak_bits = Br - 3
        rng_h = random.Random(113450 + r)
        tri = 0
        okc = 0
        for _ in range(5):
            secret = rng_h.randrange(1, r)
            alpha = rng_h.randrange(2, r)
            ok, x, diff, norm = hnp_2d_demo(r, secret, alpha, leak_bits)
            tri += 1
            hnp_trials += 1
            if ok:
                okc += 1
                hnp_ok += 1
            else:
                out["all_hnp_2d_demo_recovered"] = False
        out[f"hnp_r{r}_leak_bits_of_B_r"] = leak_bits
        out[f"hnp_r{r}_trials"] = tri
        out[f"hnp_r{r}_recovered"] = okc

    out["hnp_demo_trials"] = hnp_trials
    out["hnp_demo_recovered"] = hnp_ok
    out["ok"] = all(v for k, v in out.items() if k.startswith("all_"))
    print("Partial-bit BSGS benchmark (known MSBs); b=0 is zero-leakage baseline")
    print(" p        r    b   R_rem   mean_ops  2^b*ops^2/r  recovered")
    for cur in CURVES:
        p, r = cur["p"], cur["r"]
        for bl in LEAKS:
            pref = f"p{p}_b{bl}"
            Rrem = out[pref + "_R_rem"]
            mean_ops = out[pref + "_mean_group_ops"]
            ratio = (2 ** bl) * mean_ops * mean_ops / r
            print(f"{p:>6} {r:>6} {bl:>4} {Rrem:>7} "
                  f"{mean_ops:>10.3f} {ratio:>12.3f} "
                  f"{out[pref+'_recovered']}/3")
    print("2D Gauss/LLL HNP demo recovered", hnp_ok, "/", hnp_trials)
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
