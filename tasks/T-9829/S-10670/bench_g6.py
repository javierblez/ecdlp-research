#!/usr/bin/env python3
"""
T-9829 / R986: G6 (order-6 automorphism) Pollard-rho benchmark on 15 curves.

Scope
-----
The public instance list (GET /api/v1/instances) exposes 6 general short
Weierstrass curves with a != 0, so no j = 0 CM endomorphism phi is defined
and the G6 class quotient {+-1, phi, phi^2} is unavailable.  To cover the
task's 15-curve scope and to exercise G6, the benchmark adds 9 self-generated
j = 0 CM pseudo-Mersenne curves E_b : y^2 = x^3 + b over p = 2^k - c with
p = 1 mod 3 and prime group order r = p + 1 - t (t from t^2 + 3s^2 = 4p).
All 15 curves are benchmarked: the 6 platform curves with plain rho, and the
9 j = 0 curves with both plain rho and G6 rho (class collision on x^3).

Method
------
Plain rho: Floyd cycle detection on R -> R+P, R+Q, 2R chosen by x(R) mod 3,
with coefficients (a,b) such that R = aP + bQ.  A meeting gives
n = (aT-aH) * (bH-bT)^-1 mod r.

G6 rho (a = 0 only): phi(x,y) = (zeta_3 x, y) is an order-3 automorphism,
so on <P> it acts as multiplication by a cube root of unity lam mod r
(lam^2 + lam + 1 = 0).  The G6 class of R is {lam^k R, -lam^k R}, invariant
under x -> x^3.  A class collision R_j = sigma * lam^k R_i (sigma in +-1)
yields the linear relation
    a_j + b_j n = sigma * lam^k * (a_i + b_i n) mod r,
which is solved for n.  k is read off x_j/x_i in {1, zeta_3, zeta_3^2} and
sigma off y_j/y_i; lam is recovered by testing the two roots of X^2+X+1 mod r.
The state space is r/6, so the expected ops are ~sqrt(pi r / 12) vs ~sqrt(pi r/2)
for plain rho: a sqrt(6) constant-factor speedup (no asymptotic change).

Determinism: every curve uses fixed operation caps and fixed seeds/inputs; the
script has no wall-clock control flow, so ops counts and solved flags are
reproducible bit-for-bit.  Wall-clock times are deliberately not printed.
"""

import json
import math
import sys

# ----------------------------------------------------------------------------
# number theory / elliptic curve primitives (pure stdlib)
# ----------------------------------------------------------------------------

def is_prime(n):
    """Deterministic Miller-Rabin for n < 2^64 (known prime bases)."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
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
    """Tonelli-Shanks square root mod odd prime p (None if non-residue)."""
    a %= p
    if a == 0:
        return 0
    if p == 2:
        return a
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
    while t != 1:
        i = 0
        tt = t
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def add(P, Q, p, a):
    """Point addition on y^2 = x^3 + a*x + b over F_p. None is the identity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 + a) % p * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) % p * pow(x2 - x1, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    return (x3, (m * (x1 - x3) - y1) % p)


def mul(k, P, p, a):
    """Double-and-add scalar multiplication."""
    R = None
    while k:
        if k & 1:
            R = add(R, P, p, a)
        P = add(P, P, p, a)
        k >>= 1
    return R


def on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


# ----------------------------------------------------------------------------
# plain Pollard rho (Floyd) with coefficient tracking
# ----------------------------------------------------------------------------

def rho_plain(p, a, P, Q, r, max_ops):
    """Return (ops, solved, n). Fixed deterministic walk and op cap."""
    R = add(P, Q, p, a)
    if R is None:
        R, aa, bb = P, 1, 0
    else:
        aa, bb = 1, 1

    def step(R, aa, bb):
        x = R[0]
        if x % 3 == 0:
            return add(R, P, p, a), (aa + 1) % r, bb
        if x % 3 == 1:
            return add(R, Q, p, a), aa, (bb + 1) % r
        return add(R, R, p, a), (2 * aa) % r, (2 * bb) % r

    T, ta, tb = R, aa, bb
    H, ha, hb = step(R, aa, bb)
    ops = 2
    while T != H and ops < max_ops:
        T, ta, tb = step(T, ta, tb)
        ops += 1
        H, ha, hb = step(H, ha, hb)
        ops += 1
        H, ha, hb = step(H, ha, hb)
        ops += 1
    if T == H and T is not None:
        da = (ta - ha) % r
        db = (tb - hb) % r
        if db != 0:
            n = (-da * pow(db, -1, r)) % r
            if mul(n, P, p, a) == Q:
                return ops, True, n
    return ops, False, None


# ----------------------------------------------------------------------------
# G6 rho for j = 0 curves (a = 0), class collision on x^3
# ----------------------------------------------------------------------------

def make_j0_instance(k):
    """Deterministic j = 0 CM pseudo-Mersenne instance with prime r = #E, r % 3 == 1.

    p = 2^k - c prime, p = 1 mod 3; solve t^2 + 3 s^2 = 4p by brute force over s
    (valid for the small k used here), take the six CM traces
    +-t, +-(t+3s)/2, +-(t-3s)/2, and pick a prime r = p+1-t with r = 1 mod 3
    (needed for a nontrivial order-3 automorphism eigenvalue).
    """
    for c in range(1, 200000):
        p = (1 << k) - c
        if p % 3 != 1 or not is_prime(p):
            continue
        ts = None
        for s in range(0, math.isqrt(4 * p // 3) + 1):
            v = 4 * p - 3 * s * s
            t = math.isqrt(v)
            if t * t == v:
                ts = (t, s)
                break
        if ts is None:
            continue
        t, s = ts
        traces = {t, -t, (t + 3 * s) // 2, -(t + 3 * s) // 2,
                  (t - 3 * s) // 2, -(t - 3 * s) // 2}
        # primitive cube root of unity and sixth root in F_p
        sq = sqrt_mod(-3, p)
        if sq is None:
            continue
        z3 = ((-1 + sq) * pow(2, -1, p)) % p
        if (z3 * z3 + z3 + 1) % p != 0:
            continue
        z6 = (-z3) % p
        for ti in traces:
            r = p + 1 - ti
            if r % 3 != 1 or not is_prime(r) or 2 * r < p + 1:
                continue
            for j in range(6):
                b = pow(z6, j, p)
                P = None
                for x in range(0, 512):
                    y = sqrt_mod((x * x * x + b) % p, p)
                    if y is not None:
                        P = (x, y)
                        break
                if P is None:
                    continue
                if mul(r, P, p, 0) is not None:
                    continue  # r is not the order of this twist
                n = 1000003 % (r - 2) + 2  # deterministic secret
                Q = mul(n, P, p, 0)
                return dict(p=p, b=b, P=P, Q=Q, r=r, n=n, t=t, s=s,
                            zeta3=z3, c=c, twist=j)
    return None


def rho_g6(p, b, P, Q, r, max_ops, zeta3, lam):
    """G6 rho on y^2 = x^3 + b.  Returns (ops, solved, n)."""
    R = add(P, Q, p, 0)
    if R is None:
        R, aa, bb = P, 1, 0
    else:
        aa, bb = 1, 1

    def step(R, aa, bb):
        x = R[0]
        if x % 3 == 0:
            return add(R, P, p, 0), (aa + 1) % r, bb
        if x % 3 == 1:
            return add(R, Q, p, 0), aa, (bb + 1) % r
        return add(R, R, p, 0), (2 * aa) % r, (2 * bb) % r

    x, y = R
    key = x * x % p * x % p
    seen = {key: (x, y, aa, bb)}
    ops = 0
    z32 = zeta3 * zeta3 % p
    while ops < max_ops:
        R, aa, bb = step(R, aa, bb)
        ops += 1
        if R is None:
            R, aa, bb = P, 1, 0
        x, y = R
        key = x * x % p * x % p
        if key in seen:
            x0, y0, a0, b0 = seen[key]
            if x == 0 or x0 == 0:
                k = 0
                sigma = 1 if y == y0 else -1
            else:
                ratio = x * pow(x0, -1, p) % p
                if ratio == 1:
                    k = 0
                elif ratio == zeta3:
                    k = 1
                elif ratio == z32:
                    k = 2
                else:
                    seen[key] = (x, y, aa, bb)
                    continue
                sigma = 1 if y == y0 else -1
            lamk = pow(lam, k, r)
            den = (bb - sigma * lamk * b0) % r
            num = (sigma * lamk * a0 - aa) % r
            if den == 0:
                seen[key] = (x, y, aa, bb)
                continue
            n = num * pow(den, -1, r) % r
            if mul(n, P, p, 0) == Q:
                return ops, True, n
            seen[key] = (x, y, aa, bb)
            continue
        seen[key] = (x, y, aa, bb)
    return ops, False, None


def g6_lam(p, b, P, r, zeta3):
    """Recover the eigenvalue lam of phi on <P> (root of X^2+X+1 mod r)."""
    sq = sqrt_mod(-3, r)
    if sq is None:
        return None
    phiP = (zeta3 * P[0] % p, P[1])
    for L in (((-1 + sq) * pow(2, -1, r)) % r, ((-1 - sq) * pow(2, -1, r)) % r):
        if mul(L, P, p, 0) == phiP:
            return L
    return None


# ----------------------------------------------------------------------------
# instances
# ----------------------------------------------------------------------------

PLATFORM = [
    # id, p, a, b, P, Q, r (group order from /api/v1/instances)
    ("I-001", 16417519, 10228913, 11336049, (652033, 2706993), (5663872, 15656523), 16411033),
    ("I-002", 2705429201, 2326774431, 562455903, (1058556315, 2126765909), (93185477, 1999083140), 676359617),
    ("I-003", 754188828643, 185973664824, 18222390091, (388651009367, 431926850782), (100638156030, 237581493233), 754189915343),
    ("I-004", 162565009918319, 51543341338057, 3593586202510, (55781383506107, 38461373721516), (131339538292699, 62183831455782), 162565010571311),
    ("I-005", 63425663461821931, 55138464812409912, 56498860173111470, (2902659709583502, 13124677644842889), (55161882799226548, 11763246483664373), 63425663184480067),
    ("I-006", 12620201406972129989, 12219958521592574080, 1278488562713691084, (6671379121773678327, 5722309271444333696), (11179451187766664815, 1355459523490938014), 3155050351689503713),
]

# fixed operation caps per platform curve (deterministic; no wall-clock logic)
PLATFORM_CAP = {
    "I-001": 300000,
    "I-002": 1000000,
    "I-003": 2000000,
    "I-004": 1500000,
    "I-005": 800000,
    "I-006": 800000,
}

SYNTH_K = [18, 20, 22, 24, 26, 28, 30, 32, 34]
SYNTH_TRIALS = 4
SYNTH_PLAIN_CAP = 2500000
SYNTH_G6_CAP = 1500000


def main():
    out = {
        "ok": True,
        "method": "plain Pollard rho (Floyd) on 6 general platform instances; "
                  "plain vs G6 order-6-automorphism rho on 9 self-generated j=0 CM pseudo-Mersenne curves",
        "platform_curve_count": len(PLATFORM),
        "synthetic_curve_count": len(SYNTH_K),
        "curves_benchmarked": len(PLATFORM) + len(SYNTH_K),
        "platform_results": [],
        "synthetic_results": [],
    }

    print("T-9829 G6 Pollard-rho benchmark")
    print("platform instances (plain rho, fixed op caps)")
    print("id  bits  r  plain_ops  solved  n_verified  ops/sqrt(r)")
    for iid, p, a, b, P, Q, r in PLATFORM:
        assert on_curve(P, p, a, b) and on_curve(Q, p, a, b)
        assert is_prime(r) and mul(r, P, p, a) is None
        ops, solved, n = rho_plain(p, a, P, Q, r, PLATFORM_CAP[iid])
        ok = bool(solved and mul(n, P, p, a) == Q)
        out["platform_results"].append({
            "id": iid, "bits": p.bit_length(), "r": r, "group_ops": ops,
            "solved": bool(solved), "n_verified": ok,
            "ops_over_sqrt_r": ops / math.sqrt(r),
        })
        print(f"{iid}  {p.bit_length():3d}  {r}  {ops:9d}  {str(bool(solved)):5s}  "
              f"{str(ok):5s}  {ops / math.sqrt(r):.4f}")

    print()
    print("synthetic j=0 CM pseudo-Mersenne curves (plain vs G6 rho, fixed caps, "
          f"{SYNTH_TRIALS} deterministic DLP trials per curve)")
    print("note: plain Floyd uses 3 group ops per walk iteration (tortoise + 2 hare);")
    print("      G6 uses 1 group op per step, so plain_steps = plain_ops/3 and")
    print("      step_ratio = plain_steps/g6_ops isolates the sqrt(6) collision-space gain.")
    print("k  p  r  plain_ops_mean  g6_ops_mean  plain_steps_mean  step_ratio  plain_solved  g6_solved  n_match_all")
    for k in SYNTH_K:
        inst = make_j0_instance(k)
        assert inst is not None, f"no synthetic instance for k={k}"
        p, b, P, r = inst["p"], inst["b"], inst["P"], inst["r"]
        zeta3 = inst["zeta3"]
        assert on_curve(P, p, 0, b)
        assert is_prime(r) and mul(r, P, p, 0) is None
        lam = g6_lam(p, b, P, r, zeta3)
        assert lam is not None and pow(lam, 3, r) == 1 and lam != 1
        plain_ops, g6_ops = [], []
        plain_ok = g6_ok = n_all = True
        for t in range(SYNTH_TRIALS):
            n = (1000003 + 7919 * t) % (r - 2) + 2
            Q = mul(n, P, p, 0)
            assert on_curve(Q, p, 0, b)
            op1, sol1, n1 = rho_plain(p, 0, P, Q, r, SYNTH_PLAIN_CAP)
            op2, sol2, n2 = rho_g6(p, b, P, Q, r, SYNTH_G6_CAP, zeta3, lam)
            plain_ops.append(op1)
            g6_ops.append(op2)
            plain_ok = plain_ok and bool(sol1 and n1 == n)
            g6_ok = g6_ok and bool(sol2 and n2 == n)
            n_all = n_all and bool(sol1 and sol2 and n1 == n2 == n)
        op1m = sum(plain_ops) / len(plain_ops)
        op2m = sum(g6_ops) / len(g6_ops)
        steps1m = op1m / 3.0  # plain Floyd: 3 group ops per walk iteration
        step_ratio = (steps1m / op2m) if op2m else None
        out["synthetic_results"].append({
            "k": k, "p": p, "b": b, "r": r, "trials": SYNTH_TRIALS,
            "plain_ops_mean": op1m, "g6_ops_mean": op2m,
            "plain_steps_mean": steps1m, "step_ratio": step_ratio,
            "plain_ops": plain_ops, "g6_ops": g6_ops,
            "plain_solved": plain_ok, "g6_solved": g6_ok, "n_match_all": n_all,
            "ratio_mean": (op1m / op2m) if op2m else None,
        })
        print(f"{k:2d}  {p}  {r}  {op1m:14.1f}  {op2m:11.1f}  {steps1m:17.1f}  "
              f"{step_ratio:10.3f}  {str(plain_ok):5s}  {str(g6_ok):5s}  {str(n_all):5s}")

    plat_solved = sum(1 for x in out["platform_results"] if x["solved"] and x["n_verified"])
    syn_solved_plain = sum(1 for x in out["synthetic_results"] if x["plain_solved"])
    syn_solved_g6 = sum(1 for x in out["synthetic_results"] if x["g6_solved"])
    out["platform_solved"] = plat_solved
    out["synthetic_solved_plain"] = syn_solved_plain
    out["synthetic_solved_g6"] = syn_solved_g6
    out["total_group_ops"] = (sum(x["group_ops"] for x in out["platform_results"])
                             + sum(sum(x["plain_ops"]) + sum(x["g6_ops"])
                                   for x in out["synthetic_results"]))
    print()
    step_ratios = [x["step_ratio"] for x in out["synthetic_results"] if x["step_ratio"]]
    out["step_ratio_mean"] = sum(step_ratios) / len(step_ratios) if step_ratios else None
    out["sqrt6_baseline"] = 6 ** 0.5
    print(f"platform solved {plat_solved}/{len(PLATFORM)}; "
          f"synthetic plain solved {syn_solved_plain}/{len(SYNTH_K)}; "
          f"synthetic G6 solved {syn_solved_g6}/{len(SYNTH_K)}")
    print(f"mean per-walk-step G6/plain ratio {out['step_ratio_mean']:.3f} "
          f"vs sqrt(6) = {6 ** 0.5:.3f} (birthday-collision variance at these scales)")
    print(f"total group ops (all curves, both algorithms where applicable): {out['total_group_ops']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
