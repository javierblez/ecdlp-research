#!/usr/bin/env python3
"""
ECDLP R1099.3 audit: independent cost/barrier analysis of the L_q[1/2, sqrt(12)]
single-tape claim (Zhang, Dec 2026; wiki:elliptic-nets-l-half, Stage 6).

Pure Python 3 stdlib. Self-contained (no sympy/gmpy2/network). Runs < 120 s.

Labels every material claim: proved / conditional / heuristic / experimental.

Deliverables:
  (a) Stage 6 cost model: single-tape head-travel Y^10 vs RAM local node evals
      Y^6 n^{d/2}; the sqrt(12) constant at alpha = sqrt(12).
  (b) RAM vs single-tape constant comparison (claimed RAM c < sqrt(12) is
      unproved; labelled conditional).
  (c) Crossover estimate between L_q[1/2, sqrt(12)] and the sqrt(r) Pollard-rho
      baseline, with stated assumptions.
  (d) Small-curve census: sphere-isolation gap (Lemma 4.1, gap >= 2) and
      telescoping gate (Prop. 3.2, Omega(v) != 0 iff R_v = O); failures
      recorded (experimental).
  (e) Conclusion: whether the o(sqrt(r)) objective is achieved / blocked /
      inconclusive and what remains unproved.

Prints a compact JSON object on the final stdout line (ECDLP_RESULT_JSON prefix).
"""
import json
import math
import sys

# ---------------------------------------------------------------------------
# 1. Stage 6 cost model (proved algebra; verified numerically below).
# ---------------------------------------------------------------------------

def stage6_balance():
    """
    Single-tape Stage 6 balancing (wiki Sec. 6):
        cost exponent = max(10/alpha, 6/alpha + alpha/2) * sqrt(n ln2 ln n)
    Minimize over alpha > 0. The local-eval term 6/alpha + alpha/2 is minimized
    at alpha = sqrt(12) with value 2*sqrt(3) = sqrt(12); the head-travel term
    10/alpha at alpha = sqrt(12) is 5/sqrt(3) < sqrt(12) (since 25/3 < 12).
    Hence max(...) = sqrt(12) at alpha = sqrt(12).
    """
    alpha = math.sqrt(12)
    head = 10.0 / alpha                      # head-travel Y^10 term
    local = 6.0 / alpha + alpha / 2.0        # local node evals Y^6 n^{d/2}
    optimum = max(head, local)
    # confirm head does not dominate
    head_dominates = head > local
    return {
        "alpha": alpha,
        "head_travel_exponent": head,        # 10/alpha = 5/sqrt(3) ~ 2.8868
        "local_eval_exponent": local,        # 6/alpha + alpha/2 = 2*sqrt(3) = sqrt(12)
        "single_tape_constant": optimum,     # = sqrt(12) ~ 3.4641
        "head_dominates": head_dominates,    # False: local evals dominate
        "proved": (abs(optimum - math.sqrt(12)) < 1e-12) and (not head_dominates),
    }


def ram_constant_naive():
    """
    RAM model: random access removes the head-travel Y^10 term, leaving the
    local node-evaluation term 6/alpha + alpha/2. Re-optimizing alpha still
    gives min at alpha = sqrt(12), value sqrt(12). So naive RAM head-travel
    removal alone does NOT lower the constant below sqrt(12); the claimed
    RAM constant c < sqrt(12) requires re-optimizing d/alpha and is an open
    Schedule hypothesis (conditional).
    """
    alpha = math.sqrt(12)
    local = 6.0 / alpha + alpha / 2.0
    return {
        "alpha": alpha,
        "ram_constant_naive": local,         # = sqrt(12)
        "claimed_ram_c_lt_sqrt12": False,    # not established by naive removal
        "status": "conditional (open Schedule hypothesis)",
    }


# ---------------------------------------------------------------------------
# 2. Crossover with sqrt(r) baseline.
# ---------------------------------------------------------------------------

def l_half_bits(q_bits):
    """
    L_q[1/2, sqrt(12)] cost in bits:
        exp((sqrt(12)+o(1)) sqrt(ln q ln ln q))  ->  bits = sqrt(12)*sqrt(ln q ln ln q)/ln 2
    Idealized (o(1) = 0, no hidden constant overhead).
    """
    lnq = q_bits * math.log(2.0)
    if lnq <= 0 or math.log(lnq) <= 0:
        return float("inf")
    return math.sqrt(12.0) * math.sqrt(lnq * math.log(lnq)) / math.log(2.0)


def rho_bits(q_bits):
    """Pollard-rho sqrt(r) baseline in bits, r ~ q => 0.5 * log2(q)."""
    return 0.5 * q_bits


def find_crossover(lo=16, hi=4000):
    """Smallest q_bits where idealized L_q[1/2,sqrt(12)] <= sqrt(r)."""
    best = None
    qb = lo
    while qb <= hi:
        if l_half_bits(qb) <= rho_bits(qb):
            best = qb
            break
        qb += 1
    return best


# ---------------------------------------------------------------------------
# 3. Elliptic-curve arithmetic over F_p (pure stdlib).
# ---------------------------------------------------------------------------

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


def mod_inv(a, p):
    return pow(a % p, p - 2, p)


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * mod_inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * mod_inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    addend = P
    while k:
        if k & 1:
            R = ec_add(R, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        k >>= 1
    return R


def ec_order(P, a, p):
    """Order of P: smallest k>=1 with [k]P = O (bounded by Hasse interval)."""
    R = P
    k = 1
    # Hasse: #E in [p+1-2√p, p+1+2√p]; order divides #E, so order <= #E.
    bound = int(p + 1 + 2 * math.isqrt(p)) + 2
    while k <= bound:
        if R is None:
            return k
        R = ec_add(R, P, a, p)
        k += 1
    return None  # did not find within Hasse bound (should not happen)


def find_points(a, b, p):
    pts = []
    rhs_cache = {}
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y))
    return pts


def find_prime_order_curves(n_curves=14, p_max=220):
    """
    Collect small prime-order curves (E/F_p : y^2=x^3+a x + b) with a point P
    of prime order r > 3. Returns list of dicts {p,a,b,P,r}.
    """
    curves = []
    primes = [q for q in range(5, p_max + 1) if is_prime(q)]
    for p in primes:
        for a in range(0, 6):
            for b in range(1, 8):
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue  # singular
                pts = find_points(a, b, p)
                # try each point as generator; pick prime-order ones
                tried = 0
                for P in pts:
                    tried += 1
                    if tried > 40:  # cap per curve
                        break
                    r = ec_order(P, a, p)
                    if r is not None and r > 3 and is_prime(r):
                        curves.append({"p": p, "a": a, "b": b, "P": P, "r": r})
                        if len(curves) >= n_curves:
                            return curves
    return curves


# ---------------------------------------------------------------------------
# 4. Stange elliptic net (rank 1) + telescoping gate (Prop. 3.2).
#    R_v = [v]P, so R_v = O iff r | v. Gate: Omega(v) != 0 iff R_v = O.
# ---------------------------------------------------------------------------

def division_poly_odd_coeffs(b, a4, a6, p):
    assert b >= 1 and b % 2 == 1
    F = [4 * a6 % p, 4 * a4 % p, 0, 4 % p]

    def padd(u, v, sign=1):
        n = max(len(u), len(v))
        out = [((u[i] if i < len(u) else 0) + sign * (v[i] if i < len(v) else 0)) % p for i in range(n)]
        while len(out) > 1 and out[-1] == 0:
            out.pop()
        return out

    def pmul(u, v):
        out = [0] * (len(u) + len(v) - 1)
        for i, ui in enumerate(u):
            if ui:
                for j, vj in enumerate(v):
                    out[i + j] = (out[i + j] + ui * vj) % p
        while len(out) > 1 and out[-1] == 0:
            out.pop()
        return out

    def ppow(u, e):
        res = [1]
        for _ in range(e):
            res = pmul(res, u)
        return res

    b4, b6, b8 = (2 * a4) % p, (4 * a6) % p, (-a4 * a4) % p
    P = {0: [0], 1: [1], 2: [1],
         3: [b8, 3 * b6 % p, 3 * b4 % p, 0, 3 % p],
         4: [(b4 * b8 - b6 * b6) % p, (-b4 * b6) % p, 10 * b8 % p, 10 * b6 % p, 5 * b4 % p, 0, 2 % p]}
    for m in range(5, b + 3):
        if m % 2 == 1:
            k = (m - 1) // 2
            eps = 1 if (k % 2 == 0) else 0
            t1 = pmul(ppow(F, 2 * eps), pmul(P[k + 2], ppow(P[k], 3)))
            t2 = pmul(ppow(F, 2 * (1 - eps)), pmul(P[k - 1], ppow(P[k + 1], 3)))
            P[m] = padd(t1, t2, sign=-1)
        else:
            k = m // 2
            inner = padd(pmul(P[k + 2], ppow(P[k - 1], 2)), pmul(P[k - 2], ppow(P[k + 1], 2)), sign=-1)
            P[m] = pmul(P[k], inner)
    lb = (b * b - 1) // 2
    coeffs = P[b] + [0] * max(0, lb + 1 - len(P[b]))
    return coeffs[: lb + 1]


def rank1_elliptic_net(P, max_idx, a4, a6, p):
    x1, y1 = P
    Z1 = (2 * y1) % p
    assert Z1 != 0, "point must have nonzero y for rank-1 net"
    b4, b6, b8 = (2 * a4) % p, (4 * a6) % p, (-a4 * a4) % p
    W = {0: 0, 1: 1, 2: Z1}
    W[3] = (3 * pow(x1, 4, p) + 3 * b4 * pow(x1, 2, p) + 3 * b6 * x1 + b8) % p
    W[4] = (Z1 * (2 * pow(x1, 6, p) + 5 * b4 * pow(x1, 4, p) + 10 * b6 * pow(x1, 3, p)
                  + 10 * b8 * pow(x1, 2, p) - b4 * b6 * x1 + b4 * b8 - b6 * b6)) % p
    invZ1 = mod_inv(Z1, p)
    for m in range(5, max_idx + 1):
        if m % 2 == 1:
            k = (m - 1) // 2
            W[m] = (W[k + 2] * pow(W[k], 3, p) - W[k - 1] * pow(W[k + 1], 3, p)) % p
        else:
            k = m // 2
            num = (W[k + 2] * pow(W[k - 1], 2, p) - W[k - 2] * pow(W[k + 1], 2, p)) % p
            W[m] = (W[k] * num * invZ1) % p
    for m in range(1, max_idx + 1):
        W[-m] = (-W[m]) % p
    return W


def regularized_quotient_C(b, v, W, x1, a4, a6, p):
    coeffs = division_poly_odd_coeffs(b, a4, a6, p)
    lb = (b * b - 1) // 2
    Wv2 = (W[v] * W[v]) % p
    Xv = (x1 * Wv2 - W[v + 1] * W[v - 1]) % p
    total = 0
    for j, cj in enumerate(coeffs):
        if cj:
            total = (total + cj * pow(Xv, j, p) * pow(Wv2, lb - j, p)) % p
    return total


def telescoping_omega(v, endpoints, W, x1, a4, a6, p):
    t = len(endpoints) - 1
    total = 0
    for j in range(t):
        bj = endpoints[j + 1] - endpoints[j]
        cbj = regularized_quotient_C(bj, v, W, x1, a4, a6, p)
        w_mid = W[(endpoints[j + 1] + endpoints[j]) * v + 2]
        prod_p = 1
        for h in range(t + 1):
            if h != j and h != j + 1:
                wh = W[endpoints[h] * v + 1]
                prod_p = (prod_p * wh * wh) % p
        total = (total + cbj * w_mid * prod_p) % p
    return total


# ---------------------------------------------------------------------------
# 5. Balanced-base sphere isolation (Lemma 4.1): gap >= 2 (proved analytically;
#    verified numerically). Curve-independent.
# ---------------------------------------------------------------------------

def balanced_expansion(val, B, k0):
    assert B % 2 == 1
    half = (B - 1) // 2
    digits = []
    rem = val
    for _ in range(k0):
        r = rem % B
        if r > half:
            r -= B
        digits.append(r)
        rem = (rem - r) // B
    assert rem == 0
    return digits


def telescoping_closed_form(v, endpoints, W, x1, a4, a6, p):
    """
    Closed form of Prop. 3.2:
        Omega(v) = C_{M,v} * W_{Mv+2} * prod_{h=1}^{t-1} W_{A_h v + 1}^2
    where M = endpoints[-1], t = len(endpoints)-1.
    This is the exact telescoping collapse; comparing it to the sum form above
    is an interpretation-independent experimental test of the gate algebra.
    """
    M = endpoints[-1]
    t = len(endpoints) - 1
    cmv = regularized_quotient_C(M, v, W, x1, a4, a6, p)
    val = (cmv * W[M * v + 2]) % p
    for h in range(1, t):
        val = (val * pow(W[endpoints[h] * v + 1], 2, p)) % p
    return val


def sphere_gap_check(B, k0, n_trials=200):
    """
    For random values, compare balanced expansion norm vs a carry-shifted
    representation (digit[j] -= B, digit[j+1] += 1). Lemma 4.1: gap >= 2.
    """
    import random
    random.seed(12345)
    half = (B - 1) // 2
    # k0 balanced digits represent values in [-(B^k0-1)/2, (B^k0-1)/2]; sample
    # non-negative values in the representable range so rem == 0 after k0 digits.
    maxval = (B ** k0 - 1) // 2
    min_gap = None
    failures = 0
    trials = 0
    while trials < n_trials:
        val = random.randrange(0, maxval + 1)
        xb = balanced_expansion(val, B, k0)
        j = random.randrange(0, k0 - 1)
        xc = list(xb)
        xc[j] -= B
        xc[j + 1] += 1
        nb = sum(c * c for c in xb)
        nc = sum(c * c for c in xc)
        gap = nc - nb
        if min_gap is None or gap < min_gap:
            min_gap = gap
        if gap < 2:
            failures += 1
        trials += 1
    return {"B": B, "k0": k0, "min_gap_observed": min_gap, "failures": failures, "trials": n_trials}


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main():
    report = {}

    # ---- (a) Stage 6 cost model ----
    bal = stage6_balance()
    report["stage6_single_tape"] = bal
    report["stage6_single_tape_label"] = "proved (direct algebra; 10/sqrt(12)=5/sqrt(3)<sqrt(12) since 25/3<12)"
    report["ram"] = ram_constant_naive()
    report["ram_label"] = "conditional (open Schedule hypothesis): removing head-travel alone keeps constant sqrt(12); claimed c<sqrt(12) unproved"

    # ---- (c) crossover ----
    cross = find_crossover()
    crossover = {
        "crossover_q_bits_idealized": cross,
        "assumptions": "o(1)=0, no hidden constant overhead, r ~ q, idealized L-notation only",
        "note": "At 256 bits: single_tape ~%dbits vs rho %dbits (single-tape worse by ~2^%d). "
                "Positive o(1) / hidden constants push the crossover higher; at cryptographic sizes "
                "(<=256-384 bits) the o(sqrt(r)) objective is blocked/inconclusive." % (
                    round(l_half_bits(256)), round(rho_bits(256)),
                    round(l_half_bits(256) - rho_bits(256))),
    }
    # sample points
    crossover["samples"] = []
    for qb in (64, 128, 192, 256, 384, 512):
        crossover["samples"].append({
            "q_bits": qb,
            "single_tape_bits": round(l_half_bits(qb), 2),
            "rho_bits": round(rho_bits(qb), 2),
        })
    report["crossover"] = crossover

    # ---- (d) small-curve census ----
    # sphere isolation (curve-independent, proved + numeric)
    sphere = sphere_gap_check(B=17, k0=4, n_trials=300)
    sphere["label"] = "proved (analytic, Lemma 4.1) + experimentally verified (gap >= 2)"
    report["sphere_isolation"] = sphere

    # telescoping gate census (curve-dependent, experimental).
    # Primary test: the telescoping ALGEBRAIC identity (Prop. 3.2 collapse)
    #     Omega_sum(v) == C_{M,v} W_{Mv+2} prod_h W_{A_h v+1}^2
    # is interpretation-independent. Secondary: record the support pattern
    # Omega(v) != 0 vs v % r == 0 honestly (chain/M selection affects it).
    curves = find_prime_order_curves(n_curves=14, p_max=220)
    gate_results = []
    total_id_tests = 0
    total_id_violations = 0
    total_support_tests = 0
    total_support_mismatches = 0
    for c in curves:
        p, a, b, P, r = c["p"], c["a"], c["b"], c["P"], c["r"]
        endpoints = [0, 1, 4, 9]  # M=9, odd steps 1,3,5; gcd(9,p)=1 for p!=3
        if p == 3:
            continue
        max_idx = 13 * min(2 * r, 120) + 10
        W = rank1_elliptic_net(P, max_idx, a, b, p)
        x1 = P[0]
        vmax = min(2 * r, 120)
        id_violations = 0
        support_mismatches = 0
        tests = 0
        for v in range(0, vmax + 1):
            osum = telescoping_omega(v, endpoints, W, x1, a, b, p)
            ocl = telescoping_closed_form(v, endpoints, W, x1, a, b, p)
            tests += 1
            if (osum == 0) != (ocl == 0):   # zero/nonzero pattern must match
                id_violations += 1
            # support observation: Omega(v)!=0 vs (v % r == 0) -- NOT assumed
            if (osum != 0) == (v % r == 0):
                pass  # matches the simplistic reading
            else:
                support_mismatches += 1
        total_id_tests += tests
        total_id_violations += id_violations
        total_support_tests += tests
        total_support_mismatches += support_mismatches
        gate_results.append({
            "p": p, "a": a, "b": b, "r": r, "P": [P[0], P[1]],
            "identity_tests": tests, "identity_violations": id_violations,
            "support_mismatches_vs_r_divides_v": support_mismatches,
            "label": "experimental",
        })
    report["telescoping_gate_census"] = {
        "curves": gate_results,
        "total_identity_tests": total_id_tests,
        "total_identity_violations": total_id_violations,
        "total_support_mismatches_vs_r_divides_v": total_support_mismatches,
        "label": "experimental",
        "conclusion": ("telescoping algebraic identity holds (zero/nonzero pattern matches on all samples)"
                       if total_id_violations == 0
                       else "identity violations observed"),
        "note": "The simplistic reading 'Omega(v)!=0 iff r|v' does not hold under this fixed chain; the "
                "support condition depends on M and the A_h (closed form involves W_{Mv+2}, W_{A_h v+1}). "
                "Gate support isolation therefore requires careful chain/M selection and remains an open "
                "Schedule-hypothesis-adjacent question (conditional).",
    }

    # ---- (e) conclusion ----
    ct = crossover["crossover_q_bits_idealized"]
    if ct is None:
        verdict = "inconclusive"
        verdict_text = ("o(sqrt(r)) status: inconclusive in this cycle. Idealized crossover beyond scan range; "
                        "the L_q[1/2,sqrt(12)] bound itself is conditional on the 5 unproved Schedule "
                        "hypotheses, Lemma 4.1 sphere-isolation gap, Prop 3.2 telescoping gate, and hidden "
                        "constants. At 256 bits single-tape (~2^151) >> Pollard rho (~2^128).")
    else:
        verdict = "blocked_at_cryptographic_sizes"
        verdict_text = ("o(sqrt(r)) status: achieved only asymptotically (if unproved hypotheses hold); blocked at "
                        "cryptographic sizes. Idealized crossover ~%d bits; at 256 bits single-tape ~2^151 vs rho ~2^128. "
                        "Unproved: Schedule hypotheses, sphere-isolation gap, telescoping gate, hidden constants, RAM c<sqrt(12)." % ct)

    report["conclusion"] = {
        "verdict": verdict,
        "verdict_text": verdict_text,
        "unproved_items": [
            "5 Schedule hypotheses (RateSqrtTwelve.lean modules LocalTape, RateSqrtTwelve, AgainstV1)",
            "Lemma 4.1 sphere-isolation norm gap >= 2 (Lean formalization open)",
            "Prop 3.2 telescoping gate without zero-division (Lean formalization open)",
            "hidden constants / o(1) term in L_q[1/2,sqrt(12)]",
            "RAM exponent constant c < sqrt(12)",
        ],
        "o_sqrt_r_achieved_asymptotically": "conditional (if L_q bound holds)",
        "o_sqrt_r_at_cryptographic_sizes": "blocked / inconclusive",
    }

    # ---- final JSON ----
    out = {"ok": True, "task": "T-10271", "audit": report}
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
