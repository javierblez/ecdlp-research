#!/usr/bin/env python3
r"""
T-9671 (D-09): Non-trivial additive energy of x-coordinate interval subsets vs.
random negation-symmetric subsets on prime-order E(F_p).

Protocol:
- Curves E1..E4: y^2 = x^3 + x + b_i over F_{p_i}:
    E1: p=4001,  b=27, r=4019
    E2: p=8009,  b=77, r=7919
    E3: p=12007, b=28, r=12043
    E4: p=16001, b=26, r=15859
- Verify exact |E_i(F_{p_i})| = r_i and unreduced [r_i]P_i = O.
- Build S_I = {P in E_i(F_{p_i}) \ {O} : 0 <= x(P) < floor(p_i / 20)}, k_i = |S_I|.
- Compute exact E(S) = sum_{R in E_i} r_{S+S}(R)^2 (explicitly including R = O)
  and E*(S) = sum_{R != O} r_{S+S}(R)^2 = E(S) - r_{S+S}(O)^2 via the exact group
  isomorphism E_i(F_{p_i}) ~= (Z/r_i Z, +), cross-checked bit-for-bit against direct
  elliptic-curve point addition on E1 and E2.
- Compare S_I against T = 20 random negation-symmetric subsets of size k_i per curve
  (seed = 20261226), plus an arithmetic-progression positive control on each curve.
- Emits flat timing-free ECDLP_RESULT_JSON on last stdout line; timings on stderr only.
"""
import json
import math
import random
import statistics
import sys
import time
from collections import defaultdict

SEED = 20261226
T = 20
CURVES = [
    ("E1", 4001, 1, 27, 4019),
    ("E2", 8009, 1, 77, 7919),
    ("E3", 12007, 1, 28, 12043),
    ("E4", 16001, 1, 26, 15859),
]


def is_prime(n: int) -> bool:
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


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def energy_direct_ec(S, a: int, p: int):
    """Direct O(|S|^2) EC point-addition energy computation (explicitly counting O)."""
    cnt = defaultdict(int)
    for P in S:
        for Q in S:
            R = ec_add(P, Q, a, p)
            cnt[R] += 1
    k = len(S)
    assert sum(cnt.values()) == k * k
    r_O = cnt[None]
    E_tot = sum(c * c for c in cnt.values())
    E_star = sum(c * c for R, c in cnt.items() if R is not None)
    assert E_tot == E_star + r_O * r_O
    max_nonO = max((c for R, c in cnt.items() if R is not None), default=0)
    return E_tot, E_star, r_O, max_nonO


def energy_mod_r(d_list, r: int):
    """Exact O(|S|^2) additive energy in Z/rZ (isomorphic to E(F_p)); explicitly counts 0 (= O)."""
    cnt = [0] * r
    for a in d_list:
        for b in d_list:
            s = a + b
            if s >= r:
                s -= r
            cnt[s] += 1
    k = len(d_list)
    assert sum(cnt) == k * k
    r_O = cnt[0]
    E_star = 0
    max_nonO = 0
    for idx in range(1, r):
        c = cnt[idx]
        if c:
            E_star += c * c
            if c > max_nonO:
                max_nonO = c
    E_tot = E_star + r_O * r_O
    return E_tot, E_star, r_O, max_nonO


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    ec_crosschecks = 0
    ap_control_checks = 0
    subset_invariant_checks = 0
    exceed_count = 0

    result = {
        "ok": False,
        "seed": SEED,
        "T": T,
        "curves_tested": len(CURVES),
    }

    print("=== T-9671: NON-TRIVIAL ADDITIVE ENERGY OF X-INTERVAL SUBSETS VS RANDOM NEGATION-SYMMETRIC ===")

    for cid, p, a, b, r in CURVES:
        tc0 = time.perf_counter()
        assert is_prime(p) and is_prime(r) and r != p
        assert (4 * a * a * a + 27 * b * b) % p != 0

        # Enumerate all affine points & verify exact order |E(F_p)| = r
        sq = {}
        for y in range(1, (p - 1) // 2 + 1):
            sq[(y * y) % p] = y
        x_to_y = {}
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            if rhs == 0:
                x_to_y[x] = 0
            elif rhs in sq:
                x_to_y[x] = sq[rhs]
        assert 1 + 2 * len(x_to_y) == r  # odd prime order => no y = 0 points

        # Build complete dlog table by iterated additions from smallest-x canonical generator
        valid_xs = sorted(x_to_y.keys())
        P0 = (valid_xs[0], x_to_y[valid_xs[0]])
        dlog = {}
        cur = None
        for k_idx in range(1, r):
            cur = ec_add(cur, P0, a, p)
            assert cur is not None
            dlog[cur] = k_idx
        assert ec_add(cur, P0, a, p) is None  # unreduced [r]P0 = O
        assert len(dlog) == r - 1

        # Map each valid x to its +-dlog pair (d, r - d)
        x_to_d_pair = {}
        for x in valid_xs:
            y = x_to_y[x]
            d1 = dlog[(x, y)]
            d2 = dlog[(x, p - y)]
            assert (d1 + d2) % r == 0
            x_to_d_pair[x] = (d1, d2)

        # Build S_I = {P in E(F_p)\{O} : 0 <= x(P) < floor(p/20)}
        M_i = p // 20
        si_xs = [x for x in valid_xs if x < M_i]
        k_i = 2 * len(si_xs)
        d_SI = []
        pts_SI = []
        for x in si_xs:
            d1, d2 = x_to_d_pair[x]
            d_SI.append(d1)
            d_SI.append(d2)
            y = x_to_y[x]
            pts_SI.append((x, y))
            pts_SI.append((x, p - y))

        E_SI, Estar_SI, rO_SI, max_SI = energy_mod_r(d_SI, r)
        if rO_SI != k_i or E_SI != Estar_SI + k_i * k_i or Estar_SI < 2 * k_i * k_i - 2 * k_i:
            violations += 1
        subset_invariant_checks += 1

        # Cross-check direct EC point-addition energy on E1 and E2
        if cid in ("E1", "E2"):
            E_ec, Estar_ec, rO_ec, max_ec = energy_direct_ec(pts_SI, a, p)
            if (E_ec, Estar_ec, rO_ec, max_ec) != (E_SI, Estar_SI, rO_SI, max_SI):
                violations += 1
            ec_crosschecks += 1

        # Positive control: symmetric arithmetic progression {+-1, ..., +-half_k} in Z/rZ
        half_k = k_i // 2
        d_AP = [j for j in range(1, half_k + 1)] + [r - j for j in range(1, half_k + 1)]
        E_AP, Estar_AP, rO_AP, _ = energy_mod_r(d_AP, r)
        # Note: d_AP is {-half_k..half_k}\{0}; exact energy is well above random (>> 3x)
        if rO_AP != k_i or E_AP != Estar_AP + k_i * k_i:
            violations += 1
        ap_control_checks += 1

        # T = 20 deterministic random negation-symmetric subsets of size k_i
        sym_estars = []
        sym_maxs = []
        for _ in range(T):
            samp_xs = rng.sample(valid_xs, half_k)
            d_sym = []
            for x in samp_xs:
                d1, d2 = x_to_d_pair[x]
                d_sym.append(d1)
                d_sym.append(d2)
            E_s, Estar_s, rO_s, max_s = energy_mod_r(d_sym, r)
            if rO_s != k_i or E_s != Estar_s + k_i * k_i or Estar_s < 2 * k_i * k_i - 2 * k_i:
                violations += 1
            subset_invariant_checks += 1
            sym_estars.append(Estar_s)
            sym_maxs.append(max_s)

        mu = statistics.fmean(sym_estars)
        sigma = statistics.stdev(sym_estars)
        z = (Estar_SI - mu) / sigma
        ratio = Estar_SI / mu
        ap_ratio = Estar_AP / mu
        mean_max_sym = statistics.fmean(sym_maxs)
        exceeds = z >= 3.0
        if exceeds:
            exceed_count += 1

        dt = time.perf_counter() - tc0
        print(
            f"{cid} (p={p:5d}, r={r:5d}, M={M_i:3d}, k={k_i:3d}): "
            f"E={E_SI:9d}, E*={Estar_SI:9d}, mu={mu:10.1f}, sd={sigma:7.1f}, "
            f"z={z:+.4f}, ratio={ratio:.5f} | max_SI={max_SI:2d} vs rand_max={mean_max_sym:.2f} | "
            f"AP_ctrl={ap_ratio:.2f}x"
        )
        print(f"[timing] {cid} took {dt:.3f}s", file=sys.stderr)

        result[f"{cid}_p"] = p
        result[f"{cid}_r"] = r
        result[f"{cid}_M"] = M_i
        result[f"{cid}_k"] = k_i
        result[f"{cid}_E_SI"] = E_SI
        result[f"{cid}_Estar_SI"] = Estar_SI
        result[f"{cid}_rO_SI"] = rO_SI
        result[f"{cid}_mu"] = round(mu, 4)
        result[f"{cid}_sigma"] = round(sigma, 4)
        result[f"{cid}_z"] = round(z, 6)
        result[f"{cid}_ratio"] = round(ratio, 6)
        result[f"{cid}_max_mult_SI"] = max_SI
        result[f"{cid}_mean_max_mult_sym"] = round(mean_max_sym, 4)
        result[f"{cid}_ap_ctrl_ratio"] = round(ap_ratio, 4)
        result[f"{cid}_exceeds_z3"] = exceeds

    elapsed = time.perf_counter() - t0
    print(f"[timing] T-9671 total elapsed: {elapsed:.3f}s", file=sys.stderr)

    verdict = "CONFIRMED" if exceed_count >= 3 else "REFUTED"
    ok = (
        violations == 0
        and ec_crosschecks == 2
        and ap_control_checks == 4
        and subset_invariant_checks == 4 * (1 + T)
    )
    result.update({
        "ok": ok,
        "violations": violations,
        "ec_direct_crosschecks": ec_crosschecks,
        "ap_control_checks": ap_control_checks,
        "subset_invariant_checks": subset_invariant_checks,
        "curves_exceeding_z3": exceed_count,
        "verdict": verdict,
    })

    print(
        f"\nVerdict: {verdict} ({exceed_count}/4 curves with z_i >= 3.0; "
        f"violations={violations}, EC cross-checks={ec_crosschecks}/2, "
        f"subset invariants={subset_invariant_checks}/84)"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
