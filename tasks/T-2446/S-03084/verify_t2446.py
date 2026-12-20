#!/usr/bin/env python3
"""Standalone pure-Python verifier for T-2446 (FiatShamirSigmaROM.lean).

Independently checks:
  1. Exhaustive single-query forking bound frk >= acc * (acc - 1/r) over r in {5, 7},
     including exact equality on constant-row acceptance matrices.
  2. Exhaustive q_H = 2 Bellare-Neven splice forking bound
     frk >= acc * (acc / q_H - 1/r) and per-index bounds over r = 5, plus
     cheating q_H = 2 prefix-consistent Chaum-Pedersen prover on a false DLEQ tuple
     (verifying frk = 0 and acc <= q_H / r).
  3. Exhaustive joint (transcript, full oracle H) programmable lazy-sampling ROM
     zero-knowledge over ZMod 3 (all 243 real/sim tuples, exact 0 TVD and bijection)
     plus exhaustive q_D / r prior-query programming abort bound over ZMod 7.
  4. Certified 24-bit prime-order curve E/F_16777213 : y^2 = x^3 + x + 94 (r = 16776623):
     Fiat-Shamir Schnorr & Chaum-Pedersen completeness, two-fork witness extraction,
     programmable simulated verification, and false-statement rejection.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
import time
from collections import Counter
from fractions import Fraction
from typing import Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# Minimal prime / elliptic-curve arithmetic over F_p (short Weierstrass)
# ---------------------------------------------------------------------------

def is_prime_deterministic(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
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
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


Point = Optional[Tuple[int, int]]


class EllipticCurve:
    def __init__(self, p: int, a: int, b: int) -> None:
        self.p = p
        self.a = a % p
        self.b = b % p

    def is_on_curve(self, P: Point) -> bool:
        if P is None:
            return True
        x, y = P
        return (y * y - (x * x * x + self.a * x + self.b)) % self.p == 0

    def neg(self, P: Point) -> Point:
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

    def add(self, P: Point, Q: Point) -> Point:
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        p = self.p
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + self.a) * pow((2 * y1) % p, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def sub(self, P: Point, Q: Point) -> Point:
        return self.add(P, self.neg(Q))

    def mul(self, k: int, P: Point) -> Point:
        if P is None or k == 0:
            return None
        if k < 0:
            return self.mul(-k, self.neg(P))
        res: Point = None
        addend: Point = P
        while k > 0:
            if k & 1:
                res = self.add(res, addend)
            addend = self.add(addend, addend)
            k >>= 1
        return res


def hash_to_scalar(tag: str, pts: List[Point], r: int) -> int:
    h = hashlib.sha256()
    h.update(tag.encode("ascii"))
    for P in pts:
        if P is None:
            h.update(b"|O")
        else:
            h.update(f"|{P[0]},{P[1]}".encode("ascii"))
    return int.from_bytes(h.digest(), "big") % r


# ---------------------------------------------------------------------------
# Check 1: Exhaustive Single-Query Forking Bound (r in {5, 7})
# ---------------------------------------------------------------------------

def check_single_query_forking() -> Dict[str, object]:
    cases_checked = 0
    tight_equality_cases = 0
    all_hold = True
    min_slack = Fraction(1, 1)

    for r in (5, 7):
        omega_size = 4
        # Build diverse acceptance matrices A[w][e] in {0, 1}:
        #   0: constant row weight 2 (must attain EXACT equality!)
        #   1: constant row weight 3 (must attain EXACT equality!)
        #   2: single-hit per row (acc = 1/r, frk = 0, exact equality!)
        #   3: heterogeneous row weights [0, 1, 2, r-1]
        #   4: deterministic pseudorandom pattern
        matrices: List[Tuple[str, bool, List[List[bool]]]] = [
            ("const_w2", True, [[(e + w) % r < 2 for e in range(r)] for w in range(omega_size)]),
            ("const_w3", True, [[(e * 2 + w) % r < 3 for e in range(r)] for w in range(omega_size)]),
            ("single_hit", True, [[e == (w % r) for e in range(r)] for w in range(omega_size)]),
            ("hetero", False, [[e < w for e in range(r)] for w in range(omega_size)]),
            ("mixed", False, [[((w * 3 + e * 5 + 1) % r) < ((w + 2) % r) for e in range(r)] for w in range(omega_size)]),
        ]
        for _name, expect_tight, mat in matrices:
            total_acc = sum(1 for w in range(omega_size) for e in range(r) if mat[w][e])
            total_frk = sum(
                1
                for w in range(omega_size)
                for e1 in range(r)
                for e2 in range(r)
                if e1 != e2 and mat[w][e1] and mat[w][e2]
            )
            acc = Fraction(total_acc, omega_size * r)
            frk = Fraction(total_frk, omega_size * r * r)
            rhs = acc * (acc - Fraction(1, r))
            slack = frk - rhs
            if slack < 0:
                all_hold = False
            if slack < min_slack:
                min_slack = slack
            if expect_tight:
                if slack != 0:
                    all_hold = False
                else:
                    tight_equality_cases += 1
            cases_checked += 1

    return {
        "pass": all_hold and tight_equality_cases == 6,
        "cases_checked": cases_checked,
        "tight_equality_cases": tight_equality_cases,
        "min_slack": str(min_slack),
    }


# ---------------------------------------------------------------------------
# Check 2: Exhaustive q_H = 2 Bellare-Neven Forking & False-Statement Soundness
# ---------------------------------------------------------------------------

def splice(idx: int, h1: Tuple[int, ...], h2: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(h1[j] if j < idx else h2[j] for j in range(len(h1)))


def check_bellare_neven_q2() -> Dict[str, object]:
    r = 5
    qH = 2
    omega_size = 3
    tables = list(itertools.product(range(r), repeat=qH))  # 25 tables

    # Three distinct multi-query prover acceptance index maps I(w, h) -> Optional[int]
    def prover_balanced(w: int, h: Tuple[int, int]) -> Optional[int]:
        if (h[0] + w) % r in (0, 1):
            return 0
        if (h[0] + 2 * h[1] + w) % r in (0, 2):
            return 1
        return None

    def prover_index1_only(w: int, h: Tuple[int, int]) -> Optional[int]:
        if (h[0] * 3 + h[1] + w) % r < 3:
            return 1
        return None

    def prover_asymmetric(w: int, h: Tuple[int, int]) -> Optional[int]:
        if w == 0 and h[0] < 4:
            return 0
        if w == 1 and h[1] < 3:
            return 1
        if w == 2 and (h[0] + h[1]) % r == 0:
            return 1
        return None

    bn_all_ok = True
    per_index_all_ok = True
    bn_summaries = []

    N = omega_size * (r ** qH)
    N2 = omega_size * (r ** (2 * qH))

    for name, fn in [
        ("balanced", prover_balanced),
        ("index1_only", prover_index1_only),
        ("asymmetric", prover_asymmetric),
    ]:
        # Precompute I(w, h)
        val = {(w, h): fn(w, h) for w in range(omega_size) for h in tables}
        acc_cnt = sum(1 for v in val.values() if v is not None)
        acc = Fraction(acc_cnt, N)

        frk_per_idx = [0, 0]
        acc_per_idx = [0, 0]
        for w in range(omega_size):
            for h in tables:
                v = val[(w, h)]
                if v is not None:
                    acc_per_idx[v] += 1

        frk_union_cnt = 0
        for w in range(omega_size):
            for h1 in tables:
                v1 = val[(w, h1)]
                if v1 is None:
                    continue
                for h2 in tables:
                    if h1[v1] != h2[v1]:
                        hs = splice(v1, h1, h2)
                        if val[(w, hs)] == v1:
                            frk_per_idx[v1] += 1
                            frk_union_cnt += 1

        for idx in range(qH):
            ai = Fraction(acc_per_idx[idx], N)
            fi = Fraction(frk_per_idx[idx], N2)
            if fi < ai * ai - ai / r:
                per_index_all_ok = False

        frk = Fraction(frk_union_cnt, N2)
        rhs = acc * (acc / qH - Fraction(1, r))
        if frk < rhs:
            bn_all_ok = False
        bn_summaries.append({
            "name": name,
            "acc": str(acc),
            "frk": str(frk),
            "bn_rhs": str(rhs),
        })

    # Exhaustive false-statement Chaum-Pedersen cheating prover (q_H = 2 over ZMod 5):
    # Statement: P = 1, Q = 2 (x = 2), U = 1, V = 3 (log_U V = 3 != 2).
    # For any fixed commitment pair a = (A, B) in (ZMod 5)^2, there is at most ONE
    # challenge e in ZMod 5 admitting s with s*P - e*Q = A and s*U - e*V = B,
    # namely e = (A - B) * (V - Q)^(-1) = (A - B) mod 5!
    # A prefix-consistent q_H = 2 prover tries commitment a_0 = (w, 0) on query 0;
    # if h[0] hits the unique accepting challenge e_0, it outputs (0, a_0, s_0);
    # otherwise it adaptively chooses a_1 = (w + h[0], 1) (prefix-consistent!) and
    # tries query 1.
    P_s, Q_s, U_s, V_s = 1, 2, 1, 3

    def cp_verify(A: int, B: int, e: int, s: int) -> bool:
        return (s * P_s) % r == (A + e * Q_s) % r and (s * U_s) % r == (B + e * V_s) % r

    def cp_unique_response(A: int, B: int, e: int) -> Optional[int]:
        s = (A + e * Q_s) % r
        return s if cp_verify(A, B, e, s) else None

    def cheat_prover(w: int, h: Tuple[int, int]) -> Optional[Tuple[int, Tuple[int, int], int]]:
        a0 = (w % r, 0)
        s0 = cp_unique_response(a0[0], a0[1], h[0])
        if s0 is not None:
            return (0, a0, s0)
        a1 = ((w + h[0]) % r, 1)
        s1 = cp_unique_response(a1[0], a1[1], h[1])
        if s1 is not None:
            return (1, a1, s1)
        return None

    cheat_out = {(w, h): cheat_prover(w, h) for w in range(omega_size) for h in tables}
    # Check PrefixConsistency explicitly!
    prefix_consistent = True
    for w in range(omega_size):
        for h1 in tables:
            o1 = cheat_out[(w, h1)]
            if o1 is None:
                continue
            for h2 in tables:
                o2 = cheat_out[(w, h2)]
                if o2 is None or o1[0] != o2[0]:
                    continue
                idx = o1[0]
                if all(h1[j] == h2[j] for j in range(idx)):
                    if o1[1] != o2[1]:
                        prefix_consistent = False

    cheat_acc_cnt = sum(1 for o in cheat_out.values() if o is not None)
    cheat_frk_cnt = 0
    for w in range(omega_size):
        for h1 in tables:
            o1 = cheat_out[(w, h1)]
            if o1 is None:
                continue
            idx = o1[0]
            for h2 in tables:
                if h1[idx] != h2[idx]:
                    o2 = cheat_out[(w, splice(idx, h1, h2))]
                    if o2 is not None and o2[0] == idx:
                        cheat_frk_cnt += 1

    cheat_acc = Fraction(cheat_acc_cnt, N)
    cheat_bound = Fraction(qH, r)
    false_stmt_ok = prefix_consistent and (cheat_frk_cnt == 0) and (cheat_acc <= cheat_bound)

    return {
        "pass": bn_all_ok and per_index_all_ok and false_stmt_ok,
        "r": r,
        "qH": qH,
        "bn_cases": bn_summaries,
        "false_stmt_prefix_consistent": prefix_consistent,
        "false_stmt_frk_cnt": cheat_frk_cnt,
        "false_stmt_acc": str(cheat_acc),
        "false_stmt_bound": str(cheat_bound),
    }


# ---------------------------------------------------------------------------
# Check 3: Exhaustive Joint ROM-ZK (Zero TVD) & Prior-Query Abort Bound
# ---------------------------------------------------------------------------

def check_rom_zk_and_abort() -> Dict[str, object]:
    # Part A: Exact joint (transcript, entire oracle H) distribution over G = ZMod 3
    r = 3
    P = 1
    x = 2
    Q = (x * P) % r
    oracles = list(itertools.product(range(r), repeat=r))  # 27 full oracle tables H : ZMod 3 -> ZMod 3

    real_counts: Counter = Counter()
    sim_counts: Counter = Counter()
    bijection_imgs = set()
    bijection_ok = True

    for k in range(r):
        for v in range(r):
            for H in oracles:
                R = (k * P) % r
                e = H[R]
                s = (k + e * x) % r
                real_view = ((R, e, s), H)
                real_counts[real_view] += 1

                # Apply fsRomProgrammableEquiv forward & inverse
                Hb = list(H)
                Hb[R] = v
                Hb_t = tuple(Hb)
                fwd = (s, e, Hb_t)
                bijection_imgs.add(fwd)

                # Check inverse recovers (k, v, H)
                R_inv = (s * P - e * Q) % r
                k_inv = (s - e * x) % r
                v_inv = Hb_t[R_inv]
                H_inv = list(Hb_t)
                H_inv[R_inv] = e
                if (k_inv, v_inv, tuple(H_inv)) != (k, v, H):
                    bijection_ok = False

    for s in range(r):
        for e in range(r):
            for Hb in oracles:
                R = (s * P - e * Q) % r
                H_prog = list(Hb)
                H_prog[R] = e
                sim_view = ((R, e, s), tuple(H_prog))
                sim_counts[sim_view] += 1

    total_space = r * r * len(oracles)  # 243
    bijection_ok = bijection_ok and (len(bijection_imgs) == total_space)
    all_views = set(real_counts.keys()) | set(sim_counts.keys())
    tvd_num = sum(abs(real_counts[vw] - sim_counts[vw]) for vw in all_views)
    tvd = Fraction(tvd_num, 2 * total_space)

    # Part B: Exhaustive prior-query programming abort bound <= q_D / r over ZMod 7
    r_ab = 7
    P_ab, Q_ab = 1, 5
    abort_all_ok = True
    abort_exact_matches = 0
    for qD in range(r_ab + 1):
        Q_prior = set(range(qD))
        hits = sum(
            1
            for s in range(r_ab)
            for e in range(r_ab)
            if ((s * P_ab - e * Q_ab) % r_ab) in Q_prior
        )
        prob = Fraction(hits, r_ab * r_ab)
        bound = Fraction(qD, r_ab)
        if prob > bound:
            abort_all_ok = False
        if prob == bound:
            abort_exact_matches += 1

    return {
        "pass": bijection_ok and (tvd == 0) and abort_all_ok and (abort_exact_matches == r_ab + 1),
        "rom_zk_r": r,
        "rom_zk_total_states": total_space,
        "rom_zk_distinct_views": len(all_views),
        "rom_zk_bijection_ok": bijection_ok,
        "rom_zk_joint_tvd": str(tvd),
        "abort_r": r_ab,
        "abort_exact_matches": abort_exact_matches,
    }


# ---------------------------------------------------------------------------
# Check 4: Concrete Certified 24-Bit Curve On-Curve FS Schnorr & Chaum-Pedersen
# ---------------------------------------------------------------------------

def check_curve_fiat_shamir() -> Dict[str, object]:
    p = 16777213
    a, b = 1, 94
    r = 16776623
    P: Point = (2, 15147000)
    E = EllipticCurve(p, a, b)

    p_prime = is_prime_deterministic(p)
    r_prime = is_prime_deterministic(r)
    hasse_ok = abs(p + 1 - r) <= 2 * math.isqrt(p)
    P_on_curve = E.is_on_curve(P)
    P_order_ok = (P is not None) and (E.mul(r, P) is None)
    curve_certified = p_prime and r_prime and hasse_ok and P_on_curve and P_order_ok

    # Secret witness x and public keys Q = [x]P, U = [1234567]P, V = [x]U
    x = 9876543 % r
    Q = E.mul(x, P)
    U = E.mul(1234567, P)
    V = E.mul(x, U)

    # 1. Fiat-Shamir Schnorr completeness
    k = 4242424 % r
    R = E.mul(k, P)
    e = hash_to_scalar("FS-Schnorr", [P, Q, R], r)
    s = (k + e * x) % r
    schnorr_complete = E.mul(s, P) == E.add(R, E.mul(e, Q))

    # 2. Schnorr two-fork witness extraction (second forked challenge e2 != e)
    e2 = (e + 777) % r
    assert e2 != e
    s2 = (k + e2 * x) % r
    schnorr_v2 = E.mul(s2, P) == E.add(R, E.mul(e2, Q))
    x_ext_sch = ((s - s2) * pow((e - e2) % r, -1, r)) % r
    schnorr_extract_ok = schnorr_v2 and (x_ext_sch == x)

    # 3. Schnorr programmable ROM simulation (without knowing x)
    s_sim, e_sim = 3141592 % r, 2718281 % r
    R_sim = E.sub(E.mul(s_sim, P), E.mul(e_sim, Q))
    schnorr_sim_verify = E.mul(s_sim, P) == E.add(R_sim, E.mul(e_sim, Q))

    # 4. Fiat-Shamir Chaum-Pedersen DLEQ completeness, extraction, sim, & false rejection
    k_cp = 7654321 % r
    A_cp = E.mul(k_cp, P)
    B_cp = E.mul(k_cp, U)
    e_cp = hash_to_scalar("FS-CP", [P, Q, U, V, A_cp, B_cp], r)
    s_cp = (k_cp + e_cp * x) % r
    cp_complete = (
        E.mul(s_cp, P) == E.add(A_cp, E.mul(e_cp, Q))
        and E.mul(s_cp, U) == E.add(B_cp, E.mul(e_cp, V))
    )

    e_cp2 = (e_cp + 999) % r
    s_cp2 = (k_cp + e_cp2 * x) % r
    x_ext_cp = ((s_cp - s_cp2) * pow((e_cp - e_cp2) % r, -1, r)) % r
    cp_extract_ok = (x_ext_cp == x)

    s_cps, e_cps = 5555555 % r, 6666666 % r
    A_cps = E.sub(E.mul(s_cps, P), E.mul(e_cps, Q))
    B_cps = E.sub(E.mul(s_cps, U), E.mul(e_cps, V))
    cp_sim_verify = (
        E.mul(s_cps, P) == E.add(A_cps, E.mul(e_cps, Q))
        and E.mul(s_cps, U) == E.add(B_cps, E.mul(e_cps, V))
    )

    # False statement V_bad = V + P (different discrete log!) fails valid proof
    V_bad = E.add(V, P)
    cp_false_rejected = not (
        E.mul(s_cp, P) == E.add(A_cp, E.mul(e_cp, Q))
        and E.mul(s_cp, U) == E.add(B_cp, E.mul(e_cp, V_bad))
    )

    all_ok = (
        curve_certified
        and schnorr_complete
        and schnorr_extract_ok
        and schnorr_sim_verify
        and cp_complete
        and cp_extract_ok
        and cp_sim_verify
        and cp_false_rejected
    )
    return {
        "pass": all_ok,
        "p": p,
        "r": r,
        "curve_certified": curve_certified,
        "schnorr_complete": schnorr_complete,
        "schnorr_extract_ok": schnorr_extract_ok,
        "schnorr_sim_verify": schnorr_sim_verify,
        "cp_complete": cp_complete,
        "cp_extract_ok": cp_extract_ok,
        "cp_sim_verify": cp_sim_verify,
        "cp_false_rejected": cp_false_rejected,
    }


def main() -> None:
    t0 = time.perf_counter()
    c1 = check_single_query_forking()
    c2 = check_bellare_neven_q2()
    c3 = check_rom_zk_and_abort()
    c4 = check_curve_fiat_shamir()
    elapsed = round(time.perf_counter() - t0, 4)

    all_pass = bool(c1["pass"] and c2["pass"] and c3["pass"] and c4["pass"])
    out = {
        "task": "T-2446",
        "all_pass": all_pass,
        "elapsed_s": elapsed,
        "single_query_forking": c1,
        "bellare_neven_q2_and_false_stmt": c2,
        "rom_zk_and_abort": c3,
        "curve_24bit_fiat_shamir": c4,
    }
    print(json.dumps(out, separators=(",", ":")))
    if not all_pass:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
