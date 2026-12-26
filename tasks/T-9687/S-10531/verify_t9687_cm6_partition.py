#!/usr/bin/env python3
r"""
T-9687 (D-01, hypothesis): Partition-function overhead (x_can mod 32 vs. SHA-256 hash)
in 6-fold automorphism-quotiented 32-branch Teske r-adding Pollard rho on 4 prime-order
j = 0 CM curves E_i : y^2 = x^3 + b_i over F_{p_i}.

Pure Python standard library, deterministic seeding (SEED = 20261226), strictly
unreduced scalar multiplication (no k %= r), flat timing-free ECDLP_RESULT_JSON.
"""

import hashlib
import json
import math
import random
import statistics
import sys
import time

SEED = 20261226
T_PRIMARY = 100
T_SENSITIVITY = 500
S_BRANCHES = 32
THRESHOLD_RATIO = 1.10

# Specified 4 prime-order j=0 CM curves: (name, p, b, r, beta)
CURVES = [
    ("E1", 4003, 2, 4111, 822),
    ("E2", 8011, 14, 8191, 7921),
    ("E3", 12043, 5, 11827, 8879),
    ("E4", 16069, 2, 15823, 14117),
]


# ---------------------------------------------------------------------------
# Elliptic curve primitives & runtime certification (a = 0)
# ---------------------------------------------------------------------------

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


def ec_on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1) % p * pow((2 * y1) % p, -1, p) % p
    else:
        m = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    """Strictly unreduced binary double-and-add scalar multiplication (NO k %= r)."""
    if k < 0:
        raise ValueError("k must be non-negative")
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def count_points_legendre(p: int, b: int) -> int:
    exp = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def mod_sqrt(a: int, p: int):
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
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b_val = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b_val * b_val) % p
        t = (t * c) % p
        r = (r * b_val) % p
    return r


def find_generator(p: int, b: int, r: int):
    """Deterministically find smallest-x affine generator P of prime-order E_b(F_p)."""
    for x in range(1, p):
        rhs = (x * x * x + b) % p
        y = mod_sqrt(rhs, p)
        if y is not None and y != 0:
            P = (x, min(y, p - y))
            if ec_on_curve(P, b, p) and ec_mul(r, P, p) is None and ec_mul(r - 1, P, p) == ec_neg(P, p):
                return P
    raise RuntimeError(f"Generator not found for p={p}, b={b}")


def find_cm_eigenvalue(P, beta: int, p: int, r: int) -> int:
    """Compute and verify exact eigenvalue lam in {1..r-1} with phi(P) = (beta*x, y) = [lam]P."""
    if r % 3 != 1:
        raise RuntimeError(f"r={r} != 1 mod 3")
    phiP = ((beta * P[0]) % p, P[1])
    # Find primitive cube root of unity mod r
    exp = (r - 1) // 3
    lam1 = None
    for g in range(2, r):
        cand = pow(g, exp, r)
        if cand != 1 and (cand * cand + cand + 1) % r == 0:
            lam1 = cand
            break
    if lam1 is None:
        raise RuntimeError(f"No cube root of unity mod r={r}")
    lam2 = (lam1 * lam1) % r
    for cand in (lam1, lam2):
        if ec_mul(cand, P, p) == phiP:
            return cand
    raise RuntimeError(f"Neither cube root matches phi(P) for p={p}, r={r}")


# ---------------------------------------------------------------------------
# 6-fold automorphism canonicalization & partition functions
# ---------------------------------------------------------------------------

def canon_6fold(P, beta: int, beta2: int, lam: int, lam2: int, p: int, r: int):
    """
    Canonical 6-fold orbit representative on E / <-phi>:
      x_can = min(x, beta*x mod p, beta^2*x mod p), y_can = min(y, p - y).
    Returns (P_can, u) where u in {+-1, +-lam, +-lam^2} mod r satisfies P_can = [u]P.
    """
    if P is None:
        return None, 1
    x, y = P
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    if x <= x1 and x <= x2:
        xc, ux = x, 1
    elif x1 <= x and x1 <= x2:
        xc, ux = x1, lam
    else:
        xc, ux = x2, lam2

    ny = p - y
    if y <= ny:
        return (xc, y), ux
    return (xc, ny), (-ux) % r


def build_hash32_table(p: int):
    """Precompute j(x) = int(sha256(str(x))[:8], 16) % 32 for all x in 0..p-1 (exact match)."""
    tab = [0] * p
    for x in range(p):
        h = hashlib.sha256(str(x).encode("ascii")).hexdigest()[:8]
        tab[x] = int(h, 16) & 31
    return tab


def floyd_rho_6fold(P, Q, p: int, r: int, beta: int, beta2: int, lam: int, lam2: int,
                    M_pts, M_a, M_b, a0: int, b0: int, mode: str, hash_tab, cap: int):
    """
    Single-attempt Floyd cycle-finding on the 6-fold quotient E / <-phi> using
    32-branch Teske steps M_j = [a_j]P + [b_j]Q and partition 'mod32' or 'hash32'.
    Returns dict with:
      - status: 'solved' | 'fruitless' | 'capped'
      - steps: Floyd iteration count until tortoise == hare (or cap)
      - k_rec: recovered discrete log (or None)
      - cycle_len: exact cycle length lambda of the detected cycle (if not capped)
      - first_coll_steps: exact step of first collision on the tortoise trajectory (if <= cap)
    """
    half_p = p >> 1

    def step_fn(R, aa, bb):
        if R is None:
            j = 0
        elif mode == "mod32":
            j = R[0] & 31
        else:
            j = hash_tab[R[0]]
        Mj = M_pts[j]
        # Inline affine EC addition (a = 0)
        if R is None:
            Rn = Mj
        elif Mj is None:
            Rn = R
        else:
            x1, y1 = R
            x2, y2 = Mj
            if x1 == x2:
                if (y1 + y2) % p == 0:
                    Rn = None
                else:
                    m = (3 * x1 * x1) % p * pow((2 * y1) % p, -1, p) % p
                    x3 = (m * m - x1 - x2) % p
                    Rn = (x3, (m * (x1 - x3) - y1) % p)
            else:
                m = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
                x3 = (m * m - x1 - x2) % p
                Rn = (x3, (m * (x1 - x3) - y1) % p)

        an = (aa + M_a[j]) % r
        bn = (bb + M_b[j]) % r
        if Rn is None:
            return None, an, bn

        x, y = Rn
        x1 = (beta * x) % p
        x2 = (beta2 * x) % p
        if x <= x1 and x <= x2:
            xc, ux = x, 1
        elif x1 <= x and x1 <= x2:
            xc, ux = x1, lam
        else:
            xc, ux = x2, lam2

        if y <= half_p:
            u = ux
            yc = y
        else:
            u = r - ux  # since ux in {1, lam, lam2} are all nonzero mod r
            yc = p - y
        return (xc, yc), (u * an) % r, (u * bn) % r

    R0_raw = ec_add(ec_mul(a0, P, p), ec_mul(b0, Q, p), p)
    R0, u0 = canon_6fold(R0_raw, beta, beta2, lam, lam2, p, r)
    ta = (u0 * a0) % r
    tb = (u0 * b0) % r
    tR = R0
    hR, ha, hb = R0, ta, tb

    seen_t = {tR: 0}
    first_coll = None

    for it in range(1, cap + 1):
        tR, ta, tb = step_fn(tR, ta, tb)
        if first_coll is None:
            if tR in seen_t:
                first_coll = it
            else:
                seen_t[tR] = it

        hR, ha, hb = step_fn(hR, ha, hb)
        hR, ha, hb = step_fn(hR, ha, hb)

        if tR == hR:
            # Measure exact cycle length lambda from meeting point
            cR, ca, cb = step_fn(tR, ta, tb)
            cyc_len = 1
            while cR != tR and cyc_len <= cap:
                cR, ca, cb = step_fn(cR, ca, cb)
                cyc_len += 1

            db = (hb - tb) % r
            if db != 0:
                k_rec = ((ta - ha) * pow(db, -1, r)) % r
                return {
                    "status": "solved",
                    "steps": it,
                    "k_rec": k_rec,
                    "cycle_len": cyc_len,
                    "first_coll_steps": first_coll if first_coll is not None else it,
                }
            return {
                "status": "fruitless",
                "steps": it,
                "k_rec": None,
                "cycle_len": cyc_len,
                "first_coll_steps": first_coll if first_coll is not None else it,
            }

    return {
        "status": "capped",
        "steps": cap,
        "k_rec": None,
        "cycle_len": 0,
        "first_coll_steps": cap,
    }


def run_suite(curve_meta, n_trials: int, seed_offset: int, do_restart_arm: bool):
    """Run n_trials paired trials per curve comparing mod32 vs hash32."""
    rng = random.Random(SEED + seed_offset)
    per_curve = []
    violations = 0
    total_solved_primary = 0
    total_verified_primary = 0
    total_verified_restart = 0
    total_restart_trials = 0

    for meta in curve_meta:
        cname = meta["name"]
        p, b, r = meta["p"], meta["b"], meta["r"]
        beta, beta2, lam, lam2 = meta["beta"], meta["beta2"], meta["lam"], meta["lam2"]
        P = meta["P"]
        hash_tab = meta["hash_tab"]
        N_i = (r - 1) // 6
        norm_i = math.sqrt(math.pi * N_i / 2.0)
        cap = math.ceil(20.0 * math.sqrt(N_i))

        stats = {
            "mod32": {"steps_solved": [], "steps_all": [], "first_coll_solved": [], "fruitless": 0, "cyc2": 0, "capped": 0, "restart_steps": []},
            "hash32": {"steps_solved": [], "steps_all": [], "first_coll_solved": [], "fruitless": 0, "cyc2": 0, "capped": 0, "restart_steps": []},
        }

        for _ in range(n_trials):
            k_true = rng.randrange(1, r)
            Q = ec_mul(k_true, P, p)

            # Identical 32 Teske steps M_j = a_j P + b_j Q and identical start (a0, b0)
            M_a = [rng.randrange(1, r) for _ in range(S_BRANCHES)]
            M_b = [rng.randrange(1, r) for _ in range(S_BRANCHES)]
            M_pts = [ec_add(ec_mul(aj, P, p), ec_mul(bj, Q, p), p) for aj, bj in zip(M_a, M_b)]
            a0 = rng.randrange(1, r)
            b0 = rng.randrange(1, r)

            for mode in ("mod32", "hash32"):
                res = floyd_rho_6fold(
                    P, Q, p, r, beta, beta2, lam, lam2,
                    M_pts, M_a, M_b, a0, b0, mode, hash_tab, cap
                )
                st = stats[mode]
                st["steps_all"].append(res["steps"])
                if res["status"] == "solved":
                    total_solved_primary += 1
                    kr = res["k_rec"]
                    if kr == k_true and ec_mul(kr, P, p) == Q:
                        total_verified_primary += 1
                    else:
                        violations += 1
                    st["steps_solved"].append(res["steps"])
                    st["first_coll_solved"].append(res["first_coll_steps"])
                    cum_steps = res["steps"]
                else:
                    if res["status"] == "fruitless":
                        st["fruitless"] += 1
                        if res["cycle_len"] == 2:
                            st["cyc2"] += 1
                    else:
                        st["capped"] += 1
                    cum_steps = res["steps"]
                    if do_restart_arm:
                        # Secondary arm: fresh Teske table restart until verified solve
                        solved_restart = False
                        for att in range(1, 40):
                            ra2 = [rng.randrange(1, r) for _ in range(S_BRANCHES)]
                            rb2 = [rng.randrange(1, r) for _ in range(S_BRANCHES)]
                            mp2 = [ec_add(ec_mul(aj, P, p), ec_mul(bj, Q, p), p) for aj, bj in zip(ra2, rb2)]
                            a2 = rng.randrange(1, r)
                            b2 = rng.randrange(1, r)
                            r2 = floyd_rho_6fold(
                                P, Q, p, r, beta, beta2, lam, lam2,
                                mp2, ra2, rb2, a2, b2, mode, hash_tab, cap
                            )
                            cum_steps += r2["steps"]
                            if r2["status"] == "solved":
                                kr2 = r2["k_rec"]
                                if kr2 == k_true and ec_mul(kr2, P, p) == Q:
                                    solved_restart = True
                                    break
                                else:
                                    violations += 1
                        if not solved_restart:
                            violations += 1

                if do_restart_arm:
                    total_restart_trials += 1
                    total_verified_restart += 1
                    st["restart_steps"].append(cum_steps)

        m_mod_sol = statistics.mean(stats["mod32"]["steps_solved"])
        m_hash_sol = statistics.mean(stats["hash32"]["steps_solved"])
        m_mod_all = statistics.mean(stats["mod32"]["steps_all"])
        m_hash_all = statistics.mean(stats["hash32"]["steps_all"])
        m_mod_fc = statistics.mean(stats["mod32"]["first_coll_solved"])
        m_hash_fc = statistics.mean(stats["hash32"]["first_coll_solved"])

        ratio_sol = m_mod_sol / m_hash_sol
        ratio_all = m_mod_all / m_hash_all
        ratio_fc = m_mod_fc / m_hash_fc

        rec = {
            "name": cname,
            "p": p, "b": b, "r": r, "beta": beta, "lam": lam, "N": N_i, "norm": norm_i, "cap": cap,
            "mod32_solved": len(stats["mod32"]["steps_solved"]),
            "hash32_solved": len(stats["hash32"]["steps_solved"]),
            "mod32_fruitless": stats["mod32"]["fruitless"],
            "hash32_fruitless": stats["hash32"]["fruitless"],
            "mod32_cyc2": stats["mod32"]["cyc2"],
            "hash32_cyc2": stats["hash32"]["cyc2"],
            "mod32_capped": stats["mod32"]["capped"],
            "hash32_capped": stats["hash32"]["capped"],
            "mod32_fruitless_rate": stats["mod32"]["fruitless"] / n_trials,
            "hash32_fruitless_rate": stats["hash32"]["fruitless"] / n_trials,
            "mod32_mean_S_solved": m_mod_sol,
            "hash32_mean_S_solved": m_hash_sol,
            "mod32_c_solved": m_mod_sol / norm_i,
            "hash32_c_solved": m_hash_sol / norm_i,
            "ratio_solved": ratio_sol,
            "mod32_mean_S_all": m_mod_all,
            "hash32_mean_S_all": m_hash_all,
            "ratio_all": ratio_all,
            "ratio_first_coll": ratio_fc,
        }
        if do_restart_arm:
            m_mod_rst = statistics.mean(stats["mod32"]["restart_steps"])
            m_hash_rst = statistics.mean(stats["hash32"]["restart_steps"])
            rec["mod32_mean_S_restart"] = m_mod_rst
            rec["hash32_mean_S_restart"] = m_hash_rst
            rec["mod32_c_restart"] = m_mod_rst / norm_i
            rec["hash32_c_restart"] = m_hash_rst / norm_i
            rec["ratio_restart"] = m_mod_rst / m_hash_rst
        per_curve.append(rec)

    return {
        "per_curve": per_curve,
        "violations": violations,
        "total_solved_primary": total_solved_primary,
        "total_verified_primary": total_verified_primary,
        "total_restart_trials": total_restart_trials,
        "total_verified_restart": total_verified_restart,
    }


def main():
    t0 = time.perf_counter()
    violations = 0
    canon_checks = 0
    curve_meta = []

    print(f"T-9687: 6-fold CM Pollard-rho partition test (mod32 vs sha256) SEED={SEED}")
    print("=" * 116)

    cert_rng = random.Random(SEED)
    for cname, p, b, r, beta in CURVES:
        if not (is_prime(p) and is_prime(r)):
            violations += 1
        if (beta * beta + beta + 1) % p != 0 or beta % p == 1:
            violations += 1
        cnt = count_points_legendre(p, b)
        if cnt != r or (r - 1) % 6 != 0:
            violations += 1
        P = find_generator(p, b, r)
        lam = find_cm_eigenvalue(P, beta, p, r)
        if (lam * lam + lam + 1) % r != 0 or lam % r == 1:
            violations += 1

        beta2 = (beta * beta) % p
        lam2 = (lam * lam) % r
        # Verify canon_6fold(Q) == [u]Q on 50 random points per curve (200 checks)
        for _ in range(50):
            kk = cert_rng.randrange(1, r)
            Pt = ec_mul(kk, P, p)
            Pc, u = canon_6fold(Pt, beta, beta2, lam, lam2, p, r)
            if not ec_on_curve(Pc, b, p) or ec_mul(u, Pt, p) != Pc:
                violations += 1
            canon_checks += 1

        hash_tab = build_hash32_table(p)
        curve_meta.append({
            "name": cname, "p": p, "b": b, "r": r,
            "beta": beta, "beta2": beta2, "lam": lam, "lam2": lam2,
            "P": P, "hash_tab": hash_tab,
        })
        print(
            f"  CERT {cname}: p={p} b={b:2d} |E|=r={r} N=(r-1)/6={(r-1)//6} "
            f"beta={beta} lam={lam} P={P} (all identities verified)"
        )

    print("-" * 116)
    print(f"Primary protocol: T={T_PRIMARY} paired trials/curve (Floyd on E/<-phi>, cap=20*sqrt(N_i)):")
    prim = run_suite(curve_meta, T_PRIMARY, seed_offset=0, do_restart_arm=True)
    violations += prim["violations"]

    ge110_solved = 0
    ge110_restart = 0
    ge110_all = 0
    for c in prim["per_curve"]:
        if c["ratio_solved"] >= THRESHOLD_RATIO:
            ge110_solved += 1
        if c["ratio_restart"] >= THRESHOLD_RATIO:
            ge110_restart += 1
        if c["ratio_all"] >= THRESHOLD_RATIO:
            ge110_all += 1
        print(
            f"  {c['name']} (N={c['N']:4d}, norm={c['norm']:5.2f}): "
            f"mod32 S={c['mod32_mean_S_solved']:5.2f} (c={c['mod32_c_solved']:.3f}, fr={c['mod32_fruitless_rate']:.2f}, cyc2={c['mod32_cyc2']:2d}) | "
            f"hash32 S={c['hash32_mean_S_solved']:5.2f} (c={c['hash32_c_solved']:.3f}, fr={c['hash32_fruitless_rate']:.2f}, cyc2={c['hash32_cyc2']:2d}) | "
            f"ratio(sol)={c['ratio_solved']:.4f} ratio(rst)={c['ratio_restart']:.4f} ratio(all)={c['ratio_all']:.4f}"
        )

    print("-" * 116)
    print(f"High-power sensitivity replication: T={T_SENSITIVITY} paired trials/curve (fresh seed offset):")
    sens = run_suite(curve_meta, T_SENSITIVITY, seed_offset=100000, do_restart_arm=True)
    violations += sens["violations"]

    sens_ge110_solved = 0
    sens_ge110_restart = 0
    for c in sens["per_curve"]:
        if c["ratio_solved"] >= THRESHOLD_RATIO:
            sens_ge110_solved += 1
        if c["ratio_restart"] >= THRESHOLD_RATIO:
            sens_ge110_restart += 1
        print(
            f"  {c['name']} (T={T_SENSITIVITY}): "
            f"mod32 S={c['mod32_mean_S_solved']:5.2f} (c={c['mod32_c_solved']:.3f}, fr={c['mod32_fruitless_rate']:.3f}) | "
            f"hash32 S={c['hash32_mean_S_solved']:5.2f} (c={c['hash32_c_solved']:.3f}, fr={c['hash32_fruitless_rate']:.3f}) | "
            f"ratio(sol)={c['ratio_solved']:.4f} ratio(rst)={c['ratio_restart']:.4f}"
        )

    verdict_confirmed = (ge110_solved >= 3)
    verdict_str = "CONFIRMED" if verdict_confirmed else "REFUTED"
    outcome_str = "supports" if verdict_confirmed else "refutes"

    elapsed = time.perf_counter() - t0
    print("=" * 116)
    print(
        f"Verdict: {verdict_str} (outcome={outcome_str}) | "
        f"Primary T=100 curves >=1.10: solved={ge110_solved}/4, restart={ge110_restart}/4, all={ge110_all}/4 | "
        f"High-power T=500 curves >=1.10: solved={sens_ge110_solved}/4, restart={sens_ge110_restart}/4"
    )
    print(
        f"Exactness: canon_checks={canon_checks}, "
        f"primary_dlogs_verified={prim['total_verified_primary']}/{prim['total_solved_primary']}, "
        f"restart_dlogs_verified={prim['total_verified_restart']}/{prim['total_restart_trials']}, "
        f"sens_dlogs_verified={sens['total_verified_restart']}/{sens['total_restart_trials']}, "
        f"violations={violations}"
    )
    print(f"[timing] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "ok": (violations == 0 and prim["total_verified_primary"] == prim["total_solved_primary"]
               and prim["total_verified_restart"] == prim["total_restart_trials"]),
        "verdict": verdict_str,
        "outcome": outcome_str,
        "seed": SEED,
        "curves_tested": len(CURVES),
        "trials_primary_per_curve": T_PRIMARY,
        "trials_sensitivity_per_curve": T_SENSITIVITY,
        "canon_checks": canon_checks,
        "violations": violations,
        "primary_dlogs_solved": prim["total_solved_primary"],
        "primary_dlogs_verified": prim["total_verified_primary"],
        "primary_restart_dlogs_verified": prim["total_verified_restart"],
        "primary_curves_ge_110_solved": ge110_solved,
        "primary_curves_ge_110_restart": ge110_restart,
        "primary_curves_ge_110_all": ge110_all,
        "sens500_curves_ge_110_solved": sens_ge110_solved,
        "sens500_curves_ge_110_restart": sens_ge110_restart,
        "primary_mean_ratio_solved": round(statistics.mean(c["ratio_solved"] for c in prim["per_curve"]), 4),
        "primary_mean_ratio_restart": round(statistics.mean(c["ratio_restart"] for c in prim["per_curve"]), 4),
        "sens500_mean_ratio_solved": round(statistics.mean(c["ratio_solved"] for c in sens["per_curve"]), 4),
        "sens500_mean_ratio_restart": round(statistics.mean(c["ratio_restart"] for c in sens["per_curve"]), 4),
    }
    for c in prim["per_curve"]:
        nm = c["name"].lower()
        result[f"{nm}_lam"] = c["lam"]
        result[f"{nm}_N"] = c["N"]
        result[f"{nm}_mod32_S"] = round(c["mod32_mean_S_solved"], 4)
        result[f"{nm}_mod32_c"] = round(c["mod32_c_solved"], 4)
        result[f"{nm}_mod32_fr"] = round(c["mod32_fruitless_rate"], 4)
        result[f"{nm}_hash32_S"] = round(c["hash32_mean_S_solved"], 4)
        result[f"{nm}_hash32_c"] = round(c["hash32_c_solved"], 4)
        result[f"{nm}_hash32_fr"] = round(c["hash32_fruitless_rate"], 4)
        result[f"{nm}_ratio_solved"] = round(c["ratio_solved"], 4)
        result[f"{nm}_ratio_restart"] = round(c["ratio_restart"], 4)
    for c in sens["per_curve"]:
        nm = c["name"].lower()
        result[f"{nm}_sens500_ratio_solved"] = round(c["ratio_solved"], 4)
        result[f"{nm}_sens500_ratio_restart"] = round(c["ratio_restart"], 4)

    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
