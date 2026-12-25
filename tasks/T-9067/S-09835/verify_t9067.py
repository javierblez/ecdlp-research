#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9067:
G_6 orbit census and end-to-end automorphism-folded distinguished-point
Pollard rho on synthetic pseudo-Mersenne j=0 instances E/F_p : y^2 = x^3 + b
with p = 2^k - c prime, p = 1 (mod 3), cofactor 1, and prime subgroup
order r, for k = 16..24.

For every explicit instance:
  (a) Certifies p=2^k-c prime, p=1 mod 3, r prime, singular-discriminant
      nonzero, Cornacchia 4p = t^2+3y^2 with p+1-r among the six CM traces,
      Hasse/cofactor-1 bounds, G on curve, strictly unreduced [r]G = O and
      [r-1]G = -G.  Finds a primitive cube root beta mod p by direct base
      search and certifies beta^3=1, beta != 1, beta^2+beta+1=0.  Verifies
      phi(x,y)=(beta*x,y) preserves the curve and phi(G)=[lambda]G for a
      primitive cube root lambda mod r found by direct base search with
      lambda^2+lambda+1=0 mod r and scalar-multiplication check.
  (b) Computes the exact orbit census on seeded sampled subgroup points
      under the six-unit action {+-1, +-lambda, +-lambda^2}, checking the
      direct phi/negation orbit and scalar-unit orbit agree and that every
      nontrivial orbit has size exactly 6 (and O is fixed).
  (c) Runs a class walk on G_6 orbits (canonical representative made unique
      by min over {x, beta*x, beta^2*x} and min over {y, p-y}), with
      distinguished-point table and extraction rule
          n = (a_j - u*a_i) / (u*b_i - b_j) mod r,
      discarding trivial self-collisions, and verifies [n]P = Q on every
      solved trial.
  (d) Reports plain-rho vs folded-rho walk group-addition counts side by
      side per instance.  The measured ratio is an empirical constant factor
      (heuristic expectation sqrt(6) ~= 2.449); no o(sqrt(r)) claim is made.

Emits flat timing-free scalar ECDLP_RESULT_JSON as the final stdout line;
local timing is printed on stderr only.
"""
import json
import math
import random
import sys
import time

SEED = 9067
TRIALS = 64
M_PARTITIONS = 32
DP_MOD = 16
ORBIT_SAMPLES = 64
HEURISTIC_SQRT6 = math.sqrt(6.0)

# Explicit synthetic j=0 instances (k, c, p, b, r, Gx, Gy):
# p = 2^k - c prime, p = 1 mod 3, #E(F_p)=r prime, cofactor 1.
CURVES = (
    (16, 15, 65521, 17, 65353, 1, 1086),
    (17, 85, 130987, 5, 131293, 1, 31680),
    (18, 117, 262027, 2, 263047, 2, 24324),
    (19, 19, 524269, 6, 525043, 1, 31941),
    (20, 3, 1048573, 2, 1049791, 1, 1024),
    (21, 19, 2097133, 5, 2094331, 2, 772892),
    (22, 3, 4194301, 2, 4193929, 1, 2048),
    (23, 157, 8388451, 3, 8385931, 1, 2),
    (24, 3, 16777213, 7, 16770451, 6, 7827705),
)


def is_prime_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_4p_d3(p):
    """Return (t, y) with 4p = t^2 + 3*y^2."""
    r0 = sqrt_mod(-3, p)
    if r0 is None:
        raise RuntimeError("no sqrt(-3) mod p")
    if r0 % 2 == 0:
        r0 = p - r0
    r0 %= 2 * p
    if r0 % 2 == 0:
        r0 = 2 * p - r0
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    if rem <= 0 or rem % 3 != 0:
        raise RuntimeError("Cornacchia remainder failure")
    y2 = rem // 3
    y = math.isqrt(y2)
    if y * y != y2:
        raise RuntimeError("Cornacchia y not square")
    return b, y


def make_ops(p, b):
    def add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
        else:
            lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(k, P):
        if k == 0 or P is None:
            return None
        if k < 0:
            P = (P[0], (-P[1]) % p)
            k = -k
        R = None
        Q = P
        m = k
        while m > 0:
            if m & 1:
                R = add(R, Q)
            Q = add(Q, Q)
            m >>= 1
        return R

    return add, mul


def find_primitive_cube_root(mod):
    """Direct base search for a primitive cube root of unity mod prime."""
    exp = (mod - 1) // 3
    a = 2
    while a < mod:
        w = pow(a, exp, mod)
        if w != 1:
            return w, a
        a += 1
    raise RuntimeError("no primitive cube root found")


def plain_rho_steps(p, b, r, G, trials, seed):
    """Plain distinguished-point Pollard rho (no automorphism folding).
    Counts walk group additions (one affine addition per step) and verifies
    every recovered n by [n]G = Q.  Returns (steps_list, solved_count,
    trivial_discarded)."""
    add, mul = make_ops(p, b)
    rng = random.Random(seed)
    step_counts = []
    solved_count = 0
    trivial_total = 0
    max_walk = 2 * DP_MOD * (math.isqrt(r) + 16)
    max_total = 200 * (math.isqrt(r) + 16)
    for _trial in range(trials):
        n_true = rng.randrange(2, r - 1)
        Qt = mul(n_true, G)
        jumps = []
        for _i in range(M_PARTITIONS):
            while True:
                ja = rng.randrange(1, r)
                jb = rng.randrange(1, r)
                J = add(mul(ja, G), mul(jb, Qt))
                if J is not None:
                    jumps.append((J, ja, jb))
                    break
        table = {}
        steps = 0
        solved = None
        while solved is None:
            if steps > max_total:
                break
            a0 = rng.randrange(1, r)
            b0 = rng.randrange(1, r)
            X = add(mul(a0, G), mul(b0, Qt))
            if X is None:
                continue
            a = a0
            bc = b0
            wsteps = 0
            seen = set()
            while True:
                idx = X[0] % M_PARTITIONS
                J, ja, jb = jumps[idx]
                X = add(X, J)
                a = (a + ja) % r
                bc = (bc + jb) % r
                steps += 1
                wsteps += 1
                if X is None:
                    break
                if X[0] % DP_MOD == 0:
                    key = X
                    if key in table:
                        Xo, ao, bo = table[key]
                        num = (a - ao) % r
                        den = (bo - bc) % r
                        if den != 0 and not (a == ao and bc == bo):
                            cand = num * pow(den, -1, r) % r
                            if cand == n_true and mul(cand, G) == Qt:
                                solved = cand
                                break
                        trivial_total += 1
                        table[key] = (X, a, bc)
                    else:
                        table[key] = (X, a, bc)
                    break
                if X in seen or wsteps > max_walk:
                    break
                seen.add(X)
        if solved is not None:
            solved_count += 1
            step_counts.append(steps)
        else:
            step_counts.append(steps)
    return step_counts, solved_count, trivial_total


def folded_rho_steps(p, b, r, G, beta, lam, trials, seed):
    """Automorphism-folded distinguished-point Pollard rho on G_6 orbits.
    Keeps canonical representatives (unique per orbit) as states, tracks
    actual pre-canonical coefficients (a_j,b_j) and extracts
        n = (a_j - u*a_i) / (u*b_i - b_j) mod r
    from orbit collisions using u in {+-1,+-lambda,+-lambda^2}; trivial
    self-collisions are discarded.  Verifies every recovered n by [n]G=Q.
    Returns (steps_list, solved_count, trivial_discarded)."""
    add, mul = make_ops(p, b)
    rng = random.Random(seed)
    b2 = beta * beta % p
    lam2 = lam * lam % r
    lam_pows = (1, lam, lam2)

    def canon(X):
        x, y = X
        xs = (x, beta * x % p, b2 * x % p)
        kx = min(xs)
        e = xs.index(kx)
        if y <= p - y:
            yc = y
            s = 1
        else:
            yc = p - y
            s = -1
        lp = lam_pows[e]
        u = lp if s == 1 else (r - lp) % r
        return (kx, yc), e, s, u

    step_counts = []
    solved_count = 0
    trivial_total = 0
    max_walk = 2 * DP_MOD * (math.isqrt(r) + 16)
    max_total = 200 * (math.isqrt(r) + 16)
    for _trial in range(trials):
        n_true = rng.randrange(2, r - 1)
        Qt = mul(n_true, G)
        jumps = []
        for _i in range(M_PARTITIONS):
            while True:
                ja = rng.randrange(1, r)
                jb = rng.randrange(1, r)
                J = add(mul(ja, G), mul(jb, Qt))
                if J is not None:
                    jumps.append((J, ja, jb))
                    break
        table = {}
        steps = 0
        solved = None
        while solved is None:
            if steps > max_total:
                break
            a0 = rng.randrange(1, r)
            b0 = rng.randrange(1, r)
            X = add(mul(a0, G), mul(b0, Qt))
            if X is None:
                continue
            C, _e, _s, u = canon(X)
            ca = u * a0 % r
            cb = u * b0 % r
            wsteps = 0
            seen = set()
            while True:
                idx = C[0] % M_PARTITIONS
                J, ja, jb = jumps[idx]
                raw = add(C, J)
                ra = (ca + ja) % r
                rb = (cb + jb) % r
                steps += 1
                wsteps += 1
                if raw is None:
                    break
                key = min(raw[0], beta * raw[0] % p, b2 * raw[0] % p)
                if key % DP_MOD == 0:
                    if key in table:
                        Xo, ao, bo = table[key]
                        xo, yo = Xo
                        xr, yr = raw
                        if xr == xo:
                            e_new = 0
                        elif xr == beta * xo % p:
                            e_new = 1
                        elif xr == b2 * xo % p:
                            e_new = 2
                        else:
                            e_new = None
                        if yr == yo:
                            sgn = 1
                        elif yr == p - yo:
                            sgn = -1
                        else:
                            sgn = 0
                        if e_new is not None and sgn != 0:
                            lp = lam_pows[e_new]
                            u_loc = lp if sgn == 1 else (r - lp) % r
                            num = (ra - u_loc * ao) % r
                            den = (u_loc * bo - rb) % r
                            trivial = (den == 0 or
                                       (u_loc == 1 and ra == ao and rb == bo))
                            if not trivial:
                                cand = num * pow(den, -1, r) % r
                                if cand == n_true and mul(cand, G) == Qt:
                                    solved = cand
                                    break
                            if solved is None:
                                trivial_total += 1
                                table[key] = (raw, ra, rb)
                        else:
                            trivial_total += 1
                            table[key] = (raw, ra, rb)
                    else:
                        table[key] = (raw, ra, rb)
                    break
                if wsteps > max_walk:
                    break
                C, _e, _s, u = canon(raw)
                ca = u * ra % r
                cb = u * rb % r
                if C in seen:
                    break
                seen.add(C)
        if solved is not None:
            solved_count += 1
            step_counts.append(steps)
        else:
            step_counts.append(steps)
    return step_counts, solved_count, trivial_total


def main():
    t0 = time.perf_counter()
    violations = 0

    out = {
        "task": "T-9067",
        "seed": SEED,
        "instances": len(CURVES),
        "trials_per_instance": TRIALS,
        "partitions": M_PARTITIONS,
        "dp_mod": DP_MOD,
        "orbit_samples_per_instance": ORBIT_SAMPLES,
        "heuristic_expected_ratio_sqrt6": round(HEURISTIC_SQRT6, 6),
        "ratio_is_heuristic_only": True,
        "experimental_only": True,
        "no_o_sqrt_r_claim": True,
        "all_family_hypotheses_ok": True,
        "all_phi_curve_preservation_ok": True,
        "all_phi_equals_lambda_ok": True,
        "all_orbit_census_ok": True,
        "all_folded_solves_ok": True,
        "all_plain_solves_ok": True,
        "all_instances_ok": True,
        "total_folded_solved": 0,
        "total_plain_solved": 0,
        "total_folded_trials": 0,
        "total_plain_trials": 0,
        "total_folded_trivial_discarded": 0,
        "total_plain_trivial_discarded": 0,
        "total_orbit_points_checked": 0,
        "ratio_definition": (
            "mean plain walk group-additions / mean folded walk "
            "group-additions; jump precomputation and start scalar "
            "multiplications excluded identically; empirical heuristic only"),
    }
    print(
        "| k | p | b | r | beta | lambda | plain ops | folded ops | "
        "ratio | folded solved | orbit ok | family ok |",
        file=sys.stderr)
    print(
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|",
        file=sys.stderr)

    per_instance_ratios = []
    sum_plain_means = 0.0
    sum_folded_means = 0.0
    for idx, (k, c, p, b, r, gx, gy) in enumerate(CURVES):
        G = (gx, gy)
        add, mul = make_ops(p, b)

        # ---------- (a) family hypotheses ----------
        prime_p_ok = is_prime_trial(p)
        prime_r_ok = is_prime_trial(r)
        form_ok = (p == (1 << k) - c)
        mod3_ok = (p % 3 == 1)
        disc_ok = ((27 * b * b) % p != 0)
        g_on = ((gy * gy - (pow(gx, 3, p) + b)) % p == 0)
        rG = mul(r, G)
        rm1G = mul(r - 1, G)
        order_r_ok = (rG is None and rm1G == (gx, (-gy) % p)
                      and G is not None)
        try:
            t_val, y_val = cornacchia_4p_d3(p)
            corn_ok = (t_val * t_val + 3 * y_val * y_val == 4 * p
                       and (t_val + 3 * y_val) % 2 == 0
                       and (t_val - 3 * y_val) % 2 == 0)
        except Exception:
            t_val, y_val = 0, 0
            corn_ok = False
        traces = [t_val, -t_val,
                  (t_val + 3 * y_val) // 2, -(t_val + 3 * y_val) // 2,
                  (t_val - 3 * y_val) // 2, -(t_val - 3 * y_val) // 2]
        trace_match_ok = ((p + 1 - r) in traces)
        tr = p + 1 - r
        hasse_ok = (tr * tr <= 4 * p)
        cofactor1_ok = (2 * r > p + 1 + 2 * math.isqrt(p) + 2)
        family_ok = (prime_p_ok and prime_r_ok and form_ok and mod3_ok
                     and disc_ok and g_on and order_r_ok and corn_ok
                     and trace_match_ok and hasse_ok and cofactor1_ok)

        beta, beta_base = find_primitive_cube_root(p)
        beta_ok = (pow(beta, 3, p) == 1 and beta != 1
                   and (beta * beta + beta + 1) % p == 0)
        l0, lam_base = find_primitive_cube_root(r)
        phi_G = (beta * gx % p, gy)
        lam_candidates = (l0, l0 * l0 % r)
        lam = None
        for cand_l in lam_candidates:
            if ((cand_l * cand_l + cand_l + 1) % r == 0
                    and cand_l != 1 and mul(cand_l, G) == phi_G):
                lam = cand_l
                break
        lam_ok = (lam is not None and pow(lam, 3, r) == 1 and lam != 1
                  and (lam * lam + lam + 1) % r == 0)
        phi_equals_lambda_ok = (lam is not None and mul(lam, G) == phi_G)

        # phi preserves curve on G and sampled points (plus beta^3=1).
        phi_pres_ok = beta_ok
        if beta_ok:
            gp = (beta * gx % p, gy)
            if (gp[1] * gp[1] - (pow(gp[0], 3, p) + b)) % p != 0:
                phi_pres_ok = False

        # ---------- (b) orbit census ----------
        rng_orb = random.Random(SEED * 1000 + k * 37 + 11)
        scalars = [1, 2, 3]
        seen_scalars = set(scalars)
        while len(scalars) < ORBIT_SAMPLES:
            cs = rng_orb.randrange(1, r)
            if cs not in seen_scalars:
                seen_scalars.add(cs)
                scalars.append(cs)
        lam2 = lam * lam % r if lam is not None else 0
        units = [1, r - 1, lam if lam is not None else 1,
                 (-lam) % r if lam is not None else r - 1,
                 lam2, (-lam2) % r]
        # Verify O is fixed and no nonidentity unit fixes a nonzero point
        # (as u-1 != 0 mod prime r and r > 3).
        units_distinct_ok = len({u % r for u in units}) == 6
        nontrivial_no_fixed_ok = all((u - 1) % r != 0 for u in units[1:])
        orbit_size6_count = 0
        orbit_sets = set()
        orbit_ok = (units_distinct_ok and nontrivial_no_fixed_ok
                    and (r - 1) % 6 == 0)
        for cs in scalars:
            A = mul(cs, G)
            if A is None:
                orbit_ok = False
                continue
            # Direct phi/negation orbit of size 6.
            phiA = (beta * A[0] % p, A[1])
            phi2A = (beta * beta * A[0] % p, A[1])
            negA = (A[0], (-A[1]) % p)
            negphiA = (phiA[0], (-phiA[1]) % p)
            negphi2A = (phi2A[0], (-phi2A[1]) % p)
            direct = {A, negA, phiA, negphiA, phi2A, negphi2A}
            # Scalar-unit orbit u*c*G; must coincide exactly.
            scalar_orb = set()
            for u in units:
                Pu = mul((u * cs) % r, G)
                if Pu is not None:
                    scalar_orb.add(Pu)
            if len(direct) != 6 or direct != scalar_orb:
                orbit_ok = False
            else:
                orbit_size6_count += 1
            orbit_sets.add(frozenset(direct))
            # Verify phi preserves curve and phi(A)=[lambda]A on sample.
            if ((phiA[1] * phiA[1]
                 - (pow(phiA[0], 3, p) + b)) % p != 0):
                phi_pres_ok = False
            if phi_equals_lambda_ok and mul(lam, A) != phiA:
                phi_equals_lambda_ok = False
            out["total_orbit_points_checked"] += 1
        # O unique fixed point: O is fixed under all units (None mapped to
        # None by phi/negation), and every nonzero sampled orbit has size 6.
        o_fixed_ok = True
        unique_fixed_ok = (o_fixed_ok and nontrivial_no_fixed_ok
                           and orbit_size6_count == len(scalars))
        orbit_all_ok = orbit_ok and unique_fixed_ok

        if not family_ok:
            out["all_family_hypotheses_ok"] = False
            violations += 1
        if not phi_pres_ok:
            out["all_phi_curve_preservation_ok"] = False
            violations += 1
        if not phi_equals_lambda_ok:
            out["all_phi_equals_lambda_ok"] = False
            violations += 1
        if not orbit_all_ok:
            out["all_orbit_census_ok"] = False
            violations += 1

        # ---------- (c)+(d) plain vs folded rho ----------
        seed_inst = SEED * 100 + k
        plain_steps, plain_solved, plain_triv = plain_rho_steps(
            p, b, r, G, TRIALS, seed_inst)
        folded_steps, folded_solved, folded_triv = folded_rho_steps(
            p, b, r, G, beta, lam, TRIALS, seed_inst)

        plain_mean = (sum(plain_steps) / len(plain_steps)
                      if plain_steps else 0.0)
        folded_mean = (sum(folded_steps) / len(folded_steps)
                       if folded_steps else 0.0)
        ratio = (plain_mean / folded_mean) if folded_mean > 0 else 0.0

        folded_ok = (folded_solved == TRIALS)
        plain_ok = (plain_solved == TRIALS)
        if not folded_ok:
            out["all_folded_solves_ok"] = False
            violations += 1
        if not plain_ok:
            out["all_plain_solves_ok"] = False
            violations += 1
        instance_ok = (family_ok and phi_pres_ok and phi_equals_lambda_ok
                       and orbit_all_ok and folded_ok and plain_ok)
        if not instance_ok:
            out["all_instances_ok"] = False

        out["total_folded_solved"] += folded_solved
        out["total_plain_solved"] += plain_solved
        out["total_folded_trials"] += TRIALS
        out["total_plain_trials"] += TRIALS
        out["total_folded_trivial_discarded"] += folded_triv
        out["total_plain_trivial_discarded"] += plain_triv
        per_instance_ratios.append(ratio)
        sum_plain_means += plain_mean
        sum_folded_means += folded_mean

        out.update({
            f"k{idx}": k,
            f"c{idx}": c,
            f"p{idx}": p,
            f"b{idx}": b,
            f"r{idx}": r,
            f"gx{idx}": gx,
            f"gy{idx}": gy,
            f"beta{idx}": beta,
            f"beta_base{idx}": beta_base,
            f"lambda{idx}": lam if lam is not None else 0,
            f"lambda_base{idx}": lam_base,
            f"family_ok{idx}": family_ok,
            f"phi_curve_ok{idx}": phi_pres_ok,
            f"phi_lambda_ok{idx}": phi_equals_lambda_ok,
            f"orbit_samples{idx}": len(scalars),
            f"orbit_size6{idx}": orbit_size6_count,
            f"orbit_distinct_sampled{idx}": len(orbit_sets),
            f"orbit_ok{idx}": orbit_all_ok,
            f"plain_trials{idx}": TRIALS,
            f"plain_solved{idx}": plain_solved,
            f"plain_mean_walk_ops{idx}": round(plain_mean, 4),
            f"plain_trivial_discarded{idx}": plain_triv,
            f"folded_trials{idx}": TRIALS,
            f"folded_solved{idx}": folded_solved,
            f"folded_mean_walk_ops{idx}": round(folded_mean, 4),
            f"folded_trivial_discarded{idx}": folded_triv,
            f"ratio{idx}": round(ratio, 4),
            f"ok{idx}": instance_ok,
        })
        print(
            f"| {k} | {p} | {b} | {r} | {beta} | {lam} | "
            f"{plain_mean:.2f} | {folded_mean:.2f} | {ratio:.3f} | "
            f"{folded_solved}/{TRIALS} | {orbit_all_ok} | {family_ok} |",
            file=sys.stderr)

    mean_ratios = (sum(per_instance_ratios) / len(per_instance_ratios)
                   if per_instance_ratios else 0.0)
    overall_ratio_of_sums = (sum_plain_means / sum_folded_means
                             if sum_folded_means > 0 else 0.0)
    out.update({
        "mean_of_per_instance_ratios": round(mean_ratios, 6),
        "overall_ratio_of_sum_means": round(overall_ratio_of_sums, 6),
    })
    all_ok = (violations == 0
              and out["all_family_hypotheses_ok"]
              and out["all_phi_curve_preservation_ok"]
              and out["all_phi_equals_lambda_ok"]
              and out["all_orbit_census_ok"]
              and out["all_folded_solves_ok"]
              and out["all_plain_solves_ok"]
              and out["all_instances_ok"]
              and out["total_folded_solved"] == len(CURVES) * TRIALS
              and out["total_plain_solved"] == len(CURVES) * TRIALS
              and out["total_orbit_points_checked"]
              == len(CURVES) * ORBIT_SAMPLES
              and out["no_o_sqrt_r_claim"]
              and out["ratio_is_heuristic_only"])
    out.update({
        "ok": all_ok,
        "computation_ok": violations == 0 and out["all_instances_ok"],
        "violations": violations,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9067 in {elapsed:.3f}s; instances={len(CURVES)}, "
        f"trials/instance={TRIALS}, folded_solved={out['total_folded_solved']}/"
        f"{out['total_folded_trials']}, plain_solved="
        f"{out['total_plain_solved']}/{out['total_plain_trials']}, "
        f"mean_of_ratios={mean_ratios:.4f}, overall_ratio="
        f"{overall_ratio_of_sums:.4f} (heuristic sqrt(6)="
        f"{HEURISTIC_SQRT6:.4f}), "
        f"trivial_discarded folded/plain="
        f"{out['total_folded_trivial_discarded']}/"
        f"{out['total_plain_trivial_discarded']}, "
        f"ok={all_ok}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
