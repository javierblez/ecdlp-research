#!/usr/bin/env python3
"""T-7749: pointwise cube-root coordinates, non-homomorphism witnesses, and
G6-folded-reduced rho calibration on five certified j=0 curves.

Pure-stdlib, deterministic, flat timing-free ECDLP_RESULT_JSON.
"""
import json
import math


class RNG:
    def __init__(self, seed):
        self.s = seed & ((1 << 64) - 1)

    def next(self):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return self.s

    def randrange(self, a, b=None):
        if b is None:
            return self.next() % a
        return a + self.next() % (b - a)


def is_prime_mr(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def mod_sqrt(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        t = (t * b * b) % p
        c = (b * b) % p
        m = i
    return r


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p):
    """Affine addition on y^2 = x^3 + b (a = 0)."""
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


def ec_mul(k, P, p):
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p)
    R = None
    base = P
    while k > 0:
        if k & 1:
            R = ec_add(R, base, p)
        k >>= 1
        if k:
            base = ec_add(base, base, p)
    return R


def fp2_mul(z, w, b, p):
    u1, v1 = z
    u2, v2 = w
    return ((u1 * u2 + b * v1 * v2) % p, (u1 * v2 + u2 * v1) % p)


def fp2_pow(z, e, b, p):
    R = (1 % p, 0)
    base = z
    while e > 0:
        if e & 1:
            R = fp2_mul(R, base, b, p)
        e >>= 1
        if e:
            base = fp2_mul(base, base, b, p)
    return R


def fp2_conj(z, p):
    return (z[0], (-z[1]) % p)


def fp2_scale_fp(z, c, p):
    return ((z[0] * c) % p, (z[1] * c) % p)


def cube_root_y_plus_s(x, y, curve):
    p, b = curve["p"], curve["b"]
    m = (p * p - 1) // 3
    e = pow(3, -1, m)
    w = fp2_pow((y % p, 1), e, b, p)
    return w


def class_eq_mod_mu3(w1, w2, zeta, p):
    for j in range(3):
        zj = pow(zeta, j, p)
        if fp2_scale_fp(w2, zj, p) == w1:
            return True
    return False


def find_point(curve, start_x):
    p, b = curve["p"], curve["b"]
    x = start_x
    while True:
        x %= p
        if x == 0:
            x = 1
            continue
        rhs = (pow(x, 3, p) + b) % p
        y = mod_sqrt(rhs, p)
        if y is not None:
            return (x, y % p)
        x += 1


def state_key(X, mode, p):
    if X is None:
        return None
    x, y = X
    u = pow(x, 3, p)
    if mode == "x3":
        return u
    return (u, y)


def key_index(key, J):
    if isinstance(key, tuple):
        u, y = key
        h = ((u * 1000003) ^ (y * 1000033) ^ (y >> 11) ^ (u >> 7)) & ((1 << 64) - 1)
    else:
        h = ((key * 1000003) ^ (key >> 11)) & ((1 << 64) - 1)
    return h % J


def build_jumps(curve, P, Q):
    p, r = curve["p"], curve["r"]
    J = 64
    jumps = []
    for j in range(J):
        c = (j * 1234567 + 891011) % r
        d = (j * 7654321 + 123457) % r
        if c == 0 and d == 0:
            c = 1
        cp = ec_mul(c, P, p)
        dp = ec_mul(d, Q, p)
        Jpt = ec_add(cp, dp, p)
        jumps.append((Jpt, c, d))
    return jumps


def rho_solve(curve, P, Q, mode, lam, seed, jumps):
    p, r = curve["p"], curve["r"]
    if mode == "x3":
        lam2 = lam * lam % r
        factors = [1, r - 1, lam, (-lam) % r, lam2, (-lam2) % r]
    else:
        lam2 = lam * lam % r
        factors = [1, lam, lam2]
    J = len(jumps)
    max_steps = 8 * math.isqrt(r) + 2000
    total_steps = 0
    total_collisions = 0
    restarts = 0
    for restart in range(4):
        rng = RNG(seed ^ (0x9E3779B97F4A7C15 * (restart + 1) & ((1 << 64) - 1)))
        a = rng.randrange(r)
        b = rng.randrange(r)
        if a == 0 and b == 0:
            b = 1
        X = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p)
        seen = {}
        steps = 0
        while steps < max_steps:
            if X is None:
                break
            key = state_key(X, mode, p)
            if key in seen:
                total_collisions += 1
                a2, b2 = seen[key]
                for fac in factors:
                    coeff = (b - fac * b2) % r
                    if coeff == 0:
                        continue
                    rhs = (fac * a2 - a) % r
                    n = (rhs * pow(coeff, -1, r)) % r
                    if ec_mul(n, P, p) == Q:
                        return n, total_steps + steps + 1, total_collisions, restarts
                # degenerate collision: restart a fresh walk
                break
            seen[key] = (a, b)
            idx = key_index(key, J)
            Jpt, c, d = jumps[idx]
            X = ec_add(X, Jpt, p)
            a = (a + c) % r
            b = (b + d) % r
            steps += 1
        total_steps += steps
        restarts += 1
    return None, total_steps, total_collisions, restarts


def main():
    # Five certified prime-order j=0 pseudo-Mersenne curves, k=16,20,24,28,32.
    curves = [
        {
            "k": 16,
            "p": 65419,          # 2^16 - 117
            "c": 117,
            "b": 3,
            "r": 64921,
            "t": 499,
            "G": (1, 65417),
            "rep": (76, 141),
        },
        {
            "k": 20,
            "p": 1048423,        # 2^20 - 153
            "c": 153,
            "b": 6,
            "r": 1046701,
            "t": 1723,
            "G": (1, 997607),
            "rep": (910, 271),
        },
        {
            "k": 24,
            "p": 16777213,       # 2^24 - 3
            "c": 3,
            "b": 7,
            "r": 16770451,
            "t": 6763,
            "G": (6, 8949508),
            "rep": (311, 2358),
        },
        {
            "k": 28,
            "p": 268435147,      # 2^28 - 309
            "c": 309,
            "b": 3,
            "r": 268402669,
            "t": 32479,
            "G": (1, 268435145),
            "rep": (10000, 7493),
        },
        {
            "k": 32,
            "p": 4294966981,     # 2^32 - 315
            "c": 315,
            "b": 13,
            "r": 4294939651,
            "t": 27331,
            "G": (2, 213086585),
            "rep": (62341, 11670),
        },
    ]
    violations = 0
    cube_root_checks = 0
    norm_checks = 0
    six_root_checks = 0
    class_checks = 0
    nonhom_witnesses = 0
    total_targets = 0
    solved = {"x3": 0, "sextic": 0}
    steps = {"x3": 0, "sextic": 0}
    collisions = {"x3": 0, "sextic": 0}
    restarts = {"x3": 0, "sextic": 0}
    per_curve = {}
    all_curves_ok = True
    sample_points_per_curve = 16
    targets_per_curve = 30

    for cv in curves:
        p, b, r, t, G = cv["p"], cv["b"], cv["r"], cv["t"], cv["G"]
        k = cv["k"]
        p_prime = is_prime_mr(p)
        r_prime = is_prime_mr(r)
        pseudo = (1 << k) - cv["c"] == p
        p_mod3 = p % 3 == 1
        v3_one = (p - 1) % 9 != 0
        b_nonsq = pow(b, (p - 1) // 2, p) == p - 1
        b_noncube = pow(b, (p - 1) // 3, p) != 1
        G_on = (G[1] * G[1] - (pow(G[0], 3, p) + b)) % p == 0
        rG = ec_mul(r, G, p) is None
        hasse = t * t <= 4 * p
        trace_norm = (4 * p - t * t) % 3 == 0
        if trace_norm:
            vv = (4 * p - t * t) // 3
            vs = math.isqrt(vv)
            trace_norm = vs * vs == vv
        exact_order = 2 * r > p + 1 + 2 * math.isqrt(p) + 2
        # Cornacchia representation p = a^2 + 3*d^2
        rep_ok = cv["rep"][0] ** 2 + 3 * cv["rep"][1] ** 2 == p
        curve_ok = (
            p_prime and r_prime and pseudo and p_mod3 and v3_one and b_nonsq
            and b_noncube and G_on and rG and hasse and trace_norm
            and exact_order and rep_ok
        )
        all_curves_ok &= curve_ok
        if not curve_ok:
            violations += 1
        # primitive cube root zeta mod p
        zeta = None
        g = 2
        while g < 100:
            zc = pow(g, (p - 1) // 3, p)
            if zc != 1:
                zeta = zc
                break
            g += 1
        if zeta is None or pow(zeta, 3, p) != 1 or zeta == 1:
            violations += 1
        # eigenvalue lambda mod r with phi(G) = [lambda]G, phi(x,y)=(zeta*x,y)
        sq = mod_sqrt(pow(-3, 1, r), r) if False else mod_sqrt((-3) % r, r)
        lam = None
        if sq is not None:
            inv2 = pow(2, -1, r)
            l1 = ((-1 + sq) * inv2) % r
            l2 = ((-1 - sq) * inv2) % r
            phiG = ((zeta * G[0]) % p, G[1])
            if ec_mul(l1, G, p) == phiG:
                lam = l1
            elif ec_mul(l2, G, p) == phiG:
                lam = l2
        if lam is None or (lam * lam + lam + 1) % r != 0:
            violations += 1
        curve_ok = curve_ok and zeta is not None and lam is not None
        print(
            f"CURVE k={k} p={p} c={cv['c']} b={b} r={r} t={t} G={G} "
            f"p_prime={p_prime} r_prime={r_prime} pseudo={pseudo} p_mod3={p_mod3} "
            f"v3_one={v3_one} b_nonsq={b_nonsq} b_noncube={b_noncube} G_on={G_on} "
            f"[r]G=O={rG} hasse={hasse} trace_norm={trace_norm} "
            f"exact_order={exact_order} rep_ok={rep_ok} zeta={zeta} lam={lam}"
        )

        # --- Cube-root coordinate checks on deterministically sampled points.
        sample_pts = []
        sample_ws = []
        start_x = 2 + k
        for i in range(sample_points_per_curve):
            P = find_point(cv, start_x + i * 17)
            x, y = P
            w = cube_root_y_plus_s(x, y, cv)
            w3 = fp2_pow(w, 3, b, p)
            cube_root_checks += 1
            if w3 != (y % p, 1):
                violations += 1
            nw = (w[0] * w[0] - b * w[1] * w[1]) % p
            norm_checks += 1
            if pow(nw, 3, p) != pow(x, 3, p):
                violations += 1
            # Six roots zeta^j w and zeta^j conj(w)
            wc = fp2_conj(w, p)
            roots = []
            for base_w in (w, wc):
                for j in range(3):
                    zj = pow(zeta, j, p)
                    root = fp2_scale_fp(base_w, zj, p)
                    roots.append(root)
                    # T^6 - 2 y T^3 + x^3
                    r3 = fp2_pow(root, 3, b, p)
                    r6 = fp2_mul(r3, r3, b, p)
                    t1 = fp2_scale_fp(r3, (-2 * y) % p, p)
                    val = ((r6[0] + t1[0] + pow(x, 3, p)) % p,
                           (r6[1] + t1[1]) % p)
                    six_root_checks += 1
                    if val != (0, 0):
                        violations += 1
            if len(set(roots)) != 6:
                violations += 1
            # well-defined class mod mu3 among cube roots of y+s
            for j in range(3):
                zj = pow(zeta, j, p)
                class_checks += 1
                if not class_eq_mod_mu3(w, fp2_scale_fp(w, zj, p), zeta, p):
                    violations += 1
            sample_pts.append(P)
            sample_ws.append(w)
        # --- Non-homomorphism witnesses: find explicit pairs on this curve
        curve_witness = None
        for i in range(len(sample_pts)):
            if curve_witness is not None:
                break
            for j in range(i + 1, len(sample_pts)):
                P, Qp = sample_pts[i], sample_pts[j]
                S = ec_add(P, Qp, p)
                if S is None:
                    continue
                xr, yr = S
                wS = cube_root_y_plus_s(xr, yr, cv)
                prod = fp2_mul(sample_ws[i], sample_ws[j], b, p)
                if not class_eq_mod_mu3(wS, prod, zeta, p):
                    curve_witness = (P, Qp, S)
                    break
        if curve_witness is None:
            violations += 1
        else:
            nonhom_witnesses += 1
            P, Qp, S = curve_witness
            print(
                f"WITNESS k={k} P={P} Q={Qp} PplusQ={S} "
                f"class_non_homomorphic=True"
            )

        # --- 30 deterministic blind targets: compare x^3-certificate G6-folded
        # baseline and sextic-coefficient state rho.
        c_solved = {"x3": 0, "sextic": 0}
        c_steps = {"x3": 0, "sextic": 0}
        c_coll = {"x3": 0, "sextic": 0}
        c_rest = {"x3": 0, "sextic": 0}
        base_seed = 0x77490000 + k * 1000
        for trial in range(targets_per_curve):
            tseed = base_seed + trial
            rng = RNG(tseed ^ 0xA5A55A5A12345678)
            secret = 1 + rng.randrange(r - 1)
            Q = ec_mul(secret, G, p)
            jumps = build_jumps(cv, G, Q)
            row = {}
            for mode in ("x3", "sextic"):
                n_rec, st, coll, rest = rho_solve(
                    cv, G, Q, mode, lam, tseed ^ 0x13579BDF2468ACE, jumps
                )
                total_targets += 1
                c_steps[mode] += st
                c_coll[mode] += coll
                c_rest[mode] += rest
                ok = (
                    n_rec is not None
                    and n_rec == secret
                    and ec_mul(n_rec, G, p) == Q
                )
                if ok:
                    solved[mode] += 1
                    c_solved[mode] += 1
                else:
                    violations += 1
                row[mode] = (ok, st, coll, rest)
            print(
                f"TARGET k={k} trial={trial} seed={tseed} "
                f"x3_ok={row['x3'][0]} x3_steps={row['x3'][1]} "
                f"sextic_ok={row['sextic'][0]} sextic_steps={row['sextic'][1]} "
                f"x3_coll={row['x3'][2]} sextic_coll={row['sextic'][2]}"
            )
        steps["x3"] += c_steps["x3"]
        steps["sextic"] += c_steps["sextic"]
        collisions["x3"] += c_coll["x3"]
        collisions["sextic"] += c_coll["sextic"]
        restarts["x3"] += c_rest["x3"]
        restarts["sextic"] += c_rest["sextic"]
        per_curve[f"k{k}_x3_steps"] = c_steps["x3"]
        per_curve[f"k{k}_sextic_steps"] = c_steps["sextic"]
        per_curve[f"k{k}_x3_mean_steps"] = round(c_steps["x3"] / targets_per_curve, 4)
        per_curve[f"k{k}_sextic_mean_steps"] = round(
            c_steps["sextic"] / targets_per_curve, 4
        )
        per_curve[f"k{k}_step_ratio_sextic_over_x3"] = round(
            c_steps["sextic"] / c_steps["x3"], 6
        )
        per_curve[f"k{k}_x3_collisions"] = c_coll["x3"]
        per_curve[f"k{k}_sextic_collisions"] = c_coll["sextic"]
        per_curve[f"k{k}_collision_ratio_sextic_over_x3"] = round(
            c_coll["sextic"] / c_coll["x3"], 6
        )
        per_curve[f"k{k}_x3_restarts"] = c_rest["x3"]
        per_curve[f"k{k}_sextic_restarts"] = c_rest["sextic"]
        per_curve[f"k{k}_solved_x3"] = c_solved["x3"]
        per_curve[f"k{k}_solved_sextic"] = c_solved["sextic"]
        per_curve[f"k{k}_p"] = p
        per_curve[f"k{k}_b"] = b
        per_curve[f"k{k}_r"] = r

    mean_x3 = steps["x3"] / total_targets if total_targets else 0.0
    mean_sec = steps["sextic"] / total_targets if total_targets else 0.0
    out = {
        "ok": violations == 0
        and all_curves_ok
        and solved["x3"] == 150
        and solved["sextic"] == 150
        and total_targets == 300,
        "violations": violations,
        "curves_checked": len(curves),
        "cube_root_checks": cube_root_checks,
        "norm_checks": norm_checks,
        "six_root_checks": six_root_checks,
        "class_well_defined_checks": class_checks,
        "nonhomomorphism_witnesses": nonhom_witnesses,
        "targets_per_curve": targets_per_curve,
        "total_rho_solves": total_targets,
        "solved_x3": solved["x3"],
        "solved_sextic": solved["sextic"],
        "total_steps_x3": steps["x3"],
        "total_steps_sextic": steps["sextic"],
        "mean_steps_x3": round(mean_x3, 4),
        "mean_steps_sextic": round(mean_sec, 4),
        "step_ratio_sextic_over_x3": round(steps["sextic"] / steps["x3"], 6),
        "total_collisions_x3": collisions["x3"],
        "total_collisions_sextic": collisions["sextic"],
        "collision_ratio_sextic_over_x3": round(
            collisions["sextic"] / collisions["x3"], 6
        ),
        "total_restarts_x3": restarts["x3"],
        "total_restarts_sextic": restarts["sextic"],
        "all_solves_verified": solved["x3"] == 150 and solved["sextic"] == 150,
        "finite_measurements_experimental": True,
        "no_o_sqrt_r_ecdlp_claim": True,
        "named_curve_parameters_used": False,
    }
    out.update(per_curve)
    print(
        "LABEL: finite 20/24/28/32-bit-style j=0 calibration; ratios are "
        "constant-factor/statistical measurements only; no o(sqrt(r)) claim."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
