#!/usr/bin/env python3
r"""
T-9745 (D-01): Exact step, modular-inversion, and field-multiplication cost
comparison of (A) anti-backtrack x-only min-branch walks vs (B) canonical-
negation full-point Teske walks on 4 freshly certified general prime-order
elliptic curves (a != 0, b != 0, j not in {0, 1728}, r in [2^20, 2^22])
across J in {32, 128, 512, 2048} with N=100 paired solves per (curve, J).

Pure Python stdlib, deterministic seeding (SEED=9745), Montgomery-batched
execution preserving exact logical affine I/M/S counts, 100% unreduced
[k]P = Q verification (NO k %= r), paired bootstrap 95% CIs on A/B ratios,
and flat timing-free ECDLP_RESULT_JSON. (Constant-factor/memory tradeoff only;
no o(sqrt(r)) general ECDLP claim.)
"""

import json
import math
import random
import sys
import time

SEED = 9745
N_TRIALS = 100
J_VALUES = (32, 128, 512, 2048)
N_BOOT = 2000

# Four freshly certified general prime-order curves:
# a != 0, b != 0, j not in {0, 1728}, prime p, prime r in [2^20, 2^22].
CURVES = (
    ("E1", 1050011, 3, 56, 1049429, (1, 253588)),
    ("E2", 1350023, 5, 30, 1349533, (1, 6)),
    ("E3", 1750103, 7, 40, 1749961, (1, 818494)),
    ("E4", 2200031, 11, 45, 2199739, (1, 989389)),
)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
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
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Strictly unreduced binary double-and-add (NO k %= r)."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def certify_curve(cname: str, p: int, a: int, b: int, r: int, P):
    """Certify general prime-order curve via Miller-Rabin + Hasse-Lagrange + unreduced [r]P=O."""
    disc = (4 * a ** 3 + 27 * b * b) % p
    if disc == 0 or a % p == 0 or b % p == 0:
        raise RuntimeError(f"{cname} singular or a=0/b=0")
    j_inv = (1728 * 4 * (a ** 3) * pow(disc, -1, p)) % p
    if j_inv == 0 or j_inv == (1728 % p):
        raise RuntimeError(f"{cname} has special j={j_inv}")
    if not (is_prime(p) and is_prime(r) and (1 << 20) <= r <= (1 << 22) and r != p):
        raise RuntimeError(f"{cname} primality/range check failed")
    # Hasse interval check: |r - (p+1)| <= 2*sqrt(p) and 2*r > p + 1 + 2*sqrt(p)
    bound = math.isqrt(4 * p)
    if abs(r - (p + 1)) > bound or 2 * r <= p + 1 + bound:
        raise RuntimeError(f"{cname} Hasse uniqueness check failed")
    px, py = P
    if (py * py - (px * px * px + a * px + b)) % p != 0 or not (0 < py <= (p - 1) // 2):
        raise RuntimeError(f"{cname} generator P invalid")
    if ec_mul_unreduced(r, P, a, p) is not None:
        raise RuntimeError(f"{cname} [r]P != O")
    if ec_mul_unreduced(r - 1, P, a, p) != (px, (-py) % p):
        raise RuntimeError(f"{cname} [r-1]P != -P")
    return j_inv


def batch_inv(vals, p: int):
    """Montgomery batch inversion for non-zero vals mod p."""
    n = len(vals)
    prods = [0] * n
    acc = 1
    for i in range(n):
        acc = (acc * vals[i]) % p
        prods[i] = acc
    inv_acc = pow(acc, -1, p)
    out = [0] * n
    for i in range(n - 1, 0, -1):
        out[i] = (inv_acc * prods[i - 1]) % p
        inv_acc = (inv_acc * vals[i]) % p
    out[0] = inv_acc
    return out


def build_jump_tables(p: int, a: int, r: int, P, Qs, J: int, rng: random.Random):
    """
    Build deterministic per-target jump tables of size J using a 16-point
    random basis and Montgomery-batched pairwise additions (zero consecutive-
    index correlation). Both Walk A and Walk B share identical jump tables.
    """
    n = len(Qs)
    half_p = (p - 1) // 2
    n_basis = 16
    Rx = [[0] * J for _ in range(n)]
    Ry = [[0] * J for _ in range(n)]
    Ru = [[0] * J for _ in range(n)]
    Rv = [[0] * J for _ in range(n)]

    # Base 16 independent random linear combinations [u]P + [v]Q_t
    for t in range(n):
        Qt = Qs[t]
        for i in range(n_basis):
            while True:
                u = rng.randrange(1, r)
                v = rng.randrange(1, r)
                pt = ec_add(ec_mul_unreduced(u, P, a, p), ec_mul_unreduced(v, Qt, a, p), a, p)
                if pt is not None:
                    x, y = pt
                    if y > half_p:
                        y = p - y
                        u = (-u) % r
                        v = (-v) % r
                    Rx[t][i] = x
                    Ry[t][i] = y
                    Ru[t][i] = u
                    Rv[t][i] = v
                    break

    # Remaining J - 16 jumps via random prior pairs, batched across all n targets
    # Pair schedule is deterministic per i, independent across targets.
    for i in range(n_basis, J):
        p1s = [rng.randrange(0, i) for _ in range(n)]
        p2s = [rng.randrange(0, i) for _ in range(n)]
        dxs = [0] * n
        special = []
        for t in range(n):
            i1, i2 = p1s[t], p2s[t]
            dx = (Rx[t][i2] - Rx[t][i1]) % p
            if dx == 0:
                dxs[t] = 1
                special.append(t)
            else:
                dxs[t] = dx
        invs = batch_inv(dxs, p)
        spec_set = set(special)
        for t in range(n):
            i1, i2 = p1s[t], p2s[t]
            x1, y1, u1, v1 = Rx[t][i1], Ry[t][i1], Ru[t][i1], Rv[t][i1]
            x2, y2, u2, v2 = Rx[t][i2], Ry[t][i2], Ru[t][i2], Rv[t][i2]
            if t in spec_set:
                # Doubling (canonical points with same x are equal)
                lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
                x3 = (lam * lam - 2 * x1) % p
                y3 = (lam * (x1 - x3) - y1) % p
                u3 = (2 * u1) % r
                v3 = (2 * v1) % r
            else:
                lam = ((y2 - y1) * invs[t]) % p
                x3 = (lam * lam - x1 - x2) % p
                y3 = (lam * (x1 - x3) - y1) % p
                u3 = (u1 + u2) % r
                v3 = (v1 + v2) % r
            if y3 > half_p:
                y3 = p - y3
                u3 = (-u3) % r
                v3 = (-v3) % r
            Rx[t][i] = x3
            Ry[t][i] = y3
            Ru[t][i] = u3
            Rv[t][i] = v3

    return Rx, Ry, Ru, Rv


def canon_double(x: int, y: int, u: int, v: int, a: int, p: int, r: int, half_p: int):
    """Exact affine doubling (1I + 2M + 2S) with canonical negation."""
    lam = ((3 * x * x + a) * pow((2 * y) % p, -1, p)) % p
    x2 = (lam * lam - 2 * x) % p
    y2 = (lam * (x - x2) - y) % p
    u2 = (2 * u) % r
    v2 = (2 * v) % r
    if y2 > half_p:
        y2 = p - y2
        u2 = (-u2) % r
        v2 = (-v2) % r
    return x2, y2, u2, v2


def run_walk_A(p: int, a: int, r: int, J: int, starts, Rx, Ry, Ru, Rv):
    """
    Walk (A): Anti-backtrack x-only min-branch walk.
    Regular step: 1 shared inversion (x_J - x_S)^-1, 3M (lam+, lam-, y_new), 2S (lam+^2, lam-^2).
    Anti-backtrack escape: if min(x+, x-) == x_prev, switch to max(x+, x-) with ZERO extra I/M/S.
    """
    n = len(starts)
    mask = J - 1
    half_p = (p - 1) // 2

    xs = [s[0] for s in starts]
    ys = [s[1] for s in starts]
    aa = [s[2] for s in starts]
    bb = [s[3] for s in starts]
    x_prev = [-1] * n
    seen = [{starts[t][0]: (starts[t][2], starts[t][3])} for t in range(n)]

    steps = [0] * n
    invs_cnt = [0] * n
    muls_cnt = [0] * n
    sqs_cnt = [0] * n
    escapes = [0] * n
    fruitless = [0] * n
    recovered = [None] * n

    active = list(range(n))
    while active:
        k_act = len(active)
        dxs = [0] * k_act
        j_idxs = [0] * k_act
        same_x = [False] * k_act
        for pos in range(k_act):
            t = active[pos]
            ji = xs[t] & mask
            j_idxs[pos] = ji
            dx = (Rx[t][ji] - xs[t]) % p
            if dx == 0:
                dxs[pos] = 1
                same_x[pos] = True
            else:
                dxs[pos] = dx

        inv_d = batch_inv(dxs, p)
        next_active = []

        for pos in range(k_act):
            t = active[pos]
            x1 = xs[t]
            y1 = ys[t]
            a1 = aa[t]
            b1 = bb[t]
            if same_x[pos]:
                # x_S == x_J: S = +-J, step to canon(2*S): 1I + 2M + 2S
                x_new, y_new, a_new, b_new = canon_double(x1, y1, a1, b1, a, p, r, half_p)
                steps[t] += 1
                invs_cnt[t] += 1
                muls_cnt[t] += 2
                sqs_cnt[t] += 2
            else:
                ji = j_idxs[pos]
                jx = Rx[t][ji]
                jy = Ry[t][ji]
                d = inv_d[pos]
                lam_p = ((jy - y1) * d) % p
                lam_m = ((-jy - y1) * d) % p
                x_p = (lam_p * lam_p - x1 - jx) % p
                x_m = (lam_m * lam_m - x1 - jx) % p

                pick_plus = x_p < x_m
                x_new = x_p if pick_plus else x_m
                if x_new == x_prev[t]:
                    escapes[t] += 1
                    pick_plus = not pick_plus
                    x_new = x_p if pick_plus else x_m

                if pick_plus:
                    y_new = (lam_p * (x1 - x_new) - y1) % p
                    a_new = (a1 + Ru[t][ji]) % r
                    b_new = (b1 + Rv[t][ji]) % r
                else:
                    y_new = (lam_m * (x1 - x_new) - y1) % p
                    a_new = (a1 - Ru[t][ji]) % r
                    b_new = (b1 - Rv[t][ji]) % r

                if y_new > half_p:
                    y_new = p - y_new
                    a_new = (-a_new) % r
                    b_new = (-b_new) % r

                steps[t] += 1
                invs_cnt[t] += 1
                muls_cnt[t] += 3
                sqs_cnt[t] += 2

            st_seen = seen[t]
            old = st_seen.get(x_new)
            if old is not None:
                a_old, b_old = old
                db = (b_new - b_old) % r
                if db != 0:
                    recovered[t] = ((a_old - a_new) * pow(db, -1, r)) % r
                    continue
                # Rare fruitless cycle (e.g. 4-cycle returning to exact same (a, b)): doubling escape
                fruitless[t] += 1
                x_esc, y_esc, a_esc, b_esc = canon_double(x_new, y_new, a_new, b_new, a, p, r, half_p)
                invs_cnt[t] += 1
                muls_cnt[t] += 2
                sqs_cnt[t] += 2
                x_prev[t] = -1
                xs[t], ys[t], aa[t], bb[t] = x_esc, y_esc, a_esc, b_esc
                old2 = st_seen.get(x_esc)
                if old2 is not None:
                    db2 = (b_esc - old2[1]) % r
                    if db2 != 0:
                        recovered[t] = ((old2[0] - a_esc) * pow(db2, -1, r)) % r
                        continue
                else:
                    st_seen[x_esc] = (a_esc, b_esc)
                next_active.append(t)
            else:
                st_seen[x_new] = (a_new, b_new)
                x_prev[t] = x1
                xs[t], ys[t], aa[t], bb[t] = x_new, y_new, a_new, b_new
                next_active.append(t)

        active = next_active

    return {
        "recovered": recovered,
        "steps": steps,
        "invs": invs_cnt,
        "muls": muls_cnt,
        "sqs": sqs_cnt,
        "escapes": escapes,
        "fruitless": fruitless,
    }


def run_walk_B(p: int, a: int, r: int, J: int, starts, Rx, Ry, Ru, Rv):
    """
    Walk (B): Canonical-negation full-point Teske walk.
    Regular step: 1 inversion (x_J - x_S)^-1, 2M (lam, y_new), 1S (lam^2).
    2-cycle escape (when x(S + J_i) == x_prev): aborted attempt (1I + 1M + 1S) +
    doubling escape canon(2*S) (1I + 2M + 2S) => 2I + 3M + 3S total.
    """
    n = len(starts)
    mask = J - 1
    half_p = (p - 1) // 2

    xs = [s[0] for s in starts]
    ys = [s[1] for s in starts]
    aa = [s[2] for s in starts]
    bb = [s[3] for s in starts]
    x_prev = [-1] * n
    seen = [{starts[t][0]: (starts[t][2], starts[t][3])} for t in range(n)]

    steps = [0] * n
    invs_cnt = [0] * n
    muls_cnt = [0] * n
    sqs_cnt = [0] * n
    escapes = [0] * n
    fruitless = [0] * n
    recovered = [None] * n

    active = list(range(n))
    while active:
        k_act = len(active)
        dxs = [0] * k_act
        j_idxs = [0] * k_act
        same_x = [False] * k_act
        for pos in range(k_act):
            t = active[pos]
            ji = xs[t] & mask
            j_idxs[pos] = ji
            dx = (Rx[t][ji] - xs[t]) % p
            if dx == 0:
                dxs[pos] = 1
                same_x[pos] = True
            else:
                dxs[pos] = dx

        inv_d = batch_inv(dxs, p)
        next_active = []

        for pos in range(k_act):
            t = active[pos]
            x1 = xs[t]
            y1 = ys[t]
            a1 = aa[t]
            b1 = bb[t]
            if same_x[pos]:
                x_new, y_new, a_new, b_new = canon_double(x1, y1, a1, b1, a, p, r, half_p)
                steps[t] += 1
                invs_cnt[t] += 1
                muls_cnt[t] += 2
                sqs_cnt[t] += 2
            else:
                ji = j_idxs[pos]
                jx = Rx[t][ji]
                jy = Ry[t][ji]
                lam = ((jy - y1) * inv_d[pos]) % p
                x_new = (lam * lam - x1 - jx) % p
                if x_new == x_prev[t]:
                    # 2-cycle detected before y_new: aborted (1I+1M+1S) + doubling escape (1I+2M+2S)
                    escapes[t] += 1
                    x_new, y_new, a_new, b_new = canon_double(x1, y1, a1, b1, a, p, r, half_p)
                    steps[t] += 1
                    invs_cnt[t] += 2
                    muls_cnt[t] += 3
                    sqs_cnt[t] += 3
                else:
                    y_new = (lam * (x1 - x_new) - y1) % p
                    a_new = (a1 + Ru[t][ji]) % r
                    b_new = (b1 + Rv[t][ji]) % r
                    if y_new > half_p:
                        y_new = p - y_new
                        a_new = (-a_new) % r
                        b_new = (-b_new) % r
                    steps[t] += 1
                    invs_cnt[t] += 1
                    muls_cnt[t] += 2
                    sqs_cnt[t] += 1

            st_seen = seen[t]
            old = st_seen.get(x_new)
            if old is not None:
                a_old, b_old = old
                db = (b_new - b_old) % r
                if db != 0:
                    recovered[t] = ((a_old - a_new) * pow(db, -1, r)) % r
                    continue
                fruitless[t] += 1
                x_esc, y_esc, a_esc, b_esc = canon_double(x_new, y_new, a_new, b_new, a, p, r, half_p)
                invs_cnt[t] += 1
                muls_cnt[t] += 2
                sqs_cnt[t] += 2
                x_prev[t] = -1
                xs[t], ys[t], aa[t], bb[t] = x_esc, y_esc, a_esc, b_esc
                old2 = st_seen.get(x_esc)
                if old2 is not None:
                    db2 = (b_esc - old2[1]) % r
                    if db2 != 0:
                        recovered[t] = ((old2[0] - a_esc) * pow(db2, -1, r)) % r
                        continue
                else:
                    st_seen[x_esc] = (a_esc, b_esc)
                next_active.append(t)
            else:
                st_seen[x_new] = (a_new, b_new)
                x_prev[t] = x1
                xs[t], ys[t], aa[t], bb[t] = x_new, y_new, a_new, b_new
                next_active.append(t)

        active = next_active

    return {
        "recovered": recovered,
        "steps": steps,
        "invs": invs_cnt,
        "muls": muls_cnt,
        "sqs": sqs_cnt,
        "escapes": escapes,
        "fruitless": fruitless,
    }


def paired_ratio_bootstrap(vals_a, vals_b, rng: random.Random, n_boot: int = N_BOOT):
    """Paired bootstrap 95% CI on mean(A)/mean(B)."""
    n = len(vals_a)
    point = sum(vals_a) / sum(vals_b)
    ratios = [0.0] * n_boot
    for b in range(n_boot):
        sa = 0.0
        sb = 0.0
        for _ in range(n):
            idx = rng.randrange(0, n)
            sa += vals_a[idx]
            sb += vals_b[idx]
        ratios[b] = sa / sb
    ratios.sort()
    lo = ratios[int(0.025 * n_boot)]
    hi = ratios[int(0.975 * n_boot)]
    return point, lo, hi


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    total_solves = 0
    total_verified = 0

    result = {
        "seed": SEED,
        "n_trials_per_cell": N_TRIALS,
        "n_curves": len(CURVES),
        "n_boot": N_BOOT,
    }

    # Pooled arrays by J (normalized by sqrt(r) for cross-curve pooling)
    pooled_by_J = {
        J: {"A_st": [], "B_st": [], "A_inv": [], "B_inv": [], "A_m": [], "B_m": [], "A_ms": [], "B_ms": [], "A_esc": [], "B_esc": []}
        for J in J_VALUES
    }

    print("=== T-9745: Anti-Backtrack x-Only (A) vs Canonical-Negation Teske (B) ===")

    for cname, p, a, b, r, P in CURVES:
        j_inv = certify_curve(cname, p, a, b, r, P)
        sqrt_r = math.sqrt(r)
        half_p = (p - 1) // 2
        result[f"{cname}_p"] = p
        result[f"{cname}_a"] = a
        result[f"{cname}_b"] = b
        result[f"{cname}_r"] = r
        result[f"{cname}_j"] = j_inv

        # Generate N_TRIALS shared ECDLP targets Q_t = [k_t]P and starting points
        ks = [rng.randrange(2, r - 1) for _ in range(N_TRIALS)]
        Qs = [ec_mul_unreduced(k, P, a, p) for k in ks]
        starts = []
        for t in range(N_TRIALS):
            while True:
                a0 = rng.randrange(1, r)
                b0 = rng.randrange(1, r)
                pt = ec_add(ec_mul_unreduced(a0, P, a, p), ec_mul_unreduced(b0, Qs[t], a, p), a, p)
                if pt is not None:
                    sx, sy = pt
                    if sy > half_p:
                        sy = p - sy
                        a0 = (-a0) % r
                        b0 = (-b0) % r
                    starts.append((sx, sy, a0, b0))
                    break

        for J in J_VALUES:
            Rx, Ry, Ru, Rv = build_jump_tables(p, a, r, P, Qs, J, rng)
            # Spot-check jump table integrity on first 4 targets x 4 indices
            for t_chk in range(4):
                for j_chk in (0, 1, J // 2, J - 1):
                    chk_pt = ec_add(
                        ec_mul_unreduced(Ru[t_chk][j_chk], P, a, p),
                        ec_mul_unreduced(Rv[t_chk][j_chk], Qs[t_chk], a, p),
                        a,
                        p,
                    )
                    if chk_pt != (Rx[t_chk][j_chk], Ry[t_chk][j_chk]):
                        violations += 1

            resA = run_walk_A(p, a, r, J, starts, Rx, Ry, Ru, Rv)
            resB = run_walk_B(p, a, r, J, starts, Rx, Ry, Ru, Rv)

            # 100% unreduced [k]P == Q verification on EVERY recovered discrete log
            for label, res in (("A", resA), ("B", resB)):
                for t in range(N_TRIALS):
                    total_solves += 1
                    k_rec = res["recovered"][t]
                    if k_rec is None or not (0 <= k_rec < r):
                        violations += 1
                        continue
                    if ec_mul_unreduced(k_rec, P, a, p) != Qs[t]:
                        violations += 1
                    else:
                        total_verified += 1

            # Per-cell normalized vectors
            A_st = [v / sqrt_r for v in resA["steps"]]
            B_st = [v / sqrt_r for v in resB["steps"]]
            A_inv = [v / sqrt_r for v in resA["invs"]]
            B_inv = [v / sqrt_r for v in resB["invs"]]
            A_m = [v / sqrt_r for v in resA["muls"]]
            B_m = [v / sqrt_r for v in resB["muls"]]
            A_s = [v / sqrt_r for v in resA["sqs"]]
            B_s = [v / sqrt_r for v in resB["sqs"]]
            A_ms = [(m + s) / sqrt_r for m, s in zip(resA["muls"], resA["sqs"])]
            B_ms = [(m + s) / sqrt_r for m, s in zip(resB["muls"], resB["sqs"])]

            A_esc_rate = sum(resA["escapes"]) / sum(resA["steps"])
            B_esc_rate = sum(resB["escapes"]) / sum(resB["steps"])
            A_fr = sum(resA["fruitless"])
            B_fr = sum(resB["fruitless"])

            # Paired bootstrap 95% CIs on A/B ratios
            r_st, r_st_lo, r_st_hi = paired_ratio_bootstrap(A_st, B_st, rng)
            r_inv, r_inv_lo, r_inv_hi = paired_ratio_bootstrap(A_inv, B_inv, rng)
            r_m, r_m_lo, r_m_hi = paired_ratio_bootstrap(A_m, B_m, rng)
            r_ms, r_ms_lo, r_ms_hi = paired_ratio_bootstrap(A_ms, B_ms, rng)

            pb = pooled_by_J[J]
            pb["A_st"].extend(A_st); pb["B_st"].extend(B_st)
            pb["A_inv"].extend(A_inv); pb["B_inv"].extend(B_inv)
            pb["A_m"].extend(A_m); pb["B_m"].extend(B_m)
            pb["A_ms"].extend(A_ms); pb["B_ms"].extend(B_ms)
            pb["A_esc"].append(A_esc_rate); pb["B_esc"].append(B_esc_rate)

            pfx = f"{cname}_J{J}"
            result.update({
                f"{pfx}_A_steps": round(sum(A_st) / N_TRIALS, 4),
                f"{pfx}_B_steps": round(sum(B_st) / N_TRIALS, 4),
                f"{pfx}_A_invs": round(sum(A_inv) / N_TRIALS, 4),
                f"{pfx}_B_invs": round(sum(B_inv) / N_TRIALS, 4),
                f"{pfx}_A_muls": round(sum(A_m) / N_TRIALS, 4),
                f"{pfx}_B_muls": round(sum(B_m) / N_TRIALS, 4),
                f"{pfx}_A_sqs": round(sum(A_s) / N_TRIALS, 4),
                f"{pfx}_B_sqs": round(sum(B_s) / N_TRIALS, 4),
                f"{pfx}_A_mulsq": round(sum(A_ms) / N_TRIALS, 4),
                f"{pfx}_B_mulsq": round(sum(B_ms) / N_TRIALS, 4),
                f"{pfx}_A_esc_rate": round(A_esc_rate, 6),
                f"{pfx}_B_esc_rate": round(B_esc_rate, 6),
                f"{pfx}_A_fruitless": A_fr,
                f"{pfx}_B_fruitless": B_fr,
                f"{pfx}_ratio_steps": round(r_st, 4),
                f"{pfx}_ratio_steps_ci_lo": round(r_st_lo, 4),
                f"{pfx}_ratio_steps_ci_hi": round(r_st_hi, 4),
                f"{pfx}_ratio_invs": round(r_inv, 4),
                f"{pfx}_ratio_invs_ci_lo": round(r_inv_lo, 4),
                f"{pfx}_ratio_invs_ci_hi": round(r_inv_hi, 4),
                f"{pfx}_ratio_muls": round(r_m, 4),
                f"{pfx}_ratio_muls_ci_lo": round(r_m_lo, 4),
                f"{pfx}_ratio_muls_ci_hi": round(r_m_hi, 4),
                f"{pfx}_ratio_mulsq": round(r_ms, 4),
                f"{pfx}_ratio_mulsq_ci_lo": round(r_ms_lo, 4),
                f"{pfx}_ratio_mulsq_ci_hi": round(r_ms_hi, 4),
            })

            print(
                f"{cname} J={J:4d}: steps/sqrtr A={sum(A_st)/N_TRIALS:.4f} B={sum(B_st)/N_TRIALS:.4f} "
                f"(A/B={r_st:.4f} [{r_st_lo:.4f},{r_st_hi:.4f}]) | "
                f"invs A/B={r_inv:.4f} [{r_inv_lo:.4f},{r_inv_hi:.4f}] | "
                f"muls A/B={r_m:.4f} | mulsq A/B={r_ms:.4f} | "
                f"esc A={A_esc_rate:.5f} B={B_esc_rate:.5f} | fr A={A_fr} B={B_fr}"
            )

    print("\n--- Pooled Across All 4 Curves (N=400 pairs per J) ---")
    for J in J_VALUES:
        pb = pooled_by_J[J]
        r_st, r_st_lo, r_st_hi = paired_ratio_bootstrap(pb["A_st"], pb["B_st"], rng)
        r_inv, r_inv_lo, r_inv_hi = paired_ratio_bootstrap(pb["A_inv"], pb["B_inv"], rng)
        r_m, r_m_lo, r_m_hi = paired_ratio_bootstrap(pb["A_m"], pb["B_m"], rng)
        r_ms, r_ms_lo, r_ms_hi = paired_ratio_bootstrap(pb["A_ms"], pb["B_ms"], rng)
        mA_st = sum(pb["A_st"]) / len(pb["A_st"])
        mB_st = sum(pb["B_st"]) / len(pb["B_st"])
        mA_inv = sum(pb["A_inv"]) / len(pb["A_inv"])
        mB_inv = sum(pb["B_inv"]) / len(pb["B_inv"])
        mA_m = sum(pb["A_m"]) / len(pb["A_m"])
        mB_m = sum(pb["B_m"]) / len(pb["B_m"])
        mA_ms = sum(pb["A_ms"]) / len(pb["A_ms"])
        mB_ms = sum(pb["B_ms"]) / len(pb["B_ms"])
        mA_esc = sum(pb["A_esc"]) / len(pb["A_esc"])
        mB_esc = sum(pb["B_esc"]) / len(pb["B_esc"])

        # Montgomery-batched effective field muls (1I -> 3M amortized, counting S as 1M)
        A_batched = [3.0 * iv + ms for iv, ms in zip(pb["A_inv"], pb["A_ms"])]
        B_batched = [3.0 * iv + ms for iv, ms in zip(pb["B_inv"], pb["B_ms"])]
        r_bat, r_bat_lo, r_bat_hi = paired_ratio_bootstrap(A_batched, B_batched, rng)

        # Unbatched high-I/M effective field muls (I = 80M)
        A_unbat = [80.0 * iv + ms for iv, ms in zip(pb["A_inv"], pb["A_ms"])]
        B_unbat = [80.0 * iv + ms for iv, ms in zip(pb["B_inv"], pb["B_ms"])]
        r_unb, r_unb_lo, r_unb_hi = paired_ratio_bootstrap(A_unbat, B_unbat, rng)

        pfx = f"pooled_J{J}"
        result.update({
            f"{pfx}_A_steps": round(mA_st, 4),
            f"{pfx}_B_steps": round(mB_st, 4),
            f"{pfx}_A_invs": round(mA_inv, 4),
            f"{pfx}_B_invs": round(mB_inv, 4),
            f"{pfx}_A_muls": round(mA_m, 4),
            f"{pfx}_B_muls": round(mB_m, 4),
            f"{pfx}_A_mulsq": round(mA_ms, 4),
            f"{pfx}_B_mulsq": round(mB_ms, 4),
            f"{pfx}_A_esc_rate": round(mA_esc, 6),
            f"{pfx}_B_esc_rate": round(mB_esc, 6),
            f"{pfx}_ratio_steps": round(r_st, 4),
            f"{pfx}_ratio_steps_ci_lo": round(r_st_lo, 4),
            f"{pfx}_ratio_steps_ci_hi": round(r_st_hi, 4),
            f"{pfx}_ratio_invs": round(r_inv, 4),
            f"{pfx}_ratio_invs_ci_lo": round(r_inv_lo, 4),
            f"{pfx}_ratio_invs_ci_hi": round(r_inv_hi, 4),
            f"{pfx}_ratio_muls": round(r_m, 4),
            f"{pfx}_ratio_muls_ci_lo": round(r_m_lo, 4),
            f"{pfx}_ratio_muls_ci_hi": round(r_m_hi, 4),
            f"{pfx}_ratio_mulsq": round(r_ms, 4),
            f"{pfx}_ratio_mulsq_ci_lo": round(r_ms_lo, 4),
            f"{pfx}_ratio_mulsq_ci_hi": round(r_ms_hi, 4),
            f"{pfx}_ratio_batched_3M": round(r_bat, 4),
            f"{pfx}_ratio_batched_3M_ci_lo": round(r_bat_lo, 4),
            f"{pfx}_ratio_batched_3M_ci_hi": round(r_bat_hi, 4),
            f"{pfx}_ratio_unbatched_80M": round(r_unb, 4),
            f"{pfx}_ratio_unbatched_80M_ci_lo": round(r_unb_lo, 4),
            f"{pfx}_ratio_unbatched_80M_ci_hi": round(r_unb_hi, 4),
        })

        print(
            f"POOLED J={J:4d}: steps A={mA_st:.4f} B={mB_st:.4f} (A/B={r_st:.4f} [{r_st_lo:.4f},{r_st_hi:.4f}]) | "
            f"invs A={mA_inv:.4f} B={mB_inv:.4f} (A/B={r_inv:.4f} [{r_inv_lo:.4f},{r_inv_hi:.4f}]) | "
            f"muls A/B={r_m:.4f} [{r_m_lo:.4f},{r_m_hi:.4f}] | mulsq A/B={r_ms:.4f} [{r_ms_lo:.4f},{r_ms_hi:.4f}] | "
            f"batched(I=3M) A/B={r_bat:.4f} | unbatched(I=80M) A/B={r_unb:.4f} | "
            f"esc A={mA_esc:.5f} B={mB_esc:.5f}"
        )

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9745_xonly_vs_teske] elapsed={elapsed:.3f}s\n")

    result.update({
        "ok": violations == 0 and total_verified == total_solves and total_solves == 2 * len(CURVES) * len(J_VALUES) * N_TRIALS,
        "total_solves": total_solves,
        "total_verified": total_verified,
        "violations": violations,
    })
    print(f"\nSummary: verified={total_verified}/{total_solves}, violations={violations}, ok={result['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    sys.exit(0 if result["ok"] else 1)


if __name__ == "__main__":
    main()
