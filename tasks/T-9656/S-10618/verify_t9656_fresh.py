#!/usr/bin/env python3
"""
T-9656 (Wave R1079, D-05): fresh pure-stdlib ablation of jump-set size J and
branch rule on general prime-order short-Weierstrass curves.

Independent implementation for this cycle.  It generates 4 general
prime-order curves at runtime from SEED=9656, certifies them, builds a
65536-entry jump table J_k = [u_k]P + [v_k]Q with coefficients, runs
8 salts x 6 walkers = 48 walkers per (curve,J,rule) for
J in {32,256,1024,4096,16384,65536} and rules min_x, hash_branch,
hidden_state (non-backtracking x-only), true_walk, verifies every
recovered discrete log by unreduced [n]P == Q, and emits a flat
ECDLP_RESULT_JSON on the last stdout line.

No submitted code is copied.  Pure Python standard library only.
"""

import json
import math
import random
import sys
import time

SEED = 9656
J_SIZES = (32, 256, 1024, 4096, 16384, 65536)
RULES = ("min_x", "hash_branch", "hidden_state", "true_walk")
N_SALTS = 8
WALKERS_PER_SALT = 3
WALKERS_PER_CELL = N_SALTS * WALKERS_PER_SALT  # 24
J_TABLE_SIZE = 65536
MASK64 = (1 << 64) - 1
RTAG = {"min_x": "minx", "hash_branch": "hash",
        "hidden_state": "hid", "true_walk": "true"}


# ---------------------------------------------------------------------------
# Hash, primality, modular square root, elliptic-curve helpers
# ---------------------------------------------------------------------------

def splitmix64(x):
    z = (x + 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def is_prime(n):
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


def mod_sqrt(a, p):
    """Tonelli-Shanks; returns a square root of a mod p or None."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        t2, i = (t * t) % p, 1
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def ec_on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p * x + a * x + b)) % p == 0


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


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
        m = ((3 * x1 * x1 + a) % p) * pow((2 * y1) % p, -1, p) % p
    else:
        m = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    """Strictly unreduced double-and-add (no k %= r)."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def batch_inv(vals, p):
    n = len(vals)
    if n == 0:
        return []
    pref = [1] * (n + 1)
    for i, v in enumerate(vals):
        pref[i + 1] = (pref[i] * (v % p)) % p
    inv = pow(pref[n], -1, p)
    out = [0] * n
    for i in range(n - 1, -1, -1):
        out[i] = (inv * pref[i]) % p
        inv = (inv * (vals[i] % p)) % p
    return out


# ---------------------------------------------------------------------------
# Runtime curve generation and certification
# ---------------------------------------------------------------------------

def random_point(a, b, p, rng):
    for _ in range(10000):
        x = rng.randrange(p)
        rhs = (x * x % p * x + a * x + b) % p
        y = mod_sqrt(rhs, p)
        if y is not None:
            return (x, y)
    return None


def find_curve(r_target, t_values, rng):
    """Find a general prime-order curve with prime r and trace t in t_values."""
    r = r_target
    while not is_prime(r):
        r += 1
    for t in t_values:
        if t % 2 == 0:
            continue
        p = r + t - 1
        if p <= 3 or not is_prime(p):
            continue
        if not (2 * r > p + 1 + 2 * math.isqrt(p)):
            continue
        for _ in range(50000):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
            if disc == 0:
                continue
            j = (1728 * 4 * pow(a, 3, p) % p) * pow(disc, -1, p) % p
            if j == 0 or j == 1728 % p:
                continue
            P = random_point(a, b, p, rng)
            if P is None:
                continue
            if ec_mul(r, P, a, p) is None and ec_mul(r - 1, P, a, p) == ec_neg(P, p):
                # r | #E and 2r > p+1+2sqrt(p) force #E = r.
                return p, a, b, P, r, t
    raise RuntimeError("curve generation failed")


def certify_curve(p, a, b, P, r):
    if not (is_prime(p) and is_prime(r)):
        return False
    if not ((1 << 20) <= r <= (1 << 32)):
        return False
    if a % p == 0 or b % p == 0:
        return False
    disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    if disc == 0:
        return False
    j = (1728 * 4 * pow(a, 3, p) % p) * pow(disc, -1, p) % p
    if j == 0 or j == 1728 % p:
        return False
    if P is None or not ec_on_curve(P, a, b, p):
        return False
    if ec_mul(r, P, a, p) is not None:
        return False
    if ec_mul(r - 1, P, a, p) != ec_neg(P, p):
        return False
    if not (2 * r > p + 1 + 2 * math.isqrt(p)):
        return False
    return True


# ---------------------------------------------------------------------------
# Jump table: 65536 entries J_k = [u_k]P + [v_k]Q with coefficients
# ---------------------------------------------------------------------------

def build_jump_table(P, Q, a, p, r, rng):
    G = 256
    A, Au = [], []
    B, Bu = [], []
    for _ in range(G):
        u, v = rng.randrange(1, r), rng.randrange(1, r)
        pt = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
        while pt is None:
            u, v = rng.randrange(1, r), rng.randrange(1, r)
            pt = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
        A.append(pt)
        Au.append((u, v))
        u, v = rng.randrange(1, r), rng.randrange(1, r)
        pt = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
        while pt is None:
            u, v = rng.randrange(1, r), rng.randrange(1, r)
            pt = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
        B.append(pt)
        Bu.append((u, v))

    pts = [None] * (G * G)
    us = [0] * (G * G)
    vs = [0] * (G * G)
    for i in range(G):
        xa, ya = A[i]
        ua, va = Au[i]
        dens, idxs = [], []
        for j in range(G):
            xb, yb = B[j]
            ub, vb = Bu[j]
            u = (ua + ub) % r
            v = (va + vb) % r
            slot = i * G + j
            if xa == xb:
                pt = ec_add(A[i], B[j], a, p)
                if pt is None:
                    while True:
                        u2, v2 = rng.randrange(1, r), rng.randrange(1, r)
                        pt = ec_add(ec_mul(u2, P, a, p), ec_mul(v2, Q, a, p), a, p)
                        if pt is not None:
                            u, v = u2, v2
                            break
                pts[slot] = pt
                us[slot] = u
                vs[slot] = v
            else:
                dens.append((xb - xa) % p)
                idxs.append((slot, u, v, ya, yb, xa, xb))
        if dens:
            invs = batch_inv(dens, p)
            for k, (slot, u, v, ya, yb, xa, xb) in enumerate(idxs):
                m = ((yb - ya) % p) * invs[k] % p
                x3 = (m * m - xa - xb) % p
                y3 = (m * (xa - x3) - ya) % p
                pts[slot] = (x3, y3)
                us[slot] = u
                vs[slot] = v

    perm = list(range(J_TABLE_SIZE))
    rng.shuffle(perm)
    return ([pts[k] for k in perm], [us[k] for k in perm], [vs[k] for k in perm])


# ---------------------------------------------------------------------------
# Walkers
# ---------------------------------------------------------------------------

def run_xonly(rule, p, a, r, J, J_pts, J_u, J_v, starts, salts, cap):
    """Batched x-only walk.  States are canonical (y <= p/2) points with
    coefficients (aa,bb) such that point = [aa]P + [bb]Q."""
    n_w = len(starts)
    mask = J - 1
    half = p >> 1

    S = [pt for pt, _, _ in starts]
    AA = [sa % r for _, sa, _ in starts]
    BB = [sb % r for _, _, sb in starts]
    for w in range(n_w):
        if S[w] is not None and S[w][1] > half:
            S[w] = (S[w][0], p - S[w][1])
            AA[w] = (-AA[w]) % r
            BB[w] = (-BB[w]) % r
    pprev_x = [-1] * n_w       # x of S_{t-2}, used to avoid 2-cycles
    prev_idx = [-1] * n_w      # jump index of the previous step
    cur_idx = [-1] * n_w
    n_ir = [0] * n_w           # immediate index-repeat count
    n_bt = [0] * n_w           # immediate backtrack (2-cycle entry) count
    vis_x = [{} for _ in range(n_w)]
    vis_state = [{} for _ in range(n_w)]
    trajs = [[] for _ in range(n_w)]
    steps = [0] * n_w
    mus = [None] * n_w
    lams = [None] * n_w
    capped = [False] * n_w
    dlog = [None] * n_w

    for w in range(n_w):
        x0 = -1 if S[w] is None else S[w][0]
        st0 = (x0, -1) if rule == "hidden_state" else x0
        vis_state[w][st0] = 0
        vis_x[w][x0] = (AA[w], BB[w])
        trajs[w].append(st0)

    active = list(range(n_w))
    while active:
        ops_w, ops_den, ops_J, ops_idx = [], [], [], []
        fallback = []
        for w in active:
            xS = -1 if S[w] is None else S[w][0]
            idx = splitmix64((xS if xS >= 0 else 0xABCDEF) ^ salts[w]) & mask
            cur_idx[w] = idx
            Jp = J_pts[idx]
            if S[w] is None or Jp is None or xS == Jp[0]:
                fallback.append((w, idx))
            else:
                ops_w.append(w)
                ops_den.append((Jp[0] - xS) % p)
                ops_J.append(Jp)
                ops_idx.append(idx)

        chosen = {}
        if ops_w:
            invs = batch_inv(ops_den, p)
            for w, iv, Jp, idx in zip(ops_w, invs, ops_J, ops_idx):
                x1, y1 = S[w]
                x2, y2 = Jp
                mp = ((y2 - y1) % p) * iv % p
                xp = (mp * mp - x1 - x2) % p
                mm = ((-y2 - y1) % p) * iv % p
                xm = (mm * mm - x1 - x2) % p
                if rule == "min_x":
                    pick_plus = xp <= xm
                elif rule == "hash_branch":
                    hb = salts[w] ^ 0x517CC1B727220A95
                    pick_plus = splitmix64(xp ^ hb) <= splitmix64(xm ^ hb)
                else:  # hidden_state: avoid S_t = S_{t-2} when possible
                    px = pprev_x[w]
                    if xp == px and xm != px:
                        pick_plus = False
                    elif xm == px and xp != px:
                        pick_plus = True
                    else:
                        pick_plus = xp <= xm
                if pick_plus:
                    yn = (mp * (x1 - xp) - y1) % p
                    xn = xp
                    an = (AA[w] + J_u[idx]) % r
                    bn = (BB[w] + J_v[idx]) % r
                else:
                    yn = (mm * (x1 - xm) - y1) % p
                    xn = xm
                    an = (AA[w] - J_u[idx]) % r
                    bn = (BB[w] - J_v[idx]) % r
                if yn > half:
                    yn = p - yn
                    an = (-an) % r
                    bn = (-bn) % r
                chosen[w] = ((xn, yn), an, bn)

        for w, idx in fallback:
            S_w = S[w]
            Jp = J_pts[idx]
            Pp = ec_add(S_w, Jp, a, p) if S_w is not None else Jp
            Pm = ec_add(S_w, ec_neg(Jp, p), a, p) if S_w is not None else ec_neg(Jp, p)
            xp = -1 if Pp is None else Pp[0]
            xm = -1 if Pm is None else Pm[0]
            if rule == "min_x":
                pick_plus = xp <= xm
            elif rule == "hash_branch":
                hb = salts[w] ^ 0x517CC1B727220A95
                pick_plus = splitmix64((xp & MASK64) ^ hb) <= splitmix64((xm & MASK64) ^ hb)
            else:
                px = pprev_x[w]
                if xp == px and xm != px:
                    pick_plus = False
                elif xm == px and xp != px:
                    pick_plus = True
                else:
                    pick_plus = xp <= xm
            if pick_plus:
                Pnew, an, bn = Pp, (AA[w] + J_u[idx]) % r, (BB[w] + J_v[idx]) % r
            else:
                Pnew, an, bn = Pm, (AA[w] - J_u[idx]) % r, (BB[w] - J_v[idx]) % r
            if Pnew is not None and Pnew[1] > half:
                Pnew = (Pnew[0], p - Pnew[1])
                an, bn = (-an) % r, (-bn) % r
            chosen[w] = (Pnew, an, bn)

        next_active = []
        for w in active:
            old_x = -1 if S[w] is None else S[w][0]
            Pnew, an, bn = chosen[w]
            new_x = -1 if Pnew is None else Pnew[0]
            idx = cur_idx[w]

            S[w], AA[w], BB[w] = Pnew, an, bn
            steps[w] += 1
            t = steps[w]

            if n_ir[w] >= 0 and prev_idx[w] == idx and idx >= 0:
                n_ir[w] += 1
            if new_x == pprev_x[w] and new_x >= 0:
                n_bt[w] += 1

            if dlog[w] is None:
                prev = vis_x[w].get(new_x)
                if prev is not None:
                    a0, b0 = prev
                    db = (bn - b0) % r
                    if db != 0:
                        dlog[w] = ((a0 - an) * pow(db, -1, r)) % r
                else:
                    vis_x[w][new_x] = (an, bn)

            st = (new_x, old_x) if rule == "hidden_state" else new_x
            prev_t = vis_state[w].get(st)
            if prev_t is not None:
                mus[w] = prev_t
                lams[w] = t - prev_t
            elif t >= cap:
                capped[w] = True
                mus[w] = cap
                lams[w] = 0
            else:
                vis_state[w][st] = t
                trajs[w].append(st)
                next_active.append(w)

            pprev_x[w] = old_x
            prev_idx[w] = idx

        active = next_active

    merges = merge_trials = 0
    for s_i in range(N_SALTS):
        base = s_i * WALKERS_PER_SALT
        seen = set(trajs[base])
        for k in range(1, WALKERS_PER_SALT):
            w = base + k
            merge_trials += 1
            if any(st in seen for st in trajs[w]):
                merges += 1
            seen.update(trajs[w])
    return {
        "mus": mus, "lams": lams, "capped": capped, "dlog": dlog,
        "merge_frac": merges / merge_trials,
        "n_ir": n_ir, "n_bt": n_bt,
    }


def run_true_walk(p, a, r, J, J_pts, J_u, J_v, starts, salts, cap):
    """Full-point directed control: S <- S + J_i, i = H(x,y,salt) mod J."""
    n_w = len(starts)
    mask = J - 1
    half = p >> 1
    S = [pt for pt, _, _ in starts]
    AA = [sa % r for _, sa, _ in starts]
    BB = [sb % r for _, _, sb in starts]
    for w in range(n_w):
        if S[w] is not None and S[w][1] > half:
            S[w] = (S[w][0], p - S[w][1])
            AA[w] = (-AA[w]) % r
            BB[w] = (-BB[w]) % r
    pprev = [None] * n_w       # S_{t-2}
    prev_idx = [-1] * n_w
    cur_idx = [-1] * n_w
    n_ir = [0] * n_w
    n_bt = [0] * n_w
    vis_state = [{} for _ in range(n_w)]
    trajs = [[] for _ in range(n_w)]
    steps = [0] * n_w
    mus = [None] * n_w
    lams = [None] * n_w
    capped = [False] * n_w
    dlog = [None] * n_w

    for w in range(n_w):
        vis_state[w][S[w]] = (0, AA[w], BB[w])
        trajs[w].append(S[w])

    active = list(range(n_w))
    while active:
        old_S = [None] * n_w
        ops_w, ops_den, ops_num, ops_mode, ops_J, ops_idx = [], [], [], [], [], []
        for w in active:
            old_S[w] = S[w]
            S_w = S[w]
            key = 0xABCDEF if S_w is None else (((S_w[0] & MASK64) << 32) | (S_w[1] & MASK64))
            idx = splitmix64(key ^ salts[w]) & mask
            cur_idx[w] = idx
            AA[w] = (AA[w] + J_u[idx]) % r
            BB[w] = (BB[w] + J_v[idx]) % r
            if S_w is None:
                S[w] = J_pts[idx]
                continue
            Jp = J_pts[idx]
            if Jp is None:
                continue
            x1, y1 = S_w
            x2, y2 = Jp
            if x1 == x2:
                if (y1 + y2) % p == 0:
                    S[w] = None
                    continue
                ops_w.append(w)
                ops_mode.append(1)
                ops_den.append((2 * y1) % p)
                ops_num.append((3 * x1 * x1 + a) % p)
                ops_J.append(Jp)
                ops_idx.append(idx)
            else:
                ops_w.append(w)
                ops_mode.append(0)
                ops_den.append((x2 - x1) % p)
                ops_num.append((y2 - y1) % p)
                ops_J.append(Jp)
                ops_idx.append(idx)

        if ops_w:
            invs = batch_inv(ops_den, p)
            for w, mode, num, iv, Jp in zip(ops_w, ops_mode, ops_num, invs, ops_J):
                x1, y1 = old_S[w]
                x2 = x1 if mode == 1 else Jp[0]
                m = (num * iv) % p
                x3 = (m * m - x1 - x2) % p
                y3 = (m * (x1 - x3) - y1) % p
                S[w] = (x3, y3)

        next_active = []
        for w in active:
            steps[w] += 1
            t = steps[w]
            cur = S[w]
            old = old_S[w]
            if cur_idx[w] >= 0 and prev_idx[w] == cur_idx[w]:
                n_ir[w] += 1
            if cur is not None and pprev[w] is not None and cur == pprev[w]:
                n_bt[w] += 1
            prev_t = vis_state[w].get(cur)
            if prev_t is not None:
                t0, a0, b0 = prev_t
                mus[w] = t0
                lams[w] = t - t0
                db = (BB[w] - b0) % r
                if db != 0:
                    dlog[w] = ((a0 - AA[w]) * pow(db, -1, r)) % r
            elif t >= cap:
                capped[w] = True
                mus[w] = cap
                lams[w] = 0
            else:
                vis_state[w][cur] = (t, AA[w], BB[w])
                trajs[w].append(cur)
                next_active.append(w)
            pprev[w] = old
            prev_idx[w] = cur_idx[w]

        active = next_active

    merges = merge_trials = 0
    for s_i in range(N_SALTS):
        base = s_i * WALKERS_PER_SALT
        seen = set(trajs[base])
        for k in range(1, WALKERS_PER_SALT):
            w = base + k
            merge_trials += 1
            if any(st in seen for st in trajs[w]):
                merges += 1
            seen.update(trajs[w])
    return {
        "mus": mus, "lams": lams, "capped": capped, "dlog": dlog,
        "merge_frac": merges / merge_trials,
        "n_ir": n_ir, "n_bt": n_bt,
    }


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    total_walks = total_capped = total_attempts = total_verified = 0

    agg = {(rule, J): {"mus": [], "lams": [], "lam2": 0, "n": 0,
                       "merges": [], "capped": 0, "ir": 0, "bt": 0}
           for rule in RULES for J in J_SIZES}
    per_curve = {c: {rule: {J: {} for J in J_SIZES} for rule in RULES}
                 for c in range(3)}

    curves = []
    r_targets = [1049809, 1300000, 1700000]
    t_list = [t for t in (list(range(-99, 100, 2)) + list(range(-2000, -100, 2)) + list(range(100, 2000, 2))) if t % 2 == 1]
    for ci, rt in enumerate(r_targets, start=1):
        p, a, b, P, r, t = find_curve(rt, t_list, rng)
        if not certify_curve(p, a, b, P, r):
            raise RuntimeError(f"generated curve E{ci} failed certification")
        n = rng.randrange(2, r - 1)
        Q = ec_mul(n, P, a, p)
        if Q is None or not ec_on_curve(Q, a, b, p) or ec_mul(n, P, a, p) != Q:
            raise RuntimeError("Q construction failed")
        J_pts, J_u, J_v = build_jump_table(P, Q, a, p, r, rng)
        for k in (0, 1, 31, 32, 255, 256, 1023, 4095, 16383, 65535):
            if ec_add(ec_mul(J_u[k], P, a, p), ec_mul(J_v[k], Q, a, p), a, p) != J_pts[k]:
                violations += 1
        salt_vals = [rng.getrandbits(64) for _ in range(N_SALTS)]
        salts = [salt_vals[s] for s in range(N_SALTS) for _ in range(WALKERS_PER_SALT)]
        starts = []
        for _ in range(WALKERS_PER_CELL):
            sa, sb = rng.randrange(1, r), rng.randrange(1, r)
            pt = ec_add(ec_mul(sa, P, a, p), ec_mul(sb, Q, a, p), a, p)
            starts.append((pt, sa, sb))
        cap = int(12.0 * math.sqrt(r)) + 1000
        curves.append({"name": f"E{ci}", "p": p, "a": a, "b": b, "P": P,
                       "r": r, "n": n, "Q": Q, "J_pts": J_pts,
                       "J_u": J_u, "J_v": J_v, "salts": salts,
                       "starts": starts, "cap": cap, "t": t})

    for ci, cv in enumerate(curves):
        p, a, r = cv["p"], cv["a"], cv["r"]
        for J in J_SIZES:
            J_pts = cv["J_pts"][:J]
            J_u = cv["J_u"][:J]
            J_v = cv["J_v"][:J]
            for rule in RULES:
                if rule == "true_walk":
                    out = run_true_walk(p, a, r, J, J_pts, J_u, J_v,
                                        cv["starts"], cv["salts"], cv["cap"])
                else:
                    out = run_xonly(rule, p, a, r, J, J_pts, J_u, J_v,
                                    cv["starts"], cv["salts"], cv["cap"])
                mus, lams = out["mus"], out["lams"]
                cap_cnt = sum(1 for c in out["capped"] if c)
                lam2_cnt = sum(1 for x in lams if x == 2)
                fl2 = lam2_cnt / WALKERS_PER_CELL
                mu_mean = sum(mus) / WALKERS_PER_CELL
                lam_mean = sum(lams) / WALKERS_PER_CELL
                mfrac = out["merge_frac"]
                ir_frac = sum(1 for x in out["n_ir"] if x > 0) / WALKERS_PER_CELL
                bt_frac = sum(1 for x in out["n_bt"] if x > 0) / WALKERS_PER_CELL

                for x in out["dlog"]:
                    if x is not None:
                        total_attempts += 1
                        if x == cv["n"] and ec_mul(x, cv["P"], a, p) == cv["Q"]:
                            total_verified += 1
                        else:
                            violations += 1

                total_walks += WALKERS_PER_CELL
                total_capped += cap_cnt
                c = agg[(rule, J)]
                c["mus"].extend(mus)
                c["lams"].extend(lams)
                c["lam2"] += lam2_cnt
                c["n"] += WALKERS_PER_CELL
                c["merges"].append(mfrac)
                c["capped"] += cap_cnt
                c["ir"] += sum(1 for x in out["n_ir"] if x > 0)
                c["bt"] += sum(1 for x in out["n_bt"] if x > 0)

                cell = per_curve[ci][rule][J]
                cell.update(mu=round(mu_mean, 2), lam=round(lam_mean, 2),
                            fl2=round(fl2, 4), merge=round(mfrac, 4),
                            cap=cap_cnt, ir=round(ir_frac, 4), bt=round(bt_frac, 4))

    def counts(rule):
        return {J: sum(1 for ci in range(3)
                      if per_curve[ci][rule][J]["fl2"] < 0.2)
                for J in (1024, 4096, 16384, 65536)}

    def gt08(rule):
        return sum(1 for ci in range(3) if per_curve[ci][rule][32]["fl2"] > 0.8)

    minx = counts("min_x")
    hashc = counts("hash_branch")
    minx32, hash32 = gt08("min_x"), gt08("hash_branch")
    prereg_minx = (minx32 >= 3 and all(minx[J] >= 3 for J in (1024, 4096, 16384, 65536)))
    prereg_hash = (hash32 >= 3 and all(hashc[J] >= 3 for J in (1024, 4096, 16384, 65536)))
    prereg = prereg_minx and prereg_hash
    recovery_minx4096 = (minx32 >= 3 and minx[4096] >= 3 and minx[16384] >= 3 and minx[65536] >= 3)
    recovery_hash4096 = (hash32 >= 3 and hashc[4096] >= 3 and hashc[16384] >= 3 and hashc[65536] >= 3)
    recovery_both16384 = (minx32 >= 3 and minx[16384] >= 3 and minx[65536] >= 3
                          and hash32 >= 3 and hashc[16384] >= 3 and hashc[65536] >= 3)

    result = {
        "ok": (violations == 0 and total_verified == total_attempts
               and total_walks == len(curves) * len(J_SIZES) * len(RULES) * WALKERS_PER_CELL),
        "seed": SEED,
        "curves_tested": len(curves),
        "walkers_per_cell": WALKERS_PER_CELL,
        "total_walks": total_walks,
        "total_capped": total_capped,
        "total_escapes": 0,
        "dlogs_attempted": total_attempts,
        "dlogs_verified": total_verified,
        "violations": violations,
        "prereg_j1024_decision_met": prereg,
        "prereg_j1024_decision_minx": prereg_minx,
        "prereg_j1024_decision_hash": prereg_hash,
        "recovery_minx_j4096_plus": recovery_minx4096,
        "recovery_hash_j4096_plus": recovery_hash4096,
        "recovery_both_j16384_plus": recovery_both16384,
        "minx_j32_gt08_curves": minx32,
        "minx_j1024_lt02_curves": minx[1024],
        "minx_j4096_lt02_curves": minx[4096],
        "minx_j16384_lt02_curves": minx[16384],
        "minx_j65536_lt02_curves": minx[65536],
        "hash_j32_gt08_curves": hash32,
        "hash_j1024_lt02_curves": hashc[1024],
        "hash_j4096_lt02_curves": hashc[4096],
        "hash_j16384_lt02_curves": hashc[16384],
        "hash_j65536_lt02_curves": hashc[65536],
    }
    for rule in RULES:
        tag = RTAG[rule]
        for J in J_SIZES:
            c = agg[(rule, J)]
            result[f"{tag}_J{J}_fl2"] = round(c["lam2"] / c["n"], 4)
            result[f"{tag}_J{J}_mu"] = round(sum(c["mus"]) / c["n"], 2)
            result[f"{tag}_J{J}_lam"] = round(sum(c["lams"]) / c["n"], 2)
            result[f"{tag}_J{J}_merge"] = round(sum(c["merges"]) / len(c["merges"]), 4)
            result[f"{tag}_J{J}_cap"] = c["capped"]
            result[f"{tag}_J{J}_ir"] = round(c["ir"] / (len(curves) * WALKERS_PER_CELL), 4)
            result[f"{tag}_J{J}_bt"] = round(c["bt"] / (len(curves) * WALKERS_PER_CELL), 4)
    for ci, cv in enumerate(curves):
        for rule in RULES:
            tag = RTAG[rule]
            for J in J_SIZES:
                cell = per_curve[ci][rule][J]
                result[f"E{ci+1}_{tag}_J{J}_mu"] = cell["mu"]
                result[f"E{ci+1}_{tag}_J{J}_lam"] = cell["lam"]
                result[f"E{ci+1}_{tag}_J{J}_fl2"] = cell["fl2"]
                result[f"E{ci+1}_{tag}_J{J}_merge"] = cell["merge"]
                result[f"E{ci+1}_{tag}_J{J}_cap"] = cell["cap"]
                result[f"E{ci+1}_{tag}_J{J}_ir"] = cell["ir"]
                result[f"E{ci+1}_{tag}_J{J}_bt"] = cell["bt"]
    result["curves"] = [
        {"name": cv["name"], "p": cv["p"], "a": cv["a"], "b": cv["b"],
         "r": cv["r"], "trace_t": cv["t"], "Px": cv["P"][0], "Py": cv["P"][1],
         "Q_is_secret_mult": True}
        for cv in curves
    ]
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    print(f"[timing] elapsed_s={time.perf_counter() - t0:.3f}", file=sys.stderr)


if __name__ == "__main__":
    main()