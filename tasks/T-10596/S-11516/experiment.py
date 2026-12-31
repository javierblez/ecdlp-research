#!/usr/bin/env python3
"""
T-10596: Fruitless 2-cycle escape and sqrt(2) speedup of negation-map
16-adding Pollard rho walks on prime-order E(F_p).

Pure-stdlib Python 3 reproduction.  The script verifies the three curve
orders, runs N=300 paired ECDLP trials per curve for walks A, B and C,
verifies every recovered discrete logarithm, and prints a single JSON
object on the last stdout line (prefixed with ECDLP_RESULT_JSON).

Protocol (as specified by the task):
  E: y^2 = x^3 + a*x + b over F_p, prime order r, base point P.
  Q = kP with k in [2, r-2].
  s = 16 steps R_i = alpha_i P + beta_i Q = (alpha_i + beta_i*k) P,
      with alpha_i, beta_i in [1, r-1].
  Initial point X_0 = a_0 P + b_0 Q = (a_0 + b_0*k) P,
      with a_0, b_0 in [1, r-1].  The same X_0 and the same steps are
      used for walks A, B and C in a paired trial.

  A: X <- X + R_{x(X) mod 16}                       (no canonicalisation)
  B: X <- canon(X + R_{x(X) mod 16})
  C: if y(X+R_i) > (p-1)/2 and x(canon(X+R_i)) mod 16 == i
         X <- canon(2X)
     else
         X <- canon(X+R_i)
     with coefficients (a,b) mod r updated whenever a sign is flipped.

Collision:
  A: first repeated full point (x,y).
  B,C: first repeated x-coordinate (the canonical walk identifies X and -X).
  T_coll is the number of transitions needed to reach the repeated state
  (the second occurrence).  A repeated state with identical scalar
  coefficients is a cycle and does not yield k; a repeated point with
  different coefficients (or the opposite point with non-negated
  coefficients) yields k = ... mod r.  Every reported k is checked by
  k*P == Q.

Metrics:
  recovery_rate       = fraction of trials with a verified k
  fruitless_2cycle    = fraction of B trials whose first collision is the
                       absorbing 2-cycle (the task's fruitless 2-cycle),
                       and for C the fraction whose first collision is a
                       2-cycle despite the escape
  overall_failure     = fraction of trials without a verified k
  mean T              = mean T_coll over all N trials (including cycles)
  mu                  = mean T / sqrt(pi*r/4) for B,C and
                       mean T / sqrt(pi*r/2) for A
  speedup             = mean T_A / mean T_C
"""

import json
import math
import os
import random
import time

N_TRIALS = int(os.environ.get("ECDLP_N", "300"))
S = 16
SEED_BASE = 20261231
CAP = 5000

CURVES = [
    # name, p, a, b, r, Px, Py
    ("E1", 4001, 1, 27, 4019, 1, 921),
    ("E2", 10007, 1, 28, 9851, 2, 4582),
    ("E3", 20011, 1, 36, 19927, 0, 6),
]


# ---------------------------------------------------------------------------
# Finite-field and elliptic-curve utilities
# ---------------------------------------------------------------------------

def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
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


def point_count(p, a, b):
    """#E(F_p) for y^2 = x^3 + a*x + b, by direct x-scan and Legendre."""
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


class Curve:
    def __init__(self, name, p, a, b, r, Px, Py):
        self.name = name
        self.p = p
        self.a = a % p
        self.b = b % p
        self.r = r
        self.P = (Px % p, Py % p)
        self.inv = [0] * p
        if p > 1:
            self.inv[1] = 1
            for x in range(2, p):
                self.inv[x] = p - (p // x) * self.inv[p % x] % p
        # powers of two for fast scalar multiplication
        self.p2 = []
        q = self.P
        self.p2.append(q)
        for _ in range(p.bit_length() + 1):
            q = self.double(q)
            self.p2.append(q)

    def inv_mod(self, x):
        x %= self.p
        if x == 0:
            raise ZeroDivisionError("inverse of zero")
        return self.inv[x]

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % self.p == 0:
                return None
            # P == Q (including y1 == 0 -> 2P = O)
            m = (3 * x1 * x1 + self.a) * self.inv_mod(2 * y1) % self.p
        else:
            m = (y2 - y1) * self.inv_mod(x2 - x1) % self.p
        x3 = (m * m - x1 - x2) % self.p
        y3 = (m * (x1 - x3) - y1) % self.p
        return (x3, y3)

    def double(self, P):
        if P is None:
            return None
        x, y = P
        if y % self.p == 0:
            return None
        m = (3 * x * x + self.a) * self.inv_mod(2 * y) % self.p
        x3 = (m * m - 2 * x) % self.p
        y3 = (m * (x - x3) - y) % self.p
        return (x3, y3)

    def mul(self, k, P=None):
        if P is None:
            P = self.P
        k %= self.r
        if k == 0:
            return None
        R = None
        bb = k
        j = 0
        while bb:
            if bb & 1:
                R = self.add(R, self.p2[j])
            bb >>= 1
            j += 1
        return R

    def canon(self, P):
        if P is None:
            return None
        x, y = P
        if y > (self.p - 1) // 2:
            return (x, self.p - y)
        return P

    def on_curve(self, P):
        if P is None:
            return True
        x, y = P
        return (y * y - (x * x * x + self.a * x + self.b)) % self.p == 0


# ---------------------------------------------------------------------------
# Collision extraction
# ---------------------------------------------------------------------------

def inv_mod_r(curve, x):
    """Inverse of x modulo the prime group order r."""
    return pow(x % curve.r, -1, curve.r)


def extract_same_point(curve, a1, b1, a2, b2):
    """
    Same point: (a1-a2)P + (b1-b2)Q = O.
    With Q = kP this gives (a1-a2) + k(b1-b2) = 0, hence
    k = (a2-a1)/(b1-b2) mod r.
    """
    db = (b1 - b2) % curve.r
    if db == 0:
        return None
    return (a2 - a1) * inv_mod_r(curve, db) % curve.r


def extract_opposite_point(curve, a1, b1, a2, b2):
    """
    Opposite points: X1 + X2 = O, so (a1+a2)P + (b1+b2)Q = O.
    With Q = kP this gives (a1+a2) + k(b1+b2) = 0, hence
    k = -(a1+a2)/(b1+b2) mod r.
    """
    db = (b1 + b2) % curve.r
    if db == 0:
        return None
    return (-(a1 + a2)) * inv_mod_r(curve, db) % curve.r


def check_k(curve, k, Q):
    return k is not None and curve.mul(k) == Q


# ---------------------------------------------------------------------------
# Walks
# ---------------------------------------------------------------------------

def run_A(curve, steps, alphas, betas, X0, a0, b0, Q, cap=CAP):
    """Standard 16-adding walk without negation.  Key: full point."""
    r = curve.r
    state = X0
    a, b = a0 % r, b0 % r
    t = 0

    def key(P):
        return None if P is None else P

    seen = {key(state): (a, b, t)}
    while t < cap:
        i = 0 if state is None else state[0] % S
        Z = curve.add(state, steps[i])
        a = (a + alphas[i]) % r
        b = (b + betas[i]) % r
        t += 1
        k = key(Z)
        if k in seen:
            a_prev, b_prev, _ = seen[k]
            T_coll = t
            if Z is None:
                # both O: (a-a_prev)P + (b-b_prev)Q = O
                if a % r == a_prev % r and b % r == b_prev % r:
                    return T_coll, False, None, "cycle"
                kval = extract_same_point(curve, a, b, a_prev, b_prev)
                if check_k(curve, kval, Q):
                    return T_coll, True, kval, "collision"
                return T_coll, False, None, "bad_collision"
            # same point (key is the full point)
            if a % r == a_prev % r and b % r == b_prev % r:
                return T_coll, False, None, "cycle"
            kval = extract_same_point(curve, a, b, a_prev, b_prev)
            if check_k(curve, kval, Q):
                return T_coll, True, kval, "collision"
            return T_coll, False, None, "bad_collision"
        seen[k] = (a, b, t)
        state = Z
    return cap, False, None, "cap"


def run_BC(curve, steps, alphas, betas, X0, a0, b0, Q, walk_type, cap=CAP):
    """
    Negation-map walk B (no escape) or C (2-cycle escape).
    Key: x-coordinate (None for O).  Returns (T_coll, valid, k, reason,
    escapes, fruitless_2cycle).
    """
    p = curve.p
    r = curve.r
    state = X0
    a, b = a0 % r, b0 % r
    t = 0
    escapes = 0
    fruitless_entry = False

    def key(P):
        return None if P is None else P[0]

    seen = {key(state): (state, a, b, t)}
    while t < cap:
        i = 0 if state is None else state[0] % S
        Y0 = curve.add(state, steps[i])
        fruitless = (
            Y0 is not None
            and Y0[1] > (p - 1) // 2
            and (Y0[0] % S) == i
        )
        if walk_type == "C" and fruitless:
            # deterministic 2-cycle escape: take canon(2X)
            Z0 = curve.double(state)  # 2X, generic (not a P-multiple lookup)
            if Z0 is None:
                # 2X = O.  For prime order this means X = O; keep O.
                Z = None
                a_new = (2 * a) % r
                b_new = (2 * b) % r
            else:
                if Z0[1] > (p - 1) // 2:
                    Z = (Z0[0], p - Z0[1])
                    a_new = (-2 * a) % r
                    b_new = (-2 * b) % r
                else:
                    Z = Z0
                    a_new = (2 * a) % r
                    b_new = (2 * b) % r
            escapes += 1
        else:
            if Y0 is None:
                # X + R_i = O: the new state is O and the coefficients
                # are (a + alpha_i, b + beta_i), which represent O.
                Z = None
                a_new = (a + alphas[i]) % r
                b_new = (b + betas[i]) % r
            else:
                if Y0[1] > (p - 1) // 2:
                    Z = (Y0[0], p - Y0[1])
                    a_new = (-a - alphas[i]) % r
                    b_new = (-b - betas[i]) % r
                else:
                    Z = Y0
                    a_new = (a + alphas[i]) % r
                    b_new = (b + betas[i]) % r
            if walk_type == "B" and fruitless:
                fruitless_entry = True
        a, b = a_new, b_new
        t += 1
        k = key(Z)
        if k in seen:
            P_prev, a_prev, b_prev, t_prev = seen[k]
            T_coll = t
            gap = t - t_prev
            is_2cycle = (gap == 2 and (
                (Z is not None and P_prev is not None and Z == P_prev and
                 a % r == a_prev % r and b % r == b_prev % r)
                or (Z is not None and P_prev is not None and Z[0] == P_prev[0] and
                    (Z[1] + P_prev[1]) % p == 0 and
                    (a + a_prev) % r == 0 and (b + b_prev) % r == 0)
            ))
            if k is None:
                # both O
                if a % r == a_prev % r and b % r == b_prev % r:
                    reason = "fruitless_2cycle" if (walk_type == "B" and fruitless_entry) else "cycle"
                    return T_coll, False, None, reason, escapes, is_2cycle or (walk_type == "B" and fruitless_entry)
                kval = extract_same_point(curve, a, b, a_prev, b_prev)
                if check_k(curve, kval, Q):
                    return T_coll, True, kval, "collision", escapes, False
                return T_coll, False, None, "bad_collision", escapes, False
            if P_prev is None:
                # current Z is not None but previous was None: cannot share x key
                return T_coll, False, None, "bad_collision", escapes, False
            if Z[1] == P_prev[1]:
                # same point
                if a % r == a_prev % r and b % r == b_prev % r:
                    reason = "fruitless_2cycle" if (walk_type == "B" and fruitless_entry) else "cycle"
                    return T_coll, False, None, reason, escapes, is_2cycle or (walk_type == "B" and fruitless_entry)
                kval = extract_same_point(curve, a, b, a_prev, b_prev)
                if check_k(curve, kval, Q):
                    return T_coll, True, kval, "collision", escapes, False
                return T_coll, False, None, "bad_collision", escapes, False
            else:
                # opposite points
                if (a + a_prev) % r == 0 and (b + b_prev) % r == 0:
                    reason = "fruitless_2cycle" if (walk_type == "B" and fruitless_entry) else "cycle"
                    return T_coll, False, None, reason, escapes, is_2cycle or (walk_type == "B" and fruitless_entry)
                kval = extract_opposite_point(curve, a, b, a_prev, b_prev)
                if check_k(curve, kval, Q):
                    return T_coll, True, kval, "collision", escapes, False
                return T_coll, False, None, "bad_collision", escapes, False
        seen[k] = (Z, a_new, b_new, t)
        state = Z
    return cap, False, None, "cap", escapes, False


# ---------------------------------------------------------------------------
# Trial runner
# ---------------------------------------------------------------------------

def run_trial(curve, seed, walk_type):
    rng = random.Random(seed)
    r = curve.r
    k = rng.randrange(2, r - 1)  # [2, r-2]
    alphas = [rng.randrange(1, r) for _ in range(S)]
    betas = [rng.randrange(1, r) for _ in range(S)]
    a0 = rng.randrange(1, r)
    b0 = rng.randrange(1, r)

    Q = curve.mul(k)
    steps = [curve.mul((alphas[i] + betas[i] * k) % r) for i in range(S)]
    X0 = curve.mul((a0 + b0 * k) % r)

    if walk_type == "A":
        return run_A(curve, steps, alphas, betas, X0, a0, b0, Q)
    return run_BC(curve, steps, alphas, betas, X0, a0, b0, Q, walk_type)


def main():
    t_start = time.time()
    results = {}
    all_ok = True

    for name, p, a, b, r, Px, Py in CURVES:
        curve = Curve(name, p, a, b, r, Px, Py)
        # curve certificates
        assert curve.on_curve(curve.P), f"{name}: P not on curve"
        assert curve.mul(r) is None, f"{name}: r*P != O"
        assert curve.mul(r - 1) is not None, f"{name}: (r-1)*P == O"
        assert is_prime(r), f"{name}: r not prime"
        counted = point_count(p, a, b)
        assert counted == r, f"{name}: counted order {counted} != {r}"

        per_walk = {}
        Ts_by_walk = {}
        for walk_type in ("A", "B", "C"):
            Ts = []
            valid_flags = []
            reasons = {}
            escapes_total = 0
            fruitless_2cycle_trials = 0
            violations = 0
            for trial in range(N_TRIALS):
                seed = SEED_BASE + p * 1000003 + trial
                if walk_type == "A":
                    T, valid, k, reason = run_trial(curve, seed, "A")
                    esc = 0
                    fe = False
                else:
                    T, valid, k, reason, esc, fe = run_trial(curve, seed, walk_type)
                    escapes_total += esc
                    fruitless_2cycle_trials += 1 if fe else 0
                Ts.append(T)
                valid_flags.append(valid)
                reasons[reason] = reasons.get(reason, 0) + 1
                if valid and k is not None:
                    # Q is set by run_trial; recover it from the trial
                    # by recomputing the target (the same seed draws k).
                    rng = random.Random(seed)
                    kk = rng.randrange(2, r - 1)
                    Qcheck = curve.mul(kk)
                    if curve.mul(k) != Qcheck:
                        violations += 1
            N = len(Ts)
            Ts_by_walk[walk_type] = Ts
            mean_T = sum(Ts) / N
            var = sum((x - mean_T) ** 2 for x in Ts) / (N - 1) if N > 1 else 0.0
            se = math.sqrt(var / N) if N > 1 else 0.0
            recovery = sum(valid_flags) / N
            overall_failure = 1.0 - recovery
            se_recovery = math.sqrt(recovery * (1.0 - recovery) / N) if N else 0.0
            if walk_type == "A":
                denom = math.sqrt(math.pi * r / 2)
                mu = mean_T / denom
            else:
                denom = math.sqrt(math.pi * r / 4)
                mu = mean_T / denom
            se_mu = se / denom
            per_walk[walk_type] = {
                "mean_T": mean_T,
                "se_T": se,
                "mu": mu,
                "se_mu": se_mu,
                "recovery_rate": recovery,
                "se_recovery": se_recovery,
                "overall_failure_rate": overall_failure,
                "se_failure": se_recovery,
                "fruitless_2cycle_trial_rate": (
                    fruitless_2cycle_trials / N if walk_type in ("B", "C") else None
                ),
                "escapes_per_trial": (
                    escapes_total / N if walk_type == "C" else None
                ),
                "violations": violations,
                "reason_counts": reasons,
                "N": N,
            }
            if violations or "bad_collision" in reasons:
                all_ok = False

        mA = per_walk["A"]["mean_T"]
        mC = per_walk["C"]["mean_T"]
        speedup = mA / mC if mC else None
        # Delta-method SE for the paired ratio mean(T_A)/mean(T_C).
        if speedup is not None and N > 1:
            TA = Ts_by_walk["A"]
            TC = Ts_by_walk["C"]
            cov = sum((TA[i] - mA) * (TC[i] - mC) for i in range(N)) / (N - 1)
            seA = per_walk["A"]["se_T"]
            seC = per_walk["C"]["se_T"]
            var_speedup = speedup * speedup * (
                (seA / mA) ** 2 + (seC / mC) ** 2
                - 2.0 * (cov / N) / (mA * mC)
            )
            speedup_se = math.sqrt(max(var_speedup, 0.0))
        else:
            speedup_se = None
        per_walk["speedup_A_over_C"] = speedup
        per_walk["speedup_se"] = speedup_se

        results[name] = {
            "p": p,
            "a": a,
            "b": b,
            "r": r,
            "P": [Px, Py],
            "counted_order": counted,
            "prime_order": is_prime(r),
            "P_on_curve": curve.on_curve(curve.P),
            "rP_is_O": curve.mul(r) is None,
            "r_minus_1P_not_O": curve.mul(r - 1) is not None,
            "walks": per_walk,
        }

    # clause evaluation
    clause1_detail = []
    clause2_detail = []
    clause3_detail = []
    for name, p, a, b, r, Px, Py in CURVES:
        w = results[name]["walks"]
        bf = w["B"]["fruitless_2cycle_trial_rate"]
        # Clause 1: naive B fruitless-cycle failure rate > 80% on every curve.
        # The trial-level fruitless 2-cycle rate is used here; the overall
        # no-k failure rate is reported alongside it.
        clause1_detail.append((name, bf > 0.80, bf, w["B"]["overall_failure_rate"]))
        cr = w["C"]["recovery_rate"]
        clause2_detail.append((name, cr >= 0.95, cr, w["C"]["overall_failure_rate"]))
        muC = w["C"]["mu"]
        sp = w["speedup_A_over_C"]
        clause3_detail.append((
            name,
            (0.95 <= muC <= 1.15) and (1.25 <= sp <= 1.55),
            muC,
            sp,
        ))

    def all_true(lst):
        return all(x[1] for x in lst)

    summary = {
        "ok": all_ok,
        "N_TRIALS": N_TRIALS,
        "S": S,
        "cap": CAP,
        "curves": results,
        "clause1_B_fruitless_2cycle_rate_gt_80pct_all_curves": all_true(clause1_detail),
        "clause2_C_recovery_ge_95pct_all_curves": all_true(clause2_detail),
        "clause3_C_mu_and_speedup_all_curves": all_true(clause3_detail),
        "clause1_detail": clause1_detail,
        "clause2_detail": clause2_detail,
        "clause3_detail": clause3_detail,
        "overall_outcome": "refutes"
        if not (all_true(clause1_detail) and all_true(clause2_detail) and all_true(clause3_detail))
        else "supports",
        "runtime_seconds": time.time() - t_start,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()