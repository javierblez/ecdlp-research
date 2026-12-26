#!/usr/bin/env python3
"""T-9556 deterministic pure-stdlib verifier (<60s).

X-only / negation-quotient barrier for prime-order ECDLP:

  (1) On G = <P> of prime order r (r odd), negation X |-> -X has no fixed
      point except O, so G \\ {O} splits into (r-1)/2 ±-orbits and the full
      quotient G / {+-1} has size (r+1)/2 = Theta(r).
  (2) Birthday bound on the ~r/2 storage classes is Theta(sqrt(r)) =
      Omega(sqrt(r)); x-only sqrt(2) compression is a constant-factor
      step/memory effect, NOT an exponent gain.
  (3) Plus/minus recovery formula: [a]P + Q = +-[b]P  <=>  n = +-b - a (mod r);
      both sign candidates are tested by unreduced [cand]P == Q, resolving the
      sign ambiguity at constant factor 2.
  (4) End-to-end mini negation-rho walk on a real curve confirms recovery.

Assumptions stated: uniform random walk, fixed-point-free negation (odd prime
order), prime-order subgroup, no auxiliary information. No o(sqrt(r)) or
general-ECDLP-break claim is made.

Prints a flat JSON object prefixed ECDLP_RESULT_JSON: on the final stdout line.
"""

import json
import math
import random


# ---------------------------------------------------------------------------
# Modular arithmetic helpers
# ---------------------------------------------------------------------------
def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def mod_sqrt(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    m = p - 1
    e = 0
    while m % 2 == 0:
        m //= 2
        e += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    c = pow(z, m, p)
    t = pow(a, m, p)
    r = pow(a, (m + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            i += 1
            tmp = (tmp * tmp) % p
        b = c
        for _ in range(e - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        t = (t * b * b) % p
        c = (b * b) % p
        e = i
    return r


def is_prime(n):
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


# ---------------------------------------------------------------------------
# Elliptic curve over F_p: y^2 = x^3 + a*x + b
# ---------------------------------------------------------------------------
class EC:
    __slots__ = ("p", "a", "b")

    def __init__(self, p, a, b):
        self.p, self.a, self.b = p, a % p, b % p

    def discriminant(self):
        return (4 * pow(self.a, 3, self.p) + 27 * pow(self.b, 2, self.p)) % self.p

    def on(self, P):
        if P is None:
            return True
        x, y = P
        return (y * y - (x * x * x + self.a * x + self.b)) % self.p == 0

    def neg(self, P):
        if P is None:
            return None
        x, y = P
        return (x, (-y) % self.p)

    def add(self, P, Q):
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + self.a) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, n, P):
        R = None
        Qq = P
        while n:
            if n & 1:
                R = self.add(R, Qq)
            Qq = self.add(Qq, Qq)
            n >>= 1
        return R

    def count_order(self):
        """#E(F_p) = 1 + sum_x (1 + legendre(x^3+a*x+b))."""
        total = 1  # point at infinity
        p = self.p
        for x in range(p):
            rhs = (x * x * x + self.a * x + self.b) % p
            total += 1 + legendre(rhs, p)
        return total


# ---------------------------------------------------------------------------
# Experiments
# ---------------------------------------------------------------------------
def find_prime_order_curve(p_lo, p_hi, need):
    """Find `need` curves (p,a,b,r) with prime order r, p in [p_lo, p_hi]."""
    found = []
    p = p_lo
    while p <= p_hi and len(found) < need:
        if is_prime(p):
            for (a, b) in ((1, 1), (1, 2), (2, 1), (2, 3), (1, 3), (3, 5),
                           (2, 5), (3, 1), (4, 1), (1, 4)):
                ec = EC(p, a, b)
                if ec.discriminant() == 0:
                    continue
                r = ec.count_order()
                if r > 2 and is_prime(r):
                    # find a generator P (any non-identity point has order r)
                    P = None
                    for x in range(p):
                        rhs = (x * x * x + a * x + b) % p
                        ys = mod_sqrt(rhs, p)
                        if ys is not None:
                            P = (x, ys)
                            break
                    if P is not None and ec.mul(r, P) is None:
                        found.append((p, a, b, r, P))
                        break
        p += 1
    return found


def run():
    random.seed(9556)
    violations = 0
    details = []

    # ---------------------------------------------------------------- main curve
    main = None
    for (p, a, b) in ((1048583, 1, 104),):
        ec = EC(p, a, b)
        if ec.discriminant() != 0:
            r = ec.count_order()
            if r > 2 and is_prime(r):
                P = None
                for x in range(p):
                    rhs = (x * x * x + a * x + b) % p
                    ys = mod_sqrt(rhs, p)
                    if ys is not None:
                        P = (x, ys)
                        break
                if P is not None and ec.mul(r, P) is None:
                    main = (p, a, b, r, ec, P)
                    break
    if main is None:
        raise RuntimeError("no main prime-order curve found")
    p, a, b, r, ec, P = main
    assert ec.mul(r, P) is None and r > 2 and is_prime(r)

    inv2 = pow(2, -1, r)

    # ------------------------------------------------- (1) quotient cardinality
    # Generate all points [k]P (P has prime order r, so these are all of G).
    points = []
    R = None
    for k in range(r):
        points.append(R)
        R = ec.add(R, P)
    assert all(ec.on(Pt) for Pt in points)
    assert points[0] is None  # [0]P = O

    # Negation fixed points inside G: only O.
    fixed = [Pt for Pt in points if Pt is not None and ec.neg(Pt) == Pt]
    assert len(fixed) == 0, fixed  # odd prime order -> no order-2 element

    # ±-classes keyed by x-coordinate (x(P) == x(-P)); O is its own class.
    classes = {}
    for Pt in points:
        key = None if Pt is None else Pt[0]
        classes.setdefault(key, []).append(Pt)
    n_classes = len(classes)                      # full quotient incl. {O}
    n_nonid_classes = n_classes - 1               # non-identity ±-classes
    assert n_classes == (r + 1) // 2, (n_classes, r)
    assert n_nonid_classes == (r - 1) // 2, (n_nonid_classes, r)
    # every non-identity class has exactly 2 members
    for key, members in classes.items():
        if key is None:
            assert len(members) == 1 and members[0] is None
        else:
            assert len(members) == 2, (key, members)
            assert ec.neg(members[0]) == members[1]

    # -------------------------------------------- (3) plus/minus recovery formula
    # [a]P + Q = [b]P    <=>    n = b - a (mod r)
    # [a]P + Q = -[b]P   <=>    n = -b - a (mod r)
    rec_checked = 0
    rec_ok = True
    for _ in range(200):
        n = random.randrange(1, r)
        aa = random.randrange(0, r)
        bb = random.randrange(0, r)
        Q = ec.mul(n, P)
        L = ec.add(ec.mul(aa, P), Q)  # [aa]P + Q = [aa + n]P
        cand_plus = (bb - aa) % r       # L = [bb]P  -> n = bb - aa
        cand_minus = (-bb - aa) % r     # L = -[bb]P -> n = -bb - aa
        plus_hits = ec.mul(cand_plus, P) == Q
        minus_hits = ec.mul(cand_minus, P) == Q
        L_eq_plus = L == ec.mul(bb, P)
        L_eq_minus = L == ec.neg(ec.mul(bb, P))
        rec_checked += 1
        if (L_eq_plus != plus_hits) or (L_eq_minus != minus_hits):
            rec_ok = False
            violations += 1
            details.append(("recover", n, aa, bb, L_eq_plus, plus_hits,
                            L_eq_minus, minus_hits))
            if len(details) > 6:
                break
    # exactly one of the two candidates is n when a collision holds (r odd);
    # rec_ok above verifies the equivalence for every iteration.

    # ------------------------------------------------- (4) end-to-end mini rho walk
    # State-dependent pseudo-random walks on the quotient (3-way partition by
    # x-coordinate). Multiple independent seeds are tried; a deterministic walk
    # can short-cycle for an unlucky start, so independent restarts are the
    # standard robustness device. On a negation collision R = -R0 recover
    # n = -(a + a0)/2 (mod r) and verify [n]P == Q unreduced. This is the
    # sign-ambiguity resolution: the quotient collision yields two candidates
    # n = +-b - a (mod r), both tested by unreduced scalar multiplication.
    n_secret = random.randrange(1, r)
    Q = ec.mul(n_secret, P)
    inv2 = pow(2, -1, r)
    rho_ok = False
    rho_n_rec = None
    rho_steps = 0
    rho_walks = 0
    rho_max_walks = 16
    rho_walk_cap = 6 * math.isqrt(r) + 64
    for seed in range(rho_max_walks):
        if rho_ok:
            break
        random.seed(9559 + seed)
        step_scalars = [random.randrange(1, r) for _ in range(3)]
        step_pts = [ec.mul(s, P) for s in step_scalars]
        seen = {}
        acc = Q             # [a]P + Q, a = 0
        acc_a = 0
        while rho_steps < rho_walk_cap * (seed + 1) and not rho_ok:
            key = acc[0]
            if key in seen:
                a0, R0 = seen[key]
                if acc != R0:  # non-trivial negation collision: acc = -R0
                    n_rec = (-(acc_a + a0) * inv2) % r
                    if ec.mul(n_rec, P) == Q:
                        rho_ok = True
                        rho_n_rec = n_rec
                        break
                # trivial collision (same point): keep the first occurrence
            else:
                seen[key] = (acc_a, acc)  # scalar, point
            part = acc[0] % 3
            acc = ec.add(acc, step_pts[part])
            acc_a = (acc_a + step_scalars[part]) % r
            rho_steps += 1
            rho_walks = seed + 1

    # -------------------------------------------- (2) birthday scaling on quotient
    # Uniform sampling over N = (r+1)/2 classes until first repeat.
    # Expected first collision ~ sqrt(pi*N/2) ~ 0.886*sqrt(r): constant factor.
    rho_ratios = []
    for r_use in sorted({r} | {rr for (_, _, _, rr, _) in find_prime_order_curve(500, 40000, 3)}):
        N = (r_use + 1) // 2
        trials = 400
        total = 0
        for _ in range(trials):
            seen_s = set()
            steps = 0
            while True:
                v = random.randrange(0, N)
                steps += 1
                if v in seen_s:
                    break
                seen_s.add(v)
            total += steps
        mean = total / trials
        rho_ratios.append((r_use, N, mean, mean / math.sqrt(r_use)))

    # The collision step must scale as a *constant* times sqrt(r): bounded away
    # from 0 and not shrinking -> Theta(sqrt(r)) = Omega(sqrt(r)), no o(sqrt(r)).
    ratios = [rr for (_, _, _, rr) in rho_ratios]
    min_ratio = min(ratios)
    max_ratio = max(ratios)
    birthday_ok = (min_ratio > 0.3) and (max_ratio < 2.0) and len(ratios) >= 2

    ok = (len(fixed) == 0 and n_nonid_classes == (r - 1) // 2
          and n_classes == (r + 1) // 2 and rec_ok and rho_ok and birthday_ok)
    if not rho_ok:
        violations += 1
        details.append(("rho", rho_steps, rho_n_rec, n_secret))
    if not birthday_ok:
        violations += 1
        details.append(("birthday", rho_ratios))

    result = {
        "ok": violations == 0,
        "violations": violations,
        "main_p": p,
        "main_r": r,
        "quotient_full_size": n_classes,
        "quotient_nonidentity_size": n_nonid_classes,
        "expected_nonidentity": (r - 1) // 2,
        "negation_fixed_points": len(fixed),
        "recovery_checks": rec_checked,
        "recovery_ok": rec_ok,
        "rho_steps": rho_steps,
        "rho_ok": rho_ok,
        "rho_recovered_n": rho_n_rec,
        "rho_secret_n": n_secret,
        "birthday_ratios": rho_ratios,
        "birthday_ok": birthday_ok,
        "details": details[:8],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result))


if __name__ == "__main__":
    run()
