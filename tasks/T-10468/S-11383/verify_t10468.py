#!/usr/bin/env python3
"""
T-10468 verification: Smart-type formal-group residue cocycle obstruction
and scalar pseudorandomness on non-anomalous prime-order E(F_p).

Verifies:
(1) Exact prime order r = |E(F_p)| != p for all 12 deterministic curves (a=1, minimal b>=1).
(2) 0 violations of odd symmetry L(-P) == -L(P) mod p over all r-1 points.
(3) 0 violations of the exact cocycle identity
    L(P+Q) - L(P) - L(Q) == r * (t(c(P,Q))/p) mod p
    over 200 deterministic non-canceling pairs (P, Q) per curve.
(4) z_lin, pooled Stouffer Z_lin, and M_p for all 12 curves.
    Checks |z_lin| <= 3.5, |Z_lin| <= 2.5, M_p <= 4.5.

Pure Python, <90s.
"""

import math
import cmath
import json
import sys

PRIMES = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]
A = 1
NUM_COCYCLE_PAIRS = 200


# ---------------------------------------------------------------------------
# Number theory
# ---------------------------------------------------------------------------
def legendre_symbol(a, p):
    a %= p
    if a == 0:
        return 0
    ls = pow(a, (p - 1) // 2, p)
    return -1 if ls == p - 1 else 1


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre_symbol(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        exp = 1 << (m - i - 1)
        b = pow(c, exp, p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p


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


# ---------------------------------------------------------------------------
# Elliptic curve over F_p
# ---------------------------------------------------------------------------
class ECfp:
    def __init__(self, p, a, b):
        self.p = p
        self.a = a % p
        self.b = b % p

    def add(self, P, Q):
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
            lam = (3 * x1 * x1 + self.a) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k, P):
        if k == 0:
            return None
        if k < 0:
            return self.mul(-k, (P[0], (-P[1]) % self.p))
        result = None
        addend = P
        while k > 0:
            if k & 1:
                result = self.add(result, addend)
            addend = self.add(addend, addend)
            k >>= 1
        return result

    def find_affine_points(self):
        points = []
        p = self.p
        for x in range(p):
            rhs = (pow(x, 3, p) + self.a * x + self.b) % p
            if rhs == 0:
                points.append((x, 0))
            else:
                ls = legendre_symbol(rhs, p)
                if ls == 1:
                    y = tonelli_shanks(rhs, p)
                    points.append((x, y))
                    points.append((x, p - y))
        return points

    def order(self):
        return len(self.find_affine_points()) + 1  # +1 for point at infinity


# ---------------------------------------------------------------------------
# Elliptic curve over Z/p^2Z (affine points, plus E_1 via t/p)
# ---------------------------------------------------------------------------
class ECp2:
    def __init__(self, p, a, b):
        self.p = p
        self.p2 = p * p
        self.a = a % self.p2
        self.b = b % self.p2
        self.O = None  # point at infinity

    def hensel_lift(self, x, y):
        """Lift (x, y) over F_p to (x, y_tilde) over Z/p^2Z with x in [0,p-1]."""
        rhs = (pow(x, 3, self.p2) + self.a * x + self.b - pow(y, 2, self.p2)) % self.p2
        # rhs ≡ 0 (mod p), so rhs // p is an integer
        k = (rhs // self.p) % self.p
        u = (k * pow(2 * y, -1, self.p)) % self.p
        y_tilde = (y + self.p * u) % self.p2
        return (x % self.p2, y_tilde)

    def add_affine(self, P1, P2):
        """Add two affine points over Z/p^2Z.

        Returns:
          None                      -> O
          (x3, y3)                  -> regular affine point
          ('E1', t_over_p)          -> point in E_1, where t_over_p = t/p mod p
        """
        if P1 is None:
            return P2
        if P2 is None:
            return P1
        x1, y1 = P1
        x2, y2 = P2
        if x1 == x2:
            if (y1 + y2) % self.p2 == 0:
                return None  # exact negation -> O
            if y1 == y2:
                # doubling; 2y is a unit since y != 0 mod p (odd prime order)
                lam = (3 * x1 * x1 + self.a) * pow(2 * y1, -1, self.p2) % self.p2
                x3 = (lam * lam - 2 * x1) % self.p2
                y3 = (lam * (x1 - x3) - y1) % self.p2
                return (x3, y3)
            else:
                # x1 == x2 mod p^2 but y1 != y2 mod p^2.
                # Since same x over F_p means y1 ≡ ±y2 mod p, and y1 != y2 mod p^2,
                # we have y1 ≡ -y2 mod p but not mod p^2 -> P1 ≡ -P2 mod p -> E_1.
                u = 0  # x2 - x1 == 0 mod p^2, so u = 0 mod p
                dy = (y2 - y1) % self.p2
                t_over_p = (u * pow(dy % self.p, -1, self.p)) % self.p
                return ('E1', t_over_p)
        else:
            dx = (x2 - x1) % self.p2
            if dx % self.p == 0:
                # x1 ≡ x2 mod p but not mod p^2
                dy = (y2 - y1) % self.p2
                if dy % self.p == 0:
                    # P1 ≡ P2 mod p but not mod p^2 -> doubling-like with correction.
                    # This shouldn't arise in our usage (we never add a point to
                    # itself mod p except via doubling, which is handled above).
                    raise ValueError("P1 ≡ P2 mod p but not mod p^2: unhandled case")
                else:
                    # P1 ≡ -P2 mod p -> result in E_1
                    u = (dx // self.p) % self.p
                    t_over_p = (u * pow(dy % self.p, -1, self.p)) % self.p
                    return ('E1', t_over_p)
            else:
                lam = ((y2 - y1) % self.p2) * pow(dx, -1, self.p2) % self.p2
                x3 = (lam * lam - x1 - x2) % self.p2
                y3 = (lam * (x1 - x3) - y1) % self.p2
                return (x3, y3)

    def add_result(self, R1, R2):
        """Add two results where each is None (O), (x,y) affine, or int (E_1 t/p)."""
        if R1 is None:
            return R2
        if R2 is None:
            return R1
        if isinstance(R1, int) and isinstance(R2, int):
            # Both in E_1: formal group is additive to O(p^2) since t1*t2 ∈ p^2Z/p^2Z = 0
            return (R1 + R2) % self.p
        if isinstance(R1, int) or isinstance(R2, int):
            # E_1 + regular -> regular (translation). Handle via projective/formal group.
            # This case does not arise in our usage pattern.
            raise ValueError("E_1 + regular addition not implemented")
        # Both affine
        res = self.add_affine(R1, R2)
        if isinstance(res, tuple) and len(res) == 2 and res[0] == 'E1':
            return res[1]  # convert ('E1', t_over_p) -> t_over_p (int)
        return res

    def scalar_mul(self, k, P):
        """Compute [k]P over Z/p^2Z via double-and-add.

        Returns None (O), (x,y) affine, or int (E_1 t/p).
        """
        if k == 0:
            return None
        if k < 0:
            return self.scalar_mul(-k, (P[0], (-P[1]) % self.p2))
        result = None
        addend = P
        while k > 0:
            if k & 1:
                result = self.add_result(result, addend)
            addend = self.add_result(addend, addend)
            k >>= 1
        return result

    def compute_L(self, P_tilde, r):
        """Compute L(P) = t([r] P̃) / p mod p for Hensel lift P̃.

        [r] P̃ ∈ E_1 since r*P = O mod p. Returns t/p mod p (an int mod p).
        """
        rP = self.scalar_mul(r, P_tilde)
        if isinstance(rP, int):
            return rP % self.p
        elif rP is None:
            return 0
        else:
            raise ValueError(f"[r]P̃ is a regular point, unexpected for r*P=O mod p")


# ---------------------------------------------------------------------------
# Statistics
# ---------------------------------------------------------------------------
def pearson_z_lin(x_vals, y_vals):
    """z_lin = rho * sqrt(n - 2) (no division by sqrt(1-rho^2))."""
    n = len(x_vals)
    if n < 2:
        return float('nan')
    mean_x = sum(x_vals) / n
    mean_y = sum(y_vals) / n
    num = sum((x - mean_x) * (y - mean_y) for x, y in zip(x_vals, y_vals))
    den_x = math.sqrt(sum((x - mean_x) ** 2 for x in x_vals))
    den_y = math.sqrt(sum((y - mean_y) ** 2 for y in y_vals))
    if den_x == 0 or den_y == 0:
        return float('nan')
    rho = num / (den_x * den_y)
    return rho * math.sqrt(n - 2)


def stouffer_z(z_scores):
    """Pooled Stouffer Z = sum(z_i) / sqrt(m)."""
    m = len(z_scores)
    return sum(z_scores) / math.sqrt(m)


def norm_cdf(x):
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


def max_additive_char_sum(L_vals, p, r):
    """M_p = max_{1<=c<=p-1} (r-1)^(-1/2) |sum_{k=1}^{r-1} exp(2πi c L(k)/p)|."""
    n = r - 1
    best = 0.0
    for c in range(1, p):
        s = 0j
        for k in range(1, r):
            s += cmath.exp(2j * math.pi * c * L_vals[k] / p)
        val = abs(s) / math.sqrt(n)
        if val > best:
            best = val
    return best


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main():
    results = []
    all_z_lin = []

    for p in PRIMES:
        print(f"\n{'='*60}")
        print(f"Curve over F_{p}: y^2 = x^3 + x + b")
        print(f"{'='*60}")

        # Find minimal b >= 1 with prime order r != p
        ec_fp = ECfp(p, A, 1)
        b_found = None
        r_found = None
        for b in range(1, 1000):
            ec = ECfp(p, A, b)
            r = ec.order()
            if is_prime(r) and r != p:
                b_found = b
                r_found = r
                break
        if b_found is None:
            print(f"  FAIL: no suitable b found for p={p}")
            return False
        print(f"  b = {b_found}, r = |E(F_p)| = {r_found}, r != p: {r_found != p}")

        ec = ECfp(p, A, b_found)
        ec_p2 = ECp2(p, A, b_found)
        ec_p2.r = r_found  # for compute_L

        # All affine points over F_p
        points_fp = ec.find_affine_points()
        assert len(points_fp) == r_found - 1, f"Expected {r_found-1} points, got {len(points_fp)}"

        # Generator P_0: minimal x >= 0, minimal y in [0, p-1]
        points_sorted = sorted(points_fp, key=lambda pt: (pt[0], pt[1]))
        P0 = points_sorted[0]
        print(f"  Generator P_0 = {P0} (minimal x={P0[0]}, y={P0[1]})")

        # Verify P_0 has order r
        check = ec.mul(r_found, P0)
        assert check is None, f"P_0 does not have order r"
        print(f"  [r]P_0 = O: confirmed (order of P_0 is {r_found})")

        # Hensel lifts of all points, indexed by (x, y) over F_p
        lifts = {}
        for (x, y) in points_fp:
            lifts[(x, y)] = ec_p2.hensel_lift(x, y)

        # Compute L(P) for all points
        # L(P) = t([r] P̃) / p mod p
        L = {}
        for (x, y) in points_fp:
            P_tilde = lifts[(x, y)]
            L[(x, y)] = ec_p2.compute_L(P_tilde, r_found)
        print(f"  Computed L(P) for all {len(L)} points")

        # (1) Odd symmetry: L(-P) == -L(P) mod p for all P
        odd_violations = 0
        for (x, y) in points_fp:
            neg = (x, (-y) % p)
            lhs = L[(x, y)]
            rhs = (-L[neg]) % p
            if lhs != rhs:
                odd_violations += 1
        print(f"  Odd symmetry violations: {odd_violations} (need 0)")
        assert odd_violations == 0, f"Odd symmetry failed with {odd_violations} violations"

        # (2) Cocycle identity over 200 deterministic non-canceling pairs
        # Generate deterministic pairs: use first 200 pairs from sorted ordering
        pairs = []
        count = 0
        for i, P in enumerate(points_fp):
            for j, Q in enumerate(points_fp):
                if count >= NUM_COCYCLE_PAIRS:
                    break
                # Non-canceling: Q != -P, P != O, Q != O
                if Q == (P[0], (-P[1]) % p):
                    continue
                pairs.append((P, Q))
                count += 1
            if count >= NUM_COCYCLE_PAIRS:
                break

        cocycle_violations = 0
        for P, Q in pairs:
            P_plus_Q = ec.add(P, Q)
            # P_plus_Q should not be None (non-canceling ensures P+Q != O)
            assert P_plus_Q is not None, "Unexpected O in cocycle pair"
            xpq, ypq = P_plus_Q

            L_PQ = L[(xpq, ypq)]
            L_P = L[P]
            L_Q = L[Q]
            lhs = (L_PQ - L_P - L_Q) % p

            # Compute c(P,Q) = P̃ + Q̃ - (P+Q)̃ in E_1, then t(c)/p mod p
            P_tilde = lifts[P]
            Q_tilde = lifts[Q]
            PQ_tilde = lifts[(xpq, ypq)]
            # S = -(P+Q)̃ = (x_pq, -y_pq_tilde mod p^2)
            S = (xpq, (-ypq) % (p * p))
            R = ec_p2.add_affine(P_tilde, Q_tilde)
            # R should be regular (P+Q != O mod p)
            if isinstance(R, tuple) and R[0] == 'E1':
                print(f"    WARNING: P̃+Q̃ is in E_1 for non-canceling pair, unexpected")
                # Should not happen
                cocycle_violations += 1
                continue
            # c = R + S where R ≡ -S (mod p) -> E_1
            c = ec_p2.add_affine(R, S)
            if c is None:
                t_c_over_p = 0
            elif isinstance(c, tuple) and c[0] == 'E1':
                t_c_over_p = c[1]
            else:
                print(f"    WARNING: c(P,Q) is regular, unexpected")
                cocycle_violations += 1
                continue

            rhs = (-r_found * t_c_over_p) % p
            if lhs != rhs:
                cocycle_violations += 1

        print(f"  Cocycle identity violations: {cocycle_violations} / {NUM_COCYCLE_PAIRS} (need 0)")
        assert cocycle_violations == 0, f"Cocycle failed with {cocycle_violations} violations"

        # (3) Statistical tests on L([k]P_0) for k = 1, ..., (r-1)/2
        half = (r_found - 1) // 2
        k_vals = list(range(1, half + 1))
        L_vals = {}
        for k in k_vals:
            kP = ec.mul(k, P0)
            L_vals[k] = L[kP]
        # Also for M_p: all k = 1, ..., r-1
        L_all = {}
        for k in range(1, r_found):
            kP = ec.mul(k, P0)
            L_all[k] = L[kP]

        # z_lin
        z_lin = pearson_z_lin(k_vals, [L_vals[k] for k in k_vals])
        print(f"  z_lin = {z_lin:.6f} (|z_lin| <= 3.5: {abs(z_lin) <= 3.5})")
        assert abs(z_lin) <= 3.5, f"z_lin = {z_lin} exceeds 3.5"

        # M_p
        M_p = max_additive_char_sum(L_all, p, r_found)
        print(f"  M_p = {M_p:.6f} (M_p <= 4.5: {M_p <= 4.5})")
        assert M_p <= 4.5, f"M_p = {M_p} exceeds 4.5"

        results.append({
            'p': p,
            'b': b_found,
            'r': r_found,
            'P0': P0,
            'z_lin': z_lin,
            'M_p': M_p,
            'odd_violations': odd_violations,
            'cocycle_violations': cocycle_violations,
            'num_cocycle_pairs': NUM_COCYCLE_PAIRS,
        })
        all_z_lin.append(z_lin)

    # Pooled Stouffer
    Z_lin = stouffer_z(all_z_lin)
    print(f"\n{'='*60}")
    print(f"POOLED STOUFFER Z_lin = {Z_lin:.6f} (|Z_lin| <= 2.5: {abs(Z_lin) <= 2.5})")
    print(f"Individual z_lin values: {[f'{z:.4f}' for z in all_z_lin]}")
    assert abs(Z_lin) <= 2.5, f"Pooled Stouffer Z_lin = {Z_lin} exceeds 2.5"

    print(f"\n{'='*60}")
    print("ALL CRITERIA PASSED")
    print(f"{'='*60}")

    # Save results
    output = {
        'curves': results,
        'z_lin_values': all_z_lin,
        'pooled_Z_lin': Z_lin,
        'all_passed': True,
    }
    with open('/workspace/T-10468/results.json', 'w') as f:
        json.dump(output, f, indent=2)

    return True


if __name__ == '__main__':
    ok = main()
    sys.exit(0 if ok else 1)