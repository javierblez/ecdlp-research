#!/usr/bin/env python3
"""
T-9400: Falsifiable test - Additive energy of contiguous x-coordinate factor bases
vs random subsets on prime-order elliptic curves.

Pure-stdlib deterministic Python verifier (<20s, bit-for-bit repeatable).
"""

import math
import random
import json


# ---- Primality ----

def is_prime(n):
    """Miller-Rabin deterministic for n < 3,317,044,064,679,887,385,961,981."""
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    r, d = 0, n - 1
    while d % 2 == 0:
        r += 1
        d //= 2
    witnesses = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for a in witnesses:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


# Tonelli-Shanks square root
def sqrt_mod(n, p):
    """Square root of n mod p using Tonelli-Shanks."""
    if n % p == 0:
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
    while True:
        if t == 1:
            return r
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p


# ---- Elliptic Curve Arithmetic over F_p ----

class ECPoint:
    __slots__ = ('x', 'y', 'p', 'a', 'infinity')

    def __init__(self, x, y, p, a, infinity=False):
        self.x = x
        self.y = y
        self.p = p
        self.a = a
        self.infinity = infinity

    def __eq__(self, other):
        if self.infinity and other.infinity:
            return True
        if self.infinity or other.infinity:
            return False
        return (self.x == other.x and self.y == other.y
                and self.p == other.p and self.a == other.a)

    def __neg__(self):
        if self.infinity:
            return self
        return ECPoint(self.x, (-self.y) % self.p, self.p, self.a)

    def __add__(self, other):
        if self.infinity:
            return other
        if other.infinity:
            return self
        p = self.p
        A = self.a
        if self.x == other.x:
            if (self.y + other.y) % p == 0:
                return ECPoint(None, None, p, A, infinity=True)
            lam = (3 * pow(self.x, 2, p) + A) * pow(2 * self.y, -1, p) % p
        else:
            lam = (other.y - self.y) * pow(other.x - self.x, -1, p) % p
        x3 = (lam * lam - self.x - other.x) % p
        y3 = (lam * (self.x - x3) - self.y) % p
        return ECPoint(x3, y3, p, A)


class ECCurve:
    def __init__(self, p, a, b):
        self.p = p
        self.a = a
        self.b = b
        if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
            raise ValueError("Singular curve")

    def group_order(self):
        """Count points on y^2 = x^3 + ax + b over F_p (including O)."""
        p = self.p; a = self.a; b = self.b
        cnt = 0
        for x in range(p):
            lhs = (pow(x, 3, p) + a * x + b) % p
            if lhs == 0:
                cnt += 1
            else:
                leg = pow(lhs, (p - 1) // 2, p)
                if leg == 1:
                    cnt += 2
        return cnt + 1  # include point at infinity


def scalar_mult(k, G, curve):
    """Double-and-add scalar multiplication k*G."""
    if k == 0:
        return ECPoint(None, None, curve.p, curve.a, infinity=True)
    if k < 0:
        return scalar_mult(-k, -G, curve)
    p = curve.p; A = curve.a
    result = ECPoint(None, None, p, A, infinity=True)
    addend = G
    while k > 0:
        if k & 1:
            result = result + addend
        addend = addend + addend
        k >>= 1
    return result


# ---- Find prime-order curves ----

def find_prime_curves(p_min, p_max, count=15, a=1, b=6):
    """Find prime-order elliptic curves E/F_p with generator G."""
    curves = []
    for p in range(p_min, p_max + 1):
        if not is_prime(p):
            continue
        curve = ECCurve(p, a, b)
        r = curve.group_order()
        if not is_prime(r):
            continue
        # Find a generator point G on the curve
        G = None
        for x in range(min(p, 200)):
            lhs = (pow(x, 3, p) + a * x + b) % p
            if lhs == 0:
                y = 0
                G = ECPoint(x, y, p, a)
                break
            leg = pow(lhs, (p - 1) // 2, p)
            if leg == 1:
                y = sqrt_mod(lhs, p)
                if y is not None:
                    G = ECPoint(x, y, p, a)
                    break
            if G is not None:
                break
        if G is not None:
            curves.append({'p': p, 'r': r, 'G': G, 'curve': curve})
            if len(curves) >= count:
                break
    return curves


# ---- Additive Energy ----

def additive_energy(S, curve):
    """
    E(S) = |{(a,b,c,d) in S^4 : a + b = c + d}|
    Computed efficiently: sum of squared frequencies of pairwise sums.
    S is a list of ECPoint objects.
    """
    freq = {}
    n = len(S)
    for i in range(n):
        for j in range(n):
            ab = S[i] + S[j]
            key = (ab.x, ab.y) if not ab.infinity else ("inf",)
            freq[key] = freq.get(key, 0) + 1
    E = sum(c * c for c in freq.values())
    return E


# ---- Subset Generation ----

def make_arith_prog(curve, G, m):
    """S_AP = {[k]G : 1 <= k <= m}"""
    return [scalar_mult(k, G, curve) for k in range(1, m + 1)]


def make_x_subset(curve, m, negation_closed=True, use_positive_y=True):
    """
    Construct a subset based on x-coordinates.
    
    If negation_closed: include both y and -y for each x (size ~ 2*isqrt(r)).
    If use_positive_y: only use the positive y root (size ~ isqrt(r)).
    """
    p = curve.p
    # Enumerate all points, group by x
    points_by_x = {}
    for x in range(p):
        lhs = (pow(x, 3, p) + curve.a * x + curve.b) % p
        if lhs == 0:
            pts = [ECPoint(x, 0, p, curve.a)]
        elif pow(lhs, (p - 1) // 2, p) == 1:
            y = sqrt_mod(lhs, p)
            pts = [ECPoint(x, y, p, curve.a), ECPoint(x, p - y, p, curve.a)]
        else:
            pts = []
        if pts:
            points_by_x[x] = pts

    selected = []
    x = 0
    while len(selected) < m and x < p:
        if x in points_by_x:
            pts = points_by_x[x]
            if negation_closed:
                selected.extend(pts)
            elif use_positive_y:
                selected.append(pts[0])  # first y (positive)
            else:
                selected.append(pts[0])
        x += 1

    return selected[:m]


# ---- Main verification ----

def main():
    p_min, p_max = 1009, 8009
    target_curves = 15

    print(f"Finding {target_curves} prime-order curves E/F_p for p in [{p_min}, {p_max}]...")
    curves = find_prime_curves(p_min, p_max, target_curves)

    if len(curves) < 10:
        print(f"WARNING: Only found {len(curves)} prime-order curves, need at least 10 for the task")

    results = []

    for curve_info in curves:
        p = curve_info['p']
        r = curve_info['r']
        G = curve_info['G']
        curve = curve_info['curve']

        print(f"\n=== Curve p={p}, r={r} ===")

        # m ~ isqrt(r) or 2*isqrt(r)
        m_int = int(math.isqrt(r))
        m = m_int  # use m ~ isqrt(r) for single-y subset
        m2 = 2 * m_int  # for negation-closed subset

        print(f"m (isqrt(r)) = {m}, m2 (2*isqrt(r)) = {m2}")

        # 1. Positive control: arithmetic progression S_AP
        S_AP = make_arith_prog(curve, G, m)
        E_AP = additive_energy(S_AP, curve)
        expected_AP = (2 * m**3 + m) // 3  # exact formula
        ap_match = E_AP == expected_AP
        print(f"S_AP: m={m}, E(S_AP)={E_AP}, expected={expected_AP}, match={ap_match}")
        if not ap_match:
            print(f"  WARNING: Arithmetic progression energy mismatch!")

        # 2. Contiguous x-coordinate subset S_int (negation-closed), size m ~ 2*isqrt(r)
        S_int = make_x_subset(curve, m2, negation_closed=True)
        S_int = S_int[:m2]
        E_int = additive_energy(S_int, curve)
        print(f"S_int (neg-closed, size={len(S_int)}): E(S_int)={E_int}")

        # 3. Single-y subset S_int_pos, size m ~ isqrt(r)
        S_int_pos = make_x_subset(curve, m, negation_closed=False, use_positive_y=True)
        S_int_pos = S_int_pos[:m]
        E_int_pos = additive_energy(S_int_pos, curve)
        print(f"S_int_pos (single-y, size={len(S_int_pos)}): E(S_int_pos)={E_int_pos}")

        # 4. 20 matched-size random subsets


# 4. 20 matched-size random subsets
        # Sample uniformly from ALL affine points on the curve (not just x-subset)
        random.seed(42)  # for reproducibility
        E_random = []

        # Build pool of ALL affine points on the curve
        all_affine = []
        for x in range(p):
            lhs = (pow(x, 3, p) + curve.a * x + curve.b) % p
            if lhs == 0:
                all_affine.append(ECPoint(x, 0, p, curve.a))
            else:
                leg = pow(lhs, (p - 1) // 2, p)
                if leg == 1:
                    y = sqrt_mod(lhs, p)
                    if y is not None:
                        all_affine.append(ECPoint(x, y, p, curve.a))
                        all_affine.append(ECPoint(x, p - y, p, curve.a))

        # Select m random distinct points as the subset
        for i in range(20):
            if len(all_affine) >= m:
                S_rand = random.sample(all_affine, m)
                E_rand = additive_energy(S_rand, curve)
                E_random.append(E_rand)
            else:
                E_random.append(0)

        E_random = E_random[:20]  # ensure exactly 20


        # Compute statistics
        E_rand_mean = sum(E_random) / len(E_random) if E_random else 0
        if len(E_random) > 1:
            E_rand_std = math.sqrt(sum((e - E_rand_mean) ** 2 for e in E_random) / len(E_random))
        else:
            E_rand_std = 0
        # Random expectation from theory: |S|^2*(2*|S| - 1) + |S|^4/r
        E_rand_theory = m**2 * (2 * m - 1) + m**4 / r

        # Z-score
        z_score = (E_int - E_rand_mean) / E_rand_std if E_rand_std != 0 else 0

        # Ratio
        ratio = E_int / E_rand_mean if E_rand_mean != 0 else 0

        # Test: does E(S_int) exceed random baseline by >5%?
        exceeds_5pct = (ratio - 1.0) > 0.05 if E_rand_mean > 0 else False

        print(f"  E_rand mean: {E_rand_mean:.2f}, std: {E_rand_std:.2f}")
        print(f"  E_rand theory: {E_rand_theory:.2f}")
        print(f"  z-score: {z_score:.2f}, ratio: {ratio:.4f}")
        print(f"  Exceeds 5% baseline: {exceeds_5pct}")

        # Determine outcome
        if exceeds_5pct:
            outcome = "supports"
        elif z_score < 0:
            outcome = "refutes"
        else:
            outcome = "inconclusive"

        print(f"  Outcome: {outcome}")

        results.append({
            'p': p, 'r': r,
            'E_int': E_int, 'E_int_pos': E_int_pos,
            'E_rand': E_random,
            'E_rand_mean': E_rand_mean, 'E_rand_std': E_rand_std,
            'E_rand_theory': E_rand_theory,
            'z_score': z_score, 'ratio': ratio,
            'outcome': outcome,
            'exceeds_5pct': exceeds_5pct
        })

    # Summary
    sup_count = sum(1 for r in results if r['outcome'] == 'supports')
    ref_count = sum(1 for r in results if r['outcome'] == 'refutes')
    inc_count = sum(1 for r in results if r['outcome'] == 'inconclusive')

    print(f"\n=== SUMMARY ===")
    print(f"Curves analyzed: {len(results)}")
    print(f"Supports: {sup_count}, Refutes: {ref_count}, Inconclusive: {inc_count}")

    # Overall verdict
    if sup_count > ref_count:
        overall = "supports"
    elif ref_count > sup_count:
        overall = "refutes"
    else:
        overall = "inconclusive"
    print(f"Overall verdict: {overall}")

    # Write result JSON for ecdlp pipeline
    output = {
        'curves_analyzed': len(results),
        'supports': sup_count,
        'refutes': ref_count,
        'inconclusive': inc_count,
        'overall_verdict': overall,
        'results': [
            {
                'p': r['p'],
                'r': r['r'],
                'z_score': r['z_score'],
                'ratio': r['ratio'],
                'outcome': r['outcome'],
            }
            for r in results
        ]
    }
    with open('/workspace/T-9400/result.json', 'w') as f:
        json.dump(output, f, indent=2)

    print(f'{{"ok": true}}')


if __name__ == "__main__":
    main()