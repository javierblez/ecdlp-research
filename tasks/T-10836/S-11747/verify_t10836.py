#!/usr/bin/env python3
"""
Verification script for T-10836: Mixed selective jet differences leak only at exact principal-divisor boundary.

This implementation computes actual jet kernel dimensions by constructing the restriction matrix
and computing its kernel dimension over F_p, then compares with Riemann-Roch + principal prediction.
"""

import sys
import json
import itertools
from typing import List, Tuple, Dict, Optional, Set

# ============================================================
# Finite Field Arithmetic
# ============================================================

class Fp:
    __slots__ = ('p',)
    def __init__(self, p: int):
        self.p = p
    
    def add(self, a: int, b: int) -> int:
        s = a + b
        if s >= self.p:
            s -= self.p
        return s
    
    def sub(self, a: int, b: int) -> int:
        s = a - b
        if s < 0:
            s += self.p
        return s
    
    def mul(self, a: int, b: int) -> int:
        return (a * b) % self.p
    
    def inv(self, a: int) -> int:
        return pow(a, self.p - 2, self.p)
    
    def neg(self, a: int) -> int:
        return (self.p - a) % self.p
    
    def eq(self, a: int, b: int) -> bool:
        return a == b

# ============================================================
# Elliptic Curve Arithmetic
# ============================================================

class ECPoint:
    __slots__ = ('x', 'y', 'inf')
    def __init__(self, x: int = 0, y: int = 0, inf: bool = True):
        self.x = x
        self.y = y
        self.inf = inf
    
    @staticmethod
    def infinity() -> 'ECPoint':
        return ECPoint(0, 0, True)
    
    @staticmethod
    def from_affine(x: int, y: int) -> 'ECPoint':
        return ECPoint(x, y, False)
    
    def copy(self) -> 'ECPoint':
        return ECPoint(self.x, self.y, self.inf)
    
    def __eq__(self, other: 'ECPoint') -> bool:
        if self.inf and other.inf:
            return True
        if self.inf or other.inf:
            return False
        return self.x == other.x and self.y == other.y
    
    def __repr__(self) -> str:
        if self.inf:
            return "O"
        return f"({self.x}, {self.y})"


class EllipticCurve:
    def __init__(self, p: int, a: int, b: int, Gx: int, Gy: int, N: int):
        self.fp = Fp(p)
        self.p = p
        self.a = a % p
        self.b = b % p
        self.G = ECPoint.from_affine(Gx % p, Gy % p)
        self.N = N
        # Verify G is on curve
        lhs = (Gy * Gy) % p
        rhs = (Gx * Gx * Gx + a * Gx + b) % p
        assert lhs == rhs, f"Generator not on curve: {lhs} != {rhs}"
        # Verify N*G = O
        NG = self.scalar_mul(self.G, N)
        assert NG.inf, f"N*G != O: {NG}"
    
    def on_curve(self, P: ECPoint) -> bool:
        if P.inf:
            return True
        lhs = (P.y * P.y) % self.p
        rhs = (P.x * P.x * P.x + self.a * P.x + self.b) % self.p
        return lhs == rhs
    
    def neg(self, P: ECPoint) -> ECPoint:
        if P.inf:
            return ECPoint.infinity()
        return ECPoint.from_affine(P.x, self.fp.neg(P.y))
    
    def add(self, P: ECPoint, Q: ECPoint) -> ECPoint:
        if P.inf:
            return Q.copy()
        if Q.inf:
            return P.copy()
        if P.x == Q.x:
            if (P.y + Q.y) % self.p == 0:
                return ECPoint.infinity()
            return self.double(P)
        lam = self.fp.mul(self.fp.sub(Q.y, P.y), self.fp.inv(self.fp.sub(Q.x, P.x)))
        x3 = self.fp.sub(self.fp.sub(self.fp.mul(lam, lam), P.x), Q.x)
        y3 = self.fp.sub(self.fp.mul(lam, self.fp.sub(P.x, x3)), P.y)
        return ECPoint.from_affine(x3, y3)
    
    def double(self, P: ECPoint) -> ECPoint:
        if P.inf:
            return ECPoint.infinity()
        if P.y == 0:
            return ECPoint.infinity()
        num = self.fp.add(self.fp.mul(3, self.fp.mul(P.x, P.x)), self.a)
        den = self.fp.add(P.y, P.y)
        lam = self.fp.mul(num, self.fp.inv(den))
        x3 = self.fp.sub(self.fp.sub(self.fp.mul(lam, lam), P.x), P.x)
        y3 = self.fp.sub(self.fp.mul(lam, self.fp.sub(P.x, x3)), P.y)
        return ECPoint.from_affine(x3, y3)
    
    def scalar_mul(self, P: ECPoint, k: int) -> ECPoint:
        k = k % self.N
        if k < 0:
            k += self.N
        if k == 0 or P.inf:
            return ECPoint.infinity()
        result = ECPoint.infinity()
        addend = P.copy()
        while k > 0:
            if k & 1:
                result = self.add(result, addend)
            addend = self.double(addend)
            k >>= 1
        return result
    
    def multi_scalar_mul(self, scalars: List[int]) -> List[ECPoint]:
        return [self.scalar_mul(self.G, n) for n in scalars]


# ============================================================
# Polynomial Arithmetic over F_p
# ============================================================

def poly_trim(p: List[int]) -> List[int]:
    i = len(p) - 1
    while i >= 0 and p[i] == 0:
        i -= 1
    return p[:i+1]

def poly_add(p: List[int], q: List[int], fp: Fp) -> List[int]:
    n = max(len(p), len(q))
    res = [0] * n
    for i in range(len(p)):
        res[i] = fp.add(res[i], p[i])
    for i in range(len(q)):
        res[i] = fp.add(res[i], q[i])
    return poly_trim(res)

def poly_sub(p: List[int], q: List[int], fp: Fp) -> List[int]:
    n = max(len(p), len(q))
    res = [0] * n
    for i in range(len(p)):
        res[i] = fp.add(res[i], p[i])
    for i in range(len(q)):
        res[i] = fp.sub(res[i], q[i])
    return poly_trim(res)

def poly_mul(p: List[int], q: List[int], fp: Fp) -> List[int]:
    if not p or not q:
        return []
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            if b == 0:
                continue
            res[i + j] = fp.add(res[i + j], fp.mul(a, b))
    return poly_trim(res)

def poly_scalar_mul(p: List[int], c: int, fp: Fp) -> List[int]:
    if c == 0:
        return []
    return [fp.mul(c, a) for a in p]

def poly_eval(p: List[int], x: int, fp: Fp) -> int:
    res = 0
    for c in reversed(p):
        res = fp.add(fp.mul(res, x), c)
    return res

def poly_pow(p: List[int], e: int, fp: Fp) -> List[int]:
    result = [1]
    base = p
    while e > 0:
        if e & 1:
            result = poly_mul(result, base, fp)
        base = poly_mul(base, base, fp)
        e >>= 1
    return result


# ============================================================
# Jet Space Computation
# ============================================================

class JetSpace:
    """
    Computes jet restriction matrices for elliptic curves.
    
    For a point P = (x0, y0) with y0 != 0 (not 2-torsion), local parameter t = x - x0.
    Then y = y0 + y1*t + y2*t^2 + ... where y1 = (3x0^2 + a) / (2y0), etc.
    We can compute Taylor expansions of basis functions 1, x, y, x^2, xy, x^3, x^2y, ...
    """
    
    def __init__(self, ec: EllipticCurve):
        self.ec = ec
        self.fp = ec.fp
    
    def taylor_expand_at_point(self, P: ECPoint, max_order: int) -> Tuple[List[int], List[List[int]]]:
        """
        Returns (x_expansion, y_expansion) where:
        x = x0 + t  (so x_expansion = [x0, 1, 0, 0, ...])
        y = y0 + y1*t + y2*t^2 + ... up to order max_order-1
        y_expansion[k] = coefficient of t^k
        """
        fp = self.fp
        x0 = P.x
        y0 = P.y
        
        # x = x0 + t
        x_exp = [x0, 1] + [0] * (max_order - 2)
        x_exp = x_exp[:max_order]
        
        # y expansion: y^2 = x^3 + ax + b
        # Differentiate implicitly: 2y dy/dx = 3x^2 + a
        # dy/dx = (3x^2 + a) / (2y)
        # Higher derivatives can be computed recursively
        # We'll compute y as power series in t = x - x0
        
        y_exp = [0] * max_order
        y_exp[0] = y0
        
        if max_order == 1:
            return x_exp, y_exp
        
        # Compute derivatives at x0
        # y' = (3x^2 + a) / (2y)
        # y'' = d/dx(y') = [6x*(2y) - (3x^2+a)*2y'] / (4y^2) = [12xy - 2(3x^2+a)y'] / (4y^2)
        # Better: use the differential equation y^2 = x^3 + ax + b
        # We can compute y(t) by solving y^2 = (x0+t)^3 + a(x0+t) + b
        # = (x0^3 + ax0 + b) + (3x0^2 + a)t + 3x0 t^2 + t^3
        # = y0^2 + (3x0^2 + a)t + 3x0 t^2 + t^3
        # So y^2 = y0^2 + A t + B t^2 + C t^3 where A=3x0^2+a, B=3x0, C=1
        # Let y = y0 + y1 t + y2 t^2 + y3 t^3 + ...
        # Then y^2 = y0^2 + 2y0 y1 t + (2y0 y2 + y1^2) t^2 + (2y0 y3 + 2y1 y2) t^3 + ...
        # Equate coefficients:
        # 2y0 y1 = A  => y1 = A / (2y0)
        # 2y0 y2 + y1^2 = B => y2 = (B - y1^2) / (2y0)
        # 2y0 y3 + 2y1 y2 = C => y3 = (C - 2y1 y2) / (2y0)
        # 2y0 y4 + 2y1 y3 + y2^2 = 0 => y4 = -(2y1 y3 + y2^2) / (2y0)
        # etc.
        
        A = fp.add(fp.mul(3, fp.mul(x0, x0)), self.ec.a)
        B = fp.mul(3, x0)
        C = 1
        
        inv_2y0 = fp.inv(fp.add(y0, y0))
        
        # y1
        y1 = fp.mul(A, inv_2y0)
        y_exp[1] = y1
        
        if max_order == 2:
            return x_exp, y_exp
        
        # y2 = (B - y1^2) / (2y0)
        y1_sq = fp.mul(y1, y1)
        y2 = fp.mul(fp.sub(B, y1_sq), inv_2y0)
        y_exp[2] = y2
        
        if max_order == 3:
            return x_exp, y_exp
        
        # y3 = (C - 2*y1*y2) / (2y0)
        two_y1_y2 = fp.add(fp.mul(y1, y2), fp.mul(y1, y2))
        y3 = fp.mul(fp.sub(C, two_y1_y2), inv_2y0)
        y_exp[3] = y3
        
        if max_order == 4:
            return x_exp, y_exp
        
        # y4 = -(2*y1*y3 + y2^2) / (2y0)
        two_y1_y3 = fp.add(fp.mul(y1, y3), fp.mul(y1, y3))
        y2_sq = fp.mul(y2, y2)
        y4 = fp.mul(fp.neg(fp.add(two_y1_y3, y2_sq)), inv_2y0)
        y_exp[4] = y4
        
        if max_order == 5:
            return x_exp, y_exp
        
        # y5 = -(2*y1*y4 + 2*y2*y3) / (2y0) = -(y1*y4 + y2*y3) / y0
        y1_y4 = fp.mul(y1, y4)
        y2_y3 = fp.mul(y2, y3)
        y5 = fp.mul(fp.neg(fp.add(y1_y4, y2_y3)), fp.inv(y0))
        y_exp[5] = y5
        
        if max_order == 6:
            return x_exp, y_exp
        
        # y6 = -(2*y1*y5 + 2*y2*y4 + y3^2) / (2y0)
        two_y1_y5 = fp.add(fp.mul(y1, y5), fp.mul(y1, y5))
        two_y2_y4 = fp.add(fp.mul(y2, y4), fp.mul(y2, y4))
        y3_sq = fp.mul(y3, y3)
        y6 = fp.mul(fp.neg(fp.add(fp.add(two_y1_y5, two_y2_y4), y3_sq)), inv_2y0)
        y_exp[6] = y6
        
        # Continue pattern for higher orders if needed
        # For our purposes, max jet order is 5, so we need up to t^4 (order 5 = up to 4th derivative)
        # Actually jet order m means we need derivatives up to order m-1, so max m=5 => up to 4th derivative
        # But we have 8 points, and we might increment orders. Max base order 5 + 2 = 7, so up to 6th derivative.
        # Let's compute up to order 7 (derivatives 0..6).
        
        if max_order == 7:
            return x_exp, y_exp
        
        # y7 = -(2*y1*y6 + 2*y2*y5 + 2*y3*y4) / (2y0)
        two_y1_y6 = fp.add(fp.mul(y1, y6), fp.mul(y1, y6))
        two_y2_y5 = fp.add(fp.mul(y2, y5), fp.mul(y2, y5))
        two_y3_y4 = fp.add(fp.mul(y3, y4), fp.mul(y3, y4))
        y7 = fp.mul(fp.neg(fp.add(fp.add(two_y1_y6, two_y2_y5), two_y3_y4)), inv_2y0)
        y_exp[7] = y7
        
        return x_exp, y_exp
    
    def basis_functions_L_M(self, M: int) -> List[Tuple[int, int]]:
        """
        Returns list of (i, j) for basis x^i y^j of L(M*(O)).
        Pole order at O: x has order 2, y has order 3.
        So 2i + 3j <= M, j in {0, 1}.
        Ordered by increasing pole order.
        """
        basis = []
        for j in [0, 1]:
            for i in range(0, M + 1):
                if 2*i + 3*j <= M:
                    basis.append((i, j))
        # Sort by pole order (2i+3j)
        basis.sort(key=lambda pair: 2*pair[0] + 3*pair[1])
        return basis
    
    def expand_basis_function(self, i: int, j: int, x_exp: List[int], y_exp: List[int], max_order: int) -> List[int]:
        """
        Expand x^i y^j in powers of t up to t^{max_order-1}.
        x_exp = x0 + t (coefficients of t^0, t^1, ...)
        y_exp = y0 + y1 t + y2 t^2 + ...
        Returns list of coefficients [c0, c1, ..., c_{max_order-1}]
        """
        fp = self.fp
        # Compute x^i
        x_poly = [1]
        x_base = x_exp
        exp = i
        while exp > 0:
            if exp & 1:
                x_poly = poly_mul(x_poly, x_base, fp)
            x_base = poly_mul(x_base, x_base, fp)
            exp >>= 1
        x_poly = x_poly[:max_order]
        
        if j == 0:
            return x_poly + [0] * (max_order - len(x_poly))
        
        # Compute y^j = y
        y_poly = y_exp[:max_order]
        
        # Multiply x^i * y
        result = poly_mul(x_poly, y_poly, fp)
        return result[:max_order] + [0] * max(0, max_order - len(result))
    
    def restriction_matrix(self, M: int, points: List[ECPoint], orders: List[int]) -> List[List[int]]:
        """
        Construct the restriction matrix R(M; m) mapping L(M*(O)) to jet space.
        Rows: jet coefficients (for each point, orders 0 to m_i-1)
        Columns: basis functions of L(M*(O))
        Entry: coefficient of t^k for basis function at point P_i
        """
        fp = self.fp
        s = len(points)
        max_order = max(orders)
        
        # Basis for L(M*(O))
        basis = self.basis_functions_L_M(M)
        num_basis = len(basis)
        
        # Total jet dimension
        total_jets = sum(orders)
        
        # Matrix: rows = jets, cols = basis
        matrix = [[0] * num_basis for _ in range(total_jets)]
        
        row = 0
        for pt_idx, (P, m) in enumerate(zip(points, orders)):
            if m == 0:
                continue
            # Get Taylor expansions at this point
            x_exp, y_exp = self.taylor_expand_at_point(P, m)
            # For each basis function
            for col, (i, j) in enumerate(basis):
                coeffs = self.expand_basis_function(i, j, x_exp, y_exp, m)
                for k in range(m):
                    matrix[row + k][col] = coeffs[k]
            row += m
        
        return matrix
    
    def kernel_dimension(self, matrix: List[List[int]]) -> int:
        """
        Compute dimension of kernel of matrix over F_p using Gaussian elimination.
        Matrix is list of rows (each row is list of ints mod p).
        """
        if not matrix or not matrix[0]:
            return 0
        
        fp = self.fp
        rows = len(matrix)
        cols = len(matrix[0])
        
        # Convert to mutable copy
        mat = [row[:] for row in matrix]
        
        rank = 0
        row = 0
        for col in range(cols):
            # Find pivot
            pivot = -1
            for r in range(row, rows):
                if mat[r][col] != 0:
                    pivot = r
                    break
            if pivot == -1:
                continue
            # Swap
            mat[row], mat[pivot] = mat[pivot], mat[row]
            # Normalize pivot row
            inv_pivot = fp.inv(mat[row][col])
            for c in range(col, cols):
                mat[row][c] = fp.mul(mat[row][c], inv_pivot)
            # Eliminate other rows
            for r in range(rows):
                if r != row and mat[r][col] != 0:
                    factor = mat[r][col]
                    for c in range(col, cols):
                        mat[r][c] = fp.sub(mat[r][c], fp.mul(factor, mat[row][c]))
            row += 1
            rank += 1
            if row >= rows:
                break
        
        return cols - rank


def compute_K_riemann_roch(M: int, m_vec: List[int], n_vec: List[int], N: int) -> int:
    """Theoretical K(M,m) from Riemann-Roch + principal divisor condition."""
    T = sum(m_vec)
    deg = M - T
    if deg > 0:
        return deg
    elif deg == 0:
        s = sum(m * n for m, n in zip(m_vec, n_vec)) % N
        return 1 if s == 0 else 0
    else:
        return 0


def generate_cluster(curve_name: str, s: int = 8, seed: int = 10836) -> Tuple[List[int], List[int]]:
    state = seed
    def next_int(max_val: int) -> int:
        nonlocal state
        state = (state * 1103515245 + 12345) & 0x7fffffff
        return state % max_val
    
    if curve_name == "C24":
        N = 16780386
    elif curve_name == "C28":
        N = 268413308
    else:
        raise ValueError(f"Unknown curve: {curve_name}")
    
    n_vec = []
    used = set()
    half_N = N // 2
    while len(n_vec) < s:
        n = next_int(N - 2) + 1
        if n >= half_N:
            n += 1
        if n not in used:
            used.add(n)
            n_vec.append(n)
    
    m_vec = []
    for i in range(s):
        m_vec.append(next_int(5) + 1)
    
    if len(set(m_vec)) == 1:
        m_vec[0] = (m_vec[0] % 5) + 1
    
    return n_vec, m_vec


def compute_all_K_values(jet_space: JetSpace, points: List['ECPoint'], M: int, m_vec: List[int], 
                          n_vec: List[int], N: int) -> Dict:
    """
    Compute K(M, m) for base m and all increments, both via actual jet computation
    and via Riemann-Roch formula. Returns both for comparison.
    """
    results = {}
    base_orders = m_vec
    
    # Compute base K
    matrix = jet_space.restriction_matrix(M, points, base_orders)
    K_actual = jet_space.kernel_dimension(matrix)
    K_theory = compute_K_riemann_roch(M, base_orders, n_vec, N)
    results['base'] = {'orders': base_orders, 'K_actual': K_actual, 'K_theory': K_theory}
    
    s = len(base_orders)
    
    # First differences: m + e_i
    for i in range(s):
        m_plus = base_orders.copy()
        m_plus[i] += 1
        matrix = jet_space.restriction_matrix(M, points, m_plus)
        K_actual = jet_space.kernel_dimension(matrix)
        K_theory = compute_K_riemann_roch(M, m_plus, n_vec, N)
        results[f'first_{i}'] = {'orders': m_plus, 'K_actual': K_actual, 'K_theory': K_theory}
    
    # Second differences single: m + 2e_i
    for i in range(s):
        m_plus2 = base_orders.copy()
        m_plus2[i] += 2
        matrix = jet_space.restriction_matrix(M, points, m_plus2)
        K_actual = jet_space.kernel_dimension(matrix)
        K_theory = compute_K_riemann_roch(M, m_plus2, n_vec, N)
        results[f'second_single_{i}'] = {'orders': m_plus2, 'K_actual': K_actual, 'K_theory': K_theory}
    
    # Mixed: m + e_i + e_j
    for i in range(s):
        for j in range(i+1, s):
            m_plus = base_orders.copy()
            m_plus[i] += 1
            m_plus[j] += 1
            matrix = jet_space.restriction_matrix(M, points, m_plus)
            K_actual = jet_space.kernel_dimension(matrix)
            K_theory = compute_K_riemann_roch(M, m_plus, n_vec, N)
            results[f'mixed_{i}_{j}'] = {'orders': m_plus, 'K_actual': K_actual, 'K_theory': K_theory}
    
    # Second diff of 2e_i: m + 3e_i
    for i in range(s):
        m_plus3 = base_orders.copy()
        m_plus3[i] += 3
        matrix = jet_space.restriction_matrix(M, points, m_plus3)
        K_actual = jet_space.kernel_dimension(matrix)
        K_theory = compute_K_riemann_roch(M, m_plus3, n_vec, N)
        results[f'third_{i}'] = {'orders': m_plus3, 'K_actual': K_actual, 'K_theory': K_theory}
    
    # Second mixed: m + 2e_i + e_j
    for i in range(s):
        for j in range(s):
            if i == j:
                continue
            m_plus = base_orders.copy()
            m_plus[i] += 2
            m_plus[j] += 1
            matrix = jet_space.restriction_matrix(M, points, m_plus)
            K_actual = jet_space.kernel_dimension(matrix)
            K_theory = compute_K_riemann_roch(M, m_plus, n_vec, N)
            results[f'second_mixed_{i}_{j}'] = {'orders': m_plus, 'K_actual': K_actual, 'K_theory': K_theory}
    
    return results


def analyze_differences(K_results: Dict, base_orders: List[int], M: int, d: int, 
                        n_vec: List[int], N: int) -> List[Dict]:
    """
    Analyze all selective differences and check against hypothesis.
    """
    base_K = K_results['base']['K_actual']
    base_K_theory = K_results['base']['K_theory']
    
    s = len(base_orders)
    T = sum(base_orders)
    diffs = []
    
    # Verify base matches theory
    if base_K != base_K_theory:
        diffs.append({
            'type': 'base_mismatch',
            'orders': base_orders,
            'K_actual': base_K,
            'K_theory': base_K_theory,
            'M': M
        })
    
    # First differences
    for i in range(s):
        key = f'first_{i}'
        if key in K_results:
            K_plus = K_results[key]['K_actual']
            K_plus_theory = K_results[key]['K_theory']
            diff = K_plus - base_K
            diff_theory = K_plus_theory - base_K_theory
            m_plus = K_results[key]['orders']
            deg = M - sum(m_plus)
            
            # Check if actual matches theory
            match = (K_plus == K_plus_theory)
            
            diffs.append({
                'type': 'first_diff',
                'i': i,
                'orders': m_plus,
                'deg': deg,
                'M': M,
                'd': d,
                'K_base': base_K,
                'K_plus': K_plus,
                'K_plus_theory': K_plus_theory,
                'diff': diff,
                'diff_theory': diff_theory,
                'match': match
            })
    
    # Second differences single
    for i in range(s):
        key = f'second_single_{i}'
        if key in K_results:
            K_plus2 = K_results[key]['K_actual']
            K_plus2_theory = K_results[key]['K_theory']
            key1 = f'first_{i}'
            K_plus = K_results[key1]['K_actual'] if key1 in K_results else None
            K_plus_theory = K_results[key1]['K_theory'] if key1 in K_results else None
            
            if K_plus is not None:
                second_diff = K_plus2 - 2*K_plus + base_K
                second_diff_theory = K_plus2_theory - 2*K_plus_theory + base_K_theory
                match = (K_plus2 == K_plus2_theory)
                
                diffs.append({
                    'type': 'second_diff_single',
                    'i': i,
                    'orders': K_results[key]['orders'],
                    'deg': M - sum(K_results[key]['orders']),
                    'M': M,
                    'd': d,
                    'second_diff': second_diff,
                    'second_diff_theory': second_diff_theory,
                    'match': match
                })
    
    # Mixed differences
    for i in range(s):
        for j in range(i+1, s):
            key = f'mixed_{i}_{j}'
            if key in K_results:
                K_both = K_results[key]['K_actual']
                K_both_theory = K_results[key]['K_theory']
                key_i = f'first_{i}'
                key_j = f'first_{j}'
                K_i = K_results[key_i]['K_actual'] if key_i in K_results else None
                K_j = K_results[key_j]['K_actual'] if key_j in K_results else None
                K_i_theory = K_results[key_i]['K_theory'] if key_i in K_results else None
                K_j_theory = K_results[key_j]['K_theory'] if key_j in K_results else None
                
                if K_i is not None and K_j is not None:
                    mixed_diff = K_both - K_i - K_j + base_K
                    mixed_diff_theory = K_both_theory - K_i_theory - K_j_theory + base_K_theory
                    match = (K_both == K_both_theory)
                    
                    diffs.append({
                        'type': 'mixed_diff',
                        'i': i,
                        'j': j,
                        'orders': K_results[key]['orders'],
                        'deg': M - sum(K_results[key]['orders']),
                        'M': M,
                        'd': d,
                        'mixed_diff': mixed_diff,
                        'mixed_diff_theory': mixed_diff_theory,
                        'match': match
                    })
    
    # Second diff of 2e_i (third order)
    for i in range(s):
        key = f'third_{i}'
        key2 = f'second_single_{i}'
        key1 = f'first_{i}'
        if key in K_results and key2 in K_results and key1 in K_results:
            K3 = K_results[key]['K_actual']
            K2 = K_results[key2]['K_actual']
            K1 = K_results[key1]['K_actual']
            K3_theory = K_results[key]['K_theory']
            K2_theory = K_results[key2]['K_theory']
            K1_theory = K_results[key1]['K_theory']
            
            second_diff_2ei = K3 - 2*K2 + K1
            second_diff_2ei_theory = K3_theory - 2*K2_theory + K1_theory
            match = (K3 == K3_theory)
            
            diffs.append({
                'type': 'second_diff_2ei',
                'i': i,
                'orders': K_results[key]['orders'],
                'deg': M - sum(K_results[key]['orders']),
                'M': M,
                'd': d,
                'second_diff': second_diff_2ei,
                'second_diff_theory': second_diff_2ei_theory,
                'match': match
            })
    
    # Second mixed differences (2e_i + e_j)
    for i in range(s):
        for j in range(s):
            if i == j:
                continue
            key = f'second_mixed_{i}_{j}'
            key_ij = f'mixed_{min(i,j)}_{max(i,j)}'
            key_j = f'first_{j}'
            if key in K_results and key_ij in K_results and key_j in K_results:
                K_2i_j = K_results[key]['K_actual']
                K_i_j = K_results[key_ij]['K_actual']
                K_j = K_results[key_j]['K_actual']
                K_2i_j_theory = K_results[key]['K_theory']
                K_i_j_theory = K_results[key_ij]['K_theory']
                K_j_theory = K_results[key_j]['K_theory']
                
                second_mixed = K_2i_j - 2*K_i_j + K_j
                second_mixed_theory = K_2i_j_theory - 2*K_i_j_theory + K_j_theory
                match = (K_2i_j == K_2i_j_theory)
                
                diffs.append({
                    'type': 'second_mixed_diff',
                    'i': i,
                    'j': j,
                    'orders': K_results[key]['orders'],
                    'deg': M - sum(K_results[key]['orders']),
                    'M': M,
                    'd': d,
                    'second_mixed': second_mixed,
                    'second_mixed_theory': second_mixed_theory,
                    'match': match
                })
    
    return diffs


def main():
    curves = {
        "C24": {
            "p": 16777199,
            "a": 1,
            "b": 1,
            "Gx": 8709662,
            "Gy": 1768708,
            "N": 16780386
        },
        "C28": {
            "p": 268435399,
            "a": 1,
            "b": 1,
            "Gx": 76057580,
            "Gy": 86098227,
            "N": 268413308
        }
    }
    
    all_results = {}
    all_diffs = {}
    
    for curve_name, params in curves.items():
        print(f"\n=== Processing {curve_name} ===")
        print(f"p = {params['p']}, N = {params['N']}")
        
        ec = EllipticCurve(params['p'], params['a'], params['b'], params['Gx'], params['Gy'], params['N'])
        jet_space = JetSpace(ec)
        
        n_vec, m_vec = generate_cluster(curve_name)
        print(f"n_vec = {n_vec}")
        print(f"m_vec = {m_vec}")
        T = sum(m_vec)
        print(f"T = {T}")
        
        # Verify points
        points = ec.multi_scalar_mul(n_vec)
        for i, P in enumerate(points):
            assert ec.on_curve(P), f"Point {i} not on curve"
            assert not P.inf, f"Point {i} is infinity"
        for i in range(len(points)):
            for j in range(i+1, len(points)):
                assert points[i] != points[j], f"Points {i} and {j} coincide"
        half_N = params['N'] // 2
        for n in n_vec:
            assert n != half_N, f"n_i = N/2"
        print("All points valid.")
        
        curve_diffs = []
        
        for d in [1, 2, 3, 4]:
            M = T + d
            print(f"  Computing d={d}, M={M}...")
            
            K_results = compute_all_K_values(jet_space, points, M, m_vec, n_vec, params['N'])
            
            diffs = analyze_differences(K_results, m_vec, M, d, n_vec, params['N'])
            curve_diffs.extend(diffs)
        
        all_results[curve_name] = {
            'n_vec': n_vec,
            'm_vec': m_vec,
            'points': [(P.x, P.y) for P in points]
        }
        all_diffs[curve_name] = curve_diffs
        
        # Print summary
        mismatches = [df for df in curve_diffs if not df.get('match', True)]
        print(f"  Total diffs computed: {len(curve_diffs)}")
        print(f"  Mismatches (actual != theory): {len(mismatches)}")
        for m in mismatches:
            print(f"    MISMATCH: {m}")
    
    # Overall verification
    all_mismatches = []
    for curve_name, diffs in all_diffs.items():
        for df in diffs:
            if not df.get('match', True):
                all_mismatches.append((curve_name, df))
    
    # Check hypothesis: all actual K should match theory
    hypothesis_holds = len(all_mismatches) == 0
    
    # Collect nonzero boundary differences (where theory predicts nonzero diff at degree 0)
    nonzero_boundary = []
    for curve_name, diffs in all_diffs.items():
        N = curves[curve_name]['N']
        n_vec = all_results[curve_name]['n_vec']
        m_vec = all_results[curve_name]['m_vec']
        base_sum = sum(m * n for m, n in zip(m_vec, n_vec)) % N
        
        for df in diffs:
            if df['type'] in ['first_diff', 'second_diff_single', 'mixed_diff', 'second_diff_2ei', 'second_mixed_diff']:
                deg = df.get('deg', 0)
                if deg == 0:
                    # Check if principal
                    if df['type'] == 'first_diff':
                        i = df['i']
                        new_sum = (base_sum + n_vec[i]) % N
                    elif df['type'] == 'second_diff_single':
                        i = df['i']
                        new_sum = (base_sum + 2 * n_vec[i]) % N
                    elif df['type'] == 'mixed_diff':
                        i, j = df['i'], df['j']
                        new_sum = (base_sum + n_vec[i] + n_vec[j]) % N
                    elif df['type'] == 'second_diff_2ei':
                        i = df['i']
                        new_sum = (base_sum + 3 * n_vec[i]) % N
                    elif df['type'] == 'second_mixed_diff':
                        i, j = df['i'], df['j']
                        new_sum = (base_sum + 2 * n_vec[i] + n_vec[j]) % N
                    else:
                        new_sum = -1
                    
                    principal = (new_sum == 0)
                    
                    # Get the difference value (actual or theory, they should match)
                    diff_val = df.get('diff', df.get('second_diff', df.get('mixed_diff', df.get('second_mixed', df.get('second_diff_2ei', 0)))))
                    
                    if diff_val != 0:
                        nonzero_boundary.append({
                            'curve': curve_name,
                            'type': df['type'],
                            'd': df['d'],
                            'M': df['M'],
                            'orders': df.get('orders', []),
                            'diff': diff_val,
                            'principal': principal,
                            'sum_mn': new_sum,
                            'indices': (df.get('i', -1), df.get('j', -1))
                        })
    
    print("\n=== Nonzero Boundary Differences (degree 0) ===")
    for nb in nonzero_boundary:
        print(f"  {nb}")
    
    # Final result
    result_json = {
        "ok": hypothesis_holds,
        "curves": {},
        "summary": {
            "hypothesis_supported": hypothesis_holds,
            "total_mismatches": len(all_mismatches),
            "nonzero_boundary_diffs": len(nonzero_boundary)
        }
    }
    
    for curve_name in curves:
        result_json["curves"][curve_name] = {
            "n_vec": all_results[curve_name]['n_vec'],
            "m_vec": all_results[curve_name]['m_vec'],
            "num_diffs": len(all_diffs[curve_name]),
            "mismatches": [df for df in all_diffs[curve_name] if not df.get('match', True)]
        }
    
    print("\n=== FINAL RESULT ===")
    print(json.dumps(result_json, indent=2))
    print("\nECDLP_RESULT_JSON:", json.dumps({"ok": hypothesis_holds}))
    
    return 0 if hypothesis_holds else 1


# Fix: ECurvePoint -> ECPoint typo
ECurvePoint = ECPoint

if __name__ == "__main__":
    sys.exit(main())
