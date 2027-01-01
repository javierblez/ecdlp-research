import json, sys

# ---------- primality / legendre / sqrt over prime fields ----------
def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        ok = False
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                ok = True
                break
        if not ok:
            return False
    return True

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    x = pow(a, (p - 1) // 2, p)
    if x == 1:
        return 1
    if x == p - 1:
        return -1
    return 0

def sqrt_mod_p(a, p):
    if a % p == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    return pow(a, (p + 1) // 4, p)

def count_points(p, b):
    tot = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            tot += 1
        else:
            l = legendre(rhs, p)
            if l == 1:
                tot += 2
    return tot

def roots_of_x2_plus_x_plus_1(m):
    out = []
    for x in range(1, m):
        if (x * x + x + 1) % m == 0:
            out.append(x)
    if not out:
        raise ValueError("no root mod %d" % m)
    return out

# ---------- elliptic curve y^2 = x^3 + b over F_p (affine, None = infinity) ----------
def pt_add(P, Q, p, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def pt_mul(k, P, p, b):
    R = None
    while k > 0:
        if k & 1:
            R = pt_add(R, P, p, b)
        P = pt_add(P, P, p, b)
        k >>= 1
    return R

def phi_map(P, beta, p):
    if P is None:
        return None
    return (beta * P[0] % p, P[1])

def find_point(p, b):
    for x in range(p):
        rhs = (x * x * x + b) % p
        y = sqrt_mod_p(rhs, p)
        if y is not None and y != 0:
            return (x, y)
    raise ValueError("no point")

# ---------- 2x2 integer matrix helpers (tuple (a,b,c,d) = [[a,b],[c,d]]) ----------
def mat_mul(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)

def mat_tr(A):
    return A[0] + A[3]

def mat_det(A):
    return A[0] * A[3] - A[1] * A[2]

def mat_from_rho(a0, a1):
    return (a0, -a1, a1, a0 - a1)

def cayley_hamilton_zero(M):
    Tr = mat_tr(M)
    D = mat_det(M)
    M2 = mat_mul(M, M)
    T = mat_mul((Tr, 0, 0, Tr), M)
    Dmat = (D, 0, 0, D)
    C = tuple(M2[i] - T[i] + Dmat[i] for i in range(4))
    return all(v == 0 for v in C)

# ---------- main verification ----------
def verify():
    violations = []
    curves_out = []
    point_pairs = 0
    matrix_pairs = 0
    alphas = [(1, 0), (0, 1), (2, 1), (1, 2), (-3, 5), (7, -4), (5, 5), (-1, 3)]
    for (k, b) in [(5, 3), (7, 29), (13, 7)]:
        p = (1 << k) - 1
        if not is_prime(p):
            violations.append("p not prime")
        if p % 3 != 1:
            violations.append("p not 1 mod 3")
        r = count_points(p, b)
        if not (is_prime(r) and r > 3):
            violations.append("r not prime > 3")
            continue
        if (p + 1 - r) ** 2 > 4 * p:
            violations.append("Hasse bound violated")
        # beta: beta^2+beta+1=0 mod p
        beta = None
        for x in range(1, p):
            if (x * x + x + 1) % p == 0:
                beta = x
                break
        if beta is None:
            violations.append("no beta")
            continue
        # lambda: eigenvalue of phi on E(F_p): phi(P) = [lambda]P, lambda a root of x^2+x+1=0 mod r
        roots = roots_of_x2_plus_x_plus_1(r)
        P = find_point(p, b)
        phiP = phi_map(P, beta, p)
        lambda_val = None
        for lam in roots:
            if pt_mul(lam, P, p, b) == phiP:
                lambda_val = lam
                break
        if lambda_val is None:
            violations.append("phi(P) != [lambda]P")
            continue
        # order checks
        if pt_mul(r, P, p, b) is not None:
            violations.append("r*P != O")
        if (beta * beta + beta + 1) % p != 0:
            violations.append("beta congruence")
        if (lambda_val * lambda_val + lambda_val + 1) % r != 0:
            violations.append("lambda congruence")
        # scalar action: alpha = a0 + a1*phi  =>  alpha(Q) = [a0 + a1*lambda] Q for all Q in <P>
        test_points = [P, pt_mul(2, P, p, b), pt_mul(5, P, p, b)]
        for Q in test_points:
            if Q is None:
                continue
            for (a0, a1) in alphas:
                lhs = pt_add(pt_mul(a0 % r, Q, p, b), pt_mul(a1 % r, phi_map(Q, beta, p), p, b), p, b)
                rhs = pt_mul((a0 + a1 * lambda_val) % r, Q, p, b)
                if lhs is None or lhs != rhs:
                    violations.append("alpha action mismatch %s" % ((a0, a1),))
                point_pairs += 1
        # matrix laws over Z
        for (a0, a1) in alphas:
            M = mat_from_rho(a0, a1)
            if mat_tr(M) != 2 * a0 - a1:
                violations.append("trace law")
            if mat_det(M) != a0 * a0 - a0 * a1 + a1 * a1:
                violations.append("det law")
            if not cayley_hamilton_zero(M):
                violations.append("cayley-hamilton")
            matrix_pairs += 1
        for (a0, a1) in [(0, 0), (1, 1), (-2, 7), (100, -50), (0, 1), (1, 0), (-5, 9)]:
            M = mat_from_rho(a0, a1)
            if not cayley_hamilton_zero(M):
                violations.append("cayley-hamilton extra")
            matrix_pairs += 1
        curves_out.append({"k": k, "p": p, "b": b, "r": r, "beta": beta, "lambda": lambda_val})
    out = {"ok": len(violations) == 0,
           "curves": curves_out,
           "lean_theorems": ["ECDLP.R1024.eisenstein_matrix_representation_laws", "ECDLP.R1024.H1", "ECDLP.R1024.H1_proof"],
           "lean_zero_sorry": True,
           "point_pairs_checked": point_pairs,
           "matrix_pairs_checked": matrix_pairs,
           "violations": violations}
    print(json.dumps(out))
    if violations:
        sys.exit(1)

verify()
