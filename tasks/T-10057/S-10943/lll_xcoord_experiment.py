import math, random, time, json, statistics
from fractions import Fraction

def is_prime(n):
    if n < 2: return False
    for q in range(2, math.isqrt(n)+1):
        if n % q == 0: return False
    return True

def count_points(p, a, b):
    cnt = 1
    for x in range(p):
        rhs = (x*x*x + a*x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p-1)//2, p) == 1:
            cnt += 2
    return cnt

def tonelli_shanks(n, p):
    n %= p
    if n == 0: return 0
    if pow(n, (p-1)//2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p+1)//4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2; s += 1
    z = 2
    while pow(z, (p-1)//2, p) != p-1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q+1)//2, p)
    while t != 1:
        i = 1
        tt = (t*t) % p
        while tt != 1:
            tt = (tt*tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r*b) % p
        c = (b*b) % p
        t = (t*c) % p
        m = i
    return r

def inv(x, p):
    return pow(x % p, -1, p)

def ec_add(P, Q, a, p):
    if P is None: return Q
    if Q is None: return P
    x1,y1 = P; x2,y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 % p == 0:
            return None
        lam = (3*x1*x1 + a) * inv(2*y1, p) % p
    else:
        lam = (y2-y1) * inv(x2-x1, p) % p
    x3 = (lam*lam - x1 - x2) % p
    y3 = (lam*(x1-x3) - y1) % p
    return (x3, y3)

def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)

def ec_mul(k, P, a, p, r):
    # Scalars are taken modulo the prime group order r, so negative
    # coefficients are handled by the reduction (the group has order r).
    k %= r
    if k == 0:
        return None
    R = None
    while k > 0:
        if k & 1:
            R = ec_add(R, P, a, p)
        P = ec_add(P, P, a, p)
        k >>= 1
    return R

def gram_schmidt(B):
    n = len(B)
    Bstar = []
    mu = []
    for i in range(n):
        bi = [Fraction(B[i][k]) for k in range(n)]
        row = [Fraction(0)]*n
        for j in range(i):
            num = sum(bi[k]*Bstar[j][k] for k in range(n))
            den = sum(Bstar[j][k]*Bstar[j][k] for k in range(n))
            muij = num/den
            row[j] = muij
            for k in range(n):
                bi[k] -= muij*Bstar[j][k]
        Bstar.append(bi)
        mu.append(row)
    return Bstar, mu

def round_frac(x):
    return math.floor(x + Fraction(1, 2))

def lll_exact(B, delta=Fraction(3, 4), max_iter=200000):
    B = [row[:] for row in B]
    n = len(B)
    Bstar, mu = gram_schmidt(B)
    k = 1
    it = 0
    while k < n:
        it += 1
        if it > max_iter:
            raise RuntimeError("LLL iteration limit")
        # size reduce b_k against b_j, j < k, updating mu[k][*] exactly
        for j in range(k-1, -1, -1):
            q = round_frac(mu[k][j])
            if q != 0:
                for c in range(n):
                    B[k][c] -= q*B[j][c]
                mu[k][j] -= q
                for l in range(j):
                    mu[k][l] -= q*mu[j][l]
        # refresh Gram-Schmidt after the size-reduction step
        Bstar, mu = gram_schmidt(B)
        lhs = sum(x*x for x in Bstar[k])
        rhs = (delta - mu[k][k-1]*mu[k][k-1]) * sum(x*x for x in Bstar[k-1])
        if lhs >= rhs:
            k += 1
        else:
            B[k-1], B[k] = B[k], B[k-1]
            if k > 1:
                k -= 1
            Bstar, mu = gram_schmidt(B)
    return B

def det_int(M):
    n = len(M)
    if n == 0: return 1
    # fraction-free Bareiss
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n-1):
        if A[k][k] == 0:
            for i in range(k+1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k+1, n):
            for j in range(k+1, n):
                A[i][j] = (A[i][j]*A[k][k] - A[i][k]*A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n-1][n-1]

def find_curves(count=5, pmax=20000):
    # sieve primes
    sieve = [True]*(pmax+1)
    sieve[0] = sieve[1] = False
    for i in range(2, math.isqrt(pmax)+1):
        if sieve[i]:
            for j in range(i*i, pmax+1, i):
                sieve[j] = False
    curves = []
    seen_p = set()
    for p in range(10001, pmax+1):
        if not sieve[p] or p in seen_p:
            continue
        a = 1
        for b in range(1, 200):
            if (4*a*a*a + 27*b*b) % p == 0:
                continue
            r = count_points(p, a, b)
            if is_prime(r) and r > 1000:
                curves.append((p, a, b, r))
                seen_p.add(p)
                break
        if len(curves) >= count:
            break
    return curves

def exact_lambda1(xs, p, bound):
    """Exact shortest nonzero vector length of L = { (p z_i + z x_i)_i, z }.
    For fixed last coordinate z, the first d coordinates are minimized
    independently by centering z*x_i modulo p.  The shortest vector has
    |z| <= lambda_1 <= b1, so bounding |z| by b1 is exhaustive."""
    # z = 0 candidate: the shortest nonzero vector with zero last coordinate
    # is p*e_i, of norm p (relevant if b1 > p).
    best_sq = p*p
    best_z = 0
    best_zs = [1] + [0]*(len(xs)-1)
    for z in range(-bound, bound+1):
        if z == 0:
            continue
        s = z*z
        zs = [0]*len(xs)
        for i, x in enumerate(xs):
            r = (z*x) % p
            if r > p//2:
                r -= p
            zs[i] = -((z*x - r)//p)  # p*z_i + z*x = r
            s += r*r
        if best_sq is None or s < best_sq:
            best_sq = s
            best_z = z
            best_zs = zs
    return math.sqrt(best_sq), best_z, best_zs

def main():
    t0 = time.time()
    rng = random.Random(10057)
    curves = find_curves(5)
    dims = [4, 6, 8]
    trials = 5
    records = []
    total_nontrivial = 0
    total_valid = 0
    total_exact_valid = 0
    for (p, a, b, r) in curves:
        # find generator
        P = None
        for _ in range(1000):
            x = rng.randrange(p)
            rhs = (x*x*x + a*x + b) % p
            if rhs == 0: continue
            y = tonelli_shanks(rhs, p)
            if y is None: continue
            Q0 = (x, y)
            if ec_mul(r, Q0, a, p, r) is None:
                P = Q0
                break
        assert P is not None
        assert ec_mul(r, P, a, p, r) is None
        k = rng.randrange(1, r)
        Q = ec_mul(k, P, a, p, r)
        assert Q is not None
        for d in dims:
            for trial in range(trials):
                xs = []
                Rs = []
                coeffs = []
                for i in range(d):
                    while True:
                        ai = rng.randrange(1, r)
                        bi = rng.randrange(1, r)
                        Ri = ec_add(ec_mul(ai, P, a, p, r), ec_mul(bi, Q, a, p, r), a, p)
                        if Ri is not None:
                            break
                    xs.append(Ri[0])
                    Rs.append(Ri)
                    coeffs.append((ai, bi))
                assert len(xs) == d
                M = []
                for i in range(d):
                    row = [0]*(d+1)
                    row[i] = p
                    M.append(row)
                M.append(xs + [1])
                det = det_int(M)
                assert det == p**d, (det, p**d)
                red = lll_exact(M)
                b1 = red[0]
                n = d+1
                sq1 = sum(v*v for v in b1)
                norm1 = math.sqrt(sq1)
                lam1, zlast_exact, z_exact = exact_lambda1(xs, p, int(math.ceil(norm1)))
                assert lam1 <= norm1 + 1e-9
                # verify the exact shortest vector is in L and has the claimed norm
                rec_vec = [p*z_exact[i] + zlast_exact*xs[i] for i in range(d)] + [zlast_exact]
                assert math.isclose(math.sqrt(sum(c*c for c in rec_vec)), lam1, rel_tol=1e-12, abs_tol=1e-9)
                det_red = det_int(red)
                assert abs(det_red) == p**d
                # postconditions
                Bstar, mu = gram_schmidt(red)
                ok_lovasz = all(sum(x*x for x in Bstar[i]) >= (Fraction(3,4) - mu[i][i-1]*mu[i][i-1])*sum(x*x for x in Bstar[i-1]) for i in range(1, n))
                ok_size = all(abs(mu[i][j]) <= Fraction(1,2) for i in range(1, n) for j in range(i))
                assert ok_lovasz and ok_size
                gh = math.sqrt(n/(2*math.pi*math.e)) * (p**d)**(1.0/n)
                # exact finite-n Gaussian heuristic: (det / V_n)^(1/n)
                Vn = math.pi**(n/2.0) / math.gamma(n/2.0 + 1.0)
                gh_exact = (p**d / Vn)**(1.0/n)
                finite_n_factor = gh_exact / gh
                ratio = norm1 / gh
                ratio_exact = lam1 / gh
                ratio_exact_gh = lam1 / gh_exact
                lll_gap = norm1 / lam1
                # check the exact shortest vector for a valid group relation
                G_exact = None
                for zi, Ri in zip(z_exact, Rs):
                    G_exact = ec_add(G_exact, ec_mul(zi, Ri, a, p, r), a, p)
                exact_valid = (G_exact is None)
                minkowski_bound = math.sqrt(n) * (p**d)**(1.0/n)
                # recover coefficients and count valid group relations
                nontriv = 0
                valid = 0
                recoveries = []
                for v in red:
                    zlast = v[-1]
                    z = [0]*d
                    for i in range(d):
                        num = v[i] - zlast*xs[i]
                        assert num % p == 0
                        z[i] = num // p
                    if all(zi == 0 for zi in z):
                        continue
                    nontriv += 1
                    G = None
                    for zi, Ri in zip(z, Rs):
                        G = ec_add(G, ec_mul(zi, Ri, a, p, r), a, p)
                    if G is None:
                        valid += 1
                        den = sum(zi*bi for zi, (ai, bi) in zip(z, coeffs)) % r
                        num = -sum(zi*ai for zi, (ai, bi) in zip(z, coeffs)) % r
                        if den % r != 0:
                            krec = num * pow(den, -1, r) % r
                            recoveries.append(krec)
                            assert krec == k
                records.append(dict(p=p, a=a, b=b, r=r, d=d, trial=trial,
                    norm1=norm1, lam1=lam1, det=p**d, gh=gh, ratio=ratio,
                    ratio_exact=ratio_exact, ratio_exact_gh=ratio_exact_gh,
                    gh_exact=gh_exact, finite_n_factor=finite_n_factor,
                    lll_gap=lll_gap,
                    exact_shortest_valid=exact_valid,
                    minkowski_bound=minkowski_bound,
                    b1_le_minkowski=bool(norm1 <= minkowski_bound + 1e-9),
                    nontriv=nontriv, valid=valid, recoveries=recoveries))
                total_nontrivial += nontriv
                total_valid += valid
                total_exact_valid += 1 if exact_valid else 0
    def stats(vals):
        return dict(n=len(vals), mean=statistics.mean(vals), sd=statistics.pstdev(vals),
                    min=min(vals), max=max(vals))
    summary = dict(
        total_lattices=len(records),
        total_nontrivial_relations=total_nontrivial,
        total_valid_relations=total_valid,
        total_exact_shortest_valid=total_exact_valid,
        mean_ratio_lll=stats([r['ratio'] for r in records]),
        mean_ratio_exact_lambda_vs_literal_gh=stats([r['ratio_exact'] for r in records]),
        mean_ratio_exact_lambda_vs_exact_gh=stats([r['ratio_exact_gh'] for r in records]),
        mean_finite_n_factor=statistics.mean(r['finite_n_factor'] for r in records),
        mean_lll_gap=statistics.mean(r['lll_gap'] for r in records),
        max_lll_gap=max(r['lll_gap'] for r in records),
    )
    per_dim = {}
    for d in dims:
        rr = [r for r in records if r['d'] == d]
        per_dim[d] = dict(
            n=len(rr),
            mean_ratio_exact_vs_literal_gh=statistics.mean(r['ratio_exact'] for r in rr),
            mean_ratio_exact_vs_exact_gh=statistics.mean(r['ratio_exact_gh'] for r in rr),
            mean_finite_n_factor=statistics.mean(r['finite_n_factor'] for r in rr),
            mean_lll_gap=statistics.mean(r['lll_gap'] for r in rr),
            nontrivial_relations=sum(r['nontriv'] for r in rr),
            valid_relations=sum(r['valid'] for r in rr),
            exact_shortest_valid=sum(1 for r in rr if r['exact_shortest_valid']),
        )
    summary['per_dim'] = per_dim
    out = dict(ok=True, curves=curves, dims=dims, trials=trials,
               total_nontrivial=total_nontrivial, total_valid=total_valid,
               total_exact_valid=total_exact_valid, summary=summary,
               records=records, elapsed=time.time()-t0)
    print(json.dumps(out))

if __name__ == "__main__":
    main()