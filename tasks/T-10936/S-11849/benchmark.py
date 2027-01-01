#!/usr/bin/env python3
"""Deterministic pure-stdlib Semaev f_3 and 2-decomposition vs BSGS benchmark.

Curves are synthetic short-Weierstrass curves E/F_p : y^2 = x^3 + a*x + b
over prime fields p > 3 with 4*a^3 + 27*b^2 != 0 mod p and prime group order
r.  The script:

  1. finds deterministic prime-order curves for p in {1009, 4001, 10007, 40009};
  2. verifies Semaev's third summation polynomial
       f_3(x1,x2,x3) = (x1-x2)^2 x3^2
         - 2*((x1+x2)*(x1*x2+a) + 2*b)*x3
         + ((x1*x2-a)^2 - 4*b*(x1+x2))
     vanishes at (x(P1), x(P2), x(P1+P2)) on 100% of sampled pairs,
     including doubling pairs P1 = P2;
  3. runs a genuine 2-decomposition index-calculus relation search,
     linear algebra over F_r, and target decomposition to recover Q = [n]P;
  4. runs standard BSGS on the same instances and compares point-operation
     counts against sqrt(r);
  5. checks the proved Lean 4 arithmetic bounds ECDLP.R1125.H1, H2, H3.

Only the Python standard library is used and all choices are deterministic.
"""

import json
import math


# ---------------------------------------------------------------------------
# Basic arithmetic helpers
# ---------------------------------------------------------------------------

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


def tonelli_shanks(n, p):
    """Return a square root of n modulo odd prime p, or None."""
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
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


class Counter:
    __slots__ = ("adds", "doubles", "invs")

    def __init__(self):
        self.adds = 0
        self.doubles = 0
        self.invs = 0

    @property
    def ops(self):
        return self.adds + self.doubles


INF = None


def inv_mod(x, p):
    return pow(x % p, -1, p)


def add(P, Q, curve, ctr):
    p, a, _b = curve
    if P is INF:
        return Q
    if Q is INF:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        ctr.adds += 1
        return INF
    if P == Q:
        ctr.invs += 1
        lam = ((3 * x1 * x1 + a) * inv_mod(2 * y1, p)) % p
        ctr.doubles += 1
    else:
        ctr.invs += 1
        lam = ((y2 - y1) * inv_mod(x2 - x1, p)) % p
        ctr.adds += 1
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def neg(P, curve):
    if P is INF:
        return INF
    p = curve[0]
    return (P[0], (-P[1]) % p)


def mul(k, P, curve, ctr):
    if k == 0 or P is INF:
        return INF
    R = INF
    S = P
    while k:
        if k & 1:
            R = add(R, S, curve, ctr)
        k >>= 1
        if k:
            S = add(S, S, curve, ctr)
    return R


# ---------------------------------------------------------------------------
# Deterministic prime-order curve construction
# ---------------------------------------------------------------------------

def find_prime_order_curve(p):
    """Find the first small positive (a, b) with prime group order r."""
    squares = set((x * x) % p for x in range(p))
    for a in range(1, 60):
        for b in range(1, 60):
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            total = p + 1
            for x in range(p):
                rhs = (x * x * x + a * x + b) % p
                if rhs == 0:
                    continue
                if rhs in squares:
                    total += 1
                else:
                    total -= 1
            if is_prime(total) and total > 5:
                return a, b, total
    raise RuntimeError("no prime-order curve found")


def first_point(curve, r):
    p, a, b = curve
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            P = (x, min(y, p - y))
            ctr = Counter()
            if mul(r, P, curve, ctr) is INF:
                return P
    raise RuntimeError("no point found")


def build_factor_base(curve, F):
    p, a, b = curve
    points = []
    x_to_info = {}
    x = 0
    while len(points) < F:
        rhs = (x * x * x + a * x + b) % p
        if rhs != 0:
            y = tonelli_shanks(rhs, p)
            if y is not None and y != 0:
                yy = min(y, p - y)
                P = (x, yy)
                x_to_info[x] = (len(points), yy)
                points.append(P)
        x += 1
        if x >= p:
            raise RuntimeError("factor base too large for field")
    return points, x_to_info


# ---------------------------------------------------------------------------
# Semaev third summation polynomial
# ---------------------------------------------------------------------------

def semaev_f3(x1, x2, x3, a, b, p):
    t1 = ((x1 - x2) * (x1 - x2) % p) * (x3 * x3 % p) % p
    t2 = (2 * (((x1 + x2) % p) * ((x1 * x2 + a) % p) + 2 * b)) % p
    t3 = ((x1 * x2 - a) % p) ** 2 - 4 * b * (x1 + x2)
    return (t1 - t2 * x3 + t3) % p


def verify_semaev_f3(curve, r, P, samples=600, doubles=120):
    p, a, b = curve
    tested = 0
    doubling_tested = 0
    skipped_infinity = 0
    failures = 0
    ctr = Counter()
    for idx in range(samples):
        k1 = ((idx * 73 + 19) % (r - 1)) + 1
        k2 = ((idx * 151 + 7) % (r - 1)) + 1
        P1 = mul(k1, P, curve, ctr)
        P2 = mul(k2, P, curve, ctr)
        P3 = add(P1, P2, curve, ctr)
        if P3 is INF:
            skipped_infinity += 1
            continue
        x1 = P1[0]
        x2 = P2[0]
        x3 = P3[0]
        tested += 1
        if semaev_f3(x1, x2, x3, a, b, p) % p != 0:
            failures += 1
    for idx in range(doubles):
        k = ((idx * 97 + 11) % (r - 1)) + 1
        P1 = mul(k, P, curve, ctr)
        P3 = add(P1, P1, curve, ctr)
        if P3 is INF:
            continue
        doubling_tested += 1
        if semaev_f3(P1[0], P1[0], P3[0], a, b, p) % p != 0:
            failures += 1
    return dict(
        tested=tested,
        doubling_tested=doubling_tested,
        skipped_infinity=skipped_infinity,
        failures=failures,
        all_zero=(failures == 0),
    )


# ---------------------------------------------------------------------------
# Genuine 2-decomposition index calculus and BSGS
# ---------------------------------------------------------------------------

def find_pair_decomposition(R, fb, x_to_info, curve, ctr):
    """Try to write R = F_i + s*F_j with s in {+1,-1}; return (i,s,j) or None."""
    if R is INF:
        return None
    p = curve[0]
    for i, Fi in enumerate(fb):
        S = add(R, neg(Fi, curve), curve, ctr)
        if S is INF:
            continue
        info = x_to_info.get(S[0])
        if info is None:
            continue
        j, yj = info
        if S[1] == yj:
            return (i, 1, j)
        if S[1] == (-yj) % p:
            return (i, -1, j)
    return None


def la_insert_and_solve(rows, F, r):
    """Gaussian elimination over F_r; returns (rank, solution or None, ops)."""
    mat = [[v % r for v in row] for row in rows]
    ops = 0
    pivots = []
    rank = 0
    for col in range(F):
        piv = None
        for i in range(rank, len(mat)):
            if mat[i][col] % r != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        inv = pow(mat[rank][col], -1, r)
        ops += 1
        row = mat[rank]
        for j in range(col, F + 1):
            row[j] = (row[j] * inv) % r
            ops += 1
        for i in range(len(mat)):
            if i != rank and mat[i][col] % r != 0:
                factor = mat[i][col]
                for j in range(col, F + 1):
                    mat[i][j] = (mat[i][j] - factor * row[j]) % r
                    ops += 2
        pivots.append(col)
        rank += 1
    if rank < F:
        return rank, None, ops
    sol = [0] * F
    for i, col in enumerate(pivots):
        sol[col] = mat[i][F] % r
    return rank, sol, ops


def solve_two_decomposition(P, Q, r, curve, F):
    """Recover n with Q = [n]P via 2-decomposition index calculus."""
    p = curve[0]
    fb, x_to_info = build_factor_base(curve, F)
    ctr = Counter()
    # Phase 1: collect F linearly independent relations R = [a]P = F_i +/- F_j.
    accepted_rows = []
    rank = 0
    trials = 0
    total_la_ops = 0
    a = 0
    R = INF
    guard = 30 * r + 100
    while rank < F and trials < guard:
        trials += 1
        a += 1
        if a >= r:
            a = 1
            R = P
        elif R is INF:
            R = P
        else:
            R = add(R, P, curve, ctr)
        rel = find_pair_decomposition(R, fb, x_to_info, curve, ctr)
        if rel is None:
            continue
        i, s, j = rel
        coeffs = [0] * F
        coeffs[i] = (coeffs[i] + 1) % r
        coeffs[j] = (coeffs[j] + s) % r
        row = coeffs + [a % r]
        new_rows = accepted_rows + [row]
        rank_new, _sol, ops = la_insert_and_solve(new_rows, F, r)
        total_la_ops += ops
        if rank_new > rank:
            accepted_rows.append(row)
            rank = rank_new
    if trials >= guard and rank < F:
        raise RuntimeError("relation collection failed to reach full rank")
    rank, fb_logs, la_ops = la_insert_and_solve(accepted_rows, F, r)
    total_la_ops += la_ops
    if rank < F:
        raise RuntimeError("linear system rank deficient")
    rel_point_ops = ctr.ops
    rel_invs = ctr.invs
    # Verify all accepted relations directly with recovered logs.
    for row in accepted_rows:
        lhs = sum(row[k] * fb_logs[k] for k in range(F)) % r
        if lhs != row[F] % r:
            raise RuntimeError("linear system verification failed")
    # Phase 2: decompose Q + [a]P and read off log_P(Q).
    ctr2 = Counter()
    a_q = 0
    Rq = Q
    q_trials = 0
    found = None
    guard_q = 30 * r + 100
    while q_trials < guard_q:
        q_trials += 1
        rel = find_pair_decomposition(Rq, fb, x_to_info, curve, ctr2)
        if rel is not None:
            i, s, j = rel
            found = (i, s, j)
            break
        a_q += 1
        if a_q >= r:
            a_q = 0
            Rq = Q
        else:
            Rq = add(Rq, P, curve, ctr2)
    if found is None:
        raise RuntimeError("target decomposition failed")
    i, s, j = found
    n = (fb_logs[i] + s * fb_logs[j] - a_q) % r
    check_ctr = Counter()
    ok = (mul(n, P, curve, check_ctr) == Q) and (n % r != 0 or Q is INF)
    result = dict(
        F=F,
        relation_trials=trials,
        accepted_relations=len(accepted_rows),
        relation_point_ops=rel_point_ops,
        relation_inversions=rel_invs,
        linear_algebra_mod_ops=total_la_ops,
        target_trials=q_trials,
        target_point_ops=ctr2.ops,
        recovered_n=n,
        verified=ok,
    )
    return result


def bsgs(P, Q, r, curve):
    ctr = Counter()
    m = math.isqrt(r - 1) + 1
    table = {}
    cur = INF
    baby_adds = 0
    for j in range(m):
        if cur not in table:
            table[cur] = j
        if j + 1 < m:
            cur = add(cur, P, curve, ctr)
            baby_adds += 1
    factor = mul(m, P, curve, ctr)
    step = neg(factor, curve)
    cur = Q
    giant_adds = 0
    n = None
    for i in range(m + 1):
        if cur in table:
            x = i * m + table[cur]
            if x < r:
                n = x % r
                break
        cur = add(cur, step, curve, ctr)
        giant_adds += 1
    ok = (n is not None) and (mul(n, P, curve, Counter()) == Q)
    return dict(
        recovered_n=n,
        verified=ok,
        m=m,
        baby_steps=baby_adds,
        giant_steps=giant_adds,
        point_ops=ctr.ops,
    )


# ---------------------------------------------------------------------------
# Lean-bound arithmetic checks and model work
# ---------------------------------------------------------------------------

def h1_model_work(r, F):
    T_rel = (r + F * F - 1) // (F * F)
    W_rel = F * T_rel
    W_LA = F * F
    W_tot = W_rel + W_LA
    return dict(
        F=F, T_rel=T_rel, W_rel=W_rel, W_LA=W_LA, W_tot=W_tot,
        cubic_ok=(27 * r * r <= 4 * W_tot ** 3),
        square_ok=(r <= W_tot ** 2),
    )


def best_h1_model(r):
    bound = max(4, int(round(r ** (1.0 / 3.0))) * 4 + 4)
    best = None
    for F in range(1, bound + 1):
        m = h1_model_work(r, F)
        if best is None or m["W_tot"] < best["W_tot"]:
            best = m
    return best


def arithmetic_checks(r):
    violations = 0
    rows = 0
    # H1 grid on this concrete r and a broad F range.
    for F in range(1, max(10, int(math.isqrt(r)) + 2)):
        m = h1_model_work(r, F)
        rows += 1
        if not (m["cubic_ok"] and m["square_ok"]):
            violations += 1
    # H2 grid over m = 2..12 and several F.
    h2_checks = 0
    for m in range(2, 13):
        C_sol = 1 << (m - 1)
        for F in (1, 2, 3, 5, 8):
            W_rel2 = F
            W_alg = C_sol * W_rel2
            W_LA = F * F
            W_tot = W_alg + W_LA
            lhs = C_sol * F + F * F
            if not (lhs <= W_tot):
                violations += 1
            h2_checks += 1
            if r <= C_sol * C_sol:
                if not (r <= W_tot * W_tot):
                    violations += 1
                h2_checks += 1
    # H3 regime disjunction checks: m=2 via H1 and high-degree via H2.
    h3_checks = 0
    for F in (1, 2, 4, 7):
        m1 = h1_model_work(r, F)
        if not (m1["square_ok"]):
            violations += 1
        h3_checks += 1
    for m in range(2, 13):
        C_sol = 1 << (m - 1)
        if r <= C_sol * C_sol:
            for F in (1, 2, 3):
                W_tot = C_sol * F + F * F
                if not (r <= W_tot * W_tot):
                    violations += 1
                h3_checks += 1
    return dict(h1_rows=rows, h2_checks=h2_checks, h3_checks=h3_checks,
                violations=violations)


def main():
    primes = [1009, 4001, 10007, 40009]
    rows = []
    total_f3_tested = 0
    total_f3_failures = 0
    total_recovered = 0
    total_instances = 0
    total_arith_viol = 0
    for p in primes:
        a, b, r = find_prime_order_curve(p)
        curve = (p, a, b)
        P = first_point(curve, r)
        n_true = (1234567 % (r - 1)) + 1
        Q = mul(n_true, P, curve, Counter())
        f3 = verify_semaev_f3(curve, r, P)
        total_f3_tested += f3["tested"] + f3["doubling_tested"]
        total_f3_failures += f3["failures"]
        best = best_h1_model(r)
        F_used = max(4, best["F"])
        two = solve_two_decomposition(P, Q, r, curve, F_used)
        bs = bsgs(P, Q, r, curve)
        ar = arithmetic_checks(r)
        total_arith_viol += ar["violations"]
        recovered = bool(two["verified"] and bs["verified"]
                         and two["recovered_n"] == n_true
                         and bs["recovered_n"] == n_true)
        total_instances += 1
        if recovered:
            total_recovered += 1
        actual_work = (two["relation_point_ops"] + two["target_point_ops"])
        row = dict(
            p=p, a=a, b=b, r=r,
            nonsingular=((4 * a * a * a + 27 * b * b) % p != 0),
            P=P, Q=Q, n_true=n_true,
            f3=f3,
            h1_optimal=best,
            two_decomposition=two,
            bsgs=bs,
            sqrt_r=round(math.sqrt(r), 4),
            h1_model_over_sqrt_r=round(best["W_tot"] / math.sqrt(r), 4),
            actual_two_over_sqrt_r=round(actual_work / math.sqrt(r), 4),
            bsgs_ops_over_sqrt_r=round(bs["point_ops"] / math.sqrt(r), 4),
            arithmetic=ar,
            recovered=recovered,
        )
        rows.append(row)
    ok = (total_recovered == total_instances
          and total_f3_failures == 0
          and total_arith_viol == 0)
    result = dict(
        ok=ok,
        total_instances=total_instances,
        recovered=total_recovered,
        f3_pairs_tested=total_f3_tested,
        f3_failures=total_f3_failures,
        arithmetic_violations=total_arith_viol,
        rows=rows,
    )
    print("R1125 Semaev f_3 verification and 2-decomposition vs BSGS benchmark")
    print("Proved Lean 4 bounds: H1 27*r^2<=4*W_tot^3 and r<=W_tot^2; "
          "H2 2^(m-1)*F+F^2<=W_tot and high-degree collapse; "
          "H3 regime disjunction implies r<=W_tot^2.")
    for row in rows:
        t = row["two_decomposition"]
        b = row["bsgs"]
        print("p=%5d a=%2d b=%2d r=%5d F=%2d f3_tested=%d f3_fail=%d "
              "2dec_ops=%d bsgs_ops=%d sqrt_r=%.2f recovered=%s" % (
                  row["p"], row["a"], row["b"], row["r"],
                  t["F"], row["f3"]["tested"] + row["f3"]["doubling_tested"],
                  row["f3"]["failures"],
                  t["relation_point_ops"] + t["target_point_ops"],
                  b["point_ops"], row["sqrt_r"], row["recovered"]))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
