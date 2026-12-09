"""T-0336: exact GLV plus-kernel basis certificates, Gauss checks and scalar reconstruction.
Plus kernel L = {(u,v) in Z^2 : u + lam*v = 0 (mod r)}.  Pure integer arithmetic, no floats."""
import json, random, sys, itertools

OPS = {"mul": 0, "add": 0, "cmp": 0}

def kernel_residue(r, lam, row, sign=+1):
    """(u + sign*lam*v) mod r, with counted operations."""
    u, v = row
    OPS["mul"] += 1; OPS["add"] += 1
    return (u + sign * lam * v) % r

def det2(rows):
    (a, b), (c, d) = rows
    OPS["mul"] += 2; OPS["add"] += 1
    return a * d - b * c

def certify(r, lam, rows, sign=+1):
    """Certificate that rows span the whole kernel {u + sign*lam*v = 0 mod r}.
    Returns (accepted, reason, data).  Accepted iff r>1, both rows in the kernel, |det| = r."""
    if not (isinstance(r, int) and r > 1): return False, "r must be an integer > 1", {}
    if len(rows) != 2 or any(len(x) != 2 for x in rows): return False, "need two integer rows", {}
    lam %= r
    for i, row in enumerate(rows):
        if kernel_residue(r, lam, row, sign) != 0:
            return False, f"row {i+1} not in kernel (sign {sign:+d})", {}
    D = det2(rows)
    OPS["cmp"] += 1
    if abs(D) != r:
        return False, f"|det| = {abs(D)} != r", {"det": D}
    return True, "rows span the whole kernel", {"det": D}

def gram(rows):
    (a, b), (c, d) = rows
    OPS["mul"] += 6; OPS["add"] += 3
    return a*a + b*b, c*c + d*d, a*c + b*d

def gauss_conditions(rows):
    """Exact Gauss conditions: |v1|^2 <= |v2|^2 (ties allowed) and 2|v1.v2| <= |v1|^2 (equality allowed).
    Certifies (Lagrange-Gauss, for a basis of a rank-2 lattice) that v1 is a shortest nonzero lattice
    vector and v2 is a shortest vector among those independent of v1; it does not certify uniqueness."""
    n1, n2, dot = gram(rows)
    OPS["cmp"] += 2
    return n1 <= n2 and 2 * abs(dot) <= n1, {"n1": n1, "n2": n2, "dot": dot}

def round_half_up(num, den):
    """Exact round(num/den), ties toward +infinity; den != 0."""
    if den < 0: num, den = -num, -den
    OPS["mul"] += 1; OPS["add"] += 1
    return (2 * num + den) // (2 * den)

def decompose(r, lam, rows, n):
    """Coordinate rounding. Solve (n,0) = a*v1 + b*v2 over Q (Cramer), round a, b half-up,
    c = round(a) v1 + round(b) v2 in L, return (n1, n2) = (n,0) - c.
    Then n1 + lam*n2 = n - (c.u + lam*c.v) = n (mod r) because c is in the kernel."""
    (x1, y1), (x2, y2) = rows
    D = x1 * y2 - x2 * y1
    OPS["mul"] += 4; OPS["add"] += 3
    a = round_half_up(n * y2, D)
    b = round_half_up(-n * y1, D)
    n1 = n - (a * x1 + b * x2)
    n2 = -(a * y1 + b * y2)
    OPS["mul"] += 5
    return n1, n2

def coord_bounds(rows):
    (x1, y1), (x2, y2) = rows
    return (abs(x1) + abs(x2)), (abs(y1) + abs(y2))   # |n1|<=this/2, |n2|<=this/2

def gauss_reduce_plus(r, lam):
    """Gauss/Lagrange reduction starting from the plus-kernel basis (r,0), (-lam mod r, 1)."""
    v1, v2 = (r, 0), ((-lam) % r, 1)
    def nn(v): return v[0]*v[0] + v[1]*v[1]
    while True:
        if nn(v1) > nn(v2): v1, v2 = v2, v1
        dot = v1[0]*v2[0] + v1[1]*v2[1]
        m = round_half_up(dot, nn(v1))
        if m == 0: break
        v2 = (v2[0] - m*v1[0], v2[1] - m*v1[1])
    if nn(v1) > nn(v2): v1, v2 = v2, v1
    return [v1, v2]

# ---------------------------------------------------------------------------------------------
# independent brute-force references on small moduli
def brute_kernel_vectors(r, lam, box):
    return [(u, v) for u in range(-box, box+1) for v in range(-box, box+1)
            if (u, v) != (0, 0) and (u + lam * v) % r == 0]

def in_span(rows, vec):
    (x1, y1), (x2, y2) = rows
    D = x1*y2 - x2*y1
    a_num = vec[0]*y2 - vec[1]*x2
    b_num = -vec[0]*y1 + vec[1]*x1
    return D != 0 and a_num % D == 0 and b_num % D == 0

def brute_checks(rng):
    stats = {"moduli": 0, "bases_checked": 0, "span_equals_kernel": True, "shortest_matches": True,
             "decomp_ok": True, "decomp_bound_ok": True, "ties_seen": 0, "decomps": 0}
    for r in [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 181, 193]:
        for lam in [x for x in range(2, r) if (x*x + x + 1) % r == 0]:
            stats["moduli"] += 1
            rows = gauss_reduce_plus(r, lam)
            ok, why, _ = certify(r, lam, rows)
            g, _ = gauss_conditions(rows)
            assert ok and g, (r, lam, rows, why)
            stats["bases_checked"] += 1
            box = int(r ** 0.5) * 3 + 3
            vecs = brute_kernel_vectors(r, lam, box)
            # every brute-force kernel vector must lie in the integer span of the certified rows
            if not all(in_span(rows, w) for w in vecs): stats["span_equals_kernel"] = False
            # shortest nonzero kernel vector length equals |v1|^2
            if min(u*u + v*v for u, v in vecs) != rows[0][0]**2 + rows[0][1]**2: stats["shortest_matches"] = False
            bx, by = coord_bounds(rows)
            for n in range(r):
                n1, n2 = decompose(r, lam, rows, n)
                stats["decomps"] += 1
                if (n1 + lam * n2 - n) % r != 0: stats["decomp_ok"] = False
                if 2 * abs(n1) > bx or 2 * abs(n2) > by: stats["decomp_bound_ok"] = False
                (x1, y1), (x2, y2) = rows
                D = x1*y2 - x2*y1
                if (2 * n * y2) % (2 * abs(D)) == abs(D) or (2 * n * y1) % (2 * abs(D)) == abs(D):
                    stats["ties_seen"] += 1
    return stats

# ---------------------------------------------------------------------------------------------
def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n-1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        l = 3*x1*x1 * pow(2*y1 % p, -1, p) % p
    else:
        l = (y2-y1) * pow((x2-x1) % p, -1, p) % p
    x3 = (l*l - x1 - x2) % p
    return (x3, (l*(x1-x3) - y1) % p)

def ec_mul(k, P, p):
    R = None
    if k < 0: k, P = -k, (P[0], (-P[1]) % p) if P else None
    while k:
        if k & 1: R = ec_add(R, P, p)
        P = ec_add(P, P, p); k >>= 1
    return R

def toy_curves(rng, count=3, bits=(16, 18, 20)):
    out = []
    for k in bits[:count]:
        while True:
            p = rng.randrange(1 << (k-1), 1 << k)
            if p % 3 != 1 or not is_prime(p): continue
            sq = bytearray(p)
            for i in range(p): sq[i*i % p] = 1
            found = False
            for b in range(1, 40):
                n = 1
                for x in range(p):
                    rhs = (x*x*x + b) % p
                    n += 1 if rhs == 0 else (2 if sq[rhs] else 0)
                if is_prime(n) and n != p and n % 3 == 1:
                    out.append((p, b, n)); found = True; break
            if found: break
    return out

def toy_checks(rng):
    res = []; all_ok = True
    for p, b, r in toy_curves(rng):
        # point of prime order r: any non-identity point
        while True:
            x = rng.randrange(p); rhs = (x**3 + b) % p
            if rhs and pow(rhs, (p-1)//2, p) == 1:
                break
        # sqrt via Tonelli-Shanks
        def sqrt_mod(a):
            q, e = p-1, 0
            while q % 2 == 0: q //= 2; e += 1
            z = 2
            while pow(z, (p-1)//2, p) != p-1: z += 1
            c = pow(z, q, p); y = pow(a, (q+1)//2, p); t = pow(a, q, p); m = e
            while t != 1:
                i, t2 = 0, t
                while t2 != 1: t2 = t2*t2 % p; i += 1
                bb = pow(c, 1 << (m-i-1), p); y = y*bb % p; c = bb*bb % p; t = t*c % p; m = i
            return y
        P = (x, sqrt_mod(rhs))
        assert ec_mul(r, P, p) is None
        beta = next(g for g in range(2, p) if pow(g, 3, p) == 1)
        phiP = ((beta * P[0]) % p, P[1])
        # find lambda with phi(P) = [lambda]P using the two roots of x^2+x+1 mod r (via Tonelli on r)
        # roots: lambda = (-1 +- s)/2 with s^2 = -3 mod r
        rr = r
        q, e = rr-1, 0
        while q % 2 == 0: q //= 2; e += 1
        a = (-3) % rr; z = 2
        while pow(z, (rr-1)//2, rr) != rr-1: z += 1
        c = pow(z, q, rr); s = pow(a, (q+1)//2, rr); t = pow(a, q, rr); m = e
        while t != 1:
            i, t2 = 0, t
            while t2 != 1: t2 = t2*t2 % rr; i += 1
            bb = pow(c, 1 << (m-i-1), rr); s = s*bb % rr; c = bb*bb % rr; t = t*c % rr; m = i
        inv2 = pow(2, -1, rr)
        roots = [((-1 + s) * inv2) % rr, ((-1 - s) * inv2) % rr]
        lam = next(l for l in roots if ec_mul(l, P, p) == phiP)
        rows = gauss_reduce_plus(r, lam)
        ok, _, _ = certify(r, lam, rows); g, _ = gauss_conditions(rows)
        trials = 40; good = 0
        for _ in range(trials):
            n = rng.randrange(r)
            n1, n2 = decompose(r, lam, rows, n)
            lhs = ec_mul(n, P, p)
            rhs2 = ec_add(ec_mul(n1, P, p), ec_mul(n2, phiP, p), p)
            good += (lhs == rhs2)
        all_ok &= ok and g and good == trials
        res.append({"p": p, "b": b, "r": r, "p_prime": is_prime(p), "r_prime": is_prime(r),
                    "lam": lam, "rows": rows, "certified": ok, "gauss": g,
                    "max_coord_bound": max(coord_bounds(rows)) // 2, "sqrt_r": int(r**0.5),
                    "group_equation_ok": f"{good}/{trials}"})
    return res, all_ok

def witness_and_adversarial():
    out = {}
    r, lam = 263047, 50754
    bad = [(57, 482), (539, -57)]
    ok, why, d = certify(r, lam, bad, +1)
    out["witness_plus_rejected"] = (not ok) and "not in kernel" in why
    ok_m, _, dm = certify(r, lam, bad, -1)
    out["witness_is_minus_kernel_basis"] = ok_m and dm["det"] == -r
    fixed = [(57, -482), (539, 57)]
    okf, _, df = certify(r, lam, fixed, +1)
    out["reflected_accepted"] = okf and df["det"] == r
    out["gram_preserved"] = gram(bad) == gram(fixed)
    out["gauss_on_witness"] = gauss_conditions(fixed)[0]
    adv = {}
    adv["wrong_sign"] = not certify(r, lam, bad, +1)[0]
    adv["wrong_eigenvalue_rejected"] = not certify(r, (lam + 1) % r, fixed, +1)[0]
    adv["singular"] = certify(r, lam, [(57, -482), (114, -964)], +1)[1].startswith("|det|")
    adv["det_too_large"] = (not certify(r, lam, [(114, -964), (539, 57)], +1)[0])
    adv["det_too_large_reason"] = certify(r, lam, [(114, -964), (539, 57)], +1)[1]
    adv["proper_sublattice_rejected"] = not certify(r, lam, [(2*57, -2*482), (539, 57)], +1)[0]
    adv["bad_gauss_order"] = not gauss_conditions([fixed[1], fixed[0]])[0] or gram(fixed)[0] == gram(fixed)[1]
    adv["bad_gauss_dot"] = not gauss_conditions([(5, 0), (4, 5)])[0]
    adv["tie_convention_boundary_accepted"] = gauss_conditions([(2, 0), (1, 2)])[0]   # n1=4,n2=5,2|dot|=4=n1
    # rounding ties: unit tests of the exact half-up rounding, positive and negative denominators
    adv["tie_round_half_up_exact"] = [round_half_up(1, 2), round_half_up(-1, 2), round_half_up(3, 2),
        round_half_up(-3, 2), round_half_up(3, -2), round_half_up(1, -2), round_half_up(7, 4)] == [1, 0, 2, -1, -1, 0, 2]
    # with |det| = r odd, an exact tie num/det = k + 1/2 needs 2*num = (2k+1)*r, impossible for
    # num = n*y2 integer unless r | ... ; brute force confirms no tie occurs for any certified basis (ties_seen = 0)
    adv["no_tie_possible_when_r_odd_ties_seen_zero"] = None  # filled in main from the brute-force run
    out["adversarial"] = adv
    return out

def main():
    rng = random.Random(20261209)
    OPS.update(mul=0, add=0, cmp=0)
    br = brute_checks(rng)
    wa = witness_and_adversarial()
    toy, toy_ok = toy_checks(rng)
    # operation counters for ONE certification + one decomposition (constant)
    OPS.update(mul=0, add=0, cmp=0)
    certify(263047, 50754, [(57, -482), (539, 57)]); gauss_conditions([(57, -482), (539, 57)])
    cert_ops = dict(OPS)
    OPS.update(mul=0, add=0, cmp=0)
    decompose(263047, 50754, [(57, -482), (539, 57)], 123456)
    dec_ops = dict(OPS)
    wa["adversarial"]["no_tie_possible_when_r_odd_ties_seen_zero"] = (br["ties_seen"] == 0)
    adv_ok = all(v for k, v in wa["adversarial"].items() if k != "det_too_large_reason")
    ok = (br["span_equals_kernel"] and br["shortest_matches"] and br["decomp_ok"] and br["decomp_bound_ok"]
          and toy_ok and wa["witness_plus_rejected"] and wa["witness_is_minus_kernel_basis"]
          and wa["reflected_accepted"] and wa["gram_preserved"] and adv_ok)
    print(json.dumps({"ok": ok, "brute": br, "witness": wa, "toy": toy,
                      "ops_certify_plus_gauss": cert_ops, "ops_decompose": dec_ops}), file=sys.stderr)
    print(json.dumps({"ok": ok, "span_equals_kernel": br["span_equals_kernel"],
                      "shortest_matches": br["shortest_matches"], "decomp_ok": br["decomp_ok"],
                      "decomp_bound_ok": br["decomp_bound_ok"], "toy_group_equation_ok": toy_ok,
                      "witness_plus_rejected": wa["witness_plus_rejected"],
                      "reflected_accepted": wa["reflected_accepted"], "adversarial_ok": adv_ok}))

if __name__ == "__main__":
    main()
