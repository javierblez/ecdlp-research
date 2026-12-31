#!/usr/bin/env python3
"""T-10627: reduced grevlex Groebner bases and all-degree Hilbert series
for symmetrized Semaev S_4 systems at larger primes (p in [1000, 100000]).
Pure standard library, deterministic.

Four certified prime-order curves are used (p = 1009, 5003, 20011, 99991),
each with three distinct x_Q triples (12 systems total). For each system:
certify the curve (p and r prime, nonsingular, exact point count r, Hasse),
interpolate tilde_S_4(e1,e2,e3;x_Q) from the exact Sylvester resultant
Res_X(S_3(x1,x2,X), S_3(x3,x_Q,X)), homogenize to three quartics G_i in
(e1,e2,e3,h), compute a reduced grevlex (e1>e2>e3>h) Groebner basis by
Buchberger with representations tracked in the input ideal, then
independently verify:
  * every basis element equals its tracked combination of G_1,G_2,G_3
    (so the basis lies in the input ideal),
  * each G_i reduces to 0 modulo the basis (so the ideals are equal),
  * every S-polynomial of the final basis reduces to 0
    (Buchberger criterion: the basis is a Groebner basis),
  * the basis is reduced (monic, no term divisible by another leading term),
  * the Hilbert series of the initial monomial ideal, computed exactly by
    inclusion-exclusion over the leading monomials,
        H(t) = [sum_S (-1)^|S| t^{deg lcm(S)}] / (1-t)^4,
    has numerator (1-t^4)^3, i.e. H(t) = (1+t+t^2+t^3)^3/(1-t) and the
    quotient Hilbert function is 64 for every D >= 9.
Prints ECDLP_RESULT_JSON as the final stdout line; exits 0 iff all checks pass.
Also writes results_t10627.json.
"""
import functools
import itertools
import json
import math
import random
import sys
import time

# (p, a, b, r) certified prime-order curves and 3 distinct x_Q triples,
# each x_Q a valid affine x-coordinate on E: y^2 = x^3 + a*x + b over F_p.
SYSTEMS = [
    ((1009, 0, 11, 967), [(118, 57, 888), (492, 823, 1008),
                           (901, 664, 291)]),
    ((5003, 1, 15, 5081), [(4388, 3153, 3202), (1728, 1285, 183),
                            (632, 3158, 127)]),
    ((20011, 0, 18, 19843), [(16040, 10083, 15162), (7820, 17687, 12614),
                              (13126, 16041, 17294)]),
    ((99991, 4, 6, 99551), [(22424, 38561, 77174), (18456, 94996, 36934),
                            (44599, 79309, 86951)]),
]
# monomials e1^i e2^j e3^k of total degree <= 5 (56 of them)
MONS = [(i, j, d - i - j) for d in range(6) for i in range(d + 1)
        for j in range(d - i + 1)]
assert len(MONS) == 56


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


# ---------- S_3, resultant, interpolation of tilde_S_4 ----------

def s3_coeffs(u, v, a, b, p):
    return ((u - v) ** 2 % p,
            (-2 * ((u + v) * (u * v + a) + 2 * b)) % p,
            ((u * v - a) ** 2 - 4 * b * (u + v)) % p)


def resultant_s4(x1, x2, x3, xq, a, b, p):
    A, B, C = s3_coeffs(x1, x2, a, b, p)
    D, E, F = s3_coeffs(x3, xq, a, b, p)
    return ((A * F - C * D) ** 2 - (A * E - B * D) * (B * F - C * E)) % p


def solve_linear(mat, rhs, p):
    n = len(rhs)
    M = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c] % p)
        M[c], M[piv] = M[piv], M[c]
        inv = pow(M[c][c], -1, p)
        M[c] = [x * inv % p for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [(x - f * y) % p for x, y in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


def interpolate(p, a, b, xq):
    """Coefficients of tilde_S_4 on MONS, from 56 independent evaluations."""
    rng = random.Random(1062700 + 1000 * p + xq)
    rows, vals, basis = [], [], {}
    while len(rows) < 56:
        x1, x2, x3 = (rng.randrange(p) for _ in range(3))
        if x1 == x2 or x3 == xq:
            continue
        e1 = (x1 + x2 + x3) % p
        e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
        e3 = x1 * x2 * x3 % p
        row = [pow(e1, i, p) * pow(e2, j, p) % p * pow(e3, k, p) % p
               for i, j, k in MONS]
        r = row[:]
        for c in sorted(basis):
            if r[c]:
                f = r[c]
                r = [(x - f * y) % p for x, y in zip(r, basis[c])]
        piv = next((c for c in range(56) if r[c]), None)
        if piv is None:
            continue
        inv = pow(r[piv], -1, p)
        basis[piv] = [x * inv % p for x in r]
        rows.append(row)
        vals.append(resultant_s4(x1, x2, x3, xq, a, b, p))
    return solve_linear(rows, vals, p)


def eval_tilde(coeffs, e1, e2, e3, p):
    return sum(c * pow(e1, i, p) * pow(e2, j, p) % p * pow(e3, k, p)
               for c, (i, j, k) in zip(coeffs, MONS)) % p


# ---------- polynomials in (e1,e2,e3,h) over F_p, grevlex e1>e2>e3>h ----------
# A polynomial is a dict {(i,j,k,l): coeff}. A tracked polynomial is
# (poly, [rep1, rep2, rep3]) with poly = sum rep_i * G_i.

@functools.lru_cache(maxsize=None)
def grevlex_key(exp):
    i, j, k, l = exp
    return (i + j + k + l, -l, -k, -j)


def leading(poly):
    exp = max(poly, key=grevlex_key)
    return exp, poly[exp]


def add_scaled(dst, src, factor, shift, p):
    """dst += factor * x^shift * src (in place, pruned)."""
    si, sj, sk, sl = shift
    for (i, j, k, l), c in src.items():
        key = (i + si, j + sj, k + sk, l + sl)
        v = (dst.get(key, 0) + factor * c) % p
        if v:
            dst[key] = v
        elif key in dst:
            del dst[key]
    return dst


def divides(a, b):
    return all(x <= y for x, y in zip(a, b))


def reduce_tracked(poly, rep, basis, p):
    """Normal form of poly modulo basis (list of tracked polys), tracking
    the representation: if poly = sum rep_i G_i on entry, the returned
    (remainder, rep) satisfies remainder = sum rep_i G_i."""
    poly = dict(poly)
    rep = [dict(r) for r in rep]
    remainder = {}
    lts = [leading(b[0])[0] for b in basis]
    while poly:
        exp, coeff = leading(poly)
        for idx, lt in enumerate(lts):
            if divides(lt, exp):
                shift = tuple(e - t for e, t in zip(exp, lt))
                lc = basis[idx][0][lt]
                factor = (-coeff * pow(lc, -1, p)) % p
                add_scaled(poly, basis[idx][0], factor, shift, p)
                for m in range(3):
                    add_scaled(rep[m], basis[idx][1][m], factor, shift, p)
                break
        else:
            remainder[exp] = coeff
            del poly[exp]
    return remainder, rep


def reduce_plain(poly, basis_polys, p):
    """Normal form modulo plain polys (no representation tracking)."""
    poly = dict(poly)
    remainder = {}
    lts = [(leading(b)[0], b) for b in basis_polys]
    while poly:
        exp, coeff = leading(poly)
        for lt, b in lts:
            if divides(lt, exp):
                shift = tuple(e - t for e, t in zip(exp, lt))
                factor = (-coeff * pow(b[lt], -1, p)) % p
                add_scaled(poly, b, factor, shift, p)
                break
        else:
            remainder[exp] = coeff
            del poly[exp]
    return remainder


def spoly_tracked(f, g, p):
    lf, cf = leading(f[0])
    lg, cg = leading(g[0])
    lcm = tuple(max(x, y) for x, y in zip(lf, lg))
    sf = tuple(x - y for x, y in zip(lcm, lf))
    sg = tuple(x - y for x, y in zip(lcm, lg))
    poly = {}
    add_scaled(poly, f[0], pow(cf, -1, p), sf, p)
    add_scaled(poly, g[0], (-pow(cg, -1, p)) % p, sg, p)
    rep = []
    for m in range(3):
        r = {}
        add_scaled(r, f[1][m], pow(cf, -1, p), sf, p)
        add_scaled(r, g[1][m], (-pow(cg, -1, p)) % p, sg, p)
        rep.append(r)
    return poly, rep


def groebner(G, p):
    """Buchberger with product criterion; returns a Groebner basis
    (tracked) of the ideal generated by G (list of 3 plain polys)."""
    basis = []
    for idx, g in enumerate(G):
        rep = [{}, {}, {}]
        rep[idx] = {(0, 0, 0, 0): 1}
        basis.append((dict(g), rep))
    pairs = [(0, 1), (0, 2), (1, 2)]
    while pairs:
        # process the pair of smallest lcm degree first
        def lcm_deg(pair):
            lf = leading(basis[pair[0]][0])[0]
            lg = leading(basis[pair[1]][0])[0]
            return sum(max(x, y) for x, y in zip(lf, lg))
        pairs.sort(key=lcm_deg)
        i, j = pairs.pop(0)
        lf = leading(basis[i][0])[0]
        lg = leading(basis[j][0])[0]
        if all(min(x, y) == 0 for x, y in zip(lf, lg)):
            continue  # product criterion
        poly, rep = spoly_tracked(basis[i], basis[j], p)
        rem, rem_rep = reduce_tracked(poly, rep, basis, p)
        if rem:
            basis.append((rem, rem_rep))
            new = len(basis) - 1
            pairs.extend((k, new) for k in range(new))
    return basis


def make_reduced(basis, p):
    """Interreduce to the reduced Groebner basis, keeping representations.
    First drop elements whose leading term is divisible by another's."""
    basis = list(basis)
    changed = True
    while changed:
        changed = False
        lts = [leading(b[0])[0] for b in basis]
        for i in range(len(basis)):
            if any(i != j and divides(lts[j], lts[i])
                   for j in range(len(basis))):
                del basis[i]
                changed = True
                break
    out = []
    for i, (poly, rep) in enumerate(basis):
        others = [b for j, b in enumerate(basis) if j != i]
        rem, rem_rep = reduce_tracked(poly, rep, others, p)
        assert rem, "basis element reduced to zero during interreduction"
        # make monic
        _, lc = leading(rem)
        inv = pow(lc, -1, p)
        rem = {e: c * inv % p for e, c in rem.items()}
        rem_rep = [{e: c * inv % p for e, c in r.items()} for r in rem_rep]
        out.append((rem, rem_rep))
    out.sort(key=lambda b: grevlex_key(leading(b[0])[0]), reverse=True)
    return out


def mul(a, b, p):
    out = {}
    for (i, j, k, l), c in a.items():
        add_scaled(out, b, c, (i, j, k, l), p)
    return out


def hilbert_numerator(lts):
    """Exact numerator of the Hilbert series of R/(lts) via
    inclusion-exclusion: sum_S (-1)^|S| t^{deg lcm(S)}."""
    n = len(lts)
    lcms = [None] * (1 << n)
    lcms[0] = (0, 0, 0, 0)
    numer = {0: 1}
    for mask in range(1, 1 << n):
        low = mask & (-mask)
        idx = low.bit_length() - 1
        prev = lcms[mask ^ low]
        lt = lts[idx]
        cur = tuple(max(x, y) for x, y in zip(prev, lt))
        lcms[mask] = cur
        deg = sum(cur)
        sign = -1 if mask.bit_count() % 2 else 1
        numer[deg] = numer.get(deg, 0) + sign
    return {d: c for d, c in sorted(numer.items()) if c}


def hilbert_values(numer, dmax):
    """Coefficients of numer(t)/(1-t)^4 up to dmax."""
    vals = []
    for D in range(dmax + 1):
        vals.append(sum(c * math.comb(D - d + 3, 3)
                        for d, c in numer.items() if d <= D))
    return vals


def certify_curve(p, a, b, r):
    errs = []
    if not is_prime(p):
        errs.append(f"p={p} not prime")
    if not is_prime(r):
        errs.append(f"r={r} not prime")
    if (4 * a ** 3 + 27 * b ** 2) % p == 0:
        errs.append(f"p={p} singular curve")
    count = p + 1 + sum(legendre(x ** 3 + a * x + b, p) for x in range(p))
    if count != r:
        errs.append(f"p={p} point count {count} != r={r}")
    if abs(r - (p + 1)) > 2 * math.isqrt(p) + 1:
        errs.append(f"p={p} Hasse bound violated")
    return {"p": p, "a": a, "b": b, "r": r, "point_count": count,
            "hasse_ok": abs(r - (p + 1)) <= 2 * math.sqrt(p) + 1e-9,
            "errors": errs}


def main():
    t0 = time.time()
    violations = []
    residual_checks = 0
    g_reduction_checks = 0
    spair_checks = 0
    membership_checks = 0
    systems_out = []
    curves_out = []

    for (p, a, b, r), triples in SYSTEMS:
        cert = certify_curve(p, a, b, r)
        curves_out.append(cert)
        violations.extend(cert["errors"])
        if r >= p and is_prime(r):
            # #E(F_p) = r prime implies E(F_p) is cyclic of prime order r.
            pass

        # interpolate tilde_S_4 for the 9 x_Q values of this curve
        coeffs_by_xq = {}
        for trip in triples:
            for xq in trip:
                if xq % p == 0 or legendre(xq ** 3 + a * xq + b, p) != 1:
                    violations.append(f"p={p} xQ={xq}: not a valid affine x")
                coeffs = interpolate(p, a, b, xq)
                coeffs_by_xq[xq] = coeffs
                if any(c for c, m in zip(coeffs, MONS) if sum(m) == 5):
                    violations.append(f"p={p} xQ={xq}: degree-5 part nonzero")
                if coeffs[MONS.index((0, 0, 4))] != 1:
                    violations.append(f"p={p} xQ={xq}: e3^4 coeff != 1")
                rng = random.Random(1062777 + 1000 * p + xq)
                done = 0
                while done < 30:
                    x1, x2, x3 = (rng.randrange(p) for _ in range(3))
                    if x1 == x2 or x3 == xq:
                        continue
                    e1 = (x1 + x2 + x3) % p
                    e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
                    e3 = x1 * x2 * x3 % p
                    residual_checks += 1
                    done += 1
                    if eval_tilde(coeffs, e1, e2, e3, p) != \
                            resultant_s4(x1, x2, x3, xq, a, b, p):
                        violations.append(
                            f"p={p} xQ={xq}: residual mismatch")
        for trip in triples:
            if len(set(trip)) != 3:
                violations.append(f"p={p} trip={trip}: x_Q not distinct")
            G = []
            for xq in trip:
                g = {}
                for c, (i, j, k) in zip(coeffs_by_xq[xq], MONS):
                    if c and i + j + k <= 4:
                        g[(i, j, k, 4 - i - j - k)] = c
                G.append(g)
            basis = make_reduced(groebner(G, p), p)
            polys = [b[0] for b in basis]
            lts = [leading(poly)[0] for poly in polys]

            # independent verification 1: membership via tracked reps
            for poly, rep in basis:
                membership_checks += 1
                acc = {}
                for m in range(3):
                    acc = add_scaled(acc, mul(rep[m], G[m], p), 1,
                                     (0, 0, 0, 0), p)
                if acc != poly:
                    violations.append(
                        f"p={p} trip={trip}: basis element not in ideal")
            # independent verification 2: G_i reduce to 0
            for g in G:
                g_reduction_checks += 1
                if reduce_plain(g, polys, p):
                    violations.append(
                        f"p={p} trip={trip}: G_i does not reduce to 0")
            # independent verification 3: all S-pairs reduce to 0
            for f, g in itertools.combinations(polys, 2):
                spair_checks += 1
                lf, cf = leading(f)
                lg, cg = leading(g)
                lcm = tuple(max(x, y) for x, y in zip(lf, lg))
                sp = {}
                add_scaled(sp, f, pow(cf, -1, p),
                           tuple(x - y for x, y in zip(lcm, lf)), p)
                add_scaled(sp, g, (-pow(cg, -1, p)) % p,
                           tuple(x - y for x, y in zip(lcm, lg)), p)
                if reduce_plain(sp, polys, p):
                    violations.append(
                        f"p={p} trip={trip}: S-pair does not reduce to 0")
            # independent verification 4: reducedness
            for i, poly in enumerate(polys):
                if poly[lts[i]] != 1:
                    violations.append(f"p={p} trip={trip}: not monic")
                for exp in poly:
                    for j, lt in enumerate(lts):
                        if j != i and divides(lt, exp):
                            violations.append(
                                f"p={p} trip={trip}: not reduced")
            # Hilbert series of the initial ideal
            numer = hilbert_numerator(lts)
            expected = {0: 1, 4: -3, 8: 3, 12: -1}
            if numer != expected:
                violations.append(
                    f"p={p} trip={trip}: Hilbert numerator {numer}")
            hvals = hilbert_values(numer, 20)
            if any(hvals[D] != 64 for D in range(9, 21)):
                violations.append(
                    f"p={p} trip={trip}: H(D) != 64 for some D in 9..20")
            # direct standard-monomial count cross-check, D <= 16
            for D in range(17):
                cnt = 0
                for i in range(D + 1):
                    for j in range(D - i + 1):
                        for k in range(D - i - j + 1):
                            exp = (i, j, k, D - i - j - k)
                            if not any(divides(lt, exp) for lt in lts):
                                cnt += 1
                if cnt != hvals[D]:
                    violations.append(
                        f"p={p} trip={trip}: standard count D={D} "
                        f"{cnt} != {hvals[D]}")
            systems_out.append({
                "p": p, "a": a, "b": b, "r": r, "triple": list(trip),
                "gb_size": len(polys),
                "gb_degrees": sorted(sum(lt) for lt in lts),
                "leading_monomials": [list(lt) for lt in lts],
                "gb_terms": [len(poly) for poly in polys],
                "hilbert_numerator": {str(d): c for d, c in numer.items()},
                "H_0_16": hvals[:17],
            })

    ok = not violations
    summary = {
        "ok": ok,
        "curves": len(curves_out),
        "systems": len(systems_out),
        "residual_checks": residual_checks,
        "g_reduction_checks": g_reduction_checks,
        "spair_checks": spair_checks,
        "membership_checks": membership_checks,
        "gb_sizes": sorted({s["gb_size"] for s in systems_out}),
        "gb_degree_multisets": sorted({tuple(s["gb_degrees"])
                                       for s in systems_out}),
        "hilbert_numerators": [
            {str(d): c for d, c in sorted({int(k): v for k, v in
                                           s["hilbert_numerator"].items()}.items())}
            for s in systems_out],
        "violations": violations[:20],
        "runtime_s": round(time.time() - t0, 2),
    }
    out = {"summary": summary, "curves": curves_out, "systems": systems_out}
    with open("results_t10627.json", "w") as f:
        json.dump(out, f, indent=1)
    print(json.dumps(out))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        {"ok": ok, "systems": len(systems_out),
         "spair_checks": spair_checks,
         "membership_checks": membership_checks,
         "residual_checks": residual_checks}))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
