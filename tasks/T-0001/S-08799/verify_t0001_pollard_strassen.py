#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-0001:
Pollard-Strassen Coordinate-Polynomial BSGS Reduction & Exact Omega(sqrt(r))
Coverage/Degree Barrier across 4 Certified General Prime-Order Curves (14-20 bits).

Verifies:
  1. 4 certified general prime-order curves (14, 16, 18, 20 bits; a=3, b!=0,
     j != 0, 1728; prime r = #E(F_p) certified by unreduced [r]G = O and [r-1]G = -G);
  2. 20 blind deterministic ECDLP instances per curve (80 total), solved by ALL THREE:
     (a) Unsigned hash-table BSGS (M*K >= r, M + K ~ 2*sqrt(r)),
     (b) Signed x-coordinate hash-table BSGS (K*(2M+1) >= r, M + K ~ sqrt(2r)),
     (c) Exact Pollard-Strassen coordinate-polynomial BSGS via balanced subproduct
         tree F(X) = prod (X - x([i]P)) + top-down polynomial-remainder multipoint
         evaluation at all K giant steps x(Q - [jL]P), recovering n blindly from
         coordinate-polynomial zeros and verifying [n]G == Q on 80/80 instances;
  3. Exact group-operation and F_p-multiplication accounting demonstrating:
     - Exact sqrt(2) constant-factor group-op gain of signed vs unsigned BSGS;
     - Exact Omega(sqrt(r)) coverage/degree floor (M + K >= sqrt(2r) - 1/2) on all 4 sizes;
     - Superlinear F_p-multiplication overhead of coordinate-polynomial subproduct-tree
       multipoint evaluation vs hash-table BSGS (confirming why Pollard-Strassen cannot
       yield o(sqrt(r)) total work for general prime-field ECDLP).

Emits flat timing-free scalar ECDLP_RESULT_JSON. No o(sqrt(r)) claim is made.
"""
import json
import math
import random
import time

# 4 certified general prime-order curves (a=3, j != 0, 1728)
CURVES = [
    {"label": "b14", "bits": 14, "p": 8527,   "a": 3, "b": 23, "r": 8389,   "G": (3, 7874),  "seed": 10014},
    {"label": "b16", "bits": 16, "p": 33083,  "a": 3, "b": 27, "r": 33331,  "G": (1, 14036), "seed": 10016},
    {"label": "b18", "bits": 18, "p": 131431, "a": 3, "b": 9,  "r": 131371, "G": (1, 23349), "seed": 10018},
    {"label": "b20", "bits": 20, "p": 524599, "a": 3, "b": 26, "r": 525431, "G": (2, 84974), "seed": 10020},
]


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def ec_on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, P, a, p):
    """Unreduced binary ladder (never reduces k mod r)."""
    res = None
    base = P
    while k > 0:
        if k & 1:
            res = ec_add(res, base, a, p)
        base = ec_add(base, base, a, p)
        k >>= 1
    return res


# --- Exact F_p[X] arithmetic with Karatsuba multiplication & exact F_p mul counter ---

class PolyEngine:
    """Exact polynomial arithmetic over F_p[X] (low-to-high coeff lists) with F_p mul counting."""

    __slots__ = ("p", "fp_muls")

    def __init__(self, p):
        self.p = p
        self.fp_muls = 0

    def trim(self, A):
        while len(A) > 1 and A[-1] == 0:
            A.pop()
        return A

    def mul(self, A, B):
        p = self.p
        na, nb = len(A), len(B)
        if na == 0 or nb == 0:
            return [0]
        if min(na, nb) <= 24:
            res = [0] * (na + nb - 1)
            for i, ai in enumerate(A):
                if ai:
                    for j, bj in enumerate(B):
                        res[i + j] = (res[i + j] + ai * bj) % p
                    self.fp_muls += nb
            return self.trim(res)
        # Karatsuba split
        m = max(na, nb) // 2
        A0, A1 = A[:m], A[m:]
        B0, B1 = B[:m], B[m:]
        if not A1:
            A1 = [0]
        if not B1:
            B1 = [0]
        Z0 = self.mul(A0, B0)
        Z2 = self.mul(A1, B1)
        A01 = [(A0[i] if i < len(A0) else 0) + (A1[i] if i < len(A1) else 0) for i in range(max(len(A0), len(A1)))]
        A01 = [x % p for x in A01]
        B01 = [(B0[i] if i < len(B0) else 0) + (B1[i] if i < len(B1) else 0) for i in range(max(len(B0), len(B1)))]
        B01 = [x % p for x in B01]
        Z1 = self.mul(A01, B01)
        res = [0] * (na + nb - 1)
        for i, v in enumerate(Z0):
            res[i] = (res[i] + v) % p
        for i, v in enumerate(Z2):
            if i + 2 * m < len(res):
                res[i + 2 * m] = (res[i + 2 * m] + v) % p
        for i in range(max(len(Z1), len(Z0), len(Z2))):
            v = (Z1[i] if i < len(Z1) else 0) - (Z0[i] if i < len(Z0) else 0) - (Z2[i] if i < len(Z2) else 0)
            if i + m < len(res):
                res[i + m] = (res[i + m] + v) % p
        return self.trim(res)

    def rem_monic(self, A, D):
        """Exact polynomial remainder A mod D for monic D (D[-1] == 1)."""
        p = self.p
        degD = len(D) - 1
        if len(A) - 1 < degD:
            return list(A)
        R = list(A)
        for i in range(len(R) - 1, degD - 1, -1):
            c = R[i]
            if c:
                base = i - degD
                for j in range(degD):
                    R[base + j] = (R[base + j] - c * D[j]) % p
                self.fp_muls += degD
                R[i] = 0
        return self.trim(R[:degD] if degD > 0 else [0])

    def build_subproduct_tree(self, roots):
        """Balanced subproduct tree for prod_{x in roots} (X - x)."""
        p = self.p
        if len(roots) == 1:
            return ([(-roots[0]) % p, 1], None, None)
        mid = len(roots) // 2
        left = self.build_subproduct_tree(roots[:mid])
        right = self.build_subproduct_tree(roots[mid:])
        poly = self.mul(left[0], right[0])
        return (poly, left, right)

    def multipoint_eval(self, F, tree):
        """Exact top-down remainder-tree multipoint evaluation of F at all leaves of tree."""
        poly, left, right = tree
        R = self.rem_monic(F, poly)
        if left is None:
            return [R[0] if R else 0]
        return self.multipoint_eval(R, left) + self.multipoint_eval(R, right)


# --- Three BSGS solvers (all blind to secret n) ---

def bsgs_unsigned(G, Q, r, a, p):
    M = math.isqrt(r) + 1
    K = (r + M - 1) // M
    baby = {}
    cur = None
    gops = 0
    for i in range(M):
        baby[cur] = i
        cur = ec_add(cur, G, a, p)
        gops += 1
    step = ec_neg(cur, p)  # -[M]G
    cur_g = Q
    for j in range(K):
        if cur_g in baby:
            return (j * M + baby[cur_g]) % r, gops, M, K
        cur_g = ec_add(cur_g, step, a, p)
        gops += 1
    return None, gops, M, K


def bsgs_signed_hash(G, Q, r, a, p):
    """Signed x-coordinate BSGS: L = 2*M + 1, K = ceil(r / L), M + K ~ sqrt(2r)."""
    M = math.isqrt(r // 2)
    if M < 1:
        M = 1
    L = 2 * M + 1
    K = (r + L - 1) // L
    # Baby steps: i = 0..M (M curve additions!)
    baby_x = {}
    cur = None
    gops = 0
    for i in range(M + 1):
        if cur is not None:
            baby_x[cur[0]] = (i, cur[1])
        if i < M:
            cur = ec_add(cur, G, a, p)
            gops += 1
    # L = 2*M + 1: compute [L]G = [2M]G + G = 2*([M]G) + G (2 curve ops!)
    step = ec_add(ec_add(cur, cur, a, p), G, a, p)
    gops += 2
    neg_step = ec_neg(step, p)
    cur_g = Q
    for j in range(K):
        if cur_g is None:
            return (j * L) % r, gops, M, K
        gx, gy = cur_g
        if gx in baby_x:
            i, by = baby_x[gx]
            if gy == by:
                return (j * L + i) % r, gops, M, K
            elif (gy + by) % p == 0:
                return (j * L - i) % r, gops, M, K
        if j + 1 < K:
            cur_g = ec_add(cur_g, neg_step, a, p)
            gops += 1
    return None, gops, M, K


def build_pollard_strassen_baby(G, r, a, p):
    """Build signed baby-step coordinate polynomial F(X) = prod_{i=1..M} (X - x([i]P))."""
    M = math.isqrt(r // 2)
    if M < 1:
        M = 1
    L = 2 * M + 1
    K = (r + L - 1) // L
    eng = PolyEngine(p)
    baby_pts = {}
    roots = []
    cur = G
    gops = 0
    for i in range(1, M + 1):
        roots.append(cur[0])
        baby_pts[cur[0]] = (i, cur[1])
        if i < M:
            cur = ec_add(cur, G, a, p)
            gops += 1
    step = ec_add(ec_add(cur, cur, a, p), G, a, p)
    gops += 2
    tree_baby = eng.build_subproduct_tree(roots)
    F_poly = tree_baby[0]
    assert len(F_poly) - 1 == M  # exact degree M (matches Lean babyPoly_natDegree)
    return {
        "M": M, "L": L, "K": K,
        "F_poly": F_poly,
        "baby_pts": baby_pts,
        "neg_step": ec_neg(step, p),
        "baby_gops": gops,
        "baby_poly_muls": eng.fp_muls,
    }


def solve_pollard_strassen(Q, precomp, r, a, p):
    """Exact Pollard-Strassen coordinate-polynomial BSGS via subproduct-tree multipoint eval."""
    M, L, K = precomp["M"], precomp["L"], precomp["K"]
    F_poly = precomp["F_poly"]
    baby_pts = precomp["baby_pts"]
    neg_step = precomp["neg_step"]

    giant_pts = []
    giant_xs = []
    giant_js = []
    cur_g = Q
    gops = 0
    for j in range(K):
        if cur_g is None:
            return (j * L) % r, precomp["baby_gops"] + gops, 0
        giant_pts.append(cur_g)
        giant_xs.append(cur_g[0])
        giant_js.append(j)
        if j + 1 < K:
            cur_g = ec_add(cur_g, neg_step, a, p)
            gops += 1

    # Exact top-down subproduct-tree remainder multipoint evaluation of F at all K giant-step x's
    eng = PolyEngine(p)
    tree_giant = eng.build_subproduct_tree(giant_xs)
    vals = eng.multipoint_eval(F_poly, tree_giant)

    for idx, val in enumerate(vals):
        if val == 0:
            gx, gy = giant_pts[idx]
            j = giant_js[idx]
            i, by = baby_pts[gx]
            if gy == by:
                return (j * L + i) % r, precomp["baby_gops"] + gops, eng.fp_muls
            elif (gy + by) % p == 0:
                return (j * L - i) % r, precomp["baby_gops"] + gops, eng.fp_muls
    return None, precomp["baby_gops"] + gops, eng.fp_muls


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-0001",
        "ok": True,
        "violations": 0,
        "curves_tested": len(CURVES),
        "instances_per_curve": 20,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    total_unsigned = 0
    total_signed_hash = 0
    total_ps_poly = 0

    for c in CURVES:
        lbl = c["label"]
        p, a, b, r, G = c["p"], c["a"], c["b"], c["r"], c["G"]
        # 1. Curve certification (unreduced [r]G = O, [r-1]G = -G, non-special j)
        disc = (4 * a**3 + 27 * b**2) % p
        j_inv = (1728 * 4 * a**3 * pow(disc, -1, p)) % p
        if not (is_prime(p) and is_prime(r) and disc != 0 and j_inv not in (0, 1728 % p)):
            violations += 1
        if not ec_on_curve(G, a, b, p):
            violations += 1
        if ec_mul_unreduced(r, G, a, p) is not None:
            violations += 1
        if ec_mul_unreduced(r - 1, G, a, p) != ec_neg(G, p):
            violations += 1

        # Build Pollard-Strassen baby-step polynomial F(X)
        pre = build_pollard_strassen_baby(G, r, a, p)
        M, K = pre["M"], pre["K"]
        # Verify Lean AM-GM barriers directly
        M_u = math.isqrt(r) + 1
        K_u = (r + M_u - 1) // M_u
        if not (4 * r <= (M_u + K_u) ** 2):
            violations += 1
        if not (r <= K * (2 * M + 1) and 8 * r <= (2 * M + 2 * K + 1) ** 2):
            violations += 1

        rng = random.Random(c["seed"])
        # Include boundary edge cases n = 1, r - 1, plus 18 random scalars in [2, r - 2]
        secrets = [1, r - 1] + [rng.randrange(2, r - 1) for _ in range(18)]

        u_gops_sum = 0
        sh_gops_sum = 0
        ps_gops_sum = 0
        ps_eval_muls_sum = 0
        u_ok = sh_ok = ps_ok = 0

        for n_secret in secrets:
            Q = ec_mul_unreduced(n_secret, G, a, p)

            # (a) Unsigned hash BSGS
            nu, gu, _, _ = bsgs_unsigned(G, Q, r, a, p)
            if nu == n_secret and ec_mul_unreduced(nu, G, a, p) == Q:
                u_ok += 1
                total_unsigned += 1
            else:
                violations += 1
            u_gops_sum += gu

            # (b) Signed x-coordinate hash BSGS
            ns, gs, _, _ = bsgs_signed_hash(G, Q, r, a, p)
            if ns == n_secret and ec_mul_unreduced(ns, G, a, p) == Q:
                sh_ok += 1
                total_signed_hash += 1
            else:
                violations += 1
            sh_gops_sum += gs

            # (c) Exact Pollard-Strassen coordinate-polynomial multipoint eval BSGS
            np_, gp, m_eval = solve_pollard_strassen(Q, pre, r, a, p)
            if np_ == n_secret and ec_mul_unreduced(np_, G, a, p) == Q:
                ps_ok += 1
                total_ps_poly += 1
            else:
                violations += 1
            ps_gops_sum += gp
            ps_eval_muls_sum += m_eval

        sqrt_r = math.sqrt(r)
        sqrt_2r = math.sqrt(2.0 * r)
        out[f"{lbl}_r"] = r
        out[f"{lbl}_signed_M"] = M
        out[f"{lbl}_signed_K"] = K
        out[f"{lbl}_poly_degree"] = len(pre["F_poly"]) - 1
        out[f"{lbl}_unsigned_matches"] = u_ok
        out[f"{lbl}_signed_hash_matches"] = sh_ok
        out[f"{lbl}_pollard_strassen_matches"] = ps_ok
        out[f"{lbl}_unsigned_mean_gops_x100"] = round(u_gops_sum * 100 / 20)
        out[f"{lbl}_signed_hash_mean_gops_x100"] = round(sh_gops_sum * 100 / 20)
        out[f"{lbl}_ps_mean_gops_x100"] = round(ps_gops_sum * 100 / 20)
        out[f"{lbl}_signed_MK_over_sqrt2r_x1000"] = round((M + K) * 1000 / sqrt_2r)
        out[f"{lbl}_unsigned_over_signed_gops_x100"] = round(u_gops_sum * 100 / sh_gops_sum)
        out[f"{lbl}_ps_baby_poly_fp_muls"] = pre["baby_poly_muls"]
        out[f"{lbl}_ps_mean_eval_fp_muls"] = round(ps_eval_muls_sum / 20)
        out[f"{lbl}_ps_total_single_fp_muls"] = pre["baby_poly_muls"] + round(ps_eval_muls_sum / 20)
        out[f"{lbl}_ps_fp_muls_per_sqrt_r_x10"] = round(
            (pre["baby_poly_muls"] + ps_eval_muls_sum / 20.0) * 10 / sqrt_r
        )

    out["total_unsigned_matches"] = total_unsigned
    out["total_signed_hash_matches"] = total_signed_hash
    out["total_pollard_strassen_matches"] = total_ps_poly
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_unsigned == 80
        and total_signed_hash == 80
        and total_ps_poly == 80
    )

    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    for c in CURVES:
        lbl = c["label"]
        print(
            f"  {lbl} (r={c['r']}): M={out[lbl+'_signed_M']}, K={out[lbl+'_signed_K']}, "
            f"unsigned_gops={out[lbl+'_unsigned_mean_gops_x100']/100:.1f}, "
            f"signed_gops={out[lbl+'_signed_hash_mean_gops_x100']/100:.1f} "
            f"({out[lbl+'_unsigned_over_signed_gops_x100']/100:.2f}x), "
            f"PS_eval_fp_muls={out[lbl+'_ps_mean_eval_fp_muls']} "
            f"(single_tot={out[lbl+'_ps_total_single_fp_muls']}, "
            f"per_sqrt_r={out[lbl+'_ps_fp_muls_per_sqrt_r_x10']/10:.1f})"
        )
    print(
        f"T-0001 Pollard-Strassen BSGS: unsigned={total_unsigned}/80, "
        f"signed_hash={total_signed_hash}/80, pollard_strassen={total_ps_poly}/80, "
        f"violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
