#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8664:
Joux 3-party 1-round Diffie-Hellman via reduced Tate pairing on two
supersingular j=0 curves E_7(F_p) with p=6r-1, p in [10^4,10^5],
r prime > 1000:
  E1: p=10181, r=1697; E2: p=10193, r=1699.

The distortion map is psi(x,y)=(omega*x, y) with omega^2+omega+1=0 in
F_{p^2}=F_p[omega].  The symmetric reduced Tate pairing is
e_hat(P,Q)=e_r(P, psi(Q)) via Miller's loop and final exponentiation by
(p^2-1)/r.  For 40 seeded triples (a,b,c) per curve verify:
  (a) e_hat(bP,cP)^a = e_hat(aP,cP)^b = e_hat(aP,bP)^c;
  (b) equality to e_hat(P,P)^(abc mod r), non-trivial (not 1);
  (c) symmetry e_hat(P,Q)=e_hat(Q,P) on 50 random pairs.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

CURVES = (
    {"name": "e1", "p": 10181, "b": 7, "r": 1697},
    {"name": "e2", "p": 10193, "b": 7, "r": 1699},
)
TRIALS_PER_CURVE = 40
SYMMETRY_PAIRS = 50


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


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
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


def make_curve_ops(p):
    def add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
        else:
            lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(k, P):
        if k < 0:
            P = (P[0], (-P[1]) % p)
            k = -k
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R = add(R, Q)
            Q = add(Q, Q)
            k >>= 1
        return R

    return add, mul


def analyze_curve(curve):
    p, b, r = curve["p"], curve["b"], curve["r"]
    name = curve["name"]
    add, mul = make_curve_ops(p)

    p_prime = is_prime(p)
    r_prime = is_prime(r)
    p_mod3 = (p % 3 == 2)
    order_rel = (p + 1 == 6 * r)

    # Deterministic generator P of E(F_p)[r] via cofactor clearing.
    P = None
    for x in range(1, p):
        rhs = (pow(x, 3, p) + b) % p
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        Q = (x, y)
        cand = mul(6, Q)
        if cand is not None and mul(r, cand) is None:
            P = cand
            break
    P_ok = (
        P is not None
        and (P[1] * P[1] - (pow(P[0], 3, p) + b)) % p == 0
    )
    order_rP_ok = P is not None and mul(r, P) is None
    order_rm1P_ok = (
        P is not None
        and mul(r - 1, P) == (P[0], (-P[1]) % p)
    )

    out = {
        f"{name}_p": p,
        f"{name}_b": b,
        f"{name}_r": r,
        f"{name}_p_prime_ok": bool(p_prime),
        f"{name}_r_prime_ok": bool(r_prime),
        f"{name}_p_2_mod3_ok": bool(p_mod3),
        f"{name}_order_6r_ok": bool(order_rel),
        f"{name}_P_on_curve_ok": bool(P_ok),
        f"{name}_order_rP_ok": bool(order_rP_ok),
        f"{name}_order_rm1P_ok": bool(order_rm1P_ok),
    }
    if P is None:
        return out, 1
    out[f"{name}_Px"] = P[0]
    out[f"{name}_Py"] = P[1]

    # F_{p^2} = F_p[omega]/(omega^2 + omega + 1), elements (a, b) = a + b*omega.
    def f2_addu(u, v):
        return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)

    def f2_subu(u, v):
        return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)

    def f2_mulu(u, v):
        a0, a1 = u
        b0, b1 = v
        c11 = a1 * b1
        return ((a0 * b0 - c11) % p,
                (a0 * b1 + a1 * b0 - c11) % p)

    def f2_squ(u):
        return f2_mulu(u, u)

    def f2_invu(u):
        a0, a1 = u
        norm = (a0 * a0 - a0 * a1 + a1 * a1) % p
        invn = pow(norm, -1, p)
        return (((a0 - a1) * invn) % p, (-a1 * invn) % p)

    def f2_powu(u, e):
        res = (1, 0)
        base = u
        while e > 0:
            if e & 1:
                res = f2_mulu(res, base)
            base = f2_squ(base)
            e >>= 1
        return res

    F2_ONE = (1, 0)
    psi_x_factor = (0, 1)  # omega

    def psi(Q):
        # (x, y) in E(F_p) -> (omega*x, y) in E(F_{p^2})
        return (f2_mulu(psi_x_factor, (Q[0], 0)), (Q[1], 0))

    def line_eval(xT, yT, lam, Qp2):
        # Qy - yT - lam*(Qx - xT), with xT,yT,lam in F_p
        mx = f2_subu(Qp2[0], (xT, 0))
        return f2_subu(
            f2_subu(Qp2[1], (yT, 0)),
            f2_mulu((lam % p, 0), mx),
        )

    def vert_eval(R, Qp2):
        if R is None:
            return F2_ONE
        return f2_subu(Qp2[0], (R[0], 0))

    def tate_pairing(Ppt, Qp2):
        # Ppt in E(F_p), Qp2 in E(F_{p^2}); Miller f_{r,P}(Qp2)^((p^2-1)/r)
        if Ppt is None or Qp2 is None:
            return F2_ONE
        T = Ppt
        f = F2_ONE
        bits = bin(r)[3:]
        for bit in bits:
            # Double T
            if T is None:
                break
            lam = (3 * T[0] * T[0]) * pow((2 * T[1]) % p, -1, p) % p
            lval = line_eval(T[0], T[1], lam, Qp2)
            T2 = add(T, T)
            vval = vert_eval(T2, Qp2)
            f = f2_mulu(
                f2_squ(f),
                f2_mulu(lval, f2_invu(vval)),
            )
            T = T2
            if bit == "1":
                if T is None:
                    # T + P = P
                    T = Ppt
                    f = f2_mulu(f, line_eval(Ppt[0], Ppt[1], 0, Qp2))
                    # unreachable for r prime loop; kept safe
                    continue
                if T[0] == Ppt[0]:
                    if (T[1] + Ppt[1]) % p == 0:
                        # T = -P, T + P = O: line is vertical, denominator 1
                        f = f2_mulu(f, f2_subu(Qp2[0], (T[0], 0)))
                        T = None
                    else:
                        # T = P: tangent line and result 2T
                        lam = (3 * T[0] * T[0]) * pow((2 * T[1]) % p, -1, p) % p
                        lval = line_eval(T[0], T[1], lam, Qp2)
                        T2 = add(T, Ppt)
                        vval = vert_eval(T2, Qp2)
                        f = f2_mulu(f, f2_mulu(lval, f2_invu(vval)))
                        T = T2
                else:
                    lam = ((Ppt[1] - T[1]) * pow((Ppt[0] - T[0]) % p, -1, p)) % p
                    lval = line_eval(T[0], T[1], lam, Qp2)
                    Tnew = add(T, Ppt)
                    vval = vert_eval(Tnew, Qp2)
                    f = f2_mulu(f, f2_mulu(lval, f2_invu(vval)))
                    T = Tnew
        exp = (p * p - 1) // r
        return f2_powu(f, exp)

    def pairing(P1, P2):
        return tate_pairing(P1, psi(P2))

    # Non-degeneracy: e(P,P) has exact nontrivial order r.
    epp = pairing(P, P)
    epp_nontrivial = (epp != F2_ONE)
    epp_order_ok = (f2_powu(epp, r) == F2_ONE)
    if not (epp_nontrivial and epp_order_ok):
        return out, 1

    rng = random.Random(866400 + p)
    three_way_ok = 0
    rhs_ok = 0
    nontriv_ok = 0
    for _ in range(TRIALS_PER_CURVE):
        a = rng.randrange(1, r)
        bv = rng.randrange(1, r)
        c = rng.randrange(1, r)
        P_a = mul(a, P)
        P_b = mul(bv, P)
        P_c = mul(c, P)
        e_bc = pairing(P_b, P_c)
        e_ac = pairing(P_a, P_c)
        e_ab = pairing(P_a, P_b)
        k1 = f2_powu(e_bc, a)
        k2 = f2_powu(e_ac, bv)
        k3 = f2_powu(e_ab, c)
        if k1 == k2 and k2 == k3:
            three_way_ok += 1
        rhs = f2_powu(epp, (a * bv * c) % r)
        if k1 == rhs:
            rhs_ok += 1
        if k1 != F2_ONE:
            nontriv_ok += 1

    sym_ok = 0
    for _ in range(SYMMETRY_PAIRS):
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        Pu = mul(u, P)
        Pv = mul(v, P)
        if pairing(Pu, Pv) == pairing(Pv, Pu):
            sym_ok += 1

    violations = 0
    if not (p_prime and r_prime and p_mod3 and order_rel and P_ok
            and order_rP_ok and order_rm1P_ok and epp_nontrivial
            and epp_order_ok and three_way_ok == TRIALS_PER_CURVE
            and rhs_ok == TRIALS_PER_CURVE
            and nontriv_ok == TRIALS_PER_CURVE
            and sym_ok == SYMMETRY_PAIRS):
        violations += 1

    out.update({
        f"{name}_pairing_nondegenerate_ok": bool(epp_nontrivial),
        f"{name}_pairing_order_r_ok": bool(epp_order_ok),
        f"{name}_tripartite_trials": TRIALS_PER_CURVE,
        f"{name}_three_way_equality_ok": three_way_ok,
        f"{name}_rhs_epp_power_ok": rhs_ok,
        f"{name}_tripartite_nontrivial_ok": nontriv_ok,
        f"{name}_symmetry_pairs": SYMMETRY_PAIRS,
        f"{name}_symmetry_ok": sym_ok,
    })
    return out, violations


def main():
    t0 = time.perf_counter()
    result = {"task": "T-8664", "no_ecdlp_security_claim": True}
    violations = 0
    total_trials = 0
    total_three = 0
    total_rhs = 0
    total_nontriv = 0
    total_sym_pairs = 0
    total_sym_ok = 0
    for curve in CURVES:
        sub, v = analyze_curve(curve)
        result.update(sub)
        violations += v
        name = curve["name"]
        total_trials += sub.get(f"{name}_tripartite_trials", 0)
        total_three += sub.get(f"{name}_three_way_equality_ok", 0)
        total_rhs += sub.get(f"{name}_rhs_epp_power_ok", 0)
        total_nontriv += sub.get(f"{name}_tripartite_nontrivial_ok", 0)
        total_sym_pairs += sub.get(f"{name}_symmetry_pairs", 0)
        total_sym_ok += sub.get(f"{name}_symmetry_ok", 0)
    result.update({
        "total_tripartite_trials": total_trials,
        "total_three_way_equality_ok": total_three,
        "total_rhs_epp_power_ok": total_rhs,
        "total_tripartite_nontrivial_ok": total_nontriv,
        "total_symmetry_pairs": total_sym_pairs,
        "total_symmetry_ok": total_sym_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and total_trials == 2 * TRIALS_PER_CURVE
            and total_three == total_trials
            and total_rhs == total_trials
            and total_nontriv == total_trials
            and total_sym_pairs == 2 * SYMMETRY_PAIRS
            and total_sym_ok == total_sym_pairs
        ),
    })
    compact = json.dumps(result, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8664 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not result["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
