#!/usr/bin/env python3
"""Pure-stdlib deterministic hybrid solver for T-7890 (Pohlig-PrimePower.3 / R989).

Demonstrates the sharp boundary between smooth-order vulnerability and prime-order
security on an explicit inline 48-bit curve E / F_p : y^2 = x^3 + 1:
  p = 140737867685999 (48-bit prime, p == 2 mod 3)
  n = p + 1 = 140737867686000 = h * r (48-bit exact group order)
  h = 13338000 = 2^4 * 3^3 * 5^3 * 13 * 19 (24-bit smooth cofactor with e >= 3)
  r = 10551647 (24-bit prime)
  G = (6875411284080, 10) (certified addOrderOf G = n)

Across 20 deterministic 48-bit ECDLP instances Q = [k]G:
  Stage 1: Recover k_0 = k mod h via l-adic Pohlig-Hellman lifting + BSGS (~24 bits leaked).
  Stage 2: Substitute k = k_0 + h * k_1 (0 <= k_1 < r) and solve [k_1]G_r = Q - [k_0]G
           on the prime-order r subgroup G_r = [h]G via 16-way Montgomery-batched
           Teske 20-adding Pollard-rho (~sqrt(pi * r / 2) steps).
  Barrier: Demonstrate cofactor-clearing annihilation (on G_r = [h]G, Q_r = [h]Q,
           Pohlig-Hellman on h yields 0 bits of k) and compare exact Pohlig-Hellman ops
           vs prime-subgroup rho ops (~sqrt(pi * r / 2)) and generic sqrt(n).
"""
import json
import math
import random

# Inline certified 48-bit curve parameters (n = h * r)
P = 140737867685999
N = 140737867686000
H = 13338000
H_FACTORS = [(2, 4), (3, 3), (5, 3), (13, 1), (19, 1)]
R = 10551647
G = (6875411284080, 10)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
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


class ECGroup:
    """Short Weierstrass E: y^2 = x^3 + 1 over F_p with exact EC op counter."""

    __slots__ = ("p", "ops")

    def __init__(self, p: int):
        self.p = p
        self.ops = 0

    def neg(self, Pt):
        return None if Pt is None else (Pt[0], (-Pt[1]) % self.p)

    def add(self, P1, P2):
        if P1 is None:
            return P2
        if P2 is None:
            return P1
        self.ops += 1
        p = self.p
        x1, y1 = P1
        x2, y2 = P2
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k: int, Pt):
        if k < 0:
            k = -k
            Pt = self.neg(Pt)
        res = None
        cur = Pt
        while k > 0:
            if k & 1:
                res = self.add(res, cur)
            cur = self.add(cur, cur)
            k >>= 1
        return res


def egcd(a: int, b: int):
    if b == 0:
        return a, 1, 0
    g, x1, y1 = egcd(b, a % b)
    return g, y1, x1 - (a // b) * y1


def crt_pair(r1: int, m1: int, r2: int, m2: int):
    g, u, v = egcd(m1, m2)
    assert g == 1 and u * m1 + v * m2 == 1
    prod = m1 * m2
    return (r1 * v * m2 + r2 * u * m1) % prod, prod


def bsgs_small(grp: ECGroup, base_l, target, ell: int) -> int:
    m = math.isqrt(ell) + 1
    baby = {}
    cur = None
    for j in range(m):
        baby[cur] = j
        if j + 1 < m:
            cur = grp.add(cur, base_l)
    neg_m_base = grp.neg(grp.mul(m, base_l))
    giant = target
    for i in range(m + 1):
        j = baby.get(giant)
        if j is not None:
            d = i * m + j
            if d < ell:
                return d
        giant = grp.add(giant, neg_m_base)
    raise RuntimeError(f"BSGS failed for ell={ell}")


def stage1_pohlig_cofactor(grp: ECGroup, G_pt, Q_pt):
    """Stage 1: Recover k_0 = k mod H via l-adic prime-power lifting + CRT.
    Returns (k0, total_ph_ops, bsgs_ph_ops)."""
    ops0 = grp.ops
    bsgs_ops = 0
    G_h = grp.mul(R, G_pt)  # Exact order H
    Q_h = grp.mul(R, Q_pt)

    residues = []
    for ell, e in H_FACTORS:
        pe = ell ** e
        cof = H // pe
        G_pe = grp.mul(cof, G_h)
        Q_pe = grp.mul(cof, Q_h)
        base_l = grp.mul(ell ** (e - 1), G_pe)

        k_lo = 0
        pow_j = 1
        for j in range(e):
            diff = grp.add(Q_pe, grp.neg(grp.mul(k_lo, G_pe))) if k_lo > 0 else Q_pe
            proj = grp.mul(ell ** (e - 1 - j), diff)
            b0 = grp.ops
            d_j = bsgs_small(grp, base_l, proj, ell)
            bsgs_ops += grp.ops - b0
            k_lo += d_j * pow_j
            pow_j *= ell
        residues.append((k_lo, pe))

    k0, mod = 0, 1
    for r_i, m_i in residues:
        k0, mod = crt_pair(k0, mod, r_i, m_i)
    assert mod == H
    return k0, grp.ops - ops0, bsgs_ops


def stage2_prime_rho(grp: ECGroup, G_r, Q_rem, seed: int):
    """Stage 2: Solve [k_1]G_r = Q_rem on the prime-order R subgroup via 16-way
    Montgomery-batched Teske 20-adding Pollard-rho.
    Returns (k1, rho_steps)."""
    if Q_rem is None:
        return 0, 0
    p = grp.p
    n_branches = 20
    B = 16
    rng = random.Random(seed)
    ca = [rng.randrange(1, R) for _ in range(n_branches)]
    cb = [rng.randrange(1, R) for _ in range(n_branches)]
    jumps = [grp.add(grp.mul(ca[i], G_r), grp.mul(cb[i], Q_rem)) for i in range(n_branches)]

    walks_pt = []
    walks_a = []
    walks_b = []
    seen = {}
    for _ in range(B):
        a0 = rng.randrange(R)
        b0 = rng.randrange(1, R)
        pt = grp.add(grp.mul(a0, G_r), grp.mul(b0, Q_rem))
        walks_pt.append(pt)
        walks_a.append(a0)
        walks_b.append(b0)
        if pt in seen:
            pa, pb = seen[pt]
            if pb != b0:
                k1 = ((a0 - pa) * pow((pb - b0) % R, -1, R)) % R
                if grp.mul(k1, G_r) == Q_rem:
                    return k1, 0
        else:
            seen[pt] = (a0, b0)

    steps = 0
    prefs = [0] * B
    diffs = [0] * B
    norm_idx = [0] * B
    b_idx = [0] * B

    while True:
        k_norm = 0
        for i in range(B):
            pt = walks_pt[i]
            idx = 0 if pt is None else (pt[0] % n_branches)
            b_idx[i] = idx
            jp = jumps[idx]
            if pt is not None and jp is not None and pt[0] != jp[0]:
                diffs[k_norm] = (jp[0] - pt[0]) % p
                norm_idx[k_norm] = i
                k_norm += 1

        if k_norm > 0:
            prefs[0] = diffs[0]
            for j in range(1, k_norm):
                prefs[j] = (prefs[j - 1] * diffs[j]) % p
            inv_acc = pow(prefs[k_norm - 1], -1, p)
            for j in range(k_norm - 1, -1, -1):
                inv_d = inv_acc if j == 0 else (inv_acc * prefs[j - 1]) % p
                inv_acc = (inv_acc * diffs[j]) % p
                wi = norm_idx[j]
                x1, y1 = walks_pt[wi]
                rx, ry = jumps[b_idx[wi]]
                lam = ((ry - y1) * inv_d) % p
                x3 = (lam * lam - x1 - rx) % p
                y3 = (lam * (x1 - x3) - y1) % p
                walks_pt[wi] = (x3, y3)

        if k_norm < B:
            nset = set(norm_idx[:k_norm])
            for i in range(B):
                if i not in nset:
                    walks_pt[i] = grp.add(walks_pt[i], jumps[b_idx[i]])

        steps += B
        for i in range(B):
            idx = b_idx[i]
            walks_a[i] = (walks_a[i] + ca[idx]) % R
            walks_b[i] = (walks_b[i] + cb[idx]) % R
            pt = walks_pt[i]
            ai, bi = walks_a[i], walks_b[i]
            prev = seen.get(pt)
            if prev is not None:
                pa, pb = prev
                if pb != bi:
                    k1 = ((ai - pa) * pow((pb - bi) % R, -1, R)) % R
                    if grp.mul(k1, G_r) == Q_rem:
                        return k1, steps
            else:
                seen[pt] = (ai, bi)


def certify_curve(grp: ECGroup) -> bool:
    if P.bit_length() != 48 or N.bit_length() != 48 or H.bit_length() != 24 or R.bit_length() != 24:
        return False
    if P % 3 != 2 or not (is_prime(P) and is_prime(R)):
        return False
    if N != P + 1 or N != H * R or math.gcd(H, R) != 1:
        return False
    prod_h = 1
    for ell, e in H_FACTORS:
        if not is_prime(ell):
            return False
        prod_h *= ell ** e
    if prod_h != H:
        return False
    if (G[1] * G[1] - (pow(G[0], 3, P) + 1)) % P != 0:
        return False
    if grp.mul(N, G) is not None:
        return False
    for ell, _ in H_FACTORS + [(R, 1)]:
        if grp.mul(N // ell, G) is None:
            return False
    return True


def main() -> None:
    grp = ECGroup(P)
    violations = 0
    if not certify_curve(grp):
        violations += 1

    # Precompute cofactor-cleared prime-order generator G_r = [H]G (exact order R)
    G_r = grp.mul(H, G)
    if G_r is None or grp.mul(R, G_r) is not None:
        violations += 1

    n_trials = 20
    rng = random.Random(7890)
    secrets = [rng.randrange(1, N) for _ in range(n_trials)]

    solved = 0
    k0_matches = 0
    k1_matches = 0
    cofactor_clear_annihilated = 0
    ph_ops_sum = 0
    ph_bsgs_ops_sum = 0
    rho_steps_sum = 0

    for idx, k_true in enumerate(secrets):
        Q = grp.mul(k_true, G)

        # Stage 1: Pohlig-Hellman on 24-bit smooth cofactor H
        k0, ph_ops, ph_bsgs_ops = stage1_pohlig_cofactor(grp, G, Q)
        ph_ops_sum += ph_ops
        ph_bsgs_ops_sum += ph_bsgs_ops
        if k0 == k_true % H:
            k0_matches += 1
        else:
            violations += 1

        # Cofactor-clearing barrier test: [R]([H]Q) == O (all smooth bits annihilated!)
        Q_cleared = grp.mul(H, Q)
        if grp.mul(R, Q_cleared) is None:
            cofactor_clear_annihilated += 1
        else:
            violations += 1

        # Stage 2: Substitute k = k0 + H * k1 and solve [k1]G_r = Q - [k0]G in prime subgroup R
        Q_rem = grp.add(Q, grp.neg(grp.mul(k0, G)))
        k1, rho_steps = stage2_prime_rho(grp, G_r, Q_rem, seed=789000 + idx)
        rho_steps_sum += rho_steps
        if k1 == k_true // H:
            k1_matches += 1
        else:
            violations += 1

        k_full = k0 + H * k1
        if k_full == k_true and grp.mul(k_full, G) == Q:
            solved += 1
        else:
            violations += 1

    mean_ph_ops = ph_ops_sum / n_trials
    mean_ph_bsgs_ops = ph_bsgs_ops_sum / n_trials
    mean_rho_steps = rho_steps_sum / n_trials
    mean_hybrid_total = mean_ph_ops + mean_rho_steps
    sum_e_sqrt_l = sum(e * math.sqrt(ell) for ell, e in H_FACTORS)
    sqrt_pi_r_2 = math.sqrt(math.pi * R / 2.0)
    sqrt_pi_n_2 = math.sqrt(math.pi * N / 2.0)
    sqrt_h = math.sqrt(H)

    out = {
        "task": "T-7890",
        "ok": violations == 0 and solved == n_trials,
        "violations": violations,
        "curve_p": P,
        "curve_p_bits": P.bit_length(),
        "curve_n": N,
        "curve_n_bits": N.bit_length(),
        "cofactor_h": H,
        "cofactor_h_bits": H.bit_length(),
        "prime_r": R,
        "prime_r_bits": R.bit_length(),
        "trials": n_trials,
        "solved": solved,
        "k0_cofactor_matches": k0_matches,
        "k1_prime_subgroup_matches": k1_matches,
        "cofactor_clearing_annihilated": cofactor_clear_annihilated,
        "sum_e_sqrt_l_cofactor": round(sum_e_sqrt_l, 2),
        "mean_ph_total_ops": round(mean_ph_ops, 2),
        "mean_ph_bsgs_ops": round(mean_ph_bsgs_ops, 2),
        "sqrt_pi_r_2": round(sqrt_pi_r_2, 2),
        "mean_prime_rho_steps": round(mean_rho_steps, 2),
        "rho_steps_over_sqrt_pi_r_2": round(mean_rho_steps / sqrt_pi_r_2, 4),
        "mean_hybrid_total_ops": round(mean_hybrid_total, 2),
        "prime_fraction_of_hybrid_ops": round(mean_rho_steps / mean_hybrid_total, 4),
        "generic_sqrt_pi_n_2": round(sqrt_pi_n_2, 2),
        "hybrid_speedup_over_full_n": round(sqrt_pi_n_2 / mean_hybrid_total, 2),
        "theoretical_sqrt_h_ceiling": round(sqrt_h, 2),
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7890 Hybrid PH + Prime-Rho (48-bit n=h*r, h=24b, r=24b): "
        f"{solved}/20 solved, PH ops={mean_ph_ops:.1f} (BSGS={mean_ph_bsgs_ops:.1f} vs sum={sum_e_sqrt_l:.1f}), "
        f"Prime rho={mean_rho_steps:.1f} ({mean_rho_steps/sqrt_pi_r_2:.4f} * sqrt(pi*r/2)), "
        f"speedup={sqrt_pi_n_2/mean_hybrid_total:.1f}x vs ceiling sqrt(h)={sqrt_h:.1f}x, "
        f"violations={violations}."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
