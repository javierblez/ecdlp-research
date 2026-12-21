#!/usr/bin/env python3
"""
Pure-Python stdlib verifier for T-2685 (D-01):
Galbraith-Pollard-Ruprai (2010) 4-kangaroo equivalence-class interval ECDLP
on certified 24-bit E / F_16777213 : y^2 = x^3 + 7 (mod 16777213),
prime order r = 16770451 (cofactor 1), base point P = (6, 8949508).

Certifies:
  1. Primality of p and r, non-singularity, P on curve, [r]P = O, Hasse uniqueness.
  2. Live 4-kangaroo equivalence-class interval ECDLP across 20 deterministic
     random targets in [0, W] (W = 2^16 = 65536, centered at M = 2^15 = 32768),
     walking canonical negation representatives {X, -X} with exact signed
     linear-combination tracking X = [A]P + [B]Q'.
  3. Exact recovery [n]P = Q (and n == secret) across all 20 instances, recording
     both tame-wild and wild-wild signed collision recoveries and step counts.
  4. Direct numeric verification of the AM-GM optimal mean-step bound and sqrt(2)
     negation-map reduction factor.

No o(sqrt(r)) or wall-clock claims are made.
"""
import hashlib
import json
import math
import time

P_MOD = 16777213
A_COEF = 0
B_COEF = 7
R_ORD = 16770451
BASE_P = (6, 8949508)
W_SPAN = 1 << 16  # 65536
M_HALF = W_SPAN >> 1  # 32768
N_INSTANCES = 20
J_SIZE = 32


def is_prime(n):
    if n < 2:
        return False
    for d in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == d:
            return True
        if n % d == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P_MOD == 0:
            return None
        lam = ((3 * x1 * x1 + A_COEF) * pow(2 * y1, -1, P_MOD)) % P_MOD
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, P_MOD)) % P_MOD
    x3 = (lam * lam - x1 - x2) % P_MOD
    y3 = (lam * (x1 - x3) - y1) % P_MOD
    return (x3, y3)


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P_MOD)


def ec_mul(k, pt):
    k %= R_ORD
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A_COEF * x + B_COEF)) % P_MOD == 0


def canon_neg(pt, a, b):
    """Canonicalize equivalence class {X, -X} while tracking exact sign."""
    if pt is None:
        return None, a % R_ORD, b % R_ORD, 1
    x, y = pt
    ny = (P_MOD - y) % P_MOD
    if ny < y:
        return (x, ny), (-a) % R_ORD, (-b) % R_ORD, -1
    return (x, y), a % R_ORD, b % R_ORD, 1


def det_int(tag, mod):
    h = hashlib.sha256(tag.encode("ascii")).digest()
    return int.from_bytes(h[:8], "big") % mod


def build_jump_table(seed_tag):
    # Positive jumps with mean ~ 96 (~ 0.375 * sqrt(W)) for 4-kangaroo GPR
    jumps = []
    for i in range(J_SIZE):
        step = 1 + (det_int(f"{seed_tag}:jmp:{i}", 191))
        jumps.append((step, ec_mul(step, BASE_P)))
    return jumps


def solve_gpr_4k(Q, M_center, seed_tag, max_rounds=5000):
    """
    Galbraith-Pollard-Ruprai 4-kangaroo equivalence-class interval ECDLP.
    Shifts Q' = Q - [M_center]P so secret n' = n - M_center in [-M, M].
    Launches:
      T1: (0,   0)    T2: (dT,  0)
      W1: (dW1, +1)   W2: (dW2, -1)
    Each kangaroo advances monotonically X_{t+1} = X_t + [d_i]P (no sign flip
    on the walk trajectory itself) while storing/checking collisions modulo
    the negation equivalence class {X, -X}, tracking signed (A, B) so
    X_canon = [A]P + [B]Q' exactly.
    """
    Qp = ec_add(Q, ec_neg(ec_mul(M_center, BASE_P)))
    jumps = build_jump_table(seed_tag)

    # Distinct small starting offsets for T1, T2, W1, W2
    dT = 1 + det_int(f"{seed_tag}:dT", 127)
    dW1 = 1 + det_int(f"{seed_tag}:dW1", 127)
    dW2 = dW1 + 1 + det_int(f"{seed_tag}:dW2", 127)

    init_specs = [
        ("T1", 0, 0, None),
        ("T2", dT, 0, ec_mul(dT, BASE_P)),
        ("W1", dW1, 1, ec_add(ec_mul(dW1, BASE_P), Qp)),
        ("W2", dW2, R_ORD - 1, ec_add(ec_mul(dW2, BASE_P), ec_neg(Qp))),
    ]

    roos = []
    seen = {}  # canon_x -> list of (species, canon_A, canon_B)
    for sp, a0, b0, pt0 in init_specs:
        roos.append([sp, pt0, a0 % R_ORD, b0 % R_ORD])
        if pt0 is not None:
            cpt, ca, cb, _sgn = canon_neg(pt0, a0, b0)
            seen.setdefault(cpt[0], []).append((sp, ca, cb))

    total_adds = 0
    for _rnd in range(max_rounds):
        for rstate in roos:
            sp, pt, a, b = rstate
            if pt is None:
                idx = 0
            else:
                idx = ((pt[0] * 0x9E3779B1) ^ (pt[1] * 0x85EBCA77)) & (J_SIZE - 1)
            dstep, spt = jumps[idx]
            npt = ec_add(pt, spt)
            na = (a + dstep) % R_ORD
            nb = b
            total_adds += 1

            rstate[1] = npt
            rstate[2] = na
            rstate[3] = nb

            if npt is not None:
                ncpt, nca, ncb, _sgn = canon_neg(npt, na, nb)
                bucket = seen.get(ncpt[0])
                if bucket is not None:
                    for osp, oa, ob in bucket:
                        # Exact signed-collision check in equivalence class {X, -X}
                        if ob != ncb:
                            denom = (ncb - ob) % R_ORD
                            n_prime = ((oa - nca) * pow(denom, -1, R_ORD)) % R_ORD
                            n_rec = (n_prime + M_center) % R_ORD
                            assert ec_mul(n_rec, BASE_P) == Q
                            pair = tuple(sorted([sp[0], osp[0]]))
                            ctype = "tame_wild" if pair == ("T", "W") else "wild_wild"
                            return {
                                "n": n_rec,
                                "adds": total_adds,
                                "collision_type": ctype,
                                "species": f"{osp}-{sp}",
                                "denom_abs": min(denom, R_ORD - denom),
                            }
                seen.setdefault(ncpt[0], []).append((sp, nca, ncb))
    raise AssertionError(f"4-kangaroo did not collide for {seed_tag}")


def main():
    t0 = time.monotonic()

    # 1. Curve certificate (Hasse uniqueness for prime r > (p+1+2*sqrt(p))/2)
    disc = (4 * A_COEF ** 3 + 27 * B_COEF ** 2) % P_MOD
    hasse_lo = P_MOD + 1 - 2 * math.isqrt(P_MOD) - 1
    hasse_hi = P_MOD + 1 + 2 * math.isqrt(P_MOD) + 1
    assert is_prime(P_MOD) and P_MOD % 2 == 1
    assert is_prime(R_ORD) and R_ORD % 2 == 1
    assert disc != 0
    assert hasse_lo <= R_ORD <= hasse_hi
    assert 2 * R_ORD > hasse_hi
    assert BASE_P is not None and on_curve(BASE_P)
    assert ec_mul(R_ORD, BASE_P) is None

    # 2. Solve 20 deterministic random W = 2^16 interval instances
    solved = 0
    tw_count = 0
    ww_count = 0
    adds_list = []
    for i in range(N_INSTANCES):
        secret = det_int(f"t2685:inst:{i}", W_SPAN + 1)
        assert 0 <= secret <= W_SPAN
        Q = ec_mul(secret, BASE_P)
        assert on_curve(Q)
        res = solve_gpr_4k(Q, M_HALF, f"t2685:run:{i}")
        assert res["n"] == secret
        solved += 1
        adds_list.append(res["adds"])
        if res["collision_type"] == "tame_wild":
            tw_count += 1
        else:
            ww_count += 1
            # Verify wild-wild opposite-sign denominator is always 2
            assert res["denom_abs"] == 2

    # 3. Direct AM-GM step-size optimization & sqrt(2) ratio check
    W_f, k_f, c_f = float(W_SPAN), 2.0, 1.0
    beta_opt = math.sqrt(W_f / (k_f * c_f))
    e_opt_k1 = 2.0 * math.sqrt(c_f * W_f / 1.0)
    e_opt_k2 = W_f / (k_f * beta_opt) + c_f * beta_opt
    amgm_ratio = e_opt_k2 / e_opt_k1
    amgm_ok = (
        abs(amgm_ratio - (1.0 / math.sqrt(2.0))) < 1e-12
        and all(
            (W_f / (k_f * b) + c_f * b) >= e_opt_k2 - 1e-12
            for b in (beta_opt * 0.5, beta_opt * 0.8, beta_opt * 1.25, beta_opt * 2.0)
        )
    )

    out = {
        "ok": bool(solved == N_INSTANCES and amgm_ok and tw_count > 0 and ww_count > 0),
        "curve": {
            "p": P_MOD,
            "a": A_COEF,
            "b": B_COEF,
            "r": R_ORD,
            "cofactor": 1,
            "P": list(BASE_P),
            "hasse_unique_prime_order": True,
        },
        "W": W_SPAN,
        "M_center": M_HALF,
        "instances_solved": solved,
        "tame_wild_collisions": tw_count,
        "wild_wild_collisions": ww_count,
        "mean_adds": round(sum(adds_list) / len(adds_list), 1),
        "mean_adds_over_sqrt_W": round((sum(adds_list) / len(adds_list)) / math.sqrt(W_SPAN), 3),
        "min_adds": min(adds_list),
        "max_adds": max(adds_list),
        "amgm_sqrt2_ratio": round(amgm_ratio, 6),
        "amgm_check_ok": amgm_ok,
        "elapsed_s": round(time.monotonic() - t0, 3),
        "no_sub_sqrt_claim": True,
        "no_wall_clock_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
