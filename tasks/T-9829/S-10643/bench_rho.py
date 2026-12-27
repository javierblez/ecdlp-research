#!/usr/bin/env python3
"""Pollard rho benchmark over all ECDLP instances (pure stdlib).

Scope note
----------
The instances exposed by GET /api/v1/instances are *general* short Weierstrass
curves y^2 = x^3 + a*x + b (mod p) with a != 0, so no CM endomorphism phi is
defined over F_p.  The full G6 equivalence class {+-1, phi, phi^2} (and its
sqrt(6) constant-factor speedup) applies only to j = 0 CM curves and is
therefore not available on these instances.  This benchmark accordingly runs
plain Pollard rho over the full group and compares measured group operations
against the sqrt(r) baseline (plain rho collision ~ sqrt(pi*r/2) ~= 1.253*sqrt(r)
steps).  Results are reported per curve: group ops, solve count, elapsed time,
and ops/sqrt(r) ratio.

Method
------
Floyd (tortoise/hare) cycle detection on the walk
  R_{i+1} = f(R_i),  f partitions by x(R) mod 3:
    0: R <- R + P      (a <- a + 1)
    1: R <- R + Q      (b <- b + 1)
    2: R <- 2R         (a <- 2a, b <- 2b)  (mod r)
tracking coefficients (a, b) with R = a*P + b*Q.  When tortoise and hare meet
at the same point, (aT - aH)*P = (bH - bT)*Q, so
  n = (aT - aH) * (bH - bT)^(-1)  (mod r),
then verified by checking [n]*P == Q.

Each walk step costs exactly one group operation (one addition or doubling).
A per-instance operation cap and time cap keep the runtime bounded on larger
curves; unsolved curves still report ops attempted.
"""

import json
import sys
import time


def inv_mod(m, mod):
    return pow(m % mod, -1, mod)


def ec_add(P, Q, p, a):
    """Return P + Q on y^2 = x^3 + a*x + b (mod p). None = point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None  # P + (-P) = O
        # doubling
        m = ((3 * x1 * x1 + a) % p) * inv_mod(2 * y1, p) % p
    else:
        m = ((y2 - y1) % p) * inv_mod((x2 - x1) % p, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    k %= (1 << 64)  # just to avoid pathological huge ints; caller reduces mod r
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def rho_solve(p, ac, b, P, Q, r, max_ops, time_cap):
    """Run Pollard rho (Floyd). Returns (ops, solved, n_found, elapsed)."""
    t0 = time.time()

    def step(state):
        # state = (R, a, b); returns (newR, newa, newb) and consumes 1 group op
        R, aa, bb = state
        if R is None:
            return (P, 1 % r, 0)
        x = R[0]
        c = x % 3
        if c == 0:
            R = ec_add(R, P, p, ac)
            aa = (aa + 1) % r
        elif c == 1:
            R = ec_add(R, Q, p, ac)
            bb = (bb + 1) % r
        else:
            R = ec_add(R, R, p, ac)  # doubling
            aa = (2 * aa) % r
            bb = (2 * bb) % r
        return (R, aa, bb)

    tort = (None, 0, 0)
    hare = (None, 0, 0)
    ops = 0
    # give hare a one-step head start then move hare twice per tortoise once
    tort = step(tort); ops += 1
    hare = step(hare); ops += 1
    hare = step(hare); ops += 1

    solved = False
    n_found = None
    while tort[0] != hare[0]:
        if ops >= max_ops or (time.time() - t0) > time_cap:
            break
        tort = step(tort); ops += 1
        hare = step(hare); ops += 1
        hare = step(hare); ops += 1

    elapsed = time.time() - t0

    if tort[0] is not None and tort[0] == hare[0]:
        _, aT, bT = tort
        _, aH, bH = hare
        denom = (bH - bT) % r
        num = (aT - aH) % r
        if denom != 0:
            try:
                n_found = (num * inv_mod(denom, r)) % r
                if ec_mul(n_found, P, p, ac) == Q:
                    solved = True
            except Exception:
                solved = False
                n_found = None

    return ops, solved, n_found, elapsed


# Embedded instance snapshot (GET /api/v1/instances) so the reproduce script is
# 100% self-contained and runs offline in the server sandbox (no network).
INSTANCES = [
    {"id": "I-001", "label": "24-bit prime field, generated", "bits": 24,
     "curve": {"p": 16417519, "a": 10228913, "b": 11336049},
     "P": {"x": 652033, "y": 2706993}, "Q": {"x": 5663872, "y": 15656523},
     "n": 16411033, "h": 1},
    {"id": "I-002", "label": "32-bit prime field, generated", "bits": 32,
     "curve": {"p": 2705429201, "a": 2326774431, "b": 562455903},
     "P": {"x": 1058556315, "y": 2126765909}, "Q": {"x": 93185477, "y": 1999083140},
     "n": 676359617, "h": 4},
    {"id": "I-003", "label": "40-bit prime field, generated", "bits": 40,
     "curve": {"p": 754188828643, "a": 185973664824, "b": 18222390091},
     "P": {"x": 388651009367, "y": 431926850782}, "Q": {"x": 100638156030, "y": 237581493233},
     "n": 754189915343, "h": 1},
    {"id": "I-004", "label": "48-bit prime field, generated", "bits": 48,
     "curve": {"p": 162565009918319, "a": 51543341338057, "b": 3593586202510},
     "P": {"x": 55781383506107, "y": 38461373721516}, "Q": {"x": 131339538292699, "y": 62183831455782},
     "n": 162565010571311, "h": 1},
    {"id": "I-005", "label": "56-bit prime field, generated", "bits": 56,
     "curve": {"p": 63425663461821931, "a": 55138464812409912, "b": 56498860173111470},
     "P": {"x": 2902659709583502, "y": 13124677644842889}, "Q": {"x": 55161882799226548, "y": 11763246483664373},
     "n": 63425663184480067, "h": 1},
    {"id": "I-006", "label": "64-bit prime field, generated", "bits": 64,
     "curve": {"p": 12620201406972129989, "a": 12219958521592574080, "b": 1278488562713691084},
     "P": {"x": 6671379121773678327, "y": 5722309271444333696}, "Q": {"x": 11179451187766664815, "y": 1355459523490938014},
     "n": 3155050351689503713, "h": 4},
]


def main():
    instances = INSTANCES

    # Bound total runtime so the reproduce script stays well under 120 s.
    max_ops = 5_000_000
    time_cap_per = 25.0
    global_deadline = time.time() + 100.0

    results = []
    total_ops = 0
    solved_count = 0
    for inst in instances:
        if time.time() > global_deadline:
            break
        iid = inst["id"]
        c = inst["curve"]
        p = int(c["p"])
        ac = int(c["a"])
        b = int(c["b"])
        P = (int(inst["P"]["x"]), int(inst["P"]["y"]))
        Q = (int(inst["Q"]["x"]), int(inst["Q"]["y"]))
        r = int(inst["n"])
        bits = inst["bits"]

        ops, solved, n_found, elapsed = rho_solve(
            p, ac, b, P, Q, r, max_ops, time_cap_per
        )
        total_ops += ops
        if solved:
            solved_count += 1

        ratio = ops / (r ** 0.5) if r > 0 else float("nan")
        results.append(
            {
                "instance": iid,
                "label": inst["label"],
                "bits": bits,
                "p": p,
                "order_r": r,
                "group_ops": ops,
                "solved": solved,
                "n_found": n_found,
                "elapsed_s": round(elapsed, 4),
                "ops_over_sqrt_r": round(ratio, 4),
            }
        )
        print(
            f"{iid} {inst['label']:32s} bits={bits} ops={ops:8d} "
            f"solved={int(solved)} time={elapsed:6.2f}s ops/sqrt(r)={ratio:7.3f}"
        )

    summary = {
        "ok": True,
        "method": "Pollard rho (Floyd cycle detection), pure stdlib",
        "note": "Instances are general curves (a != 0): no CM endomorphism phi, "
                "so G6 {+-1, phi, phi^2} / sqrt(6) speedup is not available here; "
                "baseline is plain rho sqrt(r) (~1.253*sqrt(r) collision steps).",
        "instances_benchmarked": len(results),
        "total_group_ops": total_ops,
        "solved_count": solved_count,
        "results": results,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(summary))
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
