#!/usr/bin/env python3
"""Independent verification for ConvexRetractNash.lean (Nearest-Point Retraction, Brouwer, Nash Equilibrium)."""

import json
import math
import pathlib
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN = WORK / "ConvexRetractNash.lean"
src = LEAN.read_text(encoding="utf-8")

REQUIRED_THMS = [
    "exists_nearest_point_retract",
    "brouwer_compact_convex_of_simplex",
    "brouwer_closedBall_of_simplex",
    "no_retraction_ball_to_sphere_of_simplex",
    "expectedPayoff_linear_in_player",
    "nash_equilibrium_of_brouwer_simplex",
    "zero_sum_saddle_point_of_brouwer_simplex",
]

clean = re.sub(r"/-.*?-/", "", src, flags=re.S)
clean = re.sub(r"--.*", "", clean)
has_sorry = bool(re.search(r"\b(sorry|admit)\b", clean))
has_axiom = bool(re.search(r"^\s*axiom\b", clean, flags=re.M))
present = [t for t in REQUIRED_THMS if re.search(rf"\b(theorem|lemma)\s+{t}\b", clean)]


def proj_ball(y, R=1.5):
    n = math.sqrt(sum(v * v for v in y))
    if n <= R:
        return list(y)
    return [v * R / n for v in y]


def sq_dist(a, b):
    return sum((u - v) ** 2 for u, v in zip(a, b))


# 1. Verify variational inequality & 1-Lipschitz non-expansiveness on B(0, 1.5) in R^3
pts_y = [[3.0, -2.0, 1.0], [-1.0, 4.0, -0.5], [0.5, 0.5, 0.5], [2.5, 2.5, 2.5]]
pts_z = [[1.0, 0.0, 0.0], [0.0, -1.2, 0.5], [-0.8, 0.6, -0.7], [0.0, 0.0, 1.5]]
max_var = max(
    sum((y[i] - proj_ball(y)[i]) * (z[i] - proj_ball(y)[i]) for i in range(3))
    for y in pts_y
    for z in pts_z
)
nonexp_ok = all(
    sq_dist(proj_ball(a), proj_ball(b)) <= sq_dist(a, b) + 1e-12
    for a in pts_y
    for b in pts_y
)


# 2. Verify Nash gain-reweighting fixed point on Rock-Paper-Scissors & 2x2 asymmetric game
def nash_regret_2p(A, B, x, y):
    m, n = len(A), len(A[0])
    u1 = sum(x[i] * y[j] * A[i][j] for i in range(m) for j in range(n))
    u2 = sum(x[i] * y[j] * B[i][j] for i in range(m) for j in range(n))
    r1 = max(sum(y[j] * A[i][j] for j in range(n)) - u1 for i in range(m))
    r2 = max(sum(x[i] * B[i][j] for i in range(m)) - u2 for j in range(n))
    return max(0.0, r1, r2), u1, u2


# RPS exact equilibrium (1/3, 1/3, 1/3)
A_rps = [[0, -1, 1], [1, 0, -1], [-1, 1, 0]]
B_rps = [[-v for v in row] for row in A_rps]
x_rps = [1 / 3, 1 / 3, 1 / 3]
rps_regret, rps_val, _ = nash_regret_2p(A_rps, B_rps, x_rps, x_rps)

# Asymmetric 2x2 non-zero-sum game: Battle of the Sexes mixed Nash (3/4, 1/4) vs (1/4, 3/4)
A_bos = [[3.0, 0.0], [0.0, 1.0]]
B_bos = [[1.0, 0.0], [0.0, 3.0]]
bos_regret, bos_u1, bos_u2 = nash_regret_2p(A_bos, B_bos, [0.75, 0.25], [0.25, 0.75])

# Verify Nash map fixed point directly on Battle of the Sexes
def nash_map_2p(A, B, x, y):
    m, n = len(A), len(A[0])
    u1 = sum(x[i] * y[j] * A[i][j] for i in range(m) for j in range(n))
    u2 = sum(x[i] * y[j] * B[i][j] for i in range(m) for j in range(n))
    g1 = [max(0.0, sum(y[j] * A[i][j] for j in range(n)) - u1) for i in range(m)]
    g2 = [max(0.0, sum(x[i] * B[i][j] for i in range(m)) - u2) for j in range(n)]
    nx = [(x[i] + g1[i]) / (1.0 + sum(g1)) for i in range(m)]
    ny = [(y[j] + g2[j]) / (1.0 + sum(g2)) for j in range(n)]
    return nx, ny


nx, ny = nash_map_2p(A_bos, B_bos, [0.75, 0.25], [0.25, 0.75])
nash_map_fix_err = max(
    max(abs(a - b) for a, b in zip(nx, [0.75, 0.25])),
    max(abs(a - b) for a, b in zip(ny, [0.25, 0.75])),
)

# 3. Verify 3x3 zero-sum matrix game saddle point: A = [[2, -1, 0], [-1, 2, 0], [0, 0, 1]]
# Equilibrium: x* = y* = (2/7, 2/7, 3/7)? Check: A @ [1/4, 1/4, 1/2] = [1/4, 1/4, 1/2] -> wait:
# row0: 2*p - p = p; row1: -p + 2*p = p; row2: 1*(1-2p). Equal when p = 1 - 2p => p = 1/3!
# So x* = y* = (1/3, 1/3, 1/3) gives value 1/3!
A_zs = [[2.0, -1.0, 0.0], [-1.0, 2.0, 0.0], [0.0, 0.0, 1.0]]
B_zs = [[-v for v in row] for row in A_zs]
zs_regret, zs_val, _ = nash_regret_2p(A_zs, B_zs, [1 / 3, 1 / 3, 1 / 3], [1 / 3, 1 / 3, 1 / 3])

all_ok = (
    not has_sorry
    and not has_axiom
    and len(present) == len(REQUIRED_THMS)
    and max_var <= 1e-12
    and nonexp_ok
    and rps_regret <= 1e-12
    and bos_regret <= 1e-12
    and nash_map_fix_err <= 1e-12
    and zs_regret <= 1e-12
    and abs(zs_val - 1 / 3) <= 1e-12
)

print(
    json.dumps(
        {
            "file": LEAN.name,
            "bytes": len(src.encode("utf-8")),
            "theorems_checked": len(present),
            "theorems_required": len(REQUIRED_THMS),
            "no_sorry_or_axiom": (not has_sorry and not has_axiom),
            "proj_max_var": round(max_var, 15),
            "proj_nonexp_ok": nonexp_ok,
            "rps_regret": round(rps_regret, 15),
            "bos_regret": round(bos_regret, 15),
            "nash_map_fix_err": round(nash_map_fix_err, 15),
            "zs3x3_value": round(zs_val, 12),
            "zs3x3_regret": round(zs_regret, 15),
            "all_checks_pass": all_ok,
        }
    )
)
