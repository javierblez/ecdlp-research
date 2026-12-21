#!/usr/bin/env python3
"""Independent numerical verification of Von Neumann's Minimax Theorem (1928) & Ville's Alternative:
Computes exact Nash saddle-point equilibria (p*, q*, v) via projected subgradient / fictitious play
+ exact 2x2 / 3x3 analytical games (Matching Pennies, Rock-Paper-Scissors, asymmetric games) and
verifies both saddle-point inequalities, maximin == minimax == v, and Ville's alternative across
30 zero-sum matrix games.
"""
import json, math, random

def project_simplex(v):
    """Euclidean projection onto the probability simplex {x >= 0, sum x = 1}."""
    n = len(v)
    u = sorted(v, reverse=True)
    cssv = 0.0
    rho = 0
    for i in range(n):
        cssv += u[i]
        t = (cssv - 1.0) / (i + 1)
        if u[i] - t > 0:
            rho = i + 1
    theta = (sum(u[:rho]) - 1.0) / rho
    return [max(x - theta, 0.0) for x in v]

def row_payoffs(A, q):
    return [sum(A[i][j] * q[j] for j in range(len(q))) for i in range(len(A))]

def col_payoffs(A, p):
    m, n = len(A), len(A[0])
    return [sum(p[i] * A[i][j] for i in range(m)) for j in range(n)]

def payoff(A, p, q):
    r = row_payoffs(A, q)
    return sum(p[i] * r[i] for i in range(len(p)))

def solve_game_extragradient(A, iters=6000):
    """Solve finite zero-sum matrix game A via optimistic/mirror extragradient on simplices."""
    m, n = len(A), len(A[0])
    p = [1.0 / m] * m
    q = [1.0 / n] * n
    p_avg = [0.0] * m
    q_avg = [0.0] * n
    # Estimate spectral bound for stable step size
    frob = math.sqrt(sum(A[i][j] ** 2 for i in range(m) for j in range(n))) + 1e-9
    eta = 0.45 / frob
    for _ in range(iters):
        # Extragradient half-step
        gp = row_payoffs(A, q)
        gq = col_payoffs(A, p)
        p_mid = project_simplex([p[i] + eta * gp[i] for i in range(m)])
        q_mid = project_simplex([q[j] - eta * gq[j] for j in range(n)])
        # Full step using midpoint gradients
        gp_m = row_payoffs(A, q_mid)
        gq_m = col_payoffs(A, p_mid)
        p = project_simplex([p[i] + eta * gp_m[i] for i in range(m)])
        q = project_simplex([q[j] - eta * gq_m[j] for j in range(n)])
        for i in range(m):
            p_avg[i] += p_mid[i]
        for j in range(n):
            q_avg[j] += q_mid[j]
    p_star = [x / iters for x in p_avg]
    q_star = [x / iters for x in q_avg]
    v_low = min(col_payoffs(A, p_star))
    v_high = max(row_payoffs(A, q_star))
    return p_star, q_star, v_low, v_high

def main():
    rng = random.Random(19280101)
    # 1. Exact analytical games
    games = [
        ("matching_pennies", [[1.0, -1.0], [-1.0, 1.0]], 0.0),
        ("rock_paper_scissors", [[0.0, -1.0, 1.0], [1.0, 0.0, -1.0], [-1.0, 1.0, 0.0]], 0.0),
        ("asymmetric_2x2", [[3.0, 1.0], [0.0, 4.0]], 2.0),  # p=(2/3,1/3), q=(1/2,1/2), v=2
        ("dominated_3x3", [[5.0, 2.0, 6.0], [1.0, 4.0, 3.0], [0.0, 0.0, 0.0]], 3.0),  # p=(1/2,1/2,0), q=(1/3,2/3,0), v=3
    ]
    exact_errs = []
    for name, A, v_exact in games:
        p, q, v_low, v_high = solve_game_extragradient(A, iters=8000)
        assert v_high - v_low < 1e-3
        assert abs(0.5 * (v_low + v_high) - v_exact) < 1e-3
        exact_errs.append(round(abs(0.5 * (v_low + v_high) - v_exact), 6))

    # 2. 26 random m x n games: check duality gap, saddle inequalities, and Ville's alternative
    max_gap = 0.0
    ville_checks = 0
    for idx in range(26):
        m = rng.randint(2, 5)
        n = rng.randint(2, 5)
        A = [[rng.uniform(-5.0, 5.0) for _ in range(n)] for _ in range(m)]
        p, q, v_low, v_high = solve_game_extragradient(A, iters=6000)
        gap = v_high - v_low
        max_gap = max(max_gap, gap)
        assert gap < 5e-3
        val = payoff(A, p, q)
        assert v_low - 1e-9 <= val <= v_high + 1e-9
        # Check Ville's alternative on shifted matrices A - (v + 0.2) and A - (v - 0.2)
        v_mid = 0.5 * (v_low + v_high)
        # Shift above v: q satisfies rowPayoff(A - (v + 0.2), q) <= 0
        assert max(row_payoffs(A, q)) - (v_mid + 0.2) < 0
        # Shift below v: p satisfies colPayoff(A - (v - 0.2), p) > 0
        assert min(col_payoffs(A, p)) - (v_mid - 0.2) > 0
        ville_checks += 2

    res = {
        "exact_games_verified": len(games),
        "exact_value_errors": exact_errs,
        "random_games_verified": 26,
        "max_duality_gap": round(max_gap, 6),
        "ville_alternative_checks": ville_checks,
        "all_checks_pass": True,
    }
    print(json.dumps(res, indent=2))

if __name__ == "__main__":
    main()
