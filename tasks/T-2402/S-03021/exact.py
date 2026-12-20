#!/usr/bin/env python3
"""Exact composite-order additive generic-group BFS and adaptive game trees."""
from fractions import Fraction

ORDERS = (4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20)

def shoup_k(t):
    return 1 + (t + 2) * (t + 1) // 2

def prime_factors(n):
    return tuple(p for p in range(2, n + 1) if n % p == 0 and all(p % d for d in range(2, p)))

def max_prime_factor(n):
    return max(prime_factors(n))

def collision_mask(forms, n):
    mask = 0
    forms = list(forms)
    for i, (a1, b1) in enumerate(forms):
        for a2, b2 in forms[i + 1:]:
            if (a1, b1) == (a2, b2):
                continue
            for x in range(n):
                if (a1 + b1 * x - a2 - b2 * x) % n == 0:
                    mask |= 1 << x
    return mask

def candidates(forms, n, allow_neg):
    forms = list(forms)
    out = set()
    for i, (a1, b1) in enumerate(forms):
        if allow_neg:
            out.add((-a1 % n, -b1 % n))
        for a2, b2 in forms[i:]:
            out.add(((a1 + a2) % n, (b1 + b2) % n))
            out.add(((a1 - a2) % n, (b1 - b2) % n))
            out.add(((a2 - a1) % n, (b2 - b1) % n))
    return out - set(forms)

def bfs(n, t_max, allow_neg):
    init = frozenset(((1 % n, 0), (0, 1 % n)))
    levels = [{init}]
    masks = [{collision_mask(init, n)}]
    for _ in range(t_max):
        nxt = set()
        for state in levels[-1]:
            for form in candidates(state, n, allow_neg):
                nxt.add(state | {form})
        levels.append(nxt)
        masks.append({collision_mask(state, n) for state in nxt})
    return [len(level) for level in levels], masks

def distributions(n):
    uniform = [Fraction(1, n)] * n
    heavy = [Fraction(1, 3)] + [Fraction(2, 3 * (n - 1))] * (n - 1)
    zraw = [Fraction(1, k + 1) for k in range(n)]
    zsum = sum(zraw)
    zipf = [w / zsum for w in zraw]
    den = (1 << n) - 1
    geometric = [Fraction(1 << (n - 1 - k), den) for k in range(n)]
    return {"uniform": uniform, "heavy_atom": heavy, "zipf": zipf, "geometric": geometric}

def exact_opt(weights, masks):
    best = Fraction(0)
    for mask in masks:
        covered = Fraction(0)
        default = Fraction(0)
        for x, weight in enumerate(weights):
            if (mask >> x) & 1:
                covered += weight
            elif weight > default:
                default = weight
        best = max(best, covered + default)
    return best

def top_k(weights, k):
    return sum(sorted(weights, reverse=True)[:k], Fraction(0))

def adaptive_dp(n, weights, t_max, allow_neg, return_policy=False):
    memo = {}
    policy = {}
    def solve(forms, remaining, alive):
        if not alive:
            return Fraction(0)
        default = max(weights[x] for x in range(n) if (alive >> x) & 1)
        if remaining == 0:
            return default
        key = forms, remaining, alive
        if key in memo:
            return memo[key]
        best = default
        best_form = None
        old = list(forms)
        for form in candidates(forms, n, allow_neg):
            a, b = form
            partitions = {}
            for x in range(n):
                if not ((alive >> x) & 1):
                    continue
                value = (a + b * x) % n
                obs = 0
                for idx, (a1, b1) in enumerate(old):
                    if (a1 + b1 * x) % n == value:
                        obs |= 1 << idx
                partitions[obs] = partitions.get(obs, 0) | (1 << x)
            new_forms = forms | {form}
            score = sum(solve(new_forms, remaining - 1, part) for part in partitions.values())
            if score > best:
                best, best_form = score, (form, tuple(sorted(partitions)))
        memo[key] = best
        if return_policy:
            policy[key] = best_form
        return best
    init = frozenset(((1 % n, 0), (0, 1 % n)))
    alive = ((1 << n) - 1) ^ 2
    values = [weights[1] + solve(init, t, alive) for t in range(t_max + 1)]
    return (values, policy) if return_policy else values

if __name__ == "__main__":
    import time
    for n, neg, depth in ((16, False, 5), (16, True, 5), (20, False, 5)):
        start = time.monotonic()
        counts, masks = bfs(n, depth, neg)
        weights = distributions(n)["uniform"]
        print(n, neg, counts, [exact_opt(weights, m) * n for m in masks], "seconds", time.monotonic() - start, flush=True)

def bfs_with_states(n, t_max, allow_neg):
    init = frozenset(((1 % n, 0), (0, 1 % n)))
    levels = [{init}]
    masks = [{collision_mask(init, n)}]
    for _ in range(t_max):
        nxt = set()
        for state in levels[-1]:
            for form in candidates(state, n, allow_neg):
                nxt.add(state | {form})
        levels.append(nxt)
        masks.append({collision_mask(state, n) for state in nxt})
    return [len(level) for level in levels], masks, levels

def observation_signature(forms, n, x):
    values = [((a + b * x) % n) for a, b in forms]
    labels = {}
    signature = []
    for value in values:
        if value not in labels:
            labels[value] = len(labels)
        signature.append(labels[value])
    return tuple(signature)

def terminal_opt(weights, states, n):
    best = Fraction(0)
    for state in states:
        groups = {}
        for x in range(n):
            if x == 1:
                continue
            signature = observation_signature(state, n, x)
            groups.setdefault(signature, Fraction(0))
            groups[signature] = max(groups[signature], weights[x])
        best = max(best, weights[1] + sum(groups.values(), Fraction(0)))
    return best

def replay_policy(n, weights, t_max, allow_neg, policy):
    def solve(forms, remaining, alive):
        if not alive:
            return Fraction(0)
        default = max(weights[x] for x in range(n) if (alive >> x) & 1)
        if remaining == 0:
            return default
        key = forms, remaining, alive
        choice = policy.get(key)
        if choice is None:
            return default
        form = choice[0] if isinstance(choice, tuple) else choice
        assert form in candidates(forms, n, allow_neg)
        old = list(forms)
        a, b = form
        partitions = {}
        for x in range(n):
            if not ((alive >> x) & 1):
                continue
            value = (a + b * x) % n
            obs = 0
            for idx, (a1, b1) in enumerate(old):
                if (a1 + b1 * x) % n == value:
                    obs |= 1 << idx
            partitions[obs] = partitions.get(obs, 0) | (1 << x)
        return sum(solve(forms | {form}, remaining - 1, part) for part in partitions.values())
    init = frozenset(((1 % n, 0), (0, 1 % n)))
    alive = ((1 << n) - 1) ^ 2
    return weights[1] + solve(init, t_max, alive)

def extract_optimal_policy(n, weights, t_max, allow_neg, policy):
    selected = {}
    def visit(forms, remaining, alive):
        if not alive or remaining == 0:
            return
        key = forms, remaining, alive
        if key in selected:
            return
        choice = policy.get(key)
        selected[key] = choice
        if choice is None:
            return
        form = choice[0] if isinstance(choice, tuple) else choice
        old = list(forms)
        a, b = form
        partitions = {}
        for x in range(n):
            if not ((alive >> x) & 1):
                continue
            value = (a + b * x) % n
            obs = 0
            for idx, (a1, b1) in enumerate(old):
                if (a1 + b1 * x) % n == value:
                    obs |= 1 << idx
            partitions[obs] = partitions.get(obs, 0) | (1 << x)
        for part in partitions.values():
            visit(forms | {form}, remaining - 1, part)
    init = frozenset(((1 % n, 0), (0, 1 % n)))
    visit(init, t_max, ((1 << n) - 1) ^ 2)
    return selected
