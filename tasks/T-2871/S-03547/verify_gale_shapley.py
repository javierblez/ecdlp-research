#!/usr/bin/env python3
"""Pure-Python stdlib verifier for GaleShapley.lean (1962)."""
import itertools
import json
import random


def deferred_acceptance(n, m_rank, w_rank):
    idx = [0] * n
    m_pref = [[0] * n for _ in range(n)]
    for m in range(n):
        for w in range(n):
            m_pref[m][m_rank[m][w]] = w
    while True:
        props = {}
        for m in range(n):
            w = m_pref[m][idx[m]]
            props.setdefault(w, []).append(m)
        if all(len(ms) == 1 for ms in props.values()):
            return [m_pref[m][idx[m]] for m in range(n)]
        for w, ms in props.items():
            if len(ms) > 1:
                best = min(ms, key=lambda m: w_rank[w][m])
                for m in ms:
                    if m != best:
                        idx[m] += 1


def is_stable(n, m_rank, w_rank, mu):
    inv = [0] * n
    for m, w in enumerate(mu):
        inv[w] = m
    for m in range(n):
        for w in range(n):
            if m_rank[m][w] < m_rank[m][mu[m]] and w_rank[w][m] < w_rank[w][inv[w]]:
                return False
    return True


def verify():
    rng = random.Random(19620101)
    trials = 25
    stable_ok = 0
    proposer_opt_ok = 0
    receiver_pess_ok = 0

    for _ in range(trials):
        n = 5
        m_rank = [list(range(n)) for _ in range(n)]
        w_rank = [list(range(n)) for _ in range(n)]
        for i in range(n):
            rng.shuffle(m_rank[i])
            rng.shuffle(w_rank[i])
        mu = deferred_acceptance(n, m_rank, w_rank)
        if is_stable(n, m_rank, w_rank, mu):
            stable_ok += 1
        inv_mu = [0] * n
        for m, w in enumerate(mu):
            inv_mu[w] = m

        # Exhaustively find all stable matchings on n=5 (5!=120 permutations)
        all_stable = [p for p in itertools.permutations(range(n)) if is_stable(n, m_rank, w_rank, p)]
        opt = True
        pess = True
        for p in all_stable:
            inv_p = [0] * n
            for m, w in enumerate(p):
                inv_p[w] = m
            for m in range(n):
                if m_rank[m][mu[m]] > m_rank[m][p[m]]:
                    opt = False
            for w in range(n):
                if w_rank[w][inv_p[w]] > w_rank[w][inv_mu[w]]:
                    pess = False
        if opt:
            proposer_opt_ok += 1
        if pess:
            receiver_pess_ok += 1

    out = {
        "trials": trials,
        "stable_ok": stable_ok,
        "proposer_optimal_ok": proposer_opt_ok,
        "receiver_pessimal_ok": receiver_pess_ok,
        "all_checks_pass": (
            stable_ok == trials
            and proposer_opt_ok == trials
            and receiver_pess_ok == trials
        ),
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    verify()
