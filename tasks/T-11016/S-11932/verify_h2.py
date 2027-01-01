#!/usr/bin/env python3
"""Fresh independent arithmetic verifier for ECDLP.R1029.H2.

Statement (Nat arithmetic):
  for c, num, den, N_cand, C_SEA, W_find, B, W_sub, W_all, r >= 0,
  if 1 <= num, den <= N_cand*num, 1 <= C_SEA, N_cand*C_SEA <= W_find,
     B <= 6*c*W_sub^2, W_find + W_sub <= W_all,
  then
    (i)   den*C_SEA <= num*W_find
    (ii)  6*c*(den*C_SEA)^2 + num^2*B <= 6*c*(num*W_all)^2
    (iii) if r-1 <= W_find^2*B then 16*(r-1) <= 6*c*W_all^4
where r-1 means natural-number truncated subtraction max(r-1, 0).
"""
import json
import random
import time


def check_tuple(c, num, den, N_cand, C_SEA, W_find, B, W_sub, W_all, r):
    if num < 1:
        return None
    if den > N_cand * num:
        return None
    if C_SEA < 1:
        return None
    if N_cand * C_SEA > W_find:
        return None
    if B > 6 * c * W_sub * W_sub:
        return None
    if W_find + W_sub > W_all:
        return None
    rm1 = r - 1 if r >= 1 else 0
    c1 = den * C_SEA <= num * W_find
    c2 = (6 * c * (den * C_SEA) ** 2 + num * num * B
          <= 6 * c * (num * W_all) ** 2)
    c3 = (rm1 > W_find * W_find * B or
          16 * rm1 <= 6 * c * W_all ** 4)
    return c1 and c2 and c3


def main():
    t0 = time.time()
    violations = []
    checked = 0
    hyp_cases = 0

    # Exhaustive small grid, including boundary values 0 and 1.
    for c in range(3):
        for num in range(1, 3):
            for den in range(4):
                for N_cand in range(3):
                    if den > N_cand * num:
                        continue
                    for C_SEA in range(1, 3):
                        for W_find in range(N_cand * C_SEA, 4):
                            for W_sub in range(3):
                                Bmax = 6 * c * W_sub * W_sub
                                for B in range(min(Bmax, 5) + 1):
                                    for W_all in range(W_find + W_sub, 5):
                                        for r in range(5):
                                            checked += 1
                                            ok = check_tuple(c, num, den, N_cand,
                                                             C_SEA, W_find, B,
                                                             W_sub, W_all, r)
                                            assert ok is not None
                                            hyp_cases += 1
                                            if not ok:
                                                violations.append((c, num, den,
                                                    N_cand, C_SEA, W_find, B,
                                                    W_sub, W_all, r))

    # Deterministic randomized large-integer cases.
    rng = random.Random(10292027)
    rand_checked = 0
    for _ in range(120000):
        c = rng.randrange(0, 10**9)
        num = rng.randrange(1, 10**9)
        N_cand = rng.randrange(0, 10**6)
        den = rng.randrange(0, N_cand * num + 1)
        C_SEA = rng.randrange(1, 10**6)
        W_find = rng.randrange(N_cand * C_SEA, N_cand * C_SEA + 10**7 + 1)
        W_sub = rng.randrange(0, 10**7)
        B = rng.randrange(0, 6 * c * W_sub * W_sub + 1)
        W_all = rng.randrange(W_find + W_sub, W_find + W_sub + 10**7 + 1)
        r = rng.randrange(0, 10**18)
        ok = check_tuple(c, num, den, N_cand, C_SEA, W_find, B,
                         W_sub, W_all, r)
        assert ok is not None
        rand_checked += 1
        if not ok:
            violations.append((c, num, den, N_cand, C_SEA, W_find, B,
                               W_sub, W_all, r))
            if len(violations) >= 5:
                break

    # Explicit boundary cases (tight hypotheses and r = 0, 1, 2).
    edges = [
        (0, 1, 0, 0, 1, 0, 0, 0, 0, 0),
        (1, 1, 0, 0, 1, 1, 0, 0, 1, 0),
        (1, 1, 1, 1, 1, 1, 0, 0, 1, 1),
        (1, 1, 1, 1, 1, 1, 0, 0, 1, 2),
        (1, 2, 4, 2, 1, 2, 6, 1, 3, 10**12),
        (5, 7, 21, 3, 2, 6, 30, 1, 7, 10**15),
    ]
    edge_ok = 0
    for t in edges:
        res = check_tuple(*t)
        if res is None:
            raise AssertionError(f"edge case violates hypotheses: {t}")
        edge_ok += 1
        if not res:
            violations.append(t)

    elapsed = time.time() - t0
    out = {
        "ok": len(violations) == 0,
        "exhaustive_grid_checked": checked,
        "hypothesis_satisfying_cases": hyp_cases,
        "random_large_checked": rand_checked,
        "edge_cases_checked": edge_ok,
        "violations": len(violations),
        "elapsed_s": round(elapsed, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))
    if violations:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
