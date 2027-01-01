# verify_h2.py - deterministic arithmetic audit of ECDLP.R1126.H2
# (Monte Carlo amplification & independent-trial work conservation).
#
# The Lean theorem states: for all r, Q, K, e_num, e_den, W_tot in Nat with
#   1 <= e_num, 1 <= K,
#   2 * e_num * r <= e_den * Q^2          (Shoup GGM pairwise-collision bound)
#   e_den <= K * e_num                  (union-bound amplification threshold)
#   K * Q <= W_tot                      (total amplified work)
# the conclusions 2 * r <= K * Q^2,
#                   2 * K * r <= W_tot^2,
#                   2 * r <= W_tot^2 hold.
#
# Because W_tot^2 is increasing in W_tot, it suffices to test the minimal
# valid W_tot = K * Q for each hypothesis-satisfying tuple.
import json
import random

EXHAUSTIVE_R = 12
EXHAUSTIVE_Q = 12
EXHAUSTIVE_K = 6
EXHAUSTIVE_E = 6
RANDOM_CASES = 200000
RANDOM_MAX = 200


def hyps_hold(r, Q, K, e_num, e_den):
    return (
        1 <= e_num
        and 1 <= K
        and 2 * e_num * r <= e_den * Q * Q
        and e_den <= K * e_num
    )


def concl_hold(r, Q, K, W_tot):
    return (
        2 * r <= K * Q * Q
        and 2 * K * r <= W_tot * W_tot
        and 2 * r <= W_tot * W_tot
    )


def enumerate_tuples():
    tuples = []
    for r in range(1, EXHAUSTIVE_R + 1):
        for Q in range(1, EXHAUSTIVE_Q + 1):
            for K in range(1, EXHAUSTIVE_K + 1):
                for e_num in range(1, EXHAUSTIVE_E + 1):
                    # smallest e_den with 2 * e_num * r <= e_den * Q^2
                    lo = -(-(2 * e_num * r) // (Q * Q))
                    if lo < 1:
                        lo = 1
                    if lo <= K * e_num:
                        for e_den in range(lo, K * e_num + 1):
                            tuples.append((r, Q, K, e_num, e_den))
    return tuples


def random_tuples(count, maxval):
    rng = random.Random(20260101)
    out = []
    while len(out) < count:
        r = rng.randint(1, maxval)
        Q = rng.randint(1, maxval)
        K = rng.randint(1, maxval)
        e_num = rng.randint(1, maxval)
        lo = -(-(2 * e_num * r) // (Q * Q))
        if lo < 1:
            lo = 1
        if lo > K * e_num:
            continue
        e_den = rng.randint(lo, K * e_num)
        out.append((r, Q, K, e_num, e_den))
    return out


def audit(tuples):
    violations = 0
    for (r, Q, K, e_num, e_den) in tuples:
        assert hyps_hold(r, Q, K, e_num, e_den), (r, Q, K, e_num, e_den)
        # minimal valid W_tot is K * Q; all larger W_tot only help
        if not concl_hold(r, Q, K, K * Q):
            violations += 1
            print("violation", r, Q, K, e_num, e_den, K * Q)
    return violations


def main():
    tuples = enumerate_tuples()
    v1 = audit(tuples)
    rt = random_tuples(RANDOM_CASES, RANDOM_MAX)
    v2 = audit(rt)
    result = {
        "ok": (v1 == 0 and v2 == 0),
        "theorem": "ECDLP.R1126.H2",
        "scope": "general prime-field elliptic curves with prime-order subgroup",
        "exhaustive_tuples_checked": len(tuples),
        "random_tuples_checked": len(rt),
        "total_checked": len(tuples) + len(rt),
        "violations": v1 + v2,
    }
    print(json.dumps(result))


if __name__ == "__main__":
    main()
