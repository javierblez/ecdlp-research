#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for LassoDecomposableLookups (Library #57)."""
import json
import random
import time

P = 65537  # Fermat prime field


def subtable_hash(gamma, alpha, a, v, ts):
    return (a + gamma * v + gamma * gamma * ts - alpha) % P


def main():
    t0 = time.perf_counter()
    rng = random.Random(2026122157)

    # 1. Decomposable virtual table of size B^c = 16^4 = 65536 via c = 4 subtables of size B = 16
    B, c = 16, 4
    N_virt = B ** c
    assert c * B <= N_virt

    # Check identity, eq, and lt decompositions on 50 pairs in [0, 65536)
    for _ in range(50):
        x = rng.randrange(N_virt)
        y = rng.randrange(N_virt)
        cx = [(x // (B ** k)) % B for k in range(c)]
        cy = [(y // (B ** k)) % B for k in range(c)]
        assert sum((B ** k) * cx[k] for k in range(c)) == x
        eq_prod = 1
        for k in range(c):
            eq_prod *= (1 if cx[k] == cy[k] else 0)
        assert eq_prod == (1 if x == y else 0)
        # Lexicographic less-than decomposition
        lt_decomp = any(
            cx[k] < cy[k] and all(cx[j] == cy[j] for j in range(k + 1, c))
            for k in range(c)
        )
        assert lt_decomp == (x < y)

    # 2. Surge query-fiber identity on M = 32 lookups into subtable of size B = 16
    M = 32
    T = [rng.randrange(1, P) for _ in range(B)]
    qs = [rng.randrange(B) for _ in range(M)]
    q_eval = [rng.randrange(1, P) for _ in range(M)]
    lhs_surge = sum(q_eval[r] * T[qs[r]] for r in range(M)) % P
    rhs_surge = 0
    for col in range(B):
        fiber_sum = sum(q_eval[r] for r in range(M) if qs[r] == col) % P
        rhs_surge = (rhs_surge + fiber_sum * T[col]) % P
    assert lhs_surge == rhs_surge

    # 3. Full multi-address B-cell offline memory-checking grand product
    gamma, alpha = 1234, 5678
    cnt = [0] * B
    init_prod = 1
    for j in range(B):
        init_prod = (init_prod * subtable_hash(gamma, alpha, j, T[j], 0)) % P
    read_prod, write_prod = 1, 1
    for a in qs:
        read_prod = (read_prod * subtable_hash(gamma, alpha, a, T[a], cnt[a])) % P
        write_prod = (write_prod * subtable_hash(gamma, alpha, a, T[a], cnt[a] + 1)) % P
        cnt[a] += 1
    final_prod = 1
    for j in range(B):
        assert cnt[j] == qs.count(j)
        final_prod = (final_prod * subtable_hash(gamma, alpha, j, T[j], cnt[j])) % P
    assert (init_prod * write_prod) % P == (read_prod * final_prod) % P

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "field_p": P,
        "virtual_table_size": N_virt,
        "subtable_B": B,
        "chunks_c": c,
        "compression_ratio": N_virt // (c * B),
        "decomposable_trials": 50,
        "surge_fiber_ok": lhs_surge == rhs_surge,
        "mem_check_full_ok": (init_prod * write_prod) % P == (read_prod * final_prod) % P,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
