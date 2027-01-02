import json

# Deterministic pure-standard-library audit of the additive-energy
# definitions and inequalities for subsets of cyclic groups Z/rZ.

def representation_counts(r, S):
    """r_S(u) = #{(a,b) in S x S : a + b = u (mod r)], for u in Z/rZ."""
    counts = [0] * r
    for a in S:
        for b in S:
            counts[(a + b) % r] += 1
    return counts

def check_subset(r, S):
    """Check the definitions and the three bounds for one subset S."""
    s = len(S)
    counts = representation_counts(r, S)
    energy = sum(c * c for c in counts)
    support = set(u for u in range(r) if counts[u] > 0)
    sumset = set((a + b) % r for a in S for b in S)
    # definition checks: support is exactly the sumset
    def_ok = (support == sumset)
    # the three bounds
    b1 = s ** 4 <= r * energy
    b2 = s ** 4 <= len(support) * energy
    b3 = energy <= s ** 3
    return def_ok and b1 and b2 and b3

def all_subsets(r):
    """Every subset of Z/rZ for small r."""
    elems = list(range(r))
    for mask in range(1 << r):
        yield [elems[i] for i in range(r) if (mask >> i) & 1]

def sampled_subsets(r, k, size, seed):
    """Deterministic sampled subsets of a larger group."""
    import random
    rng = random.Random(seed)
    elems = list(range(r))
    for _ in range(k):
        S = tuple(sorted(rng.sample(elems, size)))
        yield list(S)

def main():
    violations = 0
    checked = 0
    exhaustive_groups = [3, 5, 7]
    for r in exhaustive_groups:
        for S in all_subsets(r):
            if not check_subset(r, S):
                violations += 1
            checked += 1
    sampled_groups = [101, 251]
    for r in sampled_groups:
        for S in sampled_subsets(r, 20, max(1, r // 4), seed=1000 + r):
            if not check_subset(r, S):
                violations += 1
            checked += 1
        for S in sampled_subsets(r, 10, max(1, r // 2), seed=2000 + r):
            if not check_subset(r, S):
                violations += 1
            checked += 1
    out = {
        "ok": violations == 0,
        "task": "T-11263-addenergy",
        "exhaustive_groups": exhaustive_groups,
        "sampled_groups": sampled_groups,
        "subsets_checked": checked,
        "violations": violations,
        "status": "completed" if violations == 0 else "failed"
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))
    if violations != 0:
        raise SystemExit(1)

if __name__ == "__main__":
    main()
