#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Knaster-Tarski Complete Lattice Fixed Points & Urysohn separation."""
import json


def verify_knaster_tarski_powerset(n, f):
    """Verify lfp, gfp, and complete lattice closure of Fix(f) on the powerset lattice 2^{0..n-1}."""
    universe = (1 << n) - 1
    # Check monotonicity
    for a in range(1 << n):
        for b in range(1 << n):
            if (a & b) == a:
                assert (f(a) & f(b)) == f(a)
    fix = [x for x in range(1 << n) if f(x) == x]
    assert fix
    pre = [x for x in range(1 << n) if (f(x) & x) == f(x)]
    post = [x for x in range(1 << n) if (x & f(x)) == x]
    lfp = universe
    for x in pre:
        lfp &= x
    gfp = 0
    for x in post:
        gfp |= x
    assert f(lfp) == lfp and all((lfp & y) == lfp for y in fix)
    assert f(gfp) == gfp and all((y & gfp) == y for y in fix)
    # Check every pair in Fix(f) has a LUB and GLB inside Fix(f)
    for a in fix:
        for b in fix:
            ubs = [z for z in fix if (a & z) == a and (b & z) == b]
            lub = universe
            for z in ubs:
                lub &= z
            assert lub in fix and (a & lub) == a and (b & lub) == b
            lbs = [z for z in fix if (z & a) == z and (z & b) == z]
            glb = 0
            for z in lbs:
                glb |= z
            assert glb in fix and (glb & a) == glb and (glb & b) == glb
    return len(fix)


def main():
    # 4 distinct monotone operators on P({0,1,2,3,4})
    ops = [
        lambda x: (x | 1) & 0b11101,                      # add 0, drop 1
        lambda x: x | (0b00100 if (x & 0b00011) == 0b00011 else 0),  # closure {0,1} -> 2
        lambda x: (x | (0b01000 if (x & 0b00100) else 0) | (0b10000 if (x & 0b01000) else 0)),  # 2->3->4
        lambda x: 0b11111 if x.bit_count() >= 3 else (x & 0b00111),  # threshold + mask
    ]
    fix_counts = [verify_knaster_tarski_powerset(5, op) for op in ops]
    # Metric-space Urysohn separation f(x) = d(x, C) / (d(x, C) + d(x, D)) on R^2
    C = [(0.0, 0.0), (1.0, 0.0)]
    D = [(3.0, 0.0), (4.0, 1.0)]
    dist = lambda p, S: min(((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2) ** 0.5 for q in S)
    urysohn = lambda p: dist(p, C) / (dist(p, C) + dist(p, D))
    for p in C:
        assert urysohn(p) == 0.0
    for p in D:
        assert urysohn(p) == 1.0
    for p in [(1.5, 0.0), (2.0, 1.0), (2.5, -2.0), (-1.0, 3.0)]:
        val = urysohn(p)
        assert 0.0 <= val <= 1.0
    out = {
        "knaster_tarski_lattices_verified": len(ops),
        "fixpoint_lattice_sizes": fix_counts,
        "urysohn_separation_verified": True,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
