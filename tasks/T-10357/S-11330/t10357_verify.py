#!/usr/bin/env python3
"""Deterministic finite-group verifier for T-10357.

Independently checks the abstract absorbing-state identity of `Main.lean` on
finite additive groups Z/nZ with negation-invariant canonicalization:
  canon(x) = min(x, n-x) in {0,...,n-1},
  h(x) = canon(x) mod L,
and deterministic step sets R: Fin L -> Z/nZ.

For every canonical x with Hit(x), checks:
  walk(walk(x)) = x,
  Hit(walk(x)),
  Hit(iterWalk(x, k)) for 0 <= k < 20,
  iterWalk(x, k+2) = iterWalk(x, k) for 0 <= k < 10,
  all T post-entry windows have T/T hit states.
Pure Python standard library, deterministic, scalar JSON only.
"""
import json


def canon(x, n):
    x %= n
    return x if x <= n - x else n - x


def check_group(n, L):
    h = [canon(x, n) % L for x in range(n)]
    # Deterministic step set depending on (n, L).
    R = [((j + 1) * (j + 3) + n) % n for j in range(L)]

    def walk(x):
        z = (x + R[h[x]]) % n
        return z, canon(z, n)

    props = 0
    canonical_states = 0
    hit_states = 0
    step_viol = 0
    iterate_viol = 0
    periodic_viol = 0
    rate_viol = 0
    for x in range(n):
        props += 1
        if canon(-x, n) != canon(x, n):
            return None
        if canon(canon(x, n), n) != canon(x, n):
            return None
        if h[(-x) % n] != h[x]:
            return None
    for x in range(n):
        if canon(x, n) != x:
            continue
        canonical_states += 1
        z, fx = walk(x)
        hit = (fx == (-z) % n and h[z] == h[x])
        if not hit:
            continue
        hit_states += 1
        # Hit step: f(f(x)) = x and Hit(f(x)).
        _, ffx = walk(fx)
        z2 = (fx + R[h[fx]]) % n
        hit_fx = (ffx == (-z2) % n and h[z2] == h[fx])
        if ffx != x or not hit_fx:
            step_viol += 1
        # All iterates from the hit node remain hits.
        cur = x
        seq = []
        for k in range(20):
            seq.append(cur)
            zk, cur_next = walk(cur)
            hit_k = (cur_next == (-zk) % n and h[zk] == h[cur])
            if k == 0:
                # cur = x is known to be a hit by construction.
                pass
            else:
                if not hit_k:
                    iterate_viol += 1
            cur = cur_next
        for k in range(18):
            if seq[k + 2] != seq[k]:
                periodic_viol += 1
        for T in range(1, 9):
            # Post-entry window starts at hit node x; recount all hits.
            cur2 = x
            cnt = 0
            for k in range(T):
                zk, nxt = walk(cur2)
                if nxt == (-zk) % n and h[zk] == h[cur2]:
                    cnt += 1
                cur2 = nxt
            if cnt != T:
                rate_viol += 1
    return {
        'n': n, 'L': L, 'properties': props,
        'canonical_states': canonical_states,
        'hit_states': hit_states,
        'step_viol': step_viol,
        'iterate_viol': iterate_viol,
        'periodic_viol': periodic_viol,
        'rate_viol': rate_viol,
    }


def main():
    rows = []
    for n in (5, 7, 8, 9, 11, 12, 13, 15, 16, 21, 24, 25, 27, 32):
        for L in (2, 3, 4, 5):
            row = check_group(n, L)
            if row is None:
                print("ECDLP_RESULT_JSON: " + json.dumps({'ok': False}))
                return
            rows.append(row)
    total_props = sum(r['properties'] for r in rows)
    total_canon = sum(r['canonical_states'] for r in rows)
    total_hit = sum(r['hit_states'] for r in rows)
    v_step = sum(r['step_viol'] for r in rows)
    v_iter = sum(r['iterate_viol'] for r in rows)
    v_per = sum(r['periodic_viol'] for r in rows)
    v_rate = sum(r['rate_viol'] for r in rows)
    ok = all(v == 0 for v in (v_step, v_iter, v_per, v_rate))
    result = {
        'ok': ok,
        'group_L_cells': len(rows),
        'properties_checked': total_props,
        'canonical_states_checked': total_canon,
        'hit_states_checked': total_hit,
        'step_violations': v_step,
        'iterate_violations': v_iter,
        'periodic_violations': v_per,
        'rate_violations': v_rate,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
