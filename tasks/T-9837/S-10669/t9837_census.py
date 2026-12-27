#!/usr/bin/env python3
"""
T-9837: Census of anomalous j=0 pseudo-Mersenne primes.

Pure-stdlib, deterministic verifier.  It

  1. enumerates all distinct primes p = 2^k - c with 1 <= c < 2^20, k <= 61,
     p == 1 (mod 3), and p = 3a^2 - 3a + 1 for an integer a, keeping the
     minimal c (equivalently minimal k = bit length) for each p;
  2. recomputes p = 3a^2 - 3a + 1, primality, p mod 3, the sextic-twist
     order spectrum {p+1-t : t in {±1, ±(1+3v)/2, ±(1-3v)/2}} with v = 2a-1,
     and checks that the anomalous trace t = 1 (hence #E = p) is present;
  3. for every small p (p <= SMALL_BOUND) performs EXHAUSTIVE point counting
     over all sextic twists E_b : y^2 = x^3 + b, b in F_p^*, and verifies that
     the resulting order multiset equals the formula spectrum and that at least
     one twist has order exactly p (#E(F_p) = p).

The exact table is printed as CSV rows and embedded in the final JSON line.

Run:  python3 t9837_census.py
Last stdout line is a JSON object with "ok": true when every check passes.
"""

import json
import math
import sys

CMAX = 1 << 20          # c < 2^20
KMAX = 61               # k <= 61
SMALL_BOUND = 2000      # exhaustive point-counting threshold
EXPECTED_N = 321


def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin (valid for all n < 2^64)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def f(a: int) -> int:
    return 3 * a * a - 3 * a + 1


def a_min_excl(P: int) -> int:
    """Smallest a >= 0 with f(a) > P."""
    if P < 1:
        return 0
    disc = 12 * P - 3
    r = math.isqrt(disc)
    if r * r < disc:
        r += 1  # ceil(sqrt(disc))
    a = (r + 3) // 6 + 1
    while f(a) <= P:
        a += 1
    while a > 0 and f(a - 1) > P:
        a -= 1
    return a


def a_max_incl(P: int) -> int:
    """Largest a >= 0 with f(a) <= P (returns -1 if none)."""
    if P < 1:
        return -1
    disc = 12 * P - 3
    r = math.isqrt(disc)
    a = (r + 3) // 6
    while f(a) > P:
        a -= 1
    while a + 1 >= 0 and f(a + 1) <= P:
        a += 1
    return a


def build_table():
    """Return {p: {'k':k,'c':c,'a':a}} with minimal c per p."""
    table = {}
    for k in range(3, KMAX + 1):
        hi = 1 << k
        lo = hi - CMAX  # need p > lo (c < CMAX) and p < hi (c > 0)
        for a in range(a_min_excl(lo), a_max_incl(hi - 1) + 1):
            p = f(a)
            if not (lo < p < hi):
                continue
            if not is_prime(p):
                continue
            c = hi - p
            if c <= 0 or c >= CMAX:
                continue
            if p not in table or c < table[p]['c']:
                table[p] = {'k': k, 'c': c, 'a': a}
    return table


def spectrum(p: int, a: int):
    """Six traces/orders for the j=0 sextic-twist family."""
    v = 2 * a - 1
    traces = {
        1, -1,
        (1 + 3 * v) // 2, (1 - 3 * v) // 2,
        -(1 + 3 * v) // 2, -(1 - 3 * v) // 2,
    }
    orders = sorted(p + 1 - t for t in traces)
    return sorted(traces), orders


def count_points(p: int, b: int, squares) -> int:
    """#E_b(F_p) including the point at infinity, using a precomputed square set."""
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif rhs in squares:
            cnt += 2
    return cnt


def exhaustive_small(table):
    """Exhaustively count all twists for p <= SMALL_BOUND and compare spectra."""
    report = {}
    for p in sorted(table):
        if p > SMALL_BOUND:
            continue
        rec = table[p]
        traces, orders = spectrum(p, rec['a'])
        squares = {(y * y) % p for y in range(p)}
        brute = {}
        anomalous_b = None
        for b in range(1, p):
            n = count_points(p, b, squares)
            brute[n] = brute.get(n, 0) + 1
            if n == p and anomalous_b is None:
                anomalous_b = b
        # every b in F_p^* gives a j=0 curve; the six twist classes should
        # reproduce the six formula orders (with multiplicity (p-1)/6 per class)
        formula_mult = {r: (p - 1) // 6 for r in orders}
        if brute != formula_mult:
            return False, {
                'p': p, 'reason': 'spectrum multiset mismatch',
                'formula': formula_mult, 'brute': brute,
            }
        if anomalous_b is None:
            return False, {'p': p, 'reason': 'no anomalous twist found'}
        report[p] = {
            'a': rec['a'], 'v': 2 * rec['a'] - 1,
            'orders': orders,
            'anomalous_b': anomalous_b,
            'anomalous_order': p,
            'n_twists_checked': p - 1,
        }
    return True, report


def main() -> int:
    table = build_table()

    # ---- structural checks on the table -----------------------------------
    errors = []
    if len(table) != EXPECTED_N:
        errors.append(f'table size {len(table)} != {EXPECTED_N}')

    for p, rec in table.items():
        k, c, a = rec['k'], rec['c'], rec['a']
        if not is_prime(p):
            errors.append(f'{p} not prime')
        if p % 3 != 1:
            errors.append(f'{p} not 1 mod 3')
        if f(a) != p:
            errors.append(f'{p} != 3a^2-3a+1 for a={a}')
        if k != p.bit_length():
            errors.append(f'{p}: k != bit_length')
        if c != (1 << k) - p:
            errors.append(f'{p}: c != 2^k-p')
        if not (1 <= c < CMAX):
            errors.append(f'{p}: c out of range')
        traces, orders = spectrum(p, a)
        if len(traces) != 6:
            errors.append(f'{p}: traces not distinct')
        if 1 not in traces:
            errors.append(f'{p}: anomalous trace 1 absent')
        if orders != sorted(orders) or len(set(orders)) != 6:
            errors.append(f'{p}: bad order spectrum')
        if p not in orders:
            errors.append(f'{p}: anomalous order p absent')

    # required explicit members
    for p, want_k, want_c, want_a in [(7, 3, 1, 2), (127, 7, 1, 7), (61, 6, 3, 5)]:
        rec = table.get(p)
        if rec is None:
            errors.append(f'required p={p} missing')
        else:
            if (rec['k'], rec['c'], rec['a']) != (want_k, want_c, want_a):
                errors.append(f'{p}: got {(rec["k"], rec["c"], rec["a"])} '
                              f'want {(want_k, want_c, want_a)}')

    c1 = sorted(p for p, rec in table.items() if rec['c'] == 1)
    if c1 != [7, 127]:
        errors.append(f'c=1 members {c1} != [7, 127]')
    if table.get(61, {}).get('c') != 3:
        errors.append('p=61 does not have minimal c=3')

    # ---- exhaustive small-p point counting --------------------------------
    small_ok, small_report = exhaustive_small(table)
    if not small_ok:
        errors.append(f'exhaustive small-p check failed: {small_report}')

    # ---- statistics -------------------------------------------------------
    counts_by_k = {}
    counts_by_c = {}
    for rec in table.values():
        counts_by_k[rec['k']] = counts_by_k.get(rec['k'], 0) + 1
        c = rec['c']
        if c == 1:
            key = '1'
        else:
            key = f'{1 << (c.bit_length() - 1)}..{(1 << c.bit_length()) - 1}'
        counts_by_c[key] = counts_by_c.get(key, 0) + 1

    # full table rows for output
    rows = []
    for p in sorted(table):
        rec = table[p]
        traces, orders = spectrum(p, rec['a'])
        rows.append({
            'p': p, 'k': rec['k'], 'c': rec['c'], 'a': rec['a'],
            'v': 2 * rec['a'] - 1,
            'traces': traces,
            'orders': orders,
        })

    result = {
        'ok': not errors,
        'task': 'T-9837',
        'n_distinct_p': len(table),
        'expected_n': EXPECTED_N,
        'k_min': min(r['k'] for r in rows),
        'k_max': max(r['k'] for r in rows),
        'p_min': min(rows, key=lambda r: r['p'])['p'],
        'p_max': max(rows, key=lambda r: r['p'])['p'],
        'c1_members': c1,
        'p61': table.get(61),
        'counts_by_k': dict(sorted(counts_by_k.items())),
        'counts_by_c_range': dict(sorted(counts_by_c.items())),
        'small_bound': SMALL_BOUND,
        'small_p_exhaustive': small_ok,
        'small_p_count': len(small_report),
        'errors': errors,
        'table': rows,
    }

    # human-readable table
    print('# T-9837 census of anomalous j=0 pseudo-Mersenne primes')
    print('# p,k,c,a,v,traces,orders')
    for r in rows:
        print(f"{r['p']},{r['k']},{r['c']},{r['a']},{r['v']},"
              f"{';'.join(map(str, r['traces']))},"
              f"{';'.join(map(str, r['orders']))}")
    print(f'# distinct_p={len(table)} k_range={result["k_min"]}..{result["k_max"]} '
          f'p_range={result["p_min"]}..{result["p_max"]}')
    print(f'# c=1 members: {c1}; p=61: {table.get(61)}')
    print(f'# counts by k: {dict(sorted(counts_by_k.items()))}')
    print(f'# counts by c-range: {dict(sorted(counts_by_c.items()))}')
    print(f'# small exhaustive (p<={SMALL_BOUND}): '
          f'{len(small_report)} primes, spectra match={small_ok}')
    if errors:
        print('# ERRORS:')
        for e in errors:
            print('#  ' + e)

    # last stdout line: pure JSON object
    print(json.dumps(result, separators=(',', ':')))
    return 0 if not errors else 1


if __name__ == '__main__':
    sys.exit(main())