import base64, lzma, json, os, math, collections, hashlib

HERE = os.path.dirname(os.path.abspath(__file__))
ATLAS = 'atlas_t2342.json.lzma.b85'
SHA_ATLAS = '98f049e398be951b1dc9d462f3c836784dc95e579838708631181b7f41b19a51'

def divisors_ge2(n):
    out = []
    for a in range(2, n + 1):
        if n % a == 0:
            out.append(a)
    return out

def minimal_elements(xs):
    return sorted(a for a in xs if not any(b < a and a % b == 0 for b in xs))

def maximal_elements(xs):
    return sorted(a for a in xs if not any(b > a and b % a == 0 for b in xs))

def main():
    rawb = open(os.path.join(HERE, ATLAS), 'rb').read()
    assert hashlib.sha256(rawb).hexdigest() == SHA_ATLAS
    atlas = json.loads(lzma.decompress(base64.b85decode(b''.join(rawb.split()))).decode())
    assert atlas['task'] == 'T-2342' and atlas['n_primes'] == 257 and atlas['n_cells'] == 3011
    assert len(atlas['rows']) == 257
    totF = totR = totX = 0
    trans = collections.Counter(); closure_bad = 0; pairs = 0
    M_hist = collections.Counter(); M_total = M_forced = M_free = 0
    MaxX_hist = collections.Counter(); MaxX_total = 0
    joint = collections.Counter(); nonempty_X = 0
    cond_bad = part_bad = 0
    rows_out = []
    for row in atlas['rows']:
        p = row['p']; n = p - 1
        divs = divisors_ge2(n); F = set(row['F']); R = set(row['R'])
        S = F | R
        # fresh cond recomputation on all divisors
        Fc = {a for a in divs if pow(2, a, p) == ((-1) ** a) % p}
        if Fc != F: cond_bad += 1
        # R cells must have cond=0
        if any(a in Fc for a in R): cond_bad += 1
        X = set(divs) - S
        if len(F) + len(R) + len(X) != len(divs): part_bad += 1
        cls = {a: ('F' if a in F else ('R' if a in R else 'X')) for a in divs}
        # ordered proper divisibility pairs A<B, A|B
        for A in divs:
            for B in divs:
                if B > A and B % A == 0:
                    pairs += 1
                    k = cls[A] + cls[B]
                    trans[k] += 1
                    if k in ('FX', 'RX', 'FR'):
                        closure_bad += 1
        M = minimal_elements(S)
        MaxX = maximal_elements(X)
        if X: nonempty_X += 1
        M_hist[len(M)] += 1; MaxX_hist[len(MaxX)] += 1
        M_total += len(M); M_forced += sum(1 for a in M if a in F); M_free += sum(1 for a in M if a in R)
        MaxX_total += len(MaxX); joint[(len(M), len(MaxX))] += 1
        totF += len(F); totR += len(R); totX += len(X)
        rows_out.append(dict(p=p, F=F, R=R, X=X, S=S, M=M, MaxX=MaxX, divs=divs))
    assert cond_bad == 0 and part_bad == 0 and closure_bad == 0
    assert (totF, totR, totX) == (538, 784, 1689)
    assert totF + totR == 1322 and sum(len(r['divs']) for r in rows_out) == 3011
    assert pairs == 11694 and dict(trans) == {'FF': 469, 'RF': 1053, 'RR': 651, 'XF': 2973, 'XR': 3390, 'XX': 3158}
    assert nonempty_X == 257 and M_total == 450 and M_forced == 76 and M_free == 374
    assert dict(M_hist) == {1: 129, 2: 78, 3: 38, 4: 9, 5: 3}
    assert MaxX_total == 523 and dict(MaxX_hist) == {1: 110, 2: 86, 3: 25, 4: 20, 5: 10, 6: 6}
    expected_joint = {(1,1):110,(1,2):19,(2,2):66,(2,3):12,(3,2):1,(3,3):13,(3,4):15,(3,5):9,(4,4):5,(4,5):1,(4,6):3,(5,6):3}
    assert dict(joint) == expected_joint
    out = {
        'task': 'T-2347',
        'atlas_sha256': SHA_ATLAS,
        'primes': 257,
        'cells': 3011,
        'totals': {'F': 538, 'R': 784, 'S': 1322, 'X': 1689},
        'checks': {'cond_bad': cond_bad, 'partition_bad': part_bad, 'closure_bad': closure_bad, 'pairs': pairs},
        'transitions': dict(trans),
        'M': {'total': M_total, 'forced': M_forced, 'free': M_free,
              'hist': {str(k): v for k, v in sorted(M_hist.items())}},
        'MaxX': {'total': MaxX_total, 'nonempty_primes': nonempty_X,
                 'hist': {str(k): v for k, v in sorted(MaxX_hist.items())}},
        'joint': {f'{k[0]},{k[1]}': v for k, v in sorted(joint.items())},
        'verdict': 'supports',
    }
    print(json.dumps(out, sort_keys=True, separators=(',', ':')))

if __name__ == '__main__':
    main()
