import json, math, base64, zlib

def crt_from_file(path):
    toks = open(path).read().split()
    A, a, b, n = int(toks[0]), int(toks[1]), int(toks[2]), int(toks[3])
    M = 1; R = 0; idx = 4
    for _ in range(n):
        q = int(toks[idx]); r = int(toks[idx+1]); idx += 2
        t = ((r - R) % q) * pow(M, -1, q) % q
        R += M * t; M *= q
    if R > M // 2: R -= M
    return A, a, b, R, M, n

rows = json.load(open('t2174_rows.json'))
det_by_A = {d['A']: d for d in rows['over_details']}
out = {}
for A in sorted(det_by_A):
    det = det_by_A[A]
    p = det['p']; v = det['v_p']
    A2, a, b, R, M, n = crt_from_file(f'residues_{A}.txt')
    assert A2 == A
    bound = pow(3, A - 1)
    assert abs(R) <= bound, (A, R.bit_length(), bound.bit_length())
    vp = 0; cof = abs(R)
    while cof % p == 0:
        cof //= p; vp += 1
    assert vp == v, (A, vp, v)
    assert cof % p != 0
    out[A] = {"A": A, "p": p, "a": a, "b": b, "sign": 1 if R >= 0 else -1,
              "bits": abs(R).bit_length(), "M_bits": M.bit_length(), "n_primes": n,
              "v_p": vp, "cofactor_bits": cof.bit_length(),
              "R": R, "cofactor": cof}
    print(f"A={A:7d} p={p:5d} bits={abs(R).bit_length():7d} bound_bits={bound.bit_length():7d} "
          f"ratio={abs(R).bit_length()/A:.3f} M_bits={M.bit_length()} n={n} v_p={vp}")

# Save compact exact resultants binary: sign byte + big-endian magnitude, base85
blob = bytearray()
for A in sorted(out):
    R = out[A]['R']
    mag = abs(R).to_bytes((abs(R).bit_length() + 7) // 8, 'big')
    blob += A.to_bytes(4, 'big') + len(mag).to_bytes(4, 'big') + (1 if R < 0 else 0).to_bytes(1, 'big') + mag
b85 = base64.b85encode(bytes(blob)).decode('ascii')
open('exact_resultants.b85', 'w').write(b85)
print("total binary bytes", len(blob), "base85 bytes", len(b85))
json.dump({str(A): {k: v for k, v in out[A].items() if k not in ('R', 'cofactor')} for A in out},
          open('resultant_meta.json', 'w'), indent=1)
