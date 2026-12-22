#!/usr/bin/env python3
"""Sensitivity of the cofactor-model z-scores to the sieve definition (T-3723).

For window widths 2^13 to 2^16 integers (around small x: 50 percent of x, that is +-25 percent)
and 4, 8, 16 grid points per octave, recomputes C(u) and z(u) from the packed orders.  The
default of verify_t3723.py is a width of 2^15 and 8 points per octave.
"""
import base64
import math
import random
import struct
import sys
import zlib

import verify_t3723 as V


def sieve_factory(W):
    def _sieve(self, g, Bs):
        x = 2.0 ** (g / self.ppo)
        Wn = int(min(W, max(256, x // 2)))
        start = max(2, int(x - Wn // 2))
        res = list(range(start, start + Wn))
        rough = bytearray(Wn)
        for q in (2, 3, 5, 7, 11, 13):
            st = (-start) % q
            rough[st::q] = b"\x01" * ((Wn - 1 - st) // q + 1)
        nrough = Wn - rough.count(1)
        cnt, out, Bi, top = 0, {}, 0, start + Wn
        for p in self.prime_list:
            while Bi < len(Bs) and Bs[Bi] < p:
                out[Bs[Bi]] = cnt / nrough
                Bi += 1
            if Bi >= len(Bs):
                break
            if p <= 13:
                continue
            st, pe = (-start) % p, p
            while pe < top:
                seg, rseg = res[st::p], rough[st::p]
                new = [v // p if v % p == 0 else v for v in seg]
                cnt += sum(1 for u, v, f in zip(new, seg, rseg) if u == 1 and v != 1 and not f)
                res[st::p] = new
                pe *= p
        while Bi < len(Bs):
            out[Bs[Bi]] = cnt / nrough
            Bi += 1
        self.sieves += 1
        return out
    return _sieve


def main():
    V.SMALL_PRIMES = V.primes_upto(100000)
    rng = random.Random(V.SEED)
    primes = V.gen_primes(rng, 24, 20) + V.gen_primes(rng, 28, 20)
    raw = zlib.decompress(base64.b64decode(open("curves24.b64").read().strip()))
    orders = [struct.unpack_from("<IIII", raw, 16 * i)[3] for i in range(8000)]
    facs = [V.factorize(N) for N in orders]
    cof = []
    for N in orders:
        for q in (2, 3, 5, 7, 11, 13):
            while N % q == 0:
                N //= q
        cof.append(N)
    Bs_all = sorted(set(V.smooth_bound(r, u) for r in primes for u in V.US))
    for W, ppo in ((8192, 4), (16384, 4), (16384, 8), (16384, 16), (32768, 8), (65536, 16)):
        Grid = type("Grid", (V.DensityGrid,), {"_sieve": sieve_factory(W)})
        grid = Grid(points_per_octave=ppo, gmin=4 * ppo, gmax=31 * ppo)
        dens = grid.densities(cof, Bs_all)
        row = []
        for u in V.US:
            ps = [dens[i][V.smooth_bound(primes[i // 200], u)] for i in range(8000)]
            C, var = sum(ps), sum(p * (1 - p) for p in ps)
            k = sum(max(facs[i]) <= V.smooth_bound(primes[i // 200], u) for i in range(8000))
            row.append("u=%.1f C=%.1f z=%+.3f" % (u, C, (k - C) / math.sqrt(var)))
        print("window 2^%d, %2d points/octave (%3d sieves): %s" % (int(math.log2(W)), ppo, grid.sieves, " | ".join(row)))


if __name__ == "__main__":
    main()
