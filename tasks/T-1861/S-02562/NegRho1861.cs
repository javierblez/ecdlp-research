// T-1861 fresh from-scratch C# negation-map DP-rho engine.
// Curves: 40-bit j=0 supersingular curves y^2 = x^3 + b, p = 2^40 - c,
// p = 2 mod 3, b nonzero, #E = p + 1 = 6r with r prime; base point P has
// order r (checked by [r]P = O). Walk: r-adding negation-map walk, canonical
// representative with even y, J=16 shared jump points, W=16 walkers per
// session, DP test low DB=8 bits of canonical x zero, restart on any detected
// canonical-x repeat at lag 2..12, event/eligible logging per lag 2..12.
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Text.Json;
using System.Threading;
using System.Threading.Tasks;

public static class M
{
    public const ulong G64 = 0x9E3779B97F4A7C15UL;
    public const ulong M64 = ulong.MaxValue;

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    public static ulong SmMix(ulong z)
    {
        unchecked
        {
            z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9UL;
            z = (z ^ (z >> 27)) * 0x94D049BB133111EBUL;
            return z ^ (z >> 31);
        }
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    public static ulong Next(ref ulong st)
    {
        unchecked { st += G64; }
        return SmMix(st);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    public static ulong Mul(ulong a, ulong b, ulong p)
    {
        return (ulong)(((UInt128)a * b) % p);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    public static ulong Diff(ulong a, ulong b, ulong p)
    {
        return a >= b ? a - b : a + p - b;
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    public static ulong AddR(ulong a, ulong b, ulong r)
    {
        ulong s = a + b;
        return s >= r ? s - r : s;
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    public static ulong SubR(ulong a, ulong b, ulong r)
    {
        return a >= b ? a - b : a + r - b;
    }

    public static ulong Pow(ulong a, ulong e, ulong p)
    {
        ulong r = 1;
        a %= p;
        while (e > 0)
        {
            if ((e & 1UL) != 0) r = Mul(r, a, p);
            a = Mul(a, a, p);
            e >>= 1;
        }
        return r;
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    public static ulong Inv(ulong a, ulong p)
    {
        long r = (long)p, nr = (long)(a % p);
        long t = 0, nt = 1;
        while (nr != 0)
        {
            long q = r / nr;
            long tmp = r - q * nr; r = nr; nr = tmp;
            tmp = t - q * nt; t = nt; nt = tmp;
        }
        if (t < 0) t += (long)p;
        return (ulong)t;
    }

    public static bool IsPrime(ulong n)
    {
        if (n < 2) return false;
        ulong[] small = { 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37 };
        foreach (ulong q in small)
        {
            if (n % q == 0) return n == q;
        }
        ulong d = n - 1;
        int s = 0;
        while ((d & 1UL) == 0) { d >>= 1; s++; }
        ulong[] bases = { 2, 325, 9375, 28178, 450775, 9780504, 1795265022 };
        foreach (ulong a in bases)
        {
            if (a % n == 0) continue;
            ulong x = Pow(a, d, n);
            if (x == 1 || x == n - 1) continue;
            bool comp = true;
            for (int i = 0; i < s - 1; i++)
            {
                x = Mul(x, x, n);
                if (x == n - 1) { comp = false; break; }
            }
            if (comp) return false;
        }
        return true;
    }

    public static ulong SqrtMod(ulong n, ulong p)
    {
        n %= p;
        if (n == 0) return 0;
        if (Pow(n, (p - 1) >> 1, p) != 1) return 0;
        if ((p & 3UL) == 3UL) return Pow(n, (p + 1) >> 2, p);
        ulong q = p - 1;
        int s = 0;
        while ((q & 1UL) == 0) { q >>= 1; s++; }
        if (s == 1) return Pow(n, (p + 1) >> 2, p);
        ulong z = 2;
        while (Pow(z, (p - 1) >> 1, p) != p - 1) z++;
        ulong m = (ulong)s;
        ulong c = Pow(z, q, p);
        ulong t = Pow(n, q, p);
        ulong r = Pow(n, (q + 1) >> 1, p);
        while (t != 1)
        {
            ulong i = 1;
            ulong t2 = Mul(t, t, p);
            while (i < m && t2 != 1)
            {
                t2 = Mul(t2, t2, p);
                i++;
            }
            if (i == m) return 0;
            ulong b = Pow(c, 1UL << (int)(m - i - 1), p);
            r = Mul(r, b, p);
            c = Mul(b, b, p);
            t = Mul(t, c, p);
            m = i;
        }
        return Mul(r, r, p) == n ? r : 0;
    }

    // affine addition on y^2 = x^3 + b (a = 0); returns false for infinity
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    public static bool PtAdd(ulong x1, ulong y1, ulong x2, ulong y2, ulong p, out ulong x3, out ulong y3)
    {
        ulong lam;
        if (x1 == x2)
        {
            ulong sy = y1 + y2;
            if (sy >= p) sy -= p;
            if (sy == 0) { x3 = 0; y3 = 0; return false; }
            ulong num = Mul(3UL, Mul(x1, x1, p), p);
            ulong den = (2UL * y1) % p;
            lam = Mul(num, Inv(den, p), p);
        }
        else
        {
            lam = Mul(Diff(y2, y1, p), Inv(Diff(x2, x1, p), p), p);
        }
        x3 = (ulong)(((UInt128)Mul(lam, lam, p) + 2UL * p - x1 - x2) % p);
        y3 = (ulong)(((UInt128)Mul(lam, Diff(x1, x3, p), p) + p - y1) % p);
        return true;
    }

    public static bool PtMul(ulong k, ulong x, ulong y, ulong p, out ulong rx, out ulong ry)
    {
        rx = 0; ry = 0;
        bool rinf = true, qinf = false;
        ulong qx = x, qy = y;
        while (k > 0)
        {
            if ((k & 1UL) != 0)
            {
                if (rinf) { rx = qx; ry = qy; rinf = qinf; }
                else if (!qinf)
                {
                    if (PtAdd(rx, ry, qx, qy, p, out ulong nx, out ulong ny)) { rx = nx; ry = ny; }
                    else rinf = true;
                }
            }
            k >>= 1;
            if (k == 0) break;
            if (!qinf)
            {
                if (PtAdd(qx, qy, qx, qy, p, out ulong nx, out ulong ny)) { qx = nx; qy = ny; }
                else qinf = true;
            }
        }
        return !rinf;
    }
}

public class Curve
{
    public int idx;
    public ulong p, b, r, c, px, py;
}

public struct DPVal
{
    public ulong a, b;
}

public class SessionResult
{
    public int curve;
    public int session;
    public int verified;
    public int censored;
    public int fail;
    public ulong planted;
    public ulong recovered;
    public ulong normal;
    public ulong total;
    public ulong restarts;
    public int dpEntries;
    public ulong[] events;   // index 0..12; lags 2..12 used
    public ulong[] eligible; // index 0..12; lags 2..12 used
}

public class Engine1861
{
    public const int J = 16;
    public const int W = 16;
    public const int DB = 8;
    public const int LMAX = 12;

    public static Curve MakeCurve(int idx, ulong c)
    {
        const ulong TWO40 = 1UL << 40;
        ulong p = TWO40 - c;
        ulong r = (p + 1) / 6;
        if (!M.IsPrime(p) || p % 3 != 2 || (p + 1) != 6 * r || !M.IsPrime(r))
            throw new Exception("bad curve params " + idx);
        Curve cv = new Curve { idx = idx, p = p, b = 1, r = r, c = c };
        ulong st = M.SmMix(0x1861C0DE12345678UL ^ ((ulong)idx * 0x9E3779B97F4A7C15UL));
        while (true)
        {
            ulong x = M.Next(ref st) % p;
            ulong rhs = (M.Mul(M.Mul(x, x, p), x, p) + cv.b) % p;
            ulong y = M.SqrtMod(rhs, p);
            if (y == 0 || M.Mul(y, y, p) != rhs) continue;
            if (!M.PtMul(6, x, y, p, out ulong Px, out ulong Py)) continue;
            // PtMul returns true when non-infinity; [r]P must be O (false)
            if (M.PtMul(r, Px, Py, p, out _, out _)) continue;
            // verify P on curve and nonzero
            ulong chk = (M.Mul(M.Mul(Px, Px, p), Px, p) + cv.b) % p;
            if (M.Mul(Py, Py, p) != chk) continue;
            cv.px = Px; cv.py = Py;
            return cv;
        }
    }

    public static SessionResult RunSession(Curve cv, int sess)
    {
        ulong p = cv.p, r = cv.r, Px = cv.px, Py = cv.py;
        SessionResult sr = new SessionResult();
        sr.curve = cv.idx; sr.session = sess;
        sr.events = new ulong[13]; sr.eligible = new ulong[13];
        ulong seed = M.SmMix(M.SmMix(0x1861504C45UL ^ ((ulong)cv.idx * 0xA24BAED4963EE407UL)) ^ ((ulong)sess * 0x9FB21C651E98DF25UL));
        ulong st = M.SmMix(seed);
        ulong planted = 1 + M.Next(ref st) % (r - 1);
        sr.planted = planted;
        if (!M.PtMul(planted, Px, Py, p, out ulong Qx, out ulong Qy)) { sr.fail = 1; return sr; }

        ulong[] gx = new ulong[J], gy = new ulong[J], jca = new ulong[J], jcb = new ulong[J];
        for (int j = 0; j < J; j++)
        {
            while (true)
            {
                ulong ca = M.Next(ref st) % r;
                ulong cb = M.Next(ref st) % r;
                if (ca == 0 && cb == 0) continue;
                bool ok1 = M.PtMul(ca, Px, Py, p, out ulong ax, out ulong ay);
                bool ok2 = M.PtMul(cb, Qx, Qy, p, out ulong bx, out ulong by);
                ulong px, py;
                bool ok;
                if (ok1 && ok2) ok = M.PtAdd(ax, ay, bx, by, p, out px, out py);
                else if (ok1) { px = ax; py = ay; ok = true; }
                else if (ok2) { px = bx; py = by; ok = true; }
                else { ok = false; px = 0; py = 0; }
                if (!ok) continue;
                gx[j] = px; gy[j] = py; jca[j] = ca; jcb[j] = cb;
                break;
            }
        }
        int rpoolN = 256;
        ulong[] rjx = new ulong[rpoolN], rjy = new ulong[rpoolN], rja = new ulong[rpoolN], rjb = new ulong[rpoolN];
        for (int rp = 0; rp < rpoolN; rp++)
        {
            while (true)
            {
                ulong ra0 = M.Next(ref st) % r;
                ulong rb0 = M.Next(ref st) % r;
                if (ra0 == 0 && rb0 == 0) continue;
                bool ok1 = M.PtMul(ra0, Px, Py, p, out ulong ax, out ulong ay);
                bool ok2 = M.PtMul(rb0, Qx, Qy, p, out ulong bx, out ulong by);
                bool ok;
                ulong px0, py0;
                if (ok1 && ok2) ok = M.PtAdd(ax, ay, bx, by, p, out px0, out py0);
                else if (ok1) { px0 = ax; py0 = ay; ok = true; }
                else if (ok2) { px0 = bx; py0 = by; ok = true; }
                else { ok = false; px0 = 0; py0 = 0; }
                if (!ok) continue;
                rjx[rp] = px0; rjy[rp] = py0; rja[rp] = ra0; rjb[rp] = rb0;
                break;
            }
        }
        ulong rstState = M.SmMix(st ^ 0xA5A5A5A55A5A5A5AUL);

        int nw = W;
        ulong[] wx = new ulong[nw], wy = new ulong[nw], wa = new ulong[nw], wb = new ulong[nw];
        int[] wpos = new int[nw], ws = new int[nw];
        ulong[] ring = new ulong[nw * 12];
        for (int w = 0; w < nw; w++)
        {
            while (true)
            {
                ulong a = M.Next(ref st) % r;
                ulong b = M.Next(ref st) % r;
                if (a == 0 && b == 0) continue;
                bool ok1 = M.PtMul(a, Px, Py, p, out ulong ax, out ulong ay);
                bool ok2 = M.PtMul(b, Qx, Qy, p, out ulong bx, out ulong by);
                ulong px, py;
                bool ok;
                if (ok1 && ok2) ok = M.PtAdd(ax, ay, bx, by, p, out px, out py);
                else if (ok1) { px = ax; py = ay; ok = true; }
                else if (ok2) { px = bx; py = by; ok = true; }
                else { ok = false; px = 0; py = 0; }
                if (!ok) continue;
                if ((py & 1UL) != 0)
                {
                    py = p - py;
                    if (a != 0) a = r - a;
                    if (b != 0) b = r - b;
                }
                wx[w] = px; wy[w] = py; wa[w] = a; wb[w] = b;
                wpos[w] = 0; ws[w] = 0; ring[w * 12] = px;
                break;
            }
        }

        Dictionary<ulong, DPVal> dp = new Dictionary<ulong, DPVal>(4096);
        ulong[] ev = sr.events, elig = sr.eligible;
        ulong normal = 0, totalAdd = 0, restarts = 0;
        int capNormal = 4000000;
        bool solved = false, censored = false;
        ulong recovered = 0;
        int dpEntries = 0;
        int wi = 0;
        while (normal < (ulong)capNormal && !solved)
        {
            int w = wi;
            wi++; if (wi == nw) wi = 0;
            ulong x = wx[w], y = wy[w];
            ulong jj = M.SmMix(x);
            int j = (int)(jj & (ulong)(J - 1));
            ulong nx, ny, na, nb;
            bool ok = M.PtAdd(x, y, gx[j], gy[j], p, out nx, out ny);
            normal++;
            totalAdd++;
            if (ok)
            {
                na = M.AddR(wa[w], jca[j], r);
                nb = M.AddR(wb[w], jcb[j], r);
                if ((ny & 1UL) != 0)
                {
                    ny = p - ny;
                    if (na != 0) na = r - na;
                    if (nb != 0) nb = r - nb;
                }
            }
            else
            {
                // W + G_j = O (probability ~1/r per step): restart at a random
                // off-table restart jump with a fresh segment.
                int ri0 = (int)(M.Next(ref rstState) & (ulong)(rpoolN - 1));
                nx = rjx[ri0]; ny = rjy[ri0]; na = rja[ri0]; nb = rjb[ri0];
                if ((ny & 1UL) != 0)
                {
                    ny = p - ny;
                    if (na != 0) na = r - na;
                    if (nb != 0) nb = r - nb;
                }
                int b0 = w * 12;
                wx[w] = nx; wy[w] = ny; wa[w] = na; wb[w] = nb;
                wpos[w] = 0; ws[w] = 0; ring[b0] = nx;
                // DP check on accepted fallback state below
            }
            if (ok)
            {
                int sn = ws[w] + 1;
                int npos = wpos[w] + 1; if (npos == 12) npos = 0;
                int maxL = sn < 12 ? sn : 12;
                bool repeat = false;
                int b0 = w * 12;
                if (maxL >= 2)
                {
                    for (int L = 2; L <= maxL; L++)
                    {
                        elig[L]++;
                        int prev = npos - L;
                        if (prev < 0) prev += 12;
                        if (ring[b0 + prev] == nx)
                        {
                            ev[L]++;
                            repeat = true;
                        }
                    }
                }
                if (repeat)
                {
                    int ri = (int)(M.Next(ref rstState) & (ulong)(rpoolN - 1));
                    ulong rxj = rjx[ri], ryj = rjy[ri], ra0 = rja[ri], rb0 = rjb[ri];
                    bool ok2 = M.PtAdd(nx, ny, rxj, ryj, p, out ulong rx, out ulong ry);
                    ulong ra, rb;
                    if (ok2)
                    {
                        ra = M.AddR(na, ra0, r); rb = M.AddR(nb, rb0, r);
                        if ((ry & 1UL) != 0)
                        {
                            ry = p - ry;
                            if (ra != 0) ra = r - ra;
                            if (rb != 0) rb = r - rb;
                        }
                    }
                    else
                    {
                        rx = rxj; ry = ryj; ra = ra0; rb = rb0;
                        if ((ry & 1UL) != 0)
                        {
                            ry = p - ry;
                            if (ra != 0) ra = r - ra;
                            if (rb != 0) rb = r - rb;
                        }
                    }
                    totalAdd++;
                    restarts++;
                    ws[w] = 0; wpos[w] = 0; ring[b0] = rx;
                    wx[w] = rx; wy[w] = ry; wa[w] = ra; wb[w] = rb;
                }
                else
                {
                    ring[b0 + npos] = nx;
                    ws[w] = sn; wpos[w] = npos;
                    wx[w] = nx; wy[w] = ny; wa[w] = na; wb[w] = nb;
                }
            }
            // distinguished point check on the accepted canonical state
            ulong dx = wx[w];
            if ((dx & 255UL) == 0)
            {
                ulong da = wa[w], db = wb[w];
                DPVal oldv;
                if (dp.TryGetValue(dx, out oldv))
                {
                    ulong den = M.SubR(oldv.b, db, r);
                    ulong num = M.SubR(da, oldv.a, r);
                    if (den != 0)
                    {
                        ulong cand = M.Mul(num, M.Inv(den, r), r);
                        if (cand != 0 && cand == planted && M.PtMul(cand, Px, Py, p, out ulong qx, out ulong qy) && qx == Qx && qy == Qy)
                        {
                            solved = true;
                            recovered = cand;
                            break;
                        }
                        else
                        {
                            sr.fail++;
                        }
                    }
                }
                else
                {
                    dp[dx] = new DPVal { a = da, b = db };
                    dpEntries++;
                }
            }
        }
        if (normal >= (ulong)capNormal && !solved) censored = true;
        sr.normal = normal;
        sr.total = totalAdd;
        sr.restarts = restarts;
        sr.dpEntries = dpEntries;
        sr.recovered = solved ? recovered : 0;
        sr.verified = solved ? 1 : 0;
        sr.censored = censored ? 1 : 0;
        return sr;
    }
}

public class CurveOut
{
    public int id { get; set; }
    public ulong c { get; set; }
    public ulong p { get; set; }
    public ulong b { get; set; }
    public ulong r { get; set; }
    public ulong[] P { get; set; }
}

public class AggOut
{
    public int curve { get; set; }
    public int attempted { get; set; }
    public int verified { get; set; }
    public int censored { get; set; }
    public int fails { get; set; }
    public ulong normal_additions { get; set; }
    public ulong total_additions { get; set; }
    public ulong restarts { get; set; }
    public ulong[] events { get; set; }
    public ulong[] eligible { get; set; }
}

public class SampleOut
{
    public int curve { get; set; }
    public int session { get; set; }
    public ulong planted { get; set; }
    public ulong recovered { get; set; }
    public ulong normal_additions { get; set; }
    public int verified { get; set; }
}

public class TopOut
{
    public string task { get; set; }
    public int J { get; set; }
    public int W { get; set; }
    public int DB { get; set; }
    public int sessions_per_curve { get; set; }
    public int threads { get; set; }
    public double elapsed_s { get; set; }
    public int total_attempted { get; set; }
    public int total_verified { get; set; }
    public int total_censored { get; set; }
    public int total_fails { get; set; }
    public ulong total_normal_additions { get; set; }
    public ulong total_additions { get; set; }
    public ulong[] total_events { get; set; }
    public ulong[] total_eligible { get; set; }
    public CurveOut[] curves { get; set; }
    public AggOut[] aggregates { get; set; }
    public SampleOut[] samples { get; set; }
}

public static class Program
{
    public static int Main(string[] args)
    {
        string outp = args[0];
        int perCurve = int.Parse(args[1]);
        int threads = int.Parse(args[2]);
        ulong[] cs = { 515, 599, 1643, 2099, 2783, 7763, 7799, 8555, 12515, 14879 };
        Curve[] curves = new Curve[cs.Length];
        for (int i = 0; i < cs.Length; i++) curves[i] = Engine1861.MakeCurve(i, cs[i]);
        var sw = Stopwatch.StartNew();
        int totalJobs = curves.Length * perCurve;
        var results = new SessionResult[totalJobs];
        int done = 0;
        var po = new ParallelOptions { MaxDegreeOfParallelism = threads };
        Parallel.For(0, totalJobs, po, idx =>
        {
            int ci = idx / perCurve;
            int sess = idx % perCurve;
            results[idx] = Engine1861.RunSession(curves[ci], sess);
            int d = Interlocked.Increment(ref done);
            if (d % 100 == 0 || d == totalJobs)
                Console.Error.WriteLine(string.Format(CultureInfo.InvariantCulture, "progress {0}/{1} elapsed {2:F1}s", d, totalJobs, sw.Elapsed.TotalSeconds));
        });
        sw.Stop();
        TopOut top = new TopOut();
        top.task = "T-1861"; top.J = Engine1861.J; top.W = Engine1861.W; top.DB = Engine1861.DB;
        top.sessions_per_curve = perCurve; top.threads = threads; top.elapsed_s = Math.Round(sw.Elapsed.TotalSeconds, 2);
        top.total_attempted = totalJobs;
        var aggs = new AggOut[curves.Length];
        for (int ci = 0; ci < curves.Length; ci++)
        {
            AggOut a = new AggOut();
            a.curve = ci; a.events = new ulong[13]; a.eligible = new ulong[13];
            aggs[ci] = a;
        }
        var samples = new List<SampleOut>();
        int[] sampleCount = new int[curves.Length];
        top.total_events = new ulong[13]; top.total_eligible = new ulong[13];
        foreach (var r in results)
        {
            top.total_verified += r.verified;
            top.total_censored += r.censored;
            top.total_fails += r.fail;
            top.total_normal_additions += r.normal;
            top.total_additions += r.total;
            AggOut a = aggs[r.curve];
            a.attempted++; a.verified += r.verified; a.censored += r.censored; a.fails += r.fail;
            a.normal_additions += r.normal; a.total_additions += r.total; a.restarts += r.restarts;
            for (int L = 2; L <= 12; L++)
            {
                a.events[L] += r.events[L]; a.eligible[L] += r.eligible[L];
                top.total_events[L] += r.events[L]; top.total_eligible[L] += r.eligible[L];
            }
            if (r.verified == 1 && sampleCount[r.curve] < 12)
            {
                sampleCount[r.curve]++;
                samples.Add(new SampleOut { curve = r.curve, session = r.session, planted = r.planted, recovered = r.recovered, normal_additions = r.normal, verified = r.verified });
            }
        }
        top.curves = new CurveOut[curves.Length];
        for (int i = 0; i < curves.Length; i++)
            top.curves[i] = new CurveOut { id = i, c = curves[i].c, p = curves[i].p, b = curves[i].b, r = curves[i].r, P = new ulong[] { curves[i].px, curves[i].py } };
        top.aggregates = aggs;
        top.samples = samples.ToArray();
        string js = JsonSerializer.Serialize(top, new JsonSerializerOptions { WriteIndented = false, IncludeFields = true });
        File.WriteAllText(outp, js);
        Console.WriteLine(string.Format(CultureInfo.InvariantCulture, "DONE sessions={0} verified={1} censored={2} fails={3} normal={4} total={5} elapsed={6:F2}s", top.total_attempted, top.total_verified, top.total_censored, top.total_fails, top.total_normal_additions, top.total_additions, top.elapsed_s));
        return 0;
    }
}
