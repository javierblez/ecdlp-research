// Fast C# implementation of the T-1968 folded-walk specification.
// It mirrors foldwalk.py bit for bit and is used only to generate the grid
// locally; the shipped Python verifier re-simulates sample rows exactly.
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Threading.Tasks;

public struct Row
{
    public byte died;
    public uint death_step;
    public uint period;
    public uint escapes;
    public uint steps;
    public uint cap;
}

public class Curve
{
    public string id;
    public string kind;
    public int A;
    public int bits;
    public int idx;
    public ulong p, a, b, r, zeta, zeta2;
    public int B;
    public int kindIdx;
}

public class Tables
{
    public ulong[] jx, jy, ex, ey;
    public ulong x0, y0;
}

public static class Engine
{
    public const ulong G64 = 0x9E3779B97F4A7C15UL;
    public const ulong C_J = 0x4A554D505441424CUL;
    public const ulong C_E = 0x4553434150453136UL;
    public const ulong C_S = 0x5354415254303031UL;
    public const int E_ESC = 16;
    public const int ESCAPE_MASK = 15;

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
    public static ulong ModMul(ulong x, ulong y, ulong p)
    {
        return (ulong)(((UInt128)x * y) % p);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    public static ulong ModDiff(ulong x, ulong y, ulong p)
    {
        return x >= y ? x - y : x + p - y;
    }

    public static ulong ModPow(ulong b, ulong e, ulong p)
    {
        ulong r = 1;
        b %= p;
        while (e > 0)
        {
            if ((e & 1) != 0) r = ModMul(r, b, p);
            b = ModMul(b, b, p);
            e >>= 1;
        }
        return r;
    }

    public static ulong ModInv(ulong a, ulong p)
    {
        // p < 251, all intermediates fit signed 64-bit (coefficients bounded by p)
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

    public static ulong Next64(ref ulong state)
    {
        unchecked { state += G64; }
        return SmMix(state);
    }

    public static ulong SqrtMod(ulong rhs, ulong p)
    {
        ulong y = ModPow(rhs, (p + 1) >> 2, p);
        return ModMul(y, y, p) == rhs % p ? y : 0;
    }

    public static void DrawPoint(ref ulong state, Curve c, out ulong x, out ulong y)
    {
        while (true)
        {
            ulong z = Next64(ref state);
            x = z % c.p;
            ulong rhs = (ModMul(ModMul(x, x, c.p), x, c.p) + ModMul(c.a, x, c.p)) % c.p;
            rhs = (rhs + c.b) % c.p;
            ulong yy = SqrtMod(rhs, c.p);
            if (yy != 0) { y = yy; return; }
        }
    }

    public static ulong DeriveSeed(int A, int bits, int J, int trialIdx)
    {
        string s = string.Format(CultureInfo.InvariantCulture, "T1968-trial|A{0}|{1}|{2}|{3}", A, bits, J, trialIdx);
        byte[] h = SHA256.HashData(Encoding.ASCII.GetBytes(s));
        ulong v = 0;
        for (int i = 0; i < 8; i++) v = (v << 8) | h[i];
        return v;
    }

    public static Tables BuildTables(Curve c, int J, int trialIdx)
    {
        Tables tb = new Tables();
        ulong p = c.p;
        tb.jx = new ulong[J]; tb.jy = new ulong[J];
        tb.ex = new ulong[E_ESC]; tb.ey = new ulong[E_ESC];
        ulong seed = DeriveSeed(c.A, c.bits, J, trialIdx);
        ulong st = SmMix(seed ^ C_J);
        for (int i = 0; i < J; i++) { DrawPoint(ref st, c, out tb.jx[i], out tb.jy[i]); }
        st = SmMix(seed ^ C_E);
        for (int i = 0; i < E_ESC; i++) { DrawPoint(ref st, c, out tb.ex[i], out tb.ey[i]); }
        st = SmMix(seed ^ C_S);
        DrawPoint(ref st, c, out ulong x0, out ulong y0);
        if ((y0 & 1UL) != 0) y0 = p - y0;
        if (c.A == 6)
        {
            ulong x2 = ModMul(c.zeta, x0, p), x3 = ModMul(c.zeta2, x0, p);
            if (x2 < x0) x0 = x2;
            if (x3 < x0) x0 = x3;
        }
        tb.x0 = x0; tb.y0 = y0;
        return tb;
    }

    public static Row RunTrial(Curve c, int J, Tables tb, int W, bool escape, Dictionary<UInt128, uint> visited, int cap)
    {
        int A = c.A;
        ulong p = c.p, a = c.a, zeta = c.zeta, zeta2 = c.zeta2;
        int B = c.B;
        ulong mask = (ulong)(J - 1);
        int Emask = ESCAPE_MASK;
        ulong[] jx = tb.jx, jy = tb.jy, ex = tb.ex, ey = tb.ey;
        visited.Clear();
        ulong x = tb.x0, y = tb.y0;
        UInt128 key = ((UInt128)x << B) | y;
        visited[key] = 0;
        uint t = 0;
        uint escapes = 0;
        bool died = false;
        uint death_step = 0, period = 0;
        ulong M64 = ulong.MaxValue;
        if (A == 2)
        {
            while (t < (uint)cap)
            {
                ulong z;
                unchecked { z = (x + G64) & M64; }
                z = unchecked((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9UL);
                z = unchecked((z ^ (z >> 27)) * 0x94D049BB133111EBUL);
                ulong i = (z ^ (z >> 31)) & mask;
                ulong xj = jx[i], yj = jy[i];
                ulong xn, yn;
                if (x == xj)
                {
                    if (y == yj)
                    {
                        ulong num = (ModMul(3, ModMul(x, x, p), p) + a) % p;
                        ulong den = (2 * y) % p;
                        ulong lam = ModMul(num, ModInv(den, p), p);
                        xn = (ulong)(((UInt128)ModMul(lam, lam, p) + 2UL * p - x - xj) % p);
                        yn = (ulong)(((UInt128)ModMul(lam, ModDiff(x, xn, p), p) + p - y) % p);
                        if ((yn & 1UL) != 0) yn = p - yn;
                        key = ((UInt128)xn << B) | yn;
                        uint prevD = 0; bool foundD = visited.TryGetValue(key, out prevD);
                        t++;
                        if (!foundD) { visited[key] = t; x = xn; y = yn; continue; }
                        uint LD = t - prevD;
                        if (!escape || LD > (uint)W) { died = true; death_step = t; period = LD; break; }
                        continue;
                    }
                    else
                    {
                        ulong e0 = (i + 1) & (ulong)Emask;
                        ulong xe0 = ex[e0], ye0 = ey[e0];
                        if ((ye0 & 1UL) != 0) ye0 = p - ye0;
                        xn = xe0; yn = ye0;
                        key = ((UInt128)xn << B) | yn;
                        uint prevO = 0; bool foundO = visited.TryGetValue(key, out prevO);
                        t++;
                        if (!foundO) { visited[key] = t; x = xn; y = yn; continue; }
                        uint LO = t - prevO;
                        if (!escape || LO > (uint)W) { died = true; death_step = t; period = LO; break; }
                        continue;
                    }
                }
                else
                {
                    ulong lam = ModMul(ModDiff(yj, y, p), ModInv(ModDiff(xj, x, p), p), p);
                    xn = (ulong)(((UInt128)ModMul(lam, lam, p) + 2UL * p - x - xj) % p);
                    yn = (ulong)(((UInt128)ModMul(lam, ModDiff(x, xn, p), p) + p - y) % p);
                }
                if ((yn & 1UL) != 0) yn = p - yn;
                key = ((UInt128)xn << B) | yn;
                uint prev;
                bool found = visited.TryGetValue(key, out prev);
                t++;
                if (!found) { visited[key] = t; x = xn; y = yn; continue; }
                uint L = t - prev;
                if (!escape || L > (uint)W) { died = true; death_step = t; period = L; break; }
                ulong e = (i + 1) & (ulong)Emask;
                int guard = 0;
                UInt128 keyz = 0;
                ulong xz = 0, yz = 0;
                while (true)
                {
                    ulong xe = ex[e], ye = ey[e];
                    ulong lam2;
                    if (xn == xe)
                    {
                        if (yn == ye)
                        {
                            ulong num = (ModMul(3, ModMul(xn, xn, p), p) + a) % p;
                            lam2 = ModMul(num, ModInv((2 * yn) % p, p), p);
                        }
                        else
                        {
                            guard++; e = (e + 1) & (ulong)Emask;
                            if (guard > 4) break;
                            continue;
                        }
                    }
                    else
                    {
                        lam2 = ModMul(ModDiff(ye, yn, p), ModInv(ModDiff(xe, xn, p), p), p);
                    }
                    xz = (ulong)(((UInt128)ModMul(lam2, lam2, p) + 2UL * p - xn - xe) % p);
                    yz = (ulong)(((UInt128)ModMul(lam2, ModDiff(xn, xz, p), p) + p - yn) % p);
                    if ((yz & 1UL) != 0) yz = p - yz;
                    keyz = ((UInt128)xz << B) | yz;
                    if (visited.ContainsKey(keyz) && guard < 4)
                    {
                        guard++; e = (e + 1) & (ulong)Emask; continue;
                    }
                    break;
                }
                escapes++;
                visited[keyz] = t;
                x = xz; y = yz;
            }
        }
        else
        {
            while (t < (uint)cap)
            {
                ulong z;
                unchecked { z = (x + G64) & M64; }
                z = unchecked((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9UL);
                z = unchecked((z ^ (z >> 27)) * 0x94D049BB133111EBUL);
                ulong i = (z ^ (z >> 31)) & mask;
                ulong xj = jx[i], yj = jy[i];
                ulong xn, yn;
                if (x == xj)
                {
                    if (y == yj)
                    {
                        ulong num = (ModMul(3, ModMul(x, x, p), p) + a) % p;
                        ulong lam = ModMul(num, ModInv((2 * y) % p, p), p);
                        xn = (ulong)(((UInt128)ModMul(lam, lam, p) + 2UL * p - x - xj) % p);
                        yn = (ulong)(((UInt128)ModMul(lam, ModDiff(x, xn, p), p) + p - y) % p);
                    }
                    else
                    {
                        ulong e0 = (i + 1) & (ulong)Emask;
                        ulong xe0 = ex[e0], ye0 = ey[e0];
                        if ((ye0 & 1UL) != 0) ye0 = p - ye0;
                        xn = xe0; yn = ye0;
                        key = ((UInt128)xn << B) | yn;
                        uint prevO = 0; bool foundO = visited.TryGetValue(key, out prevO);
                        t++;
                        if (!foundO) { visited[key] = t; x = xn; y = yn; continue; }
                        uint LO = t - prevO;
                        if (!escape || LO > (uint)W) { died = true; death_step = t; period = LO; break; }
                        continue;
                    }
                }
                else
                {
                    ulong lam = ModMul(ModDiff(yj, y, p), ModInv(ModDiff(xj, x, p), p), p);
                    xn = (ulong)(((UInt128)ModMul(lam, lam, p) + 2UL * p - x - xj) % p);
                    yn = (ulong)(((UInt128)ModMul(lam, ModDiff(x, xn, p), p) + p - y) % p);
                }
                if ((yn & 1UL) != 0) yn = p - yn;
                {
                    ulong x2 = ModMul(zeta, xn, p), x3 = ModMul(zeta2, xn, p);
                    if (x2 < xn) xn = x2;
                    if (x3 < xn) xn = x3;
                }
                key = ((UInt128)xn << B) | yn;
                uint prev;
                bool found = visited.TryGetValue(key, out prev);
                t++;
                if (!found) { visited[key] = t; x = xn; y = yn; continue; }
                uint L = t - prev;
                if (!escape || L > (uint)W) { died = true; death_step = t; period = L; break; }
                ulong e = (i + 1) & (ulong)Emask;
                int guard = 0;
                UInt128 keyz = 0;
                ulong xz = 0, yz = 0;
                while (true)
                {
                    ulong xe = ex[e], ye = ey[e];
                    ulong lam2;
                    if (xn == xe)
                    {
                        if (yn == ye)
                        {
                            ulong num = (ModMul(3, ModMul(xn, xn, p), p) + a) % p;
                            lam2 = ModMul(num, ModInv((2 * yn) % p, p), p);
                        }
                        else
                        {
                            guard++; e = (e + 1) & (ulong)Emask;
                            if (guard > 4) break;
                            continue;
                        }
                    }
                    else
                    {
                        lam2 = ModMul(ModDiff(ye, yn, p), ModInv(ModDiff(xe, xn, p), p), p);
                    }
                    xz = (ulong)(((UInt128)ModMul(lam2, lam2, p) + 2UL * p - xn - xe) % p);
                    yz = (ulong)(((UInt128)ModMul(lam2, ModDiff(xn, xz, p), p) + p - yn) % p);
                    if ((yz & 1UL) != 0) yz = p - yz;
                    ulong xz2 = ModMul(zeta, xz, p), xz3 = ModMul(zeta2, xz, p);
                    if (xz2 < xz) xz = xz2;
                    if (xz3 < xz) xz = xz3;
                    keyz = ((UInt128)xz << B) | yz;
                    if (visited.ContainsKey(keyz) && guard < 4)
                    {
                        guard++; e = (e + 1) & (ulong)Emask; continue;
                    }
                    break;
                }
                escapes++;
                visited[keyz] = t;
                x = xz; y = yz;
            }
        }
        Row row = new Row();
        row.died = (byte)(died ? 1 : 0);
        row.death_step = died ? death_step : 0;
        row.period = died ? period : 0;
        row.escapes = escapes;
        row.steps = died ? death_step : (uint)cap;
        row.cap = (uint)cap;
        return row;
    }
}

public static class Program
{
    public static int Main(string[] args)
    {
        string curvesPath = args[0];
        string outPath = args[1];
        int threads = args.Length > 2 ? int.Parse(args[2]) : 16;
        var curves = new List<Curve>();
        using (var doc = JsonDocument.Parse(File.ReadAllText(curvesPath)))
        {
            foreach (var el in doc.RootElement.EnumerateArray())
            {
                Curve c = new Curve();
                c.id = el.GetProperty("id").GetString();
                c.kind = el.GetProperty("kind").GetString();
                c.A = el.GetProperty("A").GetInt32();
                c.bits = el.GetProperty("bits").GetInt32();
                c.idx = el.GetProperty("idx").GetInt32();
                c.p = el.GetProperty("p").GetUInt64();
                c.a = el.GetProperty("a").GetUInt64();
                c.b = el.GetProperty("b").GetUInt64();
                c.r = el.GetProperty("r").GetUInt64();
                var ze = el.GetProperty("zeta");
                c.zeta = ze.ValueKind == JsonValueKind.Null ? 0UL : ze.GetUInt64();
                c.zeta2 = c.zeta == 0 ? 0UL : Engine.ModMul(c.zeta, c.zeta, c.p);
                c.B = 0; ulong pp = c.p; while (pp > 0) { c.B++; pp >>= 1; }
                curves.Add(c);
            }
        }
        int J = 256, W = 8;
        int[] muls = new int[] { 50, 100, 200, 400 };
        int repsPerCurve = 60;
        int groupsCount = curves.Count * repsPerCurve;
        // per group: 4 caps x 2 (baseline, escaped) = 8 rows
        Row[][] res = new Row[groupsCount][];
        var sw = Stopwatch.StartNew();
        int done = 0;
        object lk = new object();
        var po = new ParallelOptions { MaxDegreeOfParallelism = threads };
        Parallel.For(0, groupsCount, po, g =>
        {
            int ci = g / repsPerCurve;
            int rep = g % repsPerCurve;
            Curve c = curves[ci];
            int trialIdx = rep * 100 + c.idx;
            Tables tb = Engine.BuildTables(c, J, trialIdx);
            var visited = new Dictionary<UInt128, uint>(1024);
            Row[] rows = new Row[8];
            for (int mi = 0; mi < 4; mi++)
            {
                int cap = muls[mi] * c.A * J;
                rows[mi * 2] = Engine.RunTrial(c, J, tb, 0, false, visited, cap);
                rows[mi * 2 + 1] = Engine.RunTrial(c, J, tb, W, true, visited, cap);
            }
            res[g] = rows;
            int d = System.Threading.Interlocked.Increment(ref done);
            if (d % 80 == 0 || d == groupsCount)
                lock (lk) Console.Error.WriteLine(string.Format(CultureInfo.InvariantCulture, "progress {0}/{1} elapsed {2:F1}s", d, groupsCount, sw.Elapsed.TotalSeconds));
        });
        sw.Stop();
        using (var w = new StreamWriter(outPath, false, new UTF8Encoding(false)))
        {
            w.WriteLine("bits\tcurve_idx\tcurve_id\trep\ttrial_idx\tm\tcap\tescaped\tdied\tdeath_step\tperiod\tescapes\tsteps");
            for (int g = 0; g < groupsCount; g++)
            {
                int ci = g / repsPerCurve;
                int rep = g % repsPerCurve;
                Curve c = curves[ci];
                int trialIdx = rep * 100 + c.idx;
                Row[] rows = res[g];
                for (int mi = 0; mi < 4; mi++)
                {
                    int m = muls[mi];
                    int cap = m * c.A * J;
                    for (int ei = 0; ei < 2; ei++)
                    {
                        bool esc = ei == 1;
                        Row r = rows[mi * 2 + ei];
                        w.Write(c.bits); w.Write('\t'); w.Write(c.idx); w.Write('\t'); w.Write(c.id); w.Write('\t');
                        w.Write(rep); w.Write('\t'); w.Write(trialIdx); w.Write('\t'); w.Write(m); w.Write('\t');
                        w.Write(cap); w.Write('\t'); w.Write(esc ? 1 : 0); w.Write('\t'); w.Write(r.died); w.Write('\t');
                        w.Write(r.death_step); w.Write('\t'); w.Write(r.period); w.Write('\t'); w.Write(r.escapes); w.Write('\t');
                        w.Write(r.steps); w.Write('\n');
                    }
                }
            }
        }
        Console.WriteLine(string.Format(CultureInfo.InvariantCulture, "DONE groups={0} rows={1} elapsed={2:F2}s", groupsCount, groupsCount * 8, sw.Elapsed.TotalSeconds));
        return 0;
    }
}

