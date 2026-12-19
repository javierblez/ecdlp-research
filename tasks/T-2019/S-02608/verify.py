# Stdlib verifier for T-2019. Recomputes I/M, B*, batch model errors,
# measured-cycle crossings and winner tables from the shipped TSV rows.
RAW = '#meta task=T-2019\n#meta title=Fermat vs binary extended-GCD inversion one-limb arithmetic baseline\n#meta cpu=13th Gen Intel(R) Core(TM) i5-13600K (14 cores, 20 logical processors, 3494 MHz nominal)\n#meta os=Windows 11 Pro 10.0.22631 x86-64\n#meta rustc=1.100.0 (0ef1bc386 2026-11-09) LLVM 23.1.5 host x86_64-pc-windows-msvc\n#meta build=rustc --edition 2021 -O -C opt-level=3 -C codegen-units=1 -C target-cpu=native invbench.rs -o invbench.exe\n#meta run=invbench.exe 2 ; SetThreadAffinityMask CPU 2 ok=true ; LFENCE;RDTSC ; 61 repeats every timed quantity\n#meta method=M,S,madd,dbl are serial dependent-chain TSC ticks; both inversions are serial streams x_{n+1}=inv(x_n+seed mod p) started from random ring elements; batch rows directly measure 1I+3(B-1)M+B(2M+1S) plus one field-addition input advance per element\n#meta fields=6 batch_rows=108\n#meta source_run=invbench_pin1.txt\n#FIELDS\nfield,k,p,c,alpha_fermat,mul_med,mul_mean,mul_min,mul_max,mul_sd,sqr_med,sqr_mean,sqr_min,sqr_max,sqr_sd,iferm_med,iferm_mean,iferm_min,iferm_max,iferm_sd,igcd_med,igcd_mean,igcd_min,igcd_max,igcd_sd,madd_med,madd_mean,madd_min,madd_max,madd_sd,dbl_med,dbl_mean,dbl_min,dbl_max,dbl_sd\npm_k32_5,32,4294967291,5,60,19.6859,23.5031,19.6187,172.0357,19.6800,19.9135,20.2157,19.7264,22.1703,0.7519,1180.6680,1250.8338,1179.0040,3442.4270,295.7342,565.9410,625.6697,556.7170,2982.2720,308.7355,120.6162,130.2886,120.4394,371.4528,36.1534,107.4864,110.6650,106.5768,178.7856,9.9198\nmont_general_32,32,2654435789,0,50,9.9841,10.2165,9.9428,12.4941,0.6202,10.0115,10.1973,9.9419,12.1970,0.5430,501.7680,516.6226,501.6250,839.4670,44.8490,560.4330,571.2311,551.3940,640.4650,19.6202,57.0008,58.6520,56.1720,83.8078,5.3451,54.0836,64.3098,53.8066,567.2280,65.6483\npm_k44_17,44,17592186044399,17,84,19.6831,20.8579,19.6215,51.5658,4.6922,19.9158,20.2344,19.6844,22.2878,0.7398,1705.8860,1730.7728,1650.2260,4109.1840,312.9682,798.8850,932.9905,783.8980,5663.1950,675.2091,120.6384,124.4299,120.4948,194.9208,10.4997,107.3726,109.1705,106.6468,120.4128,3.6577\nmont_general_44,44,10872568911929,0,68,9.9842,10.1942,9.9440,12.3981,0.6028,9.9858,10.2137,9.9418,12.1325,0.5813,681.4710,694.7124,681.2320,751.5370,21.1321,788.3250,797.3332,767.3040,979.7610,35.4952,57.0304,62.5763,56.3594,327.0556,34.5447,54.0036,54.9950,53.8098,63.0550,2.4434\npm_k52_524289,52,4503599626846207,524289,100,19.6837,20.0757,19.6164,21.9655,0.7397,19.9347,20.4753,19.7336,26.5389,1.2762,2027.1200,2091.2254,1964.1680,4051.6800,371.1881,948.3920,991.4203,928.7050,2548.0370,206.7550,120.6246,128.4699,120.5210,318.5066,27.4147,107.7322,110.0794,106.8234,141.2026,5.5893\nmont_general_52,52,2783377641436387,0,82,9.9843,11.4800,9.9415,84.0312,9.4776,10.0121,10.2524,9.9452,12.2661,0.6349,821.1960,891.4469,821.0080,3383.5420,334.9444,919.0360,944.1196,908.1220,1087.9200,43.6027,57.0278,83.7491,56.3376,1638.7532,202.4341,54.0378,55.9659,53.8598,101.1920,6.4931\n#BATCH\nfield,inv,B,invcode,aff_med,aff_mean,aff_min,aff_max,aff_sd\npm_k32_5,fermat,1,0,1239.5790,1329.2022,1206.9685,2581.3545,294.1478\npm_k32_5,fermat,2,0,661.5055,1302.5267,636.9050,16182.5280,2358.2436\npm_k32_5,fermat,4,0,355.0100,362.2564,354.6300,391.7800,11.2654\npm_k32_5,fermat,8,0,214.2745,218.5895,214.0230,235.7295,7.6539\npm_k32_5,fermat,16,0,143.2400,146.2959,143.0450,166.6350,6.7467\npm_k32_5,fermat,32,0,109.1003,111.3131,108.3458,132.0842,6.2206\npm_k32_5,fermat,64,0,91.4108,92.9957,90.9929,113.4662,5.1752\npm_k32_5,fermat,128,0,82.4667,84.2723,82.1792,105.7031,5.7233\npm_k32_5,fermat,256,0,77.9955,80.1358,77.6992,102.0558,6.0322\npm_k32_5,gcd,1,1,622.7380,895.5721,580.9330,4541.6600,823.7144\npm_k32_5,gcd,2,1,324.8760,334.8545,321.6195,577.1675,33.5462\npm_k32_5,gcd,4,1,196.3265,200.5847,194.3245,250.1870,9.8071\npm_k32_5,gcd,8,1,135.3535,139.6266,134.3815,216.4320,12.7520\npm_k32_5,gcd,16,1,103.7140,106.3803,102.6695,151.3115,8.2338\npm_k32_5,gcd,32,1,89.0746,91.1779,88.6018,118.4703,6.3697\npm_k32_5,gcd,64,1,81.0927,82.8769,80.6023,104.5948,5.4175\npm_k32_5,gcd,128,1,77.0406,78.3761,76.6250,100.6708,4.7435\npm_k32_5,gcd,256,1,75.0290,78.5178,74.6708,211.2305,17.9454\nmont_general_32,fermat,1,0,511.4575,739.9235,510.7800,8993.7880,1218.3464\nmont_general_32,fermat,2,0,268.6060,275.7517,268.3135,368.9170,15.0579\nmont_general_32,fermat,4,0,152.1375,155.7899,151.9550,175.8995,7.3644\nmont_general_32,fermat,8,0,93.7380,98.7193,93.6260,290.1010,25.5306\nmont_general_32,fermat,16,0,65.0275,66.5672,64.9220,91.9425,5.4572\nmont_general_32,fermat,32,0,50.9834,72.5920,50.8286,607.1885,95.9394\nmont_general_32,fermat,64,0,43.5716,67.3136,43.3311,1441.0207,178.8716\nmont_general_32,fermat,128,0,39.8292,41.4669,39.6333,70.8234,6.0187\nmont_general_32,fermat,256,0,37.9425,38.6186,37.7980,63.8231,3.8097\nmont_general_32,gcd,1,1,593.7405,749.1781,577.6440,8833.5285,1059.3615\nmont_general_32,gcd,2,1,304.3865,314.1017,301.0380,514.9950,28.5305\nmont_general_32,gcd,4,1,168.2155,171.6503,166.1750,193.1535,7.6849\nmont_general_32,gcd,8,1,101.6250,106.2136,100.6780,236.6185,18.1544\nmont_general_32,gcd,16,1,69.1470,72.8030,68.2350,182.9475,15.4482\nmont_general_32,gcd,32,1,53.1235,53.8163,52.5716,73.1986,3.2799\nmont_general_32,gcd,64,1,44.6295,45.5483,44.3014,66.6825,4.1806\nmont_general_32,gcd,128,1,40.3875,41.5128,40.0630,65.0208,4.6046\nmont_general_32,gcd,256,1,38.1964,38.8000,37.8398,62.4375,3.4880\npm_k44_17,fermat,1,0,1716.5090,1786.5624,1713.2115,3018.0605,252.0305\npm_k44_17,fermat,2,0,903.7430,1016.0155,874.4070,3764.8045,472.2570\npm_k44_17,fermat,4,0,486.2110,552.0153,473.8505,2241.0325,250.6752\npm_k44_17,fermat,8,0,273.5095,364.7312,273.1895,2963.1120,408.3030\npm_k44_17,fermat,16,0,173.1155,177.3134,172.8740,208.3790,8.2910\npm_k44_17,fermat,32,0,123.9980,189.6279,123.2465,2878.7752,372.8607\npm_k44_17,fermat,64,0,98.7681,129.0036,97.5121,1654.0025,199.1161\npm_k44_17,fermat,128,0,86.2458,88.6007,85.7182,145.9990,8.9331\npm_k44_17,fermat,256,0,79.8984,81.6736,79.4275,104.4570,5.7685\npm_k44_17,gcd,1,1,835.9745,914.3553,798.4310,2583.8460,320.6206\npm_k44_17,gcd,2,1,431.6730,451.1154,425.9075,849.9725,61.2045\npm_k44_17,gcd,4,1,251.1690,311.1332,248.6835,1637.1910,252.9373\npm_k44_17,gcd,8,1,162.5835,733.2191,160.6605,19310.2875,2983.9429\npm_k44_17,gcd,16,1,116.9320,124.8528,115.5800,319.2050,28.7933\npm_k44_17,gcd,32,1,95.9335,98.7117,94.9007,124.9627,7.3706\npm_k44_17,gcd,64,1,84.3775,86.0167,83.8639,108.9965,5.5218\npm_k44_17,gcd,128,1,78.6844,81.7421,78.2474,177.3406,13.4151\npm_k44_17,gcd,256,1,75.7545,77.9679,75.1674,119.7840,7.5379\nmont_general_44,fermat,1,0,701.7070,722.4427,689.1630,1246.6860,89.4389\nmont_general_44,fermat,2,0,358.4250,387.2207,358.0210,957.4740,101.5632\nmont_general_44,fermat,4,0,197.2535,232.6427,196.9625,1445.6975,180.3756\nmont_general_44,fermat,8,0,116.2910,122.3334,116.1140,213.8695,16.4334\nmont_general_44,fermat,16,0,76.2850,77.6753,76.1820,98.1445,4.5835\nmont_general_44,fermat,32,0,56.5358,57.6623,56.4582,78.5323,4.3238\nmont_general_44,fermat,64,0,46.3684,47.4042,46.1759,70.0197,4.3670\nmont_general_44,fermat,128,0,41.2375,68.0457,41.0224,1621.4714,202.2545\nmont_general_44,fermat,256,0,38.6730,39.9797,38.5195,79.0787,6.2665\nmont_general_44,gcd,1,1,821.3385,844.4826,793.5250,1967.7230,152.8732\nmont_general_44,gcd,2,1,417.6910,492.4059,410.2940,1521.2560,210.3948\nmont_general_44,gcd,4,1,223.3040,245.5863,219.9715,1192.2305,124.4661\nmont_general_44,gcd,8,1,128.9695,131.7472,127.0525,156.4645,7.0335\nmont_general_44,gcd,16,1,82.8495,93.4870,81.8060,623.4885,69.2505\nmont_general_44,gcd,32,1,59.9073,93.4472,59.1905,1409.0045,187.7997\nmont_general_44,gcd,64,1,47.9289,48.8914,47.5630,71.9919,4.4819\nmont_general_44,gcd,128,1,42.0370,43.2316,41.6240,65.2198,4.7434\nmont_general_44,gcd,256,1,39.0162,39.6225,38.7628,63.8142,3.5644\npm_k52_524289,fermat,1,0,2061.0185,2322.7157,2032.5255,5089.5340,648.6410\npm_k52_524289,fermat,2,0,1069.5890,1186.3417,1036.7500,2978.4995,404.9797\npm_k52_524289,fermat,4,0,561.6680,598.0306,554.0230,2360.6645,230.0137\npm_k52_524289,fermat,8,0,313.4900,408.5902,312.8810,5418.2625,652.7884\npm_k52_524289,fermat,16,0,193.0260,197.1549,192.6400,215.2845,7.8232\npm_k52_524289,fermat,32,0,132.7122,140.7172,132.4688,428.5726,38.2854\npm_k52_524289,fermat,64,0,102.4708,105.3062,102.3740,139.5131,7.5970\npm_k52_524289,fermat,128,0,88.3510,89.9936,87.9729,111.2833,5.3823\npm_k52_524289,fermat,256,0,80.7673,83.0305,80.3465,106.9408,6.6232\npm_k52_524289,gcd,1,1,982.9145,1085.7301,939.5425,3650.9060,418.9824\npm_k52_524289,gcd,2,1,538.1420,936.8476,500.8825,15387.7330,1937.4325\npm_k52_524289,gcd,4,1,289.2570,475.5161,285.0810,9700.2390,1207.0496\npm_k52_524289,gcd,8,1,179.9925,196.1630,178.5370,780.5730,77.5314\npm_k52_524289,gcd,16,1,126.7085,131.1101,125.3750,291.5235,21.5803\npm_k52_524289,gcd,32,1,100.6724,102.7708,99.7974,123.4597,5.9358\npm_k52_524289,gcd,64,1,86.7661,88.4388,86.1426,111.3528,5.5464\npm_k52_524289,gcd,128,1,79.9703,98.5172,79.4526,1038.3651,122.5648\npm_k52_524289,gcd,256,1,76.4481,77.7730,75.8393,102.5804,5.2673\nmont_general_52,fermat,1,0,850.5155,885.7976,829.6765,1523.2435,138.5578\nmont_general_52,fermat,2,0,427.8080,476.7073,427.7060,1489.4285,148.6530\nmont_general_52,fermat,4,0,231.6970,236.4064,231.4895,268.4265,8.9424\nmont_general_52,fermat,8,0,133.5385,154.0886,133.2555,1003.2465,113.4936\nmont_general_52,fermat,16,0,84.8615,86.8730,84.7595,106.0990,5.4390\nmont_general_52,fermat,32,0,60.9032,62.4067,60.7218,83.2167,5.0492\nmont_general_52,fermat,64,0,48.5312,49.0503,48.3604,69.0655,3.0099\nmont_general_52,fermat,128,0,42.3130,43.2242,42.1667,64.9443,4.2059\nmont_general_52,fermat,256,0,39.2210,39.8153,38.9710,62.9135,3.4578\nmont_general_52,gcd,1,1,975.9215,991.1526,943.8460,1910.0970,122.3780\nmont_general_52,gcd,2,1,488.6455,506.0168,480.3730,925.6935,57.2242\nmont_general_52,gcd,4,1,260.2780,282.0809,257.5775,1295.9895,132.3715\nmont_general_52,gcd,8,1,147.4055,153.3764,145.7295,300.1725,22.0255\nmont_general_52,gcd,16,1,91.8370,118.3220,90.6500,1491.8590,179.1429\nmont_general_52,gcd,32,1,64.3135,65.5768,63.8947,88.1285,4.7149\nmont_general_52,gcd,64,1,50.3170,51.3299,49.7288,73.0050,4.3288\nmont_general_52,gcd,128,1,43.1969,44.3104,42.7828,66.8708,4.5606\nmont_general_52,gcd,256,1,39.6613,40.2717,39.3499,65.1004,3.6429\n'

import json
import math


def isprime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def parse(raw):
    meta = {}
    body = []
    for line in raw.splitlines():
        if line.startswith("#meta "):
            k, v = line[6:].split("=", 1)
            meta[k] = v
        elif line.startswith("#") or line.strip():
            body.append(line)
    fi = body.index("#FIELDS")
    bi = body.index("#BATCH")
    fh = body[fi + 1].split(",")
    fields = [dict(zip(fh, l.split(","))) for l in body[fi + 2:bi]]
    bh = body[bi + 1].split(",")
    batch = [dict(zip(bh, l.split(","))) for l in body[bi + 2:]]
    return meta, fields, batch


def stat(row, prefix):
    med, mean, mn, mx, sd = [float(row[prefix + "_" + k]) for k in ("med", "mean", "min", "max", "sd")]
    assert math.isfinite(med) and mn > 0.0 and mn <= med <= mx and mn <= mean <= mx and sd >= 0.0
    return med, mean, mn, mx, sd


def analyze(raw):
    meta, fields, batch = parse(raw)
    assert meta.get("task") == "T-2019"
    assert len(fields) == 6
    bs_all = [1, 2, 4, 8, 16, 32, 64, 128, 256]
    assert len(batch) == 6 * 2 * len(bs_all)
    assert sorted(int(r["k"]) for r in fields) == [32, 32, 44, 44, 52, 52]
    names = [r["field"] for r in fields]
    assert len(set(names)) == 6

    batch_map = {}
    for row in batch:
        name = row["field"]
        inv = row["inv"]
        code = int(row["invcode"])
        B = int(row["B"])
        stat(row, "aff")
        assert (inv == "fermat" and code == 0) or (inv == "gcd" and code == 1)
        assert name in names and B in bs_all
        slot = batch_map.setdefault(name, {}).setdefault(inv, {})
        assert B not in slot
        slot[B] = float(row["aff_med"])
    for name in names:
        assert set(batch_map[name]) == {"fermat", "gcd"}
        for inv in ("fermat", "gcd"):
            assert sorted(batch_map[name][inv]) == bs_all

    out = []
    winner_rows = []
    for r in fields:
        name = r["field"]
        k = int(r["k"])
        p = int(r["p"])
        c = int(r["c"])
        assert p.bit_length() == k and isprime(p)
        if name.startswith("pm_"):
            assert c > 0 and p == (1 << k) - c and bin(c).count("1") == 2
            a = (c - 1).bit_length() - 1
            assert (1 << a) + 1 == c and a >= 1 and c * c < (1 << k)
            assert name == "pm_k%d_%d" % (k, c)
        else:
            assert name == "mont_general_%d" % k and c == 0
            assert bin(p - 2).count("1") >= k // 3
        alpha = (p - 2).bit_length() - 1 + bin(p - 2).count("1") - 1
        assert alpha == int(r["alpha_fermat"])
        M = stat(r, "mul")[0]
        S = stat(r, "sqr")[0]
        If = stat(r, "iferm")[0]
        Ig = stat(r, "igcd")[0]
        madd = stat(r, "madd")[0]
        dbl = stat(r, "dbl")[0]
        assert S > 0 and M > 0 and If > 0 and Ig > 0 and madd > 0 and dbl > 0

        imf = If / M
        img = Ig / M
        imf_err = 100.0 * (alpha - imf) / imf
        assert abs(imf_err) < 6.0 and 45.0 < imf < 110.0
        sm = S / M
        blf = (imf - 3.0) / (2.0 + 3.0 * sm)
        blg = (img - 3.0) / (2.0 + 3.0 * sm)
        bwf = (imf - 3.0) / 5.0
        bwg = (img - 3.0) / 5.0
        assert blf > 0 and blg > 0 and bwf > 0 and bwg > 0
        rat_l = blg / blf
        red_l = 100.0 * (1.0 - rat_l)
        rat_w = bwg / bwf
        red_w = 100.0 * (1.0 - rat_w)
        assert abs(rat_l - rat_w) < 0.03
        assert abs(red_l - red_w) < 3.0

        rec = {
            "field": name, "k": k, "p": p, "c": c, "alpha": alpha,
            "M": round(M, 4), "S": round(S, 4), "S_over_M": round(sm, 5),
            "I_fermat": round(If, 2), "I_gcd": round(Ig, 2),
            "I_over_M_fermat": round(imf, 2), "I_over_M_gcd": round(img, 2),
            "I_over_M_fermat_err_pct": round(imf_err, 2),
            "Bstar_lat_fermat": round(blf, 3), "Bstar_lat_gcd": round(blg, 3),
            "Bstar_ratio_gcd_over_fermat": round(rat_l, 4),
            "Bstar_red_pct": round(red_l, 2),
            "Bstar_work_fermat": round(bwf, 3), "Bstar_work_gcd": round(bwg, 3),
            "Bstar_work_ratio": round(rat_w, 4), "Bstar_work_red_pct": round(red_w, 2),
            "Bstar_work_alpha": round((alpha - 3.0) / 5.0, 3),
            "proj_overpred_pct": round(100.0 * ((7.0 * M + 4.0 * S) - madd) / madd, 1),
            "dbl_overpred_pct": round(100.0 * ((2.0 * M + 8.0 * S) - dbl) / dbl, 1),
        }

        all_ratios = []
        for inv, I in (("fermat", If), ("gcd", Ig)):
            ratios = []
            for B in bs_all:
                pred = (5.0 - 3.0 / B) * M + S + I / B
                ratio = batch_map[name][inv][B] / pred
                assert 0.55 < ratio < 1.08
                ratios.append(ratio)
            all_ratios.extend(ratios)
            full = I + 2.0 * M + S
            b1 = batch_map[name][inv][1]
            b1err = 100.0 * (full - b1) / b1
            shm = I / full
            shme = I / b1
            sherr = 100.0 * (shm - shme) / shme
            assert abs(b1err) < 8.0 and abs(sherr) < 8.0
            vals = [(B, batch_map[name][inv][B]) for B in bs_all]
            cyc = None
            for (lo, mlo), (hi, mhi) in zip(vals, vals[1:]):
                if mlo >= madd >= mhi:
                    t = (mlo - madd) / (mlo - mhi)
                    cyc = 2.0 ** (math.log2(lo) + t * (math.log2(hi) - math.log2(lo)))
                    break
            assert cyc is not None and 1.5 < cyc < 100.0
            bstar = blf if inv == "fermat" else blg
            cr = cyc / bstar
            assert 1.2 < cr < 3.0
            rec["aff_B1_" + inv] = round(b1, 2)
            rec["full_model_B1_" + inv] = round(full, 2)
            rec["B1_full_model_err_pct_" + inv] = round(b1err, 2)
            rec["inv_share_err_pct_" + inv] = round(sherr, 2)
            rec["cycles_cross_" + inv] = round(cyc, 2)
            rec["cycles_over_Bstar_" + inv] = round(cr, 2)
        rec["batch_model_ratio_min"] = round(min(all_ratios), 3)
        rec["batch_model_ratio_max"] = round(max(all_ratios), 3)

        def work_winner(im, B):
            return "affine" if 6.0 + (im - 3.0) / B < 11.0 else "projective"

        def cyc_winner(inv, B):
            return "affine" if batch_map[name][inv][B] < madd else "projective"

        w16f = work_winner(imf, 16)
        w16g = work_winner(img, 16)
        if w16f == "projective" and w16g == "affine":
            flip = "projective_to_affine"
        elif w16f == "affine" and w16g == "projective":
            flip = "affine_to_projective"
        else:
            flip = "none"
        rec["bitwork_B16_units_fermat"] = round(6.0 + (imf - 3.0) / 16.0, 3)
        rec["bitwork_B16_units_gcd"] = round(6.0 + (img - 3.0) / 16.0, 3)
        rec["bitwork_B16_winner_fermat"] = w16f
        rec["bitwork_B16_winner_gcd"] = w16g
        rec["bitwork_B16_flip"] = flip
        rec["cycles_B16_winner_fermat"] = cyc_winner("fermat", 16)
        rec["cycles_B16_winner_gcd"] = cyc_winner("gcd", 16)
        rec["im_gcd_below_35"] = bool(img < 35.0)
        rec["bstar_red_ge_30"] = bool(red_l >= 30.0 and red_w >= 30.0)
        rec["bstar_red_lt_15"] = bool(red_l < 15.0 or red_w < 15.0)
        for B in (1, 2, 4, 8, 16, 32, 64, 256):
            winner_rows.append({
                "field": name, "B": B,
                "bitwork_fermat": work_winner(imf, B),
                "bitwork_gcd": work_winner(img, B),
                "cycles_fermat": cyc_winner("fermat", B),
                "cycles_gcd": cyc_winner("gcd", B),
            })
        out.append(rec)

    n_below = sum(1 for r in out if r["im_gcd_below_35"])
    n_red30 = sum(1 for r in out if r["bstar_red_ge_30"])
    n_red_lt15 = sum(1 for r in out if r["bstar_red_lt_15"])
    n_flip = sum(1 for r in out if r["bitwork_B16_flip"] != "none")
    supports = (n_below == 6 and n_red30 == 6 and n_flip >= 1)
    refutes = (n_red_lt15 >= 1 or n_flip == 0 or n_below < 6)
    verdict = "supports" if supports else ("refutes" if refutes else "inconclusive")
    summary = {
        "ok": True, "task": "T-2019", "fields": 6, "sizes": [32, 44, 52],
        "verdict": verdict, "im_below_35": n_below,
        "bstar_red_ge_30": n_red30, "bstar_red_lt_15": n_red_lt15,
        "b16_flips": n_flip,
    }
    return out, winner_rows, summary


if __name__ == "__main__":
    out, winner_rows, summary = analyze(RAW)
    for rec in out:
        print("ROW " + json.dumps(rec, separators=(",", ":")))
    for w in winner_rows:
        print("WIN %s B=%d bitwork=%s/%s cycles=%s/%s" % (
            w["field"], w["B"], w["bitwork_fermat"], w["bitwork_gcd"],
            w["cycles_fermat"], w["cycles_gcd"]))
    print(json.dumps(summary, separators=(",", ":")))
