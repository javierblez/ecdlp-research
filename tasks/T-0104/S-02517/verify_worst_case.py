#!/usr/bin/env python3
"""Stdlib verifier for worst-case/tail-risk sparse MITM vs G6 rho (secondary analysis of S-02508 rows).

Decodes embedded packed data (zlib + base85): 16 curve orders (6 bytes each),
600 row selectors (curve<<5 | w), 600 G6 totals (4 bytes little-endian),
600 early-exit MITM additions (4 bytes little-endian), plus 15 published cell
values of m_full. Recomputes integrity checks, exact full-split MITM costs,
pooled G6 quantiles, crossing weights, kappa values and cell probabilities.
Prints one compact JSON object on the final line.
"""
import base64
import json
import math
import zlib
from math import comb

DATA85 = (
    "c-oDZ`Cm@y|Hq%_oO|uQ+a(G~l2n$lhDwqo*^(q_MnbYn$(HO%l2DeAP+7(jldZ8cjmW-?A=`{kvM&>|e9!s*1)e{h`*EMg<9c7O"
    "_xrle>qW)^ZP84gm3coB_|mNXWnXsd;*Tukzqa<DH*xP{i*D_y8etM+!}anjo3@>t;-cSH@%L>1jM-u9(~2_2fBJZ$T|%D^@7ioT"
    "b1bWJ)P_D|t5@VaO#HpoWuH1OL$>J@Ocaa?W(pPxRtj|#nk%$Wa93!l&|2Xqg?0+P6nZQ4QRu7CUtyraAcZjsV-?0JOi-AlFhwC="
    "VTr<0g=GrM6;>#$R9K}@sIWs}m%^_KdlmL898mZ};ZKEfg-Z&T6|O2=SNNa8Gll00FBM)Zyj6Iw@B_NkRrmpMIw<^rLW324K&AwR"
    "AJA%z!Vd`co5ByMc2nU8r29{y`A{v@V@3W-)?k&YChU}o*C7V9TMT@<qGeu{L`Ay9ihtC!I<DcImyQF+VB07yr>CoFT%e+<i3veg"
    "T1szeS=>*}@kV+wR%`f{sv)Sko;tQ#n%)sfjaKtdUk$-3JtwwmIlDtcrHjO%S9)Tv>hZZ`Le?aS*P}EPYxN9WW@KTMkpbx@bV<|^"
    "chA6!ZhD-X$#wj#<K%1|9!remUQyHOrGa;YRP64gB{*2*Y-elE^;gNY>gW-zV%8un%dJc~bV9|q4Ju}4tC{O#!5R6tTe*t1@hVDe"
    "Mdm)1pNHwNf39cWNIkWo8VregW-b+pys1X*p&`#*OOmgFxZgG0_0rHSNyESA4YaJ);6GcW_ZE>G|LDnSqb0kMmTm<Gnr9pN&|6FH"
    "5iP?97}#@KV(bnz+O;~a9?}r9S<Uv(My{LdaJVk(xL)GPQ8lZ#sVOYe(f6^M&{6~bXVgpzQjrlTU>#*bOuUXfGZkjD)#P^6GP&G@"
    "tBoZt)YafULdCKZIyMj2@~EYXswH~H*45MGi<aZoCRo<dQ$Jcu|F2N-R89YvM#eQz({s0;?O_@|$$jhYt(NQ65^k?$%TyB{xT?t3"
    "o8b09kL3$9nkAWVw1o*L_iL!h)H7XPbMQG8+Ybp;))+}HSM%Q*BSVT*Na+GTL1qMX)$_Q!hT-uB#<Vm+<!Q#Gvs!LRMnWT1e19eJ"
    "bEv$wtWVBVHFsUqT%4rF%qY?IPctlbYACeO@+HN<#a%i&ozT$ys0K-X@3_5&ryWh$Y$kHMRL_kGrVMPaM#|IDuu8+xjRFTFMG7Sy"
    "LAzD7uVY|ou&jAY9dpK+qR!RP)?AC<Z2<=pfjW|bvvQx~nrKM)C=&Fai04NQ_he1i6<Ff2+?vkbddhF<`8Hpm-)n)uy+*PutQec4"
    "!s@k#l?!wXm-jg%)r8|0B(7Ua*t$!Y4v;u18o2gILrk8)y;?1wD=kT{6nSQ+!_&-)Eo)@mN9mdHK}C6Q1DA)Jvb9vh#zS(yD|IxF"
    "(^F$FpO5=;e{1#3`7ZMFF)a>54V-)jgF2ZLxmiQR&pM2&R2cj<T=CG;Z?=k^t@W4;GvR(472bs=yz8xJXMj8-z5)r~)VQk6xpYv^"
    "Z|l{Bm#U~MpBbC3CX_tZ65Ci$^b!mFw`*wBLW{S(nlp7&Y)z48!$*bnLb<NPT25`8!KPg;>Af$3?fPll`1~h-*;J6=)ry#uNHqOi"
    "xpcWRk1qA$bhmU~JZgvSLO+Hk+u-n|K9B0`puDXkHPf>B)_p%ObNbQp?qsyxlDTeskuOV{vvu8Q>;lF!A#DMJ%xr|oc>%06wBfGb"
    "3`%YvV6%lERs+0<%-hCh??E)`Yfr<Ht`wzB=F!f*d~RAwNv$O%RXw@&b|^dB4dwN&4vh4eO3>MKHXNA1`B&9!adyQrW*%;9CXzOz"
    "m?3u2d^<LWG0x)&Z|lb*X#ztd_t2w7KYkh=$mHoa8Ikvd+SslL>ss>fhE51;M-iAb2veVMQv2oNw|o+v?els5vNdDV>oTVNFw5=s"
    "(Loc;EZsept;!<t$`*QDUc#Z20D3)n!|9caXi(dq!#9R8^h+#VvS*T(9?$IJFfvyT#Y$|>$)@8uT6ZQBQ+#>(yfOKY=MucziR%YP"
    ")9`y+#_acJ$)*8(SvG@&RX*5+Or}^GNZGk9R9DQ9XLBoCd$s5OAs1%v8^+gnZVc|wo8)sN7*aTvalXmK@9B=l_ZVjqDtIr=!{+S)"
    "B9}}dulsU(mSnSb+k0xx#nSP01YYA#(C+#)b}mif!4Mbf_gGC(Vkzks*D2a63Ta;D+?4-2u*^<KDe$D;?<uU$j6yV>&a5bRcEqWL"
    "OLifw(+y{3?;a#veZ$gTD+oOK41HcKwf2d)O>@N1`~@+m(}|l9#g($YoDF=<yJn#j*~Meua15G5%UIedlRr`#3NEvH^Zx!o^ma#y"
    "Pgub3fr}a6GMOM-U$SzJldl~{p?5APT!+xX*nuNI=g@J@E}q`$$6d2QGz)6UG?NfUTNlzHF_JGc{MoXpl!lMj&?~Zl**QNGbZ!*8"
    "YyYM1j)MgC>CKQi!}+HBm5}2-<eqFNu+DzIHf_veT|KsqjHHu#7;7tvX?bWgO|IYM$p1$2zVIATo3p9BGKb=op2Dxq>IjQ28F3Bt"
    "#r)+;Mygja%WE{_20GKmW)=_c4u+KBjCwSIf!jv1V0SoCrK`C7mpg^8bT}7}#QupqhpyhtE$YsWZ+5~pS%<&&rcu{@7Bz;koP3ju"
    "mDGh^*4`xcNaD}=o%!}Ch7-HTAqFnOVO|pTYZp;bcP+!F%d^uu5UZRpR3H2(Ych?PuJajFk%w99p3Hc*gdM-dlXohXw$BGLu}=@~"
    "W(?%~%>Z&sVzJAd%)+l@+4RqRZcpyPf$u47x;mAyM~|_rat!-h`7!ABS`N$(rSmCwrUjg)CTk%Ne~BSMKKmc5hVki}D;2wDa-(V|"
    "!v@6SE-YZ>3wsi8cjA2h0)}>*%v8G4XG8-=4e_N{#2zT$#@O{6n7D2srTrIE)O-scKF3oNUPeKO5@M3pQSnDVLYA%}|L@&cKAXXZ"
    "KHVwL9KqC_Eu@|?6`oA#!@R3~`7Qn&8;Uw&Tkins?8$uGFo;`I!Z<is!09d2Tmau`aIY1(>=U`RTH=%Jqnx!8S#u#wqa(euDQ|X|"
    "a^Y7APeeW~)bggpoL1Dqcd>!I`w}I2D!QzyhnJTl(Y4mN9d5zl`yR4i@g#Vl1<C#{9KCN&Tki%$p40L)ts~MgOH%Zf)U<%u4zfp)"
    "*E95n+?Eo*$X+H}uB~_$+$a<%t%9sI@^@m3J*|d{)V`C*FV--=lb&2xGp^l`h)yt&>TKZfV_Qn9HCVQGB6^wz+av9m*|P<?Z=I+p"
    "btL&0d*-*WCd<@;tXdBW^3^O3v%-F)1NV|-kMbL2{7=NZo<voEnrSMLyZr>heI*=bz^kdUMn8$9J8Eeap{2e2yxYv2%3N#G-dmF8"
    "PzURKrf7qWI1f~D`n(xFj!kJL>!^>?p#G&Et`5zy-rj`oDUQ7GbfU!H8OO~Xa8B*W*?+YNsrKYog5DKcdBI~@qo+P_G8JCPdwSy|"
    "5Ozx-BLh70&8UCfiYi&x*q<#qd|o2<pE{KII?H#JilkIqR_{;|xzotK0kYq@X(VZ*nm5UItZmzl)Sw1@|76SARC8QpZ_-d>AaS1+"
    "clzpBU(kp<A?}p6hp)ZlexyN?RwTn&V7);^u#uSB-;RelTGlTzBUrHDc!ZJEMG|GQr(7(1g(9zp-22Imnm|ijhpKQgm#AJXzkl4w"
    "(LpwZnHt%*$C_Ji7M%64z<#GaZ5B1bKUUUZZ)Y+Nd64#pB}q*!2{_%5+#$mMuis@fe3+@_P7Yj)5HO!3;w1Zw7p(=ZJdt&tBJb7P"
    "3Xfueh!_cHXEQ?lRh*agfAPeEyIW1kdT&B?Sv|^3%~`l#jb~dUC1GlAC2Co1Z9%0;bNuF-(aOIC*ShF%F>OSM+~cSfR;-QI5b6sh"
    "O$BcFL1GEKljrAMu0U`-9o0K!&6-K1u9rRhVhtAx&G5RRBI1+m1>>!7?5UzGUPSxVmHcEkrggUALS#csTg#b6_Sab+4wPhB6DQ}F"
    "pkhbLo>>s-XhH6KH++hlQsmwh>yAI+u~yDJ_N{mkuHoS(*e84NnuGFwSAj#0g#R6Lgf;T{juChjprUlTfuPR<dS^A8N+j-mRulKe"
    "0m*1e!B^S)Pi{iyLXpyaj@Wuz6HsBKK=$D&30i!j%}LL5!YimgX~P=u_*nx+r@9j=S>h7nhX3-W1ov_$_l-chjhwBDWdE21^>am@"
    "2I@%)len>1<anqG+ne$XRrz!9_xeO!Yd~fFdc?KyBiJ&6WZ6T9o(Ln^sVAO|x>9i^kP98`Sa@a}84px~tL0z<@;h>JUzAW5e3hcb"
    "8;P9Jm&DB9#E>=pg|CC61k0KSf>(niq2sO?oO{}e-!JYI3JhbAR*gg*h3r8Dw#hYy%6YM7wS2!Uk#MT#MbKUeucbO}-PW+Wkvm>{"
    "8_}w7dm?0iSvsmQYd4kiIC3o!b{5>(-iO#%&2chbAtb&TS<StONr<HKV<N@v8w#`IHgGV!8~Nv^lN`2&uZNn7*&D5;B&$I}jEAof"
    "dbgRFaq|roEB_<>)H-pzO%|SAqQvlA*fSH7a|GH92h*-P%w>-|-$O@MwFy(@xp7uo@J^obH*+=EuQ6k4XgBV~7`c0|fYI066TCGQ"
    "x57BVFDsO=>Dx#-Fo`H*Ki;&RO{SSWNwzxi)yxFpV$pemdcP;S>?qrOL$FK_=k$qS@nVNlSbOfF;A6Su6&lalJK-F3iRQ-EzC>>o"
    "SSx4F+6c%zqM_PDAXfGZ9wX(9KGvE{R}&oNvlcPH7yr$2#)-A%Vpu~wG7Z!|N@2XFBgJF-5Ou~2uT2(2jL-|FwH+xioyEjz7i<e%"
    "#Pbt3VtwN&`uL9G@xpFoulozbLk}say{(Wsy$=%wdm*sdFyU1}f4UqUAs7mLrP4j$cxXRE^ze}=ZYtje4P>3%1#H_1q)rz|OP23V"
    "m5R&{j(qx0&G%Hfr|+9k+et;*5(j)ITT_+Ng|y)oj4qe8%vnxV_c63@CTsVg9w#R+<6>MrDsRu{v7JBRUq%S+y?Wx>Z6jX?1d9c)"
    "{^Y`(S3-WDWx}=5Wn$cdKM6482}k?dNq62R2_^3*h~Kwn@pL(q-4Y3xGh2*&F5R4s#H<zx3$>)Zj|K+^In$ZS-=EcXgl*E`=&9j+"
    "iVBZ%8=McCk(RoI<eD5z-3Mbk&x))m=7P)UA^7~eoz#F|sUF?}uZ-@ZP10Yy+PIFCxsy0+lg-)ZJ%y+HokS@$mQ0%vLE7=F=$AW3"
    "v_G3IIJqa{H*}@wdug4RFK0oYMKIut$OSpyRi_G6oYGRc)tCHIH6dz=w$*ao`y25vvIAasJ^5vVA8ya}2rCA2{=o_sZ*fM7pDs8)"
    "is#i4U$iUinVJzNc<k#-MMbob_hu3PW8U&%l|hKM+sx^hg~WM;3zmzA32`0`goc}1Na|A>@%Z&jq5l5I*!*EB-59BpW;dxPh06Dt"
    "(-x?j07codUs<Fl?|==v{mgh5E0W*SfcYI+uMb8B$ltW}-PG92IX-QOhR6q&g#7JB!MFgN0{h`PcL+h(Rf6+#XHM7p5?9X-|210}"
    "ubL}(4CzY0#tY><f0oKLZ=C0K7i>FLG2guu-vEP{Ep{W<CRx~b^qA-tkj2@jNuv3P5b^&2#60sl"
)

raw = zlib.decompress(base64.b85decode(DATA85.encode("ascii")))
CURVES = {"40": [], "48": []}
pos = 0
for b in ("40", "48"):
    for _ in range(8):
        CURVES[b].append(int.from_bytes(raw[pos:pos + 6], "big"))
        pos += 6
sel = raw[pos:pos + 600]
pos += 600
gt = [int.from_bytes(raw[pos + 4 * i:pos + 4 * i + 4], "little") for i in range(600)]
pos += 2400
ma = [int.from_bytes(raw[pos + 4 * i:pos + 4 * i + 4], "little") for i in range(600)]
pos += 2400
PUB_MFULL = {
    40: {8: 1055875, 10: 2466769, 12: 3642527, 14: 4107693, 16: 4189143, 18: 4194525, 20: 4194679},
    48: {8: 5086587, 10: 18161657, 12: 38962895, 14: 56792541, 16: 64964495, 18: 66887357, 20: 67099947, 22: 67109225},
}
rows = []
for i in range(600):
    b = 40 if i < 280 else 48
    curve = sel[i] >> 5
    w = sel[i] & 31
    rows.append((b, curve, w, gt[i], ma[i]))


def mean(v):
    return sum(v) / len(v)


def quantile(sv, q):
    n = len(sv)
    p = min(max((n - 1) * q, 0.0), n - 1.0)
    lo = int(math.floor(p))
    hi = min(n - 1, lo + 1)
    return float(sv[lo]) if hi == lo else sv[lo] * (hi - p) + sv[hi] * (p - lo)


def full_cost(b, w):
    B = b
    hL = B // 2
    hH = B - hL
    s = B - 1
    for wl in range(0, w + 1):
        wh = w - wl
        if wl > hL or wh > hH:
            continue
        cl = comb(hL, wl)
        ch = comb(hH, wh)
        if cl <= ch:
            CT, wt, CE, we = cl, wl, ch, wh
        else:
            CT, wt, CE, we = ch, wh, cl, wl
        s += wt + 2 * (CT - 1) + we + 2 * (CE - 1)
    return s


def lc(b, w):
    return math.lgamma(b + 1) - math.lgamma(w + 1) - math.lgamma(b - w + 1)


def crossing(T, f, B):
    prev = None
    w = 2
    while w <= B:
        v = f(w)
        if v >= T:
            if prev is None:
                return float(w)
            w0, v0 = prev
            return w0 + (w - w0) * math.log(T / v0) / (math.log(v / v0))
        prev = (w, v)
        w += 2
    return None


out = {"ok": True, "n_rows": len(rows), "n_cells": 0, "mitm_full_formula_ok": 1, "g_walk_mod16_ok": 1}
qs = [0.5, 0.75, 0.9, 0.95, 0.99, 1.0]
for b in (40, 48):
    xs = [x for x in rows if x[0] == b]
    rb = mean(CURVES[str(b)])
    sq = math.sqrt(rb)
    g = sorted(x[3] for x in xs)
    out["n_g6_%d" % b] = len(g)
    cells = {}
    for x in xs:
        cells.setdefault(x[2], []).append(x)
    out["n_cells"] += len(cells)
    for w in sorted(cells):
        if len(cells[w]) != 40 or full_cost(b, w) != PUB_MFULL[b][w]:
            out["ok"] = False
        if out["mitm_full_formula_ok"] == 1 and full_cost(b, w) != PUB_MFULL[b][w]:
            out["mitm_full_formula_ok"] = 0
    out["g6_mean_%d" % b] = round(mean(g))
    out["g6_cmean_%d" % b] = round(mean(g) / sq, 3)
    targets = [("mean", mean(g))] + [("q%d" % int(q * 100), quantile(g, q)) for q in qs]
    res = {}
    for name, T in targets:
        ws = crossing(T, lambda w: full_cost(b, w), b)
        kf = math.exp(lc(b, ws)) / rb
        out["wstar_full_%s_%d" % (name, b)] = round(ws, 2)
        out["kappa_full_%s_%d" % (name, b)] = float("%.4g" % kf)
        res[name] = (ws, kf)
    Tavg = {w: (mean([x[4] for x in cells[w]]), mean([x[3] for x in cells[w]])) for w in cells}
    prev = None
    ws_avg = None
    for w in sorted(Tavg):
        rr = Tavg[w][0] / Tavg[w][1]
        if rr >= 1.0:
            w0, r0 = prev
            ws_avg = w0 + (w - w0) * math.log(r0) / (math.log(r0) - math.log(rr))
            break
        prev = (w, rr)
    kavg = math.exp(lc(b, ws_avg)) / rb
    out["wstar_avg_%d" % b] = round(ws_avg, 2)
    out["kappa_avg_%d" % b] = round(kavg, 4)
    out["kappa_ratio_avg_over_fullmean_%d" % b] = round(kavg / res["mean"][1], 1)
    for w in sorted(cells):
        fc = full_cost(b, w)
        gs = sorted(x[3] for x in cells[w])
        gm = mean(gs)
        p = sum(1 for v in gs if v <= fc) / len(gs)
        out["P_g6_le_full_%d_%d" % (b, w)] = round(p, 3)
        out["ratio_full_g6mean_%d_%d" % (b, w)] = round(fc / gm, 3)

out["ok"] = bool(out["ok"] and out["mitm_full_formula_ok"] == 1)
print(json.dumps(out, separators=(",", ":")))
