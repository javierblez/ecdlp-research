#!/usr/bin/env python3
"""Stdlib verifier for the worst-case/tail sparse MITM vs G6 rho reanalysis of S-02508 rows."""
import base64
import json
import lzma
import math
from math import comb

DATA85 = (
    "{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;1}Kzt6cy9B)2&i)?H`WST*cmIN%$$L+D^SO3pj^|80-+2p|}*IAuUN1?iryRM1XWD@RO3"
    "B!@+#g`upFU_T#klQg4H%(NYp%#VJThSz#_%mB*rcG8Gn@Kt+i&uTRPJJriGcLI#u`s2)wWc*%5F{*z@Lm2WGUocb+$%AqW9!L!~"
    "G4_tUM-ho@4jCv>t+C|KAz&(~c`qHd0qqgWrSHwPO2F=D6Z+D7BNV#2G&ziJQ>Gy7-6ty4wH2gJ>Op@nOP)sUE}H9;U7(1cri&v~"
    "boYp$P|Sy`uQu=y>J`<HH)Jv{;P+_98`*{LtQU9$rLkkAI25+FAuNQGBkCc6BYMAV7s$yMsQQ5;RQ_ArX%<kdo>#Q2z9H{(2gr8V"
    "O|=qu{gn*>iKw+C8TcgnGA|~THz`n(@d21?&caiz=w-h_ifbB`5dnBvdP1UoegV8LG@E^^J!*Qa8}wrT?Qb&dZlN6;1e+zKpU`92"
    "@y<?n#;nW^Yz8C8--kRqb(RlpI!=qKC(fC|b@>z=*G@7Q7%ZlW1qr%AH>SC6M;;F0V$%#GpLOfgq!x<>0QZ3K9bJiG>2=xkaFR?T"
    "uT`37fglF*rRfx*8C3}zeKEiQB77KSSOO<hR#>YU{Y-C>%?~cwp@%)M4mILcYT&R}-jksAf=hZyP5J!j68SCIhgWbyY$JZo+U&e~"
    "SzxO3&aQ8EE(p8dhhx);Z$M(GBo@*H!#CY&^^L#Wqc{?#MdLpGsEDA&c8?FxEqEPBvt5^^#zX!fRv-63Zw0GfqG72rqgj)}YM+<}"
    ")s<7VCU>R&2g`lPg18eP#8`ud$PO5g_#3p(BkaCZVS}=C4?RIcfWm+!Ef9?ae7givjP<xB=rZ}YD<*g8SA(vjaiu$xQ_yjMaa}6G"
    "C%~SZ#DG^z9<mtBnJltl@{<`*CWKaXOUFsQ9GO_pbdCH+u>a)!b17ymlz4W+!DQ{Xqwo6Xfnz-lpk=a9zQTl%2=J`q<syCHx0E2p"
    "=;MUHJ#8=fQF3Ywk~15O{nc|Uz0xkWID%)XGWL)uItL0t#wDo=PT|&}i&xQP3~+z82m4}@_LST~&WpRFN~8~W>v!Db+Atylrmc;q"
    "{p_wJ#$eU(F8L#D<n;0}_M+2WrGUjJZS;4sHI43H-J#80L!jjKrcx;hu^;zQN6t@RZ(}nf*w)ebM(-iCxleZ!;cQL)h10-GLpX|j"
    ">)n`;Xz*{!FvRzfK1f72cce<HnYS@He6M5Wly!l2jS#f#ONmQ$cvFQ4^$=0!5Plt69?Y7vwo~KyLKoKaFw0~N4RC})3Cy~Tp&Wu)"
    "P=98Q+9}|5x&zePp7R8CJ)u*mYwU-EPo6zx5UpC3($iQy>T60v9tGa1De(xc3TOj6iv!Hw;B&{J!H#669Ouk0Evgm@3}l2UVvd6Z"
    "`UM*kFCZ3ko8C$46to27KWlB!=7qA&bK2k~V`;Q#YcSb!mCIqR5EVe(oJ1BY(>^z&^8*cjnfTa>AzHPp7Qak^s|)^8lvsfz>Z#R5"
    ")S$SpiFq~HClZ0$NC;@M3C!RaqgRaqfQokZNso@>|H_R#P^v)`y|k$@BcGI04=IT+r^y+s=$CHMfH9BbB4p5e(mShlhl!IMAklE="
    "57E~Q;Z8s`_Ma{&vt2gM4}NP+k--v3&E&zI8goAm5j{1z;PXb3WKk~tna#trA|1HrxU|p$KzdU&L`PaZD+01*bh7_#Et{DrQcfTy"
    "%*CLyQKSFLAklH(L%W6(Jel)R(>xKJcpxXNw0^EhQ=e5~9I97QIY?j^)9E>$v@)DW2!fm=>Mp#WZEB~&=^QyX{!p~@qlyf#=z;iR"
    "w2f&Ecx1SoI~^l@CCG*kZcNr`I&S~m7Qs@Y;x|3`8Oa5eV9jUcAj!u3z)2ywD<`aov?66@xsU?H1>;SrPK3UAi7!729vv#k9x|Hz"
    "Tuvg{40qqhbnMaS3ESouc#|{?Qp`o-RRYLF7Qj$%1u;PTeC61CZ#~OQObef($H3hQ)qJJ>9U~&~vfB<99A`r+8}W=YjkQp3UYIFc"
    "<<-zubi58O2mx)5Vc?DUV0R>uo7iC$j&$8Jt{Qmou(x?i<tUIp9pT?St*+WK4Tl*_B-Xz$<agxn0Ni&1wSVu+o`8~<*%-h?#eeol"
    "meuYz;FOwIv*xVL;na(r|M8xvj&{$p^{=t!Mf4h*Eltvuva-FziY+Mwv-`{frC8?icpNa>mGu%LA9kCh_sonV)#=Wk<QY1;KWB0a"
    "#+AjH%Z-4Kr9Vs*<tQxD?;)i86vNb7I)ZN-nDmb6HBWn!jaBZvzrA=R+c$Yqv$AtnvOCB84Y1Ep4|_jkK3t3f)Mq=t)BiLc-9;Y-"
    "SqMtrIBNjs4SIK5uT~=;v2WZ?zl_lcQBVSfQ;p6U`)mUuok;e{q5Aa}<BjZSo|^b=j_rq5w0<CMy96X)A>&1RU{`hhi_REtBhE^B"
    "r?>=!<+PM;UF>dqmMVW!!za=yKOy>Zb28^y{Vi2=H3GqOASqs8Md^&j9g}z(W02NbxoHN~<+9;b5zN{+5iAC!-O$*$zwl&##){5Z"
    "2ICW=S}IuLN=x`DGvidl1QoiVYDH)-1Ug*d)*sPU8VLY>{RMMWe~#mV>Hbo8{ecPJhQptS4=07~^#MTSI_5^>A8ar*u_zQ%IoQ~R"
    "y1QFY4y8o7?$@$l@It~ske>BVZRp2PL8|h<c>%~Mxl-nHKVTbW=M_&eg#TddBoJX!`M)eu3%yWs5+|0dk+XKaZ=H}kNlo5Bgphb?"
    "zGP>^<5hK7t^}^KLkt``iMWS{A)lp8?CX9alOE5$q^S+GpJkqTswG;a9U^sqa;ob%v34nh<u=YJWmthRlVHeZqH%CYCOA~uCZ9*z"
    "(ankgu26-RlD#$F-Y$u3j%^fPEALjw_UGR<w_Tf)i6n*|p!Mqcs;qWaQ4<Sk-k5KY)u=8;`)Xa3_!NPgf4w`d{mg^eanED(J9{RI"
    "SW~ibUiu?7=L`Ec2V$$0{!nO^`fyq*O&<0<-;*^HWAzodzg4F{*#{4Y_^S{HIlvx@&#!!TvdR(3Zb>t@&E)k5nSny2xs{e+PrkVp"
    "@FZN?Lb1(oW1JF4rIr=lZA&}?23FCZdD*=jbfkuwi?-<9T*0$8X(s6CmxS?99@#y<9*mkUq<!Fo6(lU;+;pq+l=C!)+gdz=6Pffz"
    "4=~t{`faF`PI7ZzFea+PBR=qfj4!BFy3TP#5_*kg4%H-@TuBAmEJAJA8c~=hpbdjj94QAP;tXxOW2()hiF!S6p&@DZrW;XCCYKQc"
    "1G|e1mTgr+ziLKs#oF-Akir=@;YVxuDU$P5BnJX@7Z8(eIi+1H?_!|iG=WDI+Hoa6>ihTrK-c&TOHnd$TN)Mzp%X}+JZV=MxD|Q@"
    "?qeMlu}AZy-rJzd=x{>Mi1#~VU0*j%Rz2e`1fqS2vJpOC^QlLp=MPyNj3-hSjqR*6|G5px#KPo$toZVFHE>OqVQ!ncWMaaTdz{*r"
    ";lox@*nOv%E_%$Oe-&fhjyO7$eo!Bp9$G^}WIBaQCWixzm{27wepGCXuCEvm$koykr-z6SsfS_KjZN?F*Xw?5I7^=X=~!cYaE(c7"
    "A)|HJ1@b_#R0oltZ<1m_kZxmXb`NtBdpT;JD>gO}^)K$EP)-4{+N8bYPaof3gZo9fM+dlWnecqUmb;@m4vQkulI0e3sW-2_mWK;r"
    ")KS3Usuj|9SAPufPWoGS6;nv-x8eqCZJ@iT7OM$NUR&F}CZItD{Uyh=*9chKh5TMQH8+T=uVEa4Ij96kE@snTfFR4SdVzgT|7CEa"
    "{rXVeE1o5`s&!O+bm=!w4aT3yY_~;33JjM@a8gY(l*^N;75)v~8<|#(9*A42p2y6xy>un)s4>~&63X(=m3YOI#@B`i1F(1#wskY("
    "nnEnEYW%vh6nqrRw9rrE`u0u3?g91z>*XG7XDd<z1fGo9toL#QFJAjr>;7v%NLLU!oxmt4Rf`=SCbx|ja<T9p&rPAOk*5yd_vBfA"
    "kgVWEXE+Z?VXo_A)C^xlg5lhb{ogs~`cu#5F#j<@7S@}keLlkrJfat{o6Ncvh;wu;_r8GJVSoFq1QgtPo!eGzf+0Z24Sofa!twpC"
    "1<+@dCk2C7NMC-jI9C-Rf2=RR_FO5)HJ#eb#(p8FT&Yy@R}e`}K$|tQJ1#$FZHL8je#@)JMd9p!r(^lIT;|3bTKQ~7Ah}oIN>N?M"
    "M?IFvJ)wt66$dUj%f6Cv=T;~PKwKYsURU2I2Gt37sw>X@^UVC?e)zvVK<p<AJ~Phc99w=XSXd07HTarsx6|f)s-4C62SDvviOuOe"
    "?c`<|(?`X2jrf4waaYleM3lq81D6Dw{Tl6DVb`wf2erh+@mrHuAdV8>7x;z4e7jXgNQJ&oFw=Png_8b@uhZY&Hv=VT>S<#)s;QB^"
    "ttHDyxZzcn*-5PH2{B*dO4{Y#b?G~yBDPO2fa^7%_3%A%9(evXgv71-D2;EGc~_A8c8L2&M;6l=RfAS2Q%@@mRd%3DyS0=h;0Lqf"
    "Y3QNKG!aQof4~KpfNW{hKxo)am)sTA0m||a^1)z(YRCq56j2O(*7stu{qMq&iY#6Syp$^{;6Li=mn45~=x?@`?8>i~OdXtXq3*nS"
    "vnkfUyuX$uL76-x?sAHy;Zu-rrSZqtZK0FAYKIX!lsBm@r=4NOD5jA!fA4fL!O>UZPVlA)D$>e0nzp6Y)d~$I5Q|&=i<Y)B-a?2O"
    "W##ZI<lBfrie%k_MdJjhmjMH3Hy`Z~eMD<$so8n#JJ6OU%aeOIbyeY9tGZvmXV5Ky3dZ<*2Cj0*VT#sYN>qG%9~feZ&CiAsd`1-K"
    "S3K!nCVK!qYq*@CBh|RDsB1|Q!uq<l(n04>KA{Xh>}wC$RG_1@-l@TLPPIK2wv<T&21pSDYx0md^XaP*zc^Pdej0H|`zR_ok3DFM"
    "K;IkMu0dI)E$4X~a&8{M^&<g>P_g5x9cE(!di}QD<9q@%poI5$9sa?vkusAqpw{>p!3jtw@;xwClfJ3>aplC-YQOjbBi<ufR&LyT"
    "o<1g+{|Lkvrw{~7fPj2(!wh#{=bGTu5SN!K^y!RpQUm*^cjb}gNA4tH&5y%jmC_=VW&aYY(AdI)%u@xX0PSAFhpU1|8G!5hYGh7s"
    "hKG4>9!CSeg~boY6vV?mq&pEL_|o@V5U-A`KcxeEjY+<ziE-*#14;q^!IY~Bt+9#_iKWWcq%@h{y{zTP@KtVHyS$sPZ%)s2JTuFL"
    "z%4y~r4*H&o_@4U9~)|uo*Yo0n0LF~wY^Bap^LlNyK_mzD*JhS^EK){h+Hq}^w|p8Y?uh-4_TtYYOV}qx%=Z_Tn1nnZ3Klwx=ssw"
    "&Txk6x=PeW`w?NW2GZG$wVEIexYUsop$%%3v@!)kCme2vZn_Ko0uw2w@<)?I?fH}18H8YWdyP*H@px41EeEgQzC5~p1TUc14~y>*"
    "yJeB9<NC4mMiG#qT^_jb{qx~!iLlSo;sNT@+t2tiN!_vutBl<MCr;E!#0F&Efz+HZ#W13FrcLoyj#f#h@RQLkB$oy{%dG#%s<u(F"
    "dgvS3x8k#$kKtZHTDi=;qvKnb7<F;INm3z^QLWqSR;*V{skDgohg|+B0u_Nfbf;qOf->ZbMJq6-i)f?B61Z~Ke__7}%;C4af8raX"
    "dw0(+fyy+OmxM^)xZ8OioR2VmK)<<haOf7Bwj5O#6H@?JsB1}hafgJLehKO^z)8Z7O_+xMeI570H3U5HJ-vwtWPfxE@5C9TrxEOp"
    "br$yTNkaY4RlFzNhAAHS*TkD_K8GjWRjsNMRR!Fn>~*wss}k<-b+FdRPVl(Cr?=j4Jb@Gw+m@Ajo6BkfbN{W&3-}AwO0EC^`V~}$"
    "<-}If00GA%-!A|F7YF|YvBYQl0ssI200dcD"
)
raw = lzma.decompress(base64.b85decode(DATA85.encode("ascii")))
CR = {"40": [], "48": []}
p = 0
for b in ("40", "48"):
    for _ in range(8):
        CR[b].append(int.from_bytes(raw[p:p + 6], "big"))
        p += 6
rows = []
for i in range(600):
    b = 40 if i < 280 else 48
    a = raw[p]
    c = raw[p + 1]
    p += 2
    rows.append((b, a >> 5, a & 31, c >> 1, c & 1))
MT = list(raw[p:p + 15])
p += 15
GT = [int.from_bytes(raw[p + 4 * i:p + 4 * i + 4], "little") for i in range(600)]
p += 2400
MA = [int.from_bytes(raw[p + 4 * i:p + 4 * i + 4], "little") for i in range(600)]
PUB = {
    40: {8: 1055875, 10: 2466769, 12: 3642527, 14: 4107693, 16: 4189143, 18: 4194525, 20: 4194679},
    48: {8: 5086587, 10: 18161657, 12: 38962895, 14: 56792541, 16: 64964495, 18: 66887357, 20: 67099947, 22: 67109225},
}
SP = {}


def splits(b, w):
    k = (b, w)
    if k in SP:
        return SP[k]
    h = b // 2
    h2 = b - h
    sp = []
    for wl in range(w + 1):
        wh = w - wl
        if wl > h or wh > h2:
            continue
        cl = comb(h, wl)
        ch = comb(h2, wh)
        CT, wt, CE, we = (cl, wl, ch, wh) if cl <= ch else (ch, wh, cl, wl)
        f = wt + 2 * (CT - 1) + we
        sp.append((wl, cl * ch, f, f + 2 * (CE - 1)))
    sp.sort(key=lambda s: (-s[1], s[0]))
    SP[k] = sp
    return sp


def full(b, w):
    return b - 1 + sum(s[3] for s in splits(b, w))


def mean(v):
    return sum(v) / len(v)


def quant(sv, q):
    n = len(sv)
    x = min(max((n - 1) * q, 0), n - 1)
    lo = int(x)
    hi = min(n - 1, lo + 1)
    return sv[lo] if hi == lo else sv[lo] * (hi - x) + sv[hi] * (x - lo)


def lc(b, w):
    return math.lgamma(b + 1) - math.lgamma(w + 1) - math.lgamma(b - w + 1)


def cross(T, f, B):
    pr = None
    w = 2
    while w <= B:
        v = f(w)
        if v >= T:
            if pr is None:
                return float(w)
            w0, v0 = pr
            return w0 + (w - w0) * math.log(T / v0) / (math.log(v / v0))
        pr = (w, v)
        w += 2
    return None


out = {"ok": False, "n_rows": len(rows), "n_cells": 0, "mitm_full_formula_ok": 1}
cells = {}
for i, x in enumerate(rows):
    cells.setdefault((x[0], x[2]), []).append(i)
ch = ins = ex1 = ex0 = 0
atr = afr = 0
ait = None
for i, x in enumerate(rows):
    b, cu, w, wl, me = x
    sp = splits(b, w)
    r = next(j for j, s in enumerate(sp) if s[0] == wl)
    pf = b - 1 + sum(s[3] for s in sp[:r])
    lo = pf + sp[r][2]
    hi = pf + sp[r][3]
    if me == 1:
        ch += 1
        if lo <= MA[i] <= hi:
            ins += 1
        else:
            ex1 += 1
    else:
        ex0 += 1
        atr = r + 1
        ait = bool(lo <= MA[i] <= hi)
        for j, s in enumerate(sp):
            q = b - 1 + sum(t[3] for t in sp[:j])
            if q + s[2] <= MA[i] <= q + s[3]:
                afr = j + 1
                break
out.update(bracket_checked=ch, bracket_inside=ins, bracket_exceptions_m_exact1=ex1,
           m_exact0_rows=ex0, alias_true_rank=atr, alias_found_rank=afr, alias_in_true_bracket=ait)
out["n_cells"] = len(cells)
for (b, w), ii in cells.items():
    if len(ii) != 40 or full(b, w) != PUB[b][w]:
        out["mitm_full_formula_ok"] = 0
co = [(40, w) for w in range(8, 21, 2)] + [(48, w) for w in range(8, 23, 2)]
for ci, (b, w) in enumerate(co):
    sp = splits(b, w)
    tot = sum(s[3] for s in sp)
    rch = sum(s[3] for s in sp[:MT[ci]])
    out["untouched_%d_%d" % (b, w)] = round(1 - rch / tot, 3)
for b in (40, 48):
    ii = [i for i, x in enumerate(rows) if x[0] == b]
    rb = mean(CR[str(b)])
    sq = math.sqrt(rb)
    g = sorted(GT[i] for i in ii)
    out["n_g6_%d" % b] = len(g)
    out["g6_mean_%d" % b] = round(mean(g))
    out["g6_cmean_%d" % b] = round(mean(g) / sq, 3)
    tg = [("mean", mean(g))] + [("q%d" % int(q * 100), quant(g, q)) for q in (0.5, 0.75, 0.9, 0.95, 0.99, 1.0)]
    res = {}
    for nm, T in tg:
        ws = cross(T, lambda w: full(b, w), b)
        kf = math.exp(lc(b, ws)) / rb
        out["wstar_full_%s_%d" % (nm, b)] = round(ws, 2)
        out["kappa_full_%s_%d" % (nm, b)] = float("%.4g" % kf)
        res[nm] = (ws, kf)
    ks = [math.exp(lc(b, res["mean"][0])) / r for r in CR[str(b)]]
    out["kappa_r_min_%d" % b] = float("%.4g" % min(ks))
    out["kappa_r_max_%d" % b] = float("%.4g" % max(ks))
    out["kappa_r_factor_%d" % b] = round(max(ks) / min(ks), 2)
    ta = {}
    for w in sorted({x[2] for x in rows if x[0] == b}):
        jj = cells[(b, w)]
        ta[w] = (mean([MA[i] for i in jj]), mean([GT[i] for i in jj]))
    pr = None
    wa = None
    for w in sorted(ta):
        rr = ta[w][0] / ta[w][1]
        if rr >= 1:
            w0, r0 = pr
            wa = w0 + (w - w0) * math.log(r0) / (math.log(r0) - math.log(rr))
            break
        pr = (w, rr)
    ka = math.exp(lc(b, wa)) / rb
    out["wstar_avg_%d" % b] = round(wa, 2)
    out["kappa_avg_%d" % b] = round(ka, 4)
    out["kappa_ratio_avg_over_fullmean_%d" % b] = round(ka / res["mean"][1], 1)
    for w in sorted({x[2] for x in rows if x[0] == b}):
        jj = cells[(b, w)]
        fc = full(b, w)
        gs = sorted(GT[i] for i in jj)
        gm = mean(gs)
        out["P_g6_le_full_%d_%d" % (b, w)] = round(sum(1 for v in gs if v <= fc) / len(gs), 3)
        out["ratio_full_g6mean_%d_%d" % (b, w)] = round(fc / gm, 3)
out["ok"] = bool(len(rows) == 600 and out["n_cells"] == 15 and out["mitm_full_formula_ok"] == 1
                and ch == 599 and ins == 599 and ex1 == 0 and ex0 == 1 and atr == 5 and afr == 3 and ait is False)
print(json.dumps(out, separators=(",", ":")))
