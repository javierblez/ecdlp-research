import json,math,random,statistics as st,zlib,base64,struct
CURVES=[[1008602152543, 3, 1008600372127, 182350897529, 965986073335], [1015597011211, 19, 1015597507783, 755122647355, 345689721125], [994047550723, 5, 994048368139, 315587713424, 65712636769], [1026259212691, 2, 1026260792923, 975690006052, 752573119580], [1069182580153, 20, 1069181408521, 732402494708, 656419181175], [1030560720811, 14, 1030559383453, 610332844241, 357745046230], [1054470056491, 2, 1054470783973, 189147224832, 45992781291], [1021847470081, 17, 1021847539639, 42650013198, 630891884319], [1063347642673, 37, 1063349681971, 829611206158, 1028979590910], [997981712701, 18, 997981213783, 161443330466, 297370874299], [1076308655377, 10, 1076309723233, 176157287179, 80085518114], [1035034930087, 10, 1035036404923, 279208205366, 509807328246], [1072999407331, 11, 1073001396151, 334537819132, 509957995264], [1030978101721, 22, 1030976148121, 209073251631, 954855801812], [1003061645317, 11, 1003063614913, 4293490951, 658785299631], [1022501656489, 14, 1022499860947, 511275140772, 888657606640], [1072331544607, 3, 1072329879253, 511947011406, 942131932496], [997885139431, 6, 997884414511, 193135030937, 278397154241], [1030641084931, 17, 1030643102581, 979998054736, 40969458745], [1051032122893, 6, 1051031559349, 341814354966, 806631253623]]
_raw=zlib.decompress(base64.b85decode('c-rNgd3@Bx`Nu!AnceJeb~o80o0DwF#UW?_<&+SJK)?h91Uv#LhlmvL0K{+$Dgxz_phXlxM5=%URIH$)mcy1Jh+sKHsihV?umr6j;_sQ~$*bl?AchcA>+dh-HOzPBndhE2ENsoD0sa39APSb4Wq{SiW9K)w1KvOI*ira0@bWc04y?HxszVBF2*TO3F|Aq8^ZK*yK*T*fj{D(rpnf635d&M-9zgp2JRddX5Y)j`D0pFySqh{q;(6ca6QEl4gdMR6&RYZ(<AX*3*p~`e>hhXe`Grv3<KRR*!XCB)j($Avnpg}3>hsv+XbWWina5$z4g>6O$vC(P2wx-jnojdif579U+ZO=W4dgvz{z><{C5-RoKhqqjQ^Mmw{FSiyZ)15}@6sK2UM=Si-wcd9&SP)Wc0ik6JdW;I4=O*8_p~(50Q9#!Z|xroxZ3g9etbNT`yG#MgVq5a#pCeTwgO}F<i0D?pc>AE2T8DfmJbZNOxE}&0+B(vZ^0_kTP}~)s!4R#U1G<HiGZz;$NoD>-lrF`{GNrM0Ev+zPg@@_<aa!dab-cJZe#ria_CN%J<aQrGv0!__en$`0k-WawDcA^H!uUZa<}-#)Du8Qo9N^b(p$_cqKC{Y0RK|<0Z+drKxdD9yS9Yv^(P(&8<5WKYmYGaVfWFw-jzHb`}kC-teLFC$m^aXf9WE++I0koT`p^yoq)ROAj^zHXUR{*KP}71hi$XOC-<)c+MN`iY_W{)cq7Z>y|zD)Ci)4qxD)6S$M^NN?FviMcd)<*`}c?GuSK8nv;F|}?J7Pi@!&M5f-Wpu#Hkg4ub9`kr)C2|v5_<JDVi4>#dg0QYL|ioaj+z}r}!E!`u`w~?0&Q8a4-2%a#tSLZb{=lSHp!wc!x#<wfl3t)b39{^ZGVKA_QyKHvy;U%9U6|-##Jd=F{B+Q)JIQq)*?AJdQ{^K)QWd<n*kCn(~eK%tDGw>jGJ`bu<ty@+5w>m;AX1Zq$OMdjjphO!mBgDCzTWGEQg-G~6Y6_LB~r$ugh)M>^|u@zt-%Co}#o`rmXTRG+@AXX_BM<BgJAoF~W*8ShJ693Z{<=ZfBz_Jn234E8<eK{_kyCXvmV4VAo`^>3XTMmjIz`B2t<BxfG44}Yf??bCwiQ=?KS{&V>*-d3+cwQb7!j6QXc&RxmA=Z?$)k{%QvTU`%GeM)qjO7{pzyo8Ni`ky<hDf@xAQ#?+X77LXU$@aBgHJH|jABNQ)L^((F?0l*>(7vhIebbes=a9^|w^P1)pwvG}uB-cV&hZ{O3pH>a%jrxYzlyPlK7*9oJnu@*98PyX(2dtvXDlY2e=KXZ%%(N}ko-34GvJlJEL&VR3X$Ji*#BdD4FP66%VYm7ly8!cvRwjqP=2d(JCDPQ=>u=H$n1NYa{HSi^Is;AUwtq72`9U3ll&8D9RQ0i5S=`f0X4rNtcXT*z0FWZYV%oPR?>60<Ur?Q2gULj@t-9W-|ojn|3k=^W5jPAF_agZyeE0AKjpxpnG%~z+#~}e-fy6Mk}h}mSZ;-y6eIg=ptyIX$ypQY0B6Lv{l7Z|tXjhRMC~DYJKV<OxZ84|LT6Z4Y9Qs<Fp({KR5DcHbM_Pex;sebm3$ZH0}V;HuZn)Aw5GE}502xff!$H!17{zj8YF%av#tx&n?LZkkw@nP&Bcy-Ddn$-fY{Vde%I(~(f`+TXzE6u$Iy*{vdj8-I>*^e#>c6?L^#DKpQT!<+sYm7A5vW0&HL24D<5ja2OKZ;pDczYaR=Qb73sx;U{OKNC$29^{zpZA{VCZc;`gG@;pFG(5i<XdravU6;=MzlPMly}MRyEAec<4;e7Ysnm>*c5wupH^-eaPl*5toeJR`DYQXcC!MSSBh`NHxSd2GFzYLQcH9anS=mYZ5~EGL#wd_P#g`Owwo7{$vRvHQDJ$HOJZI@*$+e4@{w(+Rcm5sstiSH6ML0hY}^hk6qKF|o^Y3&}2b$XR>I-~RenULRLLxn+Gnmd82q-xT|;B&PmGz0i=aB}WA)E^fbG&YeegOYloxJ^d+A>u&MA&9uK~pM0B7HF4BYk@-dPNt^US{yWB!t@rV{?hzfJa{9{r*~3tEOT@>P(0<+z<=hO4O`q5(e$Br~pY^yN*_Tlt(ZyTZhwOkl9Af$HJE`|cA1gKPb?Vt-9^>_~`>3y&ZRK<Ek0z89I!eE>c_Y+RALmJ1!c{aSvFtk3i1O7(;twCwIa$)TgcXy|*u`GfLll1$BfKV&;`Ae_n`s&31BcSs$6{ltF7(~N_X_MIeO~se^jEJ^T|Q7x^zZ=X*h5JY3(ctyJyybT7krrJ@3yi0wHK^_<>Q^DwTbeawWa8J7WrD>A(8nds{7M3#1`u)E<92rd~16_*?hcDsCYdT`J|D}X(gXr>MYk^d3*GMDq79@^tf-O{_r<)--Fb*4%#nuDlijx{&I=yo|GpO56QWY#*^PlZH>GCpHR75S>}w51At*6J~z~XYH>f!e(so0F_I;9$MePWK(hnlW6zM?JB^b0M=2-8OC1R;p!yy?pX1thh}KLW&3>Lfg8u%CIvnFMTj=};9$?vOy+?68t&n3jcyuI`8ZZ6TmOoKyk)AW$M(4yy><88zBcFVWzm199PW}9P-e2z;NpUJMXnT-i=ax4_52O50o&?ry+5RfHlzM<0?&Wg>tw+Gp^dQ^XHLerI<HPdpeeXcM_&$FdKb>rp)stm&jiTP)e}&vVhiY$(qkMn0mi&3q8@%4WtpUx8@7cD~THj^m`m3ZF)bAC9xUUYZqWYFTobMIN?*qKBQ~K?>WNWw74p)nw^zA?8+z;sP(Vaw|Ep131dGEM~QC;@O$^5@8P@APUwhX6U$v$58DcQm~nR~nt)$5#I><?joBwM$XJNh<JKm74@mdA01{QAn$x7E#bC#UpFu?;8>ZyYDFpHDhzC~v5Q&_41dFZ-(Fb;=K`U*P%1yXfzydntQ1pkAG(0tb0Mqo64)pFBmY(-C<Y<wd{LyZGIE$c|~8Z*6YMZ6WEqLX)U3OCQ4eu_x1={E`z=UpflQ-aRx*hHoIfM{?id{2z>>d{`$W?~cLr#z_|W!yA%+WypKeeb1NV&m%>*38bq9zm;6qiQ;;W^e}Nd_Cf_`iG8P$9Xt~6*3r~AxmU|w7E)e)VVmiaVS9jbbL=~^e*xvo+fPgV-9H+t_G+mM+n<DbqmX5DQfr2oK_Xi}ijl}}Vx!UI|AQ~*IJM0tdnGLq+1Ap#GfHe7T0ngWUDL=G|3oS*Z!MButNsRH=0=X|;Pq#K!n2b19$E|3oh>%{&g9h_<St)O595(HQN;U{KLU+JejmMS4`zwo`!<B-%rf?wgzYaw&2+O5q|VKQC1n8XKdgXqi(Puf$V94%A$gzrPg1{qO)<;qpFR$lC2{R&IT>gw@94myFUYT=#rLvaqu4ntKKvc^Y>g$BJs&EHHF=ALTc}5KNqupR>kTzQYFuE@leEvBoVNq1&jI;oS?4h=nm{?Xvwn0T<%fv-#4hePpt2{*+jHnPs;4fgeI=B`-xS-0ANvdSf%1-aen@%sQ;8RAL(0byDdPY6hoGp%Fgo|$O?A2TeD00)Yg88^+Dk8&OF1D=YK?OWy=DE9_ta^6OX)wA>#uC%>0Rr7TGqTwf9l($E^H#ZN6%wBCLVA@-MWX*t$%YfSgv}4cF#aYTq9WO{E>aqy_?oA?=3Pvf9gNEB~qEUkJKjDaVyEJ#jlnxhWflc`(Cj2Z0@g&%(2BKQ2+i7+tJa7`iSYJHERs{Rj>JyZ->%b?DgOCnqXg=U+d>@Z6$PfxAcdNAHE-!TU(Nr>mXr1y{C)Dv;3ZH>WP{+milfd{fA3DI-@C`0u5yUp7Bt{XW3pck8FWT@4<SA=$J@xCq0<e<cx@`#4f$5MwCpEcgOXSP``_j{%R}r>4C{|_ioe!Z@*XK>mJHo!{yEBSWR!K1o1KNOOy-ie#$nr9Va;>W5q@n$*-<ib2+RL?w{sYsdAU{{7PcK9KUM$ocQxT^1JIxq;D_7uk!N?Vg2nx)yl8B7=HD}xF7k|fagVq6pEKCMo2swepPpXoK;zV)lKYjDf}vbMH+N<@vG&+94^GK;?h?@wGlSO{3=!aHtmoLmZHg}{lLZXtM-OpwM_bHes!<Zud@6q_wlLFi%(a`uX3B6fOY7JO7p8uEtbLdbhGpGt2|l5{HpP@B2O89m3#bVgl`|rKA(4R8g#)c7sszo%e^Yauhx-1V?Pynm|uy{bn8E!-gNcYAAW9rm1p?XqwiEdzj~;Yhg5=J<u0Wjc3Y2f{3_3x4V~8N{QN3rt(;qiU-gJef$NhWe&km@?i6|6qTV4x{P0rv)wR=Np)>kjGQaB7qABzXN$g{7k5GMRdqXAomE_V3@vG!<<ii7}%Kp@rxxCW1q|c)F@(#&k%&$V(5(|c3rN1rvTq?hsQ(N*tz0GjE-M*Umm9VKx=2t7flwSQ^+GK<<jZU}aK-WKcetzYVnv&dvVyKq%7**j{mL{dW<puav(wM%$+_9yxQ+0loWB(AAZ9i}?ntxY5ta+0-UJ6cS!n(B^=a8PogQ$<#!sCnOSDn2>5MI*eKm5v~UladnMfK?LXQKZL@T;86@v!})<&XSondIuS{HjyYF*qWkIrj4mzdF<V;`r5uTg7&UU#SG~nG5i%j2oh%7E4Zx|Mp?1qhX~!^YiknoIA!MZ1J3O{3_?{VdyWfu8?0PJWc+PCU5F;{OaUhnLn3b^^tgCe)Zr>;#Xz(RsQCUu)Z;|TKQG4aciLNdxd?B`PIPEe|x%%Y}cfY$oA?oSgzhFIxNSpM1JO1H;9e8Em#5D#@1EhSM5If5<03s>$Yq0dg#jVt0#uYy(;2Y`z3!?$gkS>5S{#uWGh_BI!XI>94wEn5?{JVeszuES1pflTn8e_F2h95K?{e$f>nGk=2!R2TR!E+&J=^`JnnFGB=mqO74oZVMtWfFlE}J>OQhbszS#6a{3>@8y^|)NIzPYay+dqm_|?J_rElIJ`Bg{%287RfhrjJSy%%(wrWeJpELz@}mEl*Z6DTjmi5{3=rAqJ7HNOum*JjlSzv^cA)xzcH=T{#|O}P-i%59+O%{b%y{A#(pLCW&0{<{`I^-5sAQI=ozDrgE<>wWAeW%*U--Fu+Do6GYn>faC}{Zd(e)#Ih3a6K!1Df6r0QiJ0DOz)ly(Zi+it4=%iLMPPuNq(hrdWzjIz^^*)9}Qi!i1Tgx?N7q~_}B{hRkzW{U~M-^^5F&eRl0e9-zj(L{6s2T_5aQ_v2MTyi%sH}`BiP%pZQgWyss~oUj-(uLs+cD4)d$W#3y^q&4cssJl6k(_*KryBT&vn)?v={aZtmio}XVmCq3IG^Q%_}i_a`;3`~{U)Uibq=%A+@ze;#76RJqgN`8}ab}g}QRrr-<zSI}yS8c@4%krzxtyE*5=^*=D0>5gz$xXF9j(eEA18!Ke=5w#|V1vnUOm5BpcF-%X5v-XFIKD2HUv*u+7~y63l_h18#C~xJ>_gXA$gesKEhax6{Ug6xE&V`Qel`31W@O_lDTCC-wWKo@ap%SHt1Y4*=2xlt;<p#zS9R`t25N1h{2ST2eXz7E)qj=v)e*T%)%lguYc5A1rgcs8E9K5FL~v}I>f~3-bNd2VM)&?D@+;+Dk%p-MU4EsknO8u4b*d`-O4%Qu3SX!~ex>ZqP9S>UipugU<!G@CNmb)l%6|N2goIxy*THGj+SfS0Qr`aKVc+_3P4Fw_`f4xK7fJt3ex>Y7d!o_%Q_kgA%H_;PROR`V@<*lM%J}_17r#;w(_#^I>HLcPvnhOoPO*=vBWIENf~Pw9m2yy9)@W{x^DAYow;5LyCjZj;m2%vcgQ(1`Ujx5VVfGK<5q_oIcjY7SYI74WD)Ce%{1Y0Q9HOF&2a$JGiC-zFcL+jN<5wyyb3AI#IZ_e7QjVfyNPRum#J+Ns6j87E_^*v$sjxf7!rSXN=khBRcJ?s*r-#)vzf$ha8xdU9v^x2f3XWTYu*^rQlV2(Cf)xnXJ6RQerBvgki1N-ex>b?I>k(D+{7MC@hhHhZ;5gL3Hl53_RQgZzD`h)665dZL<X1|M^dNe}dzIx^%09}Eq^j{N74F}Fknk(zoZbsjHP5e9WPTsmU-`Nw_?7a87DFBXt}6UW*&AqB-VU!Uzfvi?7D2zg>s)@Nf(1>{q_g8(ex;nd_fU*fnqMjZOGnY<koD){SIV(tFQP7;U#al@qv6XN!~K<Y`;$m>G_HtWDevfG2&`#dS$?IQPo$#Jb2ZMdlz(m>G9MdO5x-JlCyzh}`8OjfZ2CCp1FdSBU#ajGO~{VxehvIesZDNpgkLGw0XG6G`F9@{TZ74{^W{myuT(Iu5xiC7S1NM(VuZ@`D`hV(K}yOa74a)&8(NGMdZ$#tuPl+@H$$51tl?KGf^=qi`>X#i{7M^sbsd?whWV8?{OYF0)%yEEZTOX=+vZ;)ztV<ZW&iK;D{c6def!|5@GEWjRc^)nN*jLFd(PC#@+)ol)r6|?D{c7IMB!K3@T=^a=U3YBtCR^FYl2^C!>_{I-Sgk%SK9Ea9o7!#@+)olRd(h1l{Wlp=Qp`O7r)YmUu9o9ztV<Zb!sa<X86_ILC30-Uunayw$?nq(uQAc={f6{&abrLSJ}S~ex(h+$`XF14ZrGsm*2#THvFpdjSEc<(S~2Ots1}5hF?vr8o$zpU(IYary_o(4ZoT-ga7}PHvGyl$Np>MSK9Ea-15I4)P`SOcUfjl^DAxm)lCDd_4k9?@GGZFRVTmFhF|rl+V2Oo;aAzhue9M;*)`9vbT#oSZTOY_FPERouXH8&l{WmUW5xVR8-CUM?$wp$SK9Ea3031)+VHE1!mqU9SJ^esue9M;DI;p+_k-H-tMK;MRfS(^!>=68Pgj;-X~VC4g{#ixSK9EacMG?l%dfQISJ{>4SK9EaoqxFd=i*n|@T=@g=U3YBt4?)}aDQd^)!a?)iujc_{Hpt4UuF4~HvDR9&GRd5_|?{X4phXiwBc7#9lhKG7=GoO7gN*xN*jKa{p;XY+VHC^;aA%5tL_6bOs`@${A$TF?;3uk4ZmtzHGZWHznWN{UunayrkzDa{7M^sHS@(kSH!REhF{IjO)~sS8-C?j-1mQ#U;Q8UDCcz'))
CAPS=(1<<16,1<<18,1<<20,1<<22)
JOBS=[(ci,ti,DB,cap) for cap in CAPS for DB in (7,13) for ci in range(20) for ti in range(10)]
ROWS=[];_off=0
for ci,ti,DB,cap in JOBS:
    adds,lag2=struct.unpack('>II',_raw[_off:_off+8]);_off+=8
    capped,spawns=struct.unpack('>HH',_raw[_off:_off+4]);_off+=4
    ROWS.append(dict(ci=ci,ti=ti,DB=DB,cap=cap,adds=adds,lag2=lag2,capped=capped,spawns=spawns))
assert _off==len(_raw) and len(ROWS)==1600
def is_prime(n):
    if n<2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0: return n==q
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in (2,3,5,7,11,13):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def jac_mul(k,x,y,p):
    RX,RY,RZ=0,1,0
    for bit in bin(k)[2:]:
        if RZ:
            YY=RY*RY%p;S=4*RX*YY%p;M=3*RX*RX%p
            X3=(M*M-2*S)%p;Y3=(M*(S-X3)-8*YY*YY)%p;Z3=2*RY*RZ%p
            RX,RY,RZ=X3,Y3,Z3
        if bit=='1':
            if RZ==0: RX,RY,RZ=x,y,1
            else:
                Z1Z1=RZ*RZ%p;U2=x*Z1Z1%p;S2=y*RZ*Z1Z1%p
                H=(U2-RX)%p;Rr=(S2-RY)%p
                if H==0:
                    if Rr==0:
                        YY=RY*RY%p;S=4*RX*YY%p;M=3*RX*RX%p
                        X3=(M*M-2*S)%p;Y3=(M*(S-X3)-8*YY*YY)%p;Z3=2*RY*RZ%p
                        RX,RY,RZ=X3,Y3,Z3
                    else: RX,RY,RZ=0,1,0
                else:
                    HH=H*H%p;HHH=H*HH%p;X1HH=RX*HH%p
                    X3=(Rr*Rr-HHH-2*X1HH)%p;Y3=(Rr*(X1HH-X3)-RY*HHH)%p;Z3=RZ*H%p
                    RX,RY,RZ=X3,Y3,Z3
    if RZ==0: return None
    iz=pow(RZ,-1,p);iz2=iz*iz%p
    return (RX*iz2%p,RY*iz2*iz%p)
for p,b,r,px,py in CURVES:
    assert is_prime(p) and is_prime(r)
    assert (py*py-px**3-b)%p==0
    assert jac_mul(r,px,py,p) is None
targets=0
for ci in range(20):
    p,b,r,px,py=CURVES[ci]
    for ti in range(10):
        rng=random.Random(192300000+ci*1000+ti)
        n=rng.randrange(1,r-1)
        assert jac_mul(n,px,py,p) is not None
        targets+=1
def cell(DB,cap): return [r for r in ROWS if r['DB']==DB and r['cap']==cap]
def boot_ratio(num,den,seed):
    # paired (ci,ti) ratio of sums, cluster bootstrap over curves
    keys=sorted(num); ratio=sum(num[k] for k in keys)/sum(den[k] for k in keys)
    by={}
    for k in keys: by.setdefault(k[0],[]).append(k)
    rng=random.Random(seed); cis=list(by); vals=[]
    for _ in range(4000):
        ks=[]
        for _ in cis: ks+=by[rng.choice(cis)]
        vals.append(sum(num[k] for k in ks)/sum(den[k] for k in ks))
    vals.sort(); return ratio,[vals[100],vals[3899]]
out={"curves":20,"targets":targets,"runs":len(ROWS),"cells":{},"db_ratio":{},"cap_ratio_db7":{}}
for cap in CAPS:
    for DB in (7,13):
        c=cell(DB,cap)
        out["cells"][f"{cap}/{DB}"]={
            "n":len(c),"mean":round(st.mean([r['adds'] for r in c])),
            "median":round(st.median([r['adds'] for r in c])),
            "mean_sqrtr6":round(st.mean([r['adds']/math.sqrt(CURVES[r['ci']][2]/6) for r in c]),3),
            "median_sqrtr6":round(st.median([r['adds']/math.sqrt(CURVES[r['ci']][2]/6) for r in c]),3),
            "lag2_rate":round(sum(r['lag2'] for r in c)/sum(r['adds'] for r in c),6),
            "capped":sum(r['capped'] for r in c),"spawns":sum(r['spawns'] for r in c),
            "runs_with_cap":sum(1 for r in c if r['capped']>0)}
    lo={(r['ci'],r['ti']):r['adds'] for r in cell(7,cap)}
    hi={(r['ci'],r['ti']):r['adds'] for r in cell(13,cap)}
    ratio,ci=boot_ratio(hi,lo,200700+cap.bit_length())
    out["db_ratio"][str(cap)]={"ratio":round(ratio,4),"ci":[round(v,4) for v in ci]}
base={(r['ci'],r['ti']):r['adds'] for r in cell(7,1<<16)}
for cap in CAPS:
    cur={(r['ci'],r['ti']):r['adds'] for r in cell(7,cap)}
    ratio,ci=boot_ratio(cur,base,200800+cap.bit_length())
    out["cap_ratio_db7"][str(cap)]={"ratio":round(ratio,4),"ci":[round(v,4) for v in ci]}
print(json.dumps(out))
