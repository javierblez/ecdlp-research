#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8427:
Random prime-order curve MOV embedding degree k = ord_n(p) distribution.

The 400 distinct ordinary curves E_{a,b}: y^2 = x^3 + a*x + b over primes
p in [10000, 500000] below were selected by deterministic seeded sampling
(seed 84272026) from uniformly sampled primes in the range, accepting
nonsingular curves whose exact Legendre-symbol point count #E(F_p) is a
64-bit prime and with gcd(p,n)=1.  Five initially sampled primes landed on
anomalous curves #E=p (so p is divisible by n and ord_n(p) is undefined);
at those same sampled primes a deterministic replacement curve with prime
order n != p was selected.  The (p,a,b) triples are inline; this <60s
verifier recomputes for every curve, from scratch:
  - deterministic 64-bit primality of p;
  - exact Legendre symbol sum s = sum_x chi_p(x^3+a*x+b) via a per-prime
    quadratic-residue table and exact #E = p + 1 + s;
  - nonsingularity 4a^3+27b^2 != 0 mod p and ordinary/nonzero trace;
  - primality of n = #E via deterministic 64-bit Miller-Rabin;
  - complete trial-division factorization of n-1;
  - exact multiplicative order k = ord_n(p) (the MOV/Frey-Ruck embedding
    degree) by exact factor reduction and pow(p,k,n)=1 verification;
  - exact thresholds k^2 > n (k > n^{1/2}), k <= 20, and quantiles of
    k/(n-1).

It also constructs 10 explicit supersingular curves y^2=x^3+1 over primes
p == 2 (mod 3) spanning [10^4,5*10^5] (b=1), verifies exact #E=p+1 via
Legendre summation (zero trace), and verifies exact MOV embedding degree
k=2 from p^2 == 1 (mod p+1) and p != 1 (mod p+1).

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only;
no general o(sqrt(n)) ECDLP or cryptographic security claim.
"""
import json
import math

SEED = 84272026
RANGE_LO = 10000
RANGE_HI = 500000
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)

CURVE_TRIPLES = "415729:288833:78124;449171:372156:221941;107773:84168:100847;236111:98011:113990;13399:12497:643;139547:1470:67399;176087:100689:166704;350429:21020:146424;246473:210523:221347;68437:1311:48792;193003:66599:50156;17837:2747:2981;107171:1058:99714;403621:119342:86348;187687:52359:160282;278143:39837:181560;426233:330243:332671;466331:394800:226228;473939:12964:176482;133691:70132:35963;30347:20963:27742;35809:14281:15171;268757:237040:229298;348769:296218:292354;170899:135095:161996;311687:32664:258592;100523:38084:33582;333253:323986:21111;269069:164076:160955;128393:30367:72011;354799:136414:132048;440159:56828:327413;277427:162238:27034;219829:193259:147705;162823:32515:113617;422479:90855:6005;413887:228774:212367;249397:37738:227147;284023:86462:207875;105037:11911:4045;378793:194652:21015;130241:81139:74034;222877:148649:173823;232811:9906:113419;275371:54832:613;299479:264043:283115;106189:66083:81208;27109:24576:13393;288257:121056:157721;483829:137408:371355;125509:53872:65398;435317:391934:233527;336373:161552:334630;148669:56220:69548;254911:252014:174754;318287:303067:88167;465271:31739:312035;69001:65842:12146;140297:113158:98901;213641:174270:162958;353359:21434:82945;197891:166836:60532;344819:123905:129658;263129:61263:105185;204859:32639:162005;35923:8503:5273;207509:32941:85;477091:183371:440201;303703:5630:229434;270973:228737:74233;488287:218941:78690;68963:13644:35610;35083:28262:5466;86477:49268:32066;176849:1194:35871;203233:80081:116437;181301:148809:124357;493729:60562:265027;258109:256636:213644;308801:221272:299698;241337:101577:179982;428951:243528:184426;376063:97317:15780;32939:6862:17695;206641:41611:158665;390869:323223:108431;306503:298152:253174;378149:196175:193796;237203:110328:204267;188609:150648:180053;414311:261825:52098;373213:180242:153084;448057:394228:224071;419297:289192:374751;146191:79892:27976;16693:7409:8594;317783:205671:21390;321833:237402:44270;139241:10125:58716;169069:99058:94253;58757:55456:45669;323623:80084:70018;281833:103323:276515;327071:52767:176933;216751:165438:56378;274993:176408:68397;449851:69886:303485;397469:269498:299757;286973:39341:217721;310721:121686:97014;423749:74568:5695;365489:215479:205823;58897:53073:37968;297881:62891:201893;30577:20712:7498;89809:23972:36405;492319:427586:261928;481171:326494:347180;112603:97617:75465;240733:204535:186202;159073:83430:59746;140683:32634:81;41387:32023:4849;106487:33117:45611;487727:112304:18033;395687:252918:194088;268661:128356:14248;400721:104088:323474;62119:35514:59389;359137:83208:240005;344567:106574:245927;387529:167456:57162;23911:2916:6176;270701:60825:220458;392159:211296:44806;161039:892:45406;171637:31131:36653;213599:44571:16656;380867:120253:47692;108557:1905:34128;201121:19148:72556;167633:30746:48156;414763:34294:130261;479533:473280:447519;13613:9227:10373;492629:96333:254374;261169:52671:198502;82549:54476:49284;404449:94483:381215;46499:28892:25137;92717:66322:14484;442147:11216:124019;410299:181784:218801;94343:56595:89716;287731:37892:74691;150401:20036:5999;480647:371073:200957;86287:3540:29491;376889:102419:81652;400723:189864:309099;493027:310911:113626;230773:216861:205915;220291:55631:107484;42349:38977:24435;214531:40555:128093;343267:132636:310173;355559:291708:333363;111833:38556:8948;50497:32745:34055;101869:47472:79738;370793:348307:202938;442919:366656:86241;298691:198970:285456;54673:34965:30637;98347:2184:59977;80669:2388:11815;126683:126288:30039;189583:178507:157709;151553:15321:38509;104683:73774:54471;111949:98914:52894;366983:293466:342704;248401:42370:194664;64499:44311:45223;253763:252763:220988;169957:142054:84406;218509:161142:149727;77783:42762:36869;252313:168691:159670;355609:62359:280309;257711:4860:155804;85793:48655:78684;480379:368449:309245;190889:127617:138068;116539:1862:93143;243553:113648:25714;148171:99113:10322;20359:8791:14890;231331:161345:214371;105967:35506:15766;371941:190437:21699;212627:193130:98415;220901:157448:113714;183707:17033:174416;173137:24489:161974;307651:17128:105992;318407:86726:145048;79907:7889:75614;386777:220005:59677;497047:32177:403034;345263:274189:207399;198761:193038:121716;206813:166042:135003;313739:154214:192812;316937:36158:240662;21383:2925:2404;18131:9796:4602;391967:129163:138439;102673:3170:37214;28229:1157:19557;147047:99316:28938;344251:343219:304262;312553:286037:114587;450071:380909:58635;46471:15858:5226;16061:11081:3633;425387:86803:413089;233419:159375:226022;351397:320555:168475;35533:35162:10975;363683:264758:353685;284111:128602:13171;342421:90394:281427;140717:107088:2919;68059:12823:49241;109847:4184:21640;145687:10175:74183;96053:31026:22982;65269:44442:914;208687:166271:68942;40841:37713:37325;241979:173594:152056;288361:217994:52457;193751:144664:161357;415937:329142:31879;96643:79787:23917;393721:193747:201416;68371:26766:3955;95441:51200:92382;300109:212564:251541;431339:96420:7866;271181:232366:235607;55381:6237:27633;432961:391322:169095;461441:353750:222988;305297:34266:271980;488567:326840:140690;212981:72613:208242;49939:16479:21835;434243:377983:201716;59509:57322:54011;111443:22489:72209;411569:354036:5133;230999:71334:220354;374159:46562:322004;294311:243951:116742;163063:94175:56752;41351:10595:28433;131267:115046:128602;68279:41668:30276;58243:10752:47300;140281:123722:33404;455491:242561:421071;494783:29236:436590;453421:49668:226981;445747:199583:424830;121327:4071:57813;81547:44902:15204;165449:12670:84809;201667:50002:155815;10513:10360:6024;262321:11595:151625;72091:19908:58253;480989:282210:373874;446227:123573:23312;268811:101220:221485;178327:18375:38092;89363:8043:47758;13807:9471:9633;66107:22091:45273;198971:87884:13038;385289:117586:293834;240283:56239:86662;282011:66065:22658;93151:10639:76393;56923:11121:41884;133631:94851:5898;297809:102163:115445;250343:25825:129098;293099:131403:59390;84991:12895:81576;91631:48761:77606;291563:50757:216692;498599:149438:325113;183959:52999:175164;385079:377863:178881;349109:164538:50362;61879:40980:43265;271867:210747:118224;77369:45975:27489;330427:310860:199931;375901:53149:35113;103681:55185:55550;434939:249756:148724;13907:6886:1762;10211:2530:2931;68597:19709:3792;96827:48063:73999;246251:96178:192442;179897:147919:135409;138637:110594:39951;271927:13132:54744;275981:80299:80280;267521:138453:161482;281557:90532:18067;81883:25268:54599;56827:6468:45282;203909:162666:199914;324523:153509:279434;460013:295774:42139;384479:133670:42530;27551:20181:15834;433033:158995:168084;239947:24722:59065;431797:291187:326637;13043:11817:4921;175411:1231:73098;213329:62140:40355;57923:49099:56198;427243:140696:347377;103387:25168:84177;335557:316543:80632;87121:46597:54050;30059:19127:7387;167611:74727:79293;491527:239652:104547;166847:7117:118491;398863:298885:152843;429521:246074:9846;497473:449289:470113;363989:139443:363094;43049:4691:23977;39341:18859:37289;68683:9475:45244;164321:97569:122464;367699:23753:150263;486503:371307:477452;357653:207186:134617;343199:140442:119713;93937:18887:10147;477797:258952:390695;460709:280353:202618;128659:41552:28113;155663:111094:142031;99877:71441:46698;481067:304478:403622;265831:5099:195691;33347:2219:16491;281663:281204:86556;442903:213178:17836;227471:16593:14081;24049:22681:5298;34231:83:26790;318557:244027:294989;89897:6763:13818;206501:123734:182289;156347:135076:69626;201007:61577:88645;94427:42626:57388;42451:18692:902;179021:98578:116455;172153:138906:110028;71999:19504:18170;119689:110538:105929;99469:51495:49684;325081:99866:20049;427169:191669:158836;85889:29368:55908;334861:273901:49190;50873:31983:7902;250799:55978:10815;498611:340518:336215;352619:42537:168069;221497:65823:80635;222361:153209:60910;171671:91042:83450;121151:116827:4820;451249:409077:132584;148013:124012:55270;190823:97585:109054"

SUPERSINGULAR_PRIMES = [
    10007, 57041, 104003, 151007, 198017,
    245033, 292037, 339023, 386039, 433049,
]


def is_prime_64(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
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
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factorize(n):
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def legendre_trace(p, a, b):
    qr = bytearray(p)
    for y in range(1, (p - 1) // 2 + 1):
        qr[(y * y) % p] = 1
    s = 0
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v:
            s += 1 if qr[v] else -1
    return -s  # trace t = -sum chi


def exact_order_mod_prime(p, n, n_minus_1_factors):
    if p % n == 0:
        return 0
    order = n - 1
    for q in n_minus_1_factors:
        while order % q == 0 and pow(p, order // q, n) == 1:
            order //= q
    return order


def nearest_rank(sorted_vals, q):
    idx = int(math.ceil(q * len(sorted_vals))) - 1
    return sorted_vals[max(0, min(len(sorted_vals) - 1, idx))]


def main():
    violations = 0
    curves = []
    for item in CURVE_TRIPLES.split(";"):
        p_s, a_s, b_s = item.split(":")
        curves.append((int(p_s), int(a_s), int(b_s)))
    distinct_ok = len(curves) == 400 and len(set(curves)) == 400

    ratios = []
    k_gt_sqrt = 0
    k_le_20 = 0
    k_ge_n_over_log2sq = 0
    all_p_prime = True
    all_n_prime = True
    all_nonsingular = True
    all_ordinary = True
    all_factorization = True
    all_order_verified = True
    all_legendre_order_ok = True
    all_p_coprime_n = True

    for p, a, b in curves:
        p_prime = is_prime_64(p)
        if not p_prime:
            all_p_prime = False
            violations += 1
        disc = (4 * a * a * a + 27 * b * b) % p
        if disc == 0:
            all_nonsingular = False
            violations += 1
        t = legendre_trace(p, a, b)
        n = p + 1 - t
        if t == 0 or t % p == 0:
            all_ordinary = False
            violations += 1
        n_prime = is_prime_64(n)
        if not n_prime:
            all_n_prime = False
            violations += 1
        if p % n == 0:
            all_p_coprime_n = False
            violations += 1
        factors = factorize(n - 1)
        prod = 1
        for q, e in factors.items():
            prod *= q ** e
            if not is_prime_64(q):
                all_factorization = False
                violations += 1
        if prod != n - 1:
            all_factorization = False
            violations += 1
        k = exact_order_mod_prime(p, n, factors)
        if k <= 0 or pow(p, k, n) != 1:
            all_legendre_order_ok = False
            violations += 1
        for q in factors:
            if k % q == 0 and pow(p, k // q, n) == 1:
                all_order_verified = False
                violations += 1
        if not (RANGE_LO <= p <= RANGE_HI):
            violations += 1
        ratios.append(k / (n - 1))
        if k * k > n:
            k_gt_sqrt += 1
        if k <= 20:
            k_le_20 += 1
        if k * (math.log2(n) ** 2) >= n:
            k_ge_n_over_log2sq += 1

    ratios.sort()
    ncurves = len(curves)
    frac_gt_sqrt = k_gt_sqrt / ncurves
    frac_le_20 = k_le_20 / ncurves
    frac_ge_nlog2 = k_ge_n_over_log2sq / ncurves

    # Supersingular j=0 contrast curves: y^2=x^3+1 over p == 2 mod 3.
    supersing_ok = True
    supersing_p2_ok = True
    supersing_count = 0
    for p in SUPERSINGULAR_PRIMES:
        supersing_count += 1
        if not (is_prime_64(p) and p % 3 == 2):
            supersing_ok = False
            violations += 1
        t = legendre_trace(p, 0, 1)
        n = p + 1 - t
        if t != 0 or n != p + 1 or n <= 2:
            supersing_ok = False
            violations += 1
        if (p * p) % n != 1 or p % n == 1:
            supersing_p2_ok = False
            violations += 1
        # p == -1 mod (p+1) with n>2 gives exact multiplicative order 2.
        if p % n != n - 1:
            supersing_p2_ok = False
            violations += 1

    out = {
        "task_id": "T-8427",
        "sampling_seed": SEED,
        "range_lo": RANGE_LO,
        "range_hi": RANGE_HI,
        "curves_sampled": ncurves,
        "curves_distinct_ok": distinct_ok,
        "all_p_prime_ok": all_p_prime,
        "all_n_prime_ok": all_n_prime,
        "all_gcd_p_n_eq_1_ok": all_p_coprime_n,
        "all_nonsingular_ok": all_nonsingular,
        "all_ordinary_trace_nonzero_ok": all_ordinary,
        "all_legendre_order_computations_ok": all_legendre_order_ok,
        "all_n_minus_1_factorizations_ok": all_factorization,
        "all_mov_orders_exact_ok": all_order_verified,
        "count_k_gt_sqrt_n": k_gt_sqrt,
        "fraction_k_gt_sqrt_n": round(frac_gt_sqrt, 6),
        "count_k_le_20": k_le_20,
        "fraction_k_le_20": round(frac_le_20, 6),
        "count_k_ge_n_over_log2n_sq": k_ge_n_over_log2sq,
        "fraction_k_ge_n_over_log2n_sq": round(frac_ge_nlog2, 6),
        "quantile_k_over_nminus1_q50": round(nearest_rank(ratios, 0.5), 6),
        "quantile_k_over_nminus1_q90": round(nearest_rank(ratios, 0.9), 6),
        "quantile_k_over_nminus1_q95": round(nearest_rank(ratios, 0.95), 6),
        "quantile_k_over_nminus1_q99": round(nearest_rank(ratios, 0.99), 6),
        "min_k_over_nminus1": round(ratios[0], 6),
        "max_k_over_nminus1": round(ratios[-1], 6),
        "hypothesis_gt_sqrt_ge_95pct_ok": frac_gt_sqrt >= 0.95,
        "hypothesis_le_20_lt_0_5pct_ok": frac_le_20 < 0.005,
        "supersingular_curves_tested": supersing_count,
        "supersingular_all_order_p_plus_1_legendre_ok": supersing_ok,
        "supersingular_all_p2_eq_1_mod_n_ok": supersing_p2_ok,
        "supersingular_all_k_eq_2_ok": supersing_ok and supersing_p2_ok,
        "hypothesis_supported": (
            distinct_ok
            and all_p_prime
            and all_n_prime
            and all_p_coprime_n
            and all_nonsingular
            and all_ordinary
            and all_legendre_order_ok
            and all_factorization
            and all_order_verified
            and frac_gt_sqrt >= 0.95
            and frac_le_20 < 0.005
            and supersing_ok
            and supersing_p2_ok
            and violations == 0
        ),
        "violations": violations,
        "ok": violations == 0,
    }
    print("T-8427 MOV embedding-degree distribution verifier: 400 prime-order curves + 10 supersingular curves.")
    print(
        f"k>sqrt(n): {k_gt_sqrt}/{ncurves} = {frac_gt_sqrt:.6f}; "
        f"k<=20: {k_le_20}/{ncurves} = {frac_le_20:.6f}; "
        f"k>=n/log2(n)^2: {k_ge_n_over_log2sq}/{ncurves} = {frac_ge_nlog2:.6f}"
    )
    print(
        f"quantiles k/(n-1): q50={out['quantile_k_over_nminus1_q50']}, "
        f"q90={out['quantile_k_over_nminus1_q90']}, "
        f"q95={out['quantile_k_over_nminus1_q95']}, "
        f"q99={out['quantile_k_over_nminus1_q99']}, "
        f"max={out['max_k_over_nminus1']}"
    )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
