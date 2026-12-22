import Mathlib.Tactic.NormNum

namespace B65C_2

def p_jubjub : ℤ := 52435875175126190479447740508185965837690552500527637822603658699938581184513
def a_jubjub : ℤ := -1
def d_jubjub : ℤ := 19257038036680949359750312669786877991949435402254120286184196891950884077233
def gx_jubjub : ℤ := 8076246640662884909881801758704306714034609987455869804520522091855516602923
def gy_jubjub : ℤ := 13262374693698910701929044844600465831413122818447359594527400194675274060458
def x2_jubjub : ℤ := 29927994414980659866747158113976867771786823169860303107907009997724489194957
def y2_jubjub : ℤ := 462950763047385854792912911337076492277172577361226262929952084963852328241
def x5_jubjub : ℤ := 40134466168188403712396453092328897984452658040457075574932724693722028011694
def y5_jubjub : ℤ := 37500573824998473681420982187479351988501722210924681659640667018284673357470
def x6_jubjub : ℤ := 33227030221777490710068853687074321051209691081825063321040726419944992699697
def y6_jubjub : ℤ := 38837466634664543098556025294342129434176083501181844249531373652692076948779
def x7_jubjub : ℤ := 48221275125183893145840582936760315282837790232081549967399412516012150044703
def y7_jubjub : ℤ := 27268168097608886988572881467743815156050084741958874611405633236616759765488
def x9_jubjub : ℤ := 9883800783339057865308188883330845950682549933033898425810163389733323156570
def y9_jubjub : ℤ := 27491530210718976400927993625238256587436752859847842492932143104014611541956
def x10_jubjub : ℤ := 40096665076007671139079487235540580814765967615256216718630736156704202901930
def y10_jubjub : ℤ := 35360366656048815455266453138261419257801732477986263371234976296337863962247
def x11_jubjub : ℤ := 8489005941766114157001724650034876216787398582446652673064238544741738744641
def y11_jubjub : ℤ := 16436455783964635607598314210688987818952941708872589426054913223602748388868
def x12_jubjub : ℤ := 12404320578648943806908772229227406233204911383402157608293912519824446588858
def y12_jubjub : ℤ := 7400432285880155083830159462654847440651637297118534303526465832986078068926

theorem jubjub_3path_11g_and_12g_unified_edwards_cert :
    (x11_jubjub * (1 + d_jubjub * gx_jubjub * x10_jubjub * gy_jubjub * y10_jubjub)) % p_jubjub = (gx_jubjub * y10_jubjub + gy_jubjub * x10_jubjub) % p_jubjub ∧
    (y11_jubjub * (1 - d_jubjub * gx_jubjub * x10_jubjub * gy_jubjub * y10_jubjub)) % p_jubjub = (gy_jubjub * y10_jubjub - a_jubjub * gx_jubjub * x10_jubjub) % p_jubjub ∧
    (x11_jubjub * (1 + d_jubjub * x2_jubjub * x9_jubjub * y2_jubjub * y9_jubjub)) % p_jubjub = (x2_jubjub * y9_jubjub + y2_jubjub * x9_jubjub) % p_jubjub ∧
    (y11_jubjub * (1 - d_jubjub * x2_jubjub * x9_jubjub * y2_jubjub * y9_jubjub)) % p_jubjub = (y2_jubjub * y9_jubjub - a_jubjub * x2_jubjub * x9_jubjub) % p_jubjub ∧
    (x11_jubjub * (1 + d_jubjub * x5_jubjub * x6_jubjub * y5_jubjub * y6_jubjub)) % p_jubjub = (x5_jubjub * y6_jubjub + y5_jubjub * x6_jubjub) % p_jubjub ∧
    (y11_jubjub * (1 - d_jubjub * x5_jubjub * x6_jubjub * y5_jubjub * y6_jubjub)) % p_jubjub = (y5_jubjub * y6_jubjub - a_jubjub * x5_jubjub * x6_jubjub) % p_jubjub ∧
    (a_jubjub * x11_jubjub ^ 2 + y11_jubjub ^ 2) % p_jubjub = (1 + d_jubjub * x11_jubjub ^ 2 * y11_jubjub ^ 2) % p_jubjub ∧
    (x12_jubjub * (1 + d_jubjub * x6_jubjub ^ 2 * y6_jubjub ^ 2)) % p_jubjub = (2 * x6_jubjub * y6_jubjub) % p_jubjub ∧
    (y12_jubjub * (1 - d_jubjub * x6_jubjub ^ 2 * y6_jubjub ^ 2)) % p_jubjub = (y6_jubjub ^ 2 - a_jubjub * x6_jubjub ^ 2) % p_jubjub ∧
    (x12_jubjub * (1 + d_jubjub * gx_jubjub * x11_jubjub * gy_jubjub * y11_jubjub)) % p_jubjub = (gx_jubjub * y11_jubjub + gy_jubjub * x11_jubjub) % p_jubjub ∧
    (y12_jubjub * (1 - d_jubjub * gx_jubjub * x11_jubjub * gy_jubjub * y11_jubjub)) % p_jubjub = (gy_jubjub * y11_jubjub - a_jubjub * gx_jubjub * x11_jubjub) % p_jubjub ∧
    (x12_jubjub * (1 + d_jubjub * x5_jubjub * x7_jubjub * y5_jubjub * y7_jubjub)) % p_jubjub = (x5_jubjub * y7_jubjub + y5_jubjub * x7_jubjub) % p_jubjub ∧
    (y12_jubjub * (1 - d_jubjub * x5_jubjub * x7_jubjub * y5_jubjub * y7_jubjub)) % p_jubjub = (y5_jubjub * y7_jubjub - a_jubjub * x5_jubjub * x7_jubjub) % p_jubjub ∧
    (a_jubjub * x12_jubjub ^ 2 + y12_jubjub ^ 2) % p_jubjub = (1 + d_jubjub * x12_jubjub ^ 2 * y12_jubjub ^ 2) % p_jubjub := by
  unfold p_jubjub a_jubjub d_jubjub gx_jubjub gy_jubjub x2_jubjub y2_jubjub x5_jubjub y5_jubjub x6_jubjub y6_jubjub x7_jubjub y7_jubjub x9_jubjub y9_jubjub x10_jubjub y10_jubjub x11_jubjub y11_jubjub x12_jubjub y12_jubjub
  norm_num

def p_babyjubjub : ℤ := 21888242871839275222246405745257275088548364400416034343698204186575808495617
def a_babyjubjub : ℤ := 168700
def d_babyjubjub : ℤ := 168696
def gx_babyjubjub : ℤ := 5299619240641551281634865583518297030282874472190772894086521144482721001553
def gy_babyjubjub : ℤ := 16950150798460657717958625567821834550301663161624707787222815936182638968203
def x2_babyjubjub : ℤ := 10031262171927540148667355526369034398030886437092045105752248699557385197826
def y2_babyjubjub : ℤ := 633281375905621697187330766174974863687049529291089048651929454608812697683
def x5_babyjubjub : ℤ := 11480966271046430430613841218147196773252373073876138147006741179837832100836
def y5_babyjubjub : ℤ := 15148236048131954717802795400425086368006776860859772698778589175317365693546
def x6_babyjubjub : ℤ := 10483991165196995731760716870725509190315033255344071753161464961897900552628
def y6_babyjubjub : ℤ := 16822899191463256771813724222715007505997804748105685077895991386716774358231
def x7_babyjubjub : ℤ := 20092560661213339045022877747484245238324772779820628739268223482659246842641
def y7_babyjubjub : ℤ := 12112450042127193446189577552007703839818242727902437791835414514847797088033
def x9_babyjubjub : ℤ := 4705897243203718691035604313913899717760209962238015362153877735592901317263
def y9_babyjubjub : ℤ := 11533909001000295577818857040682494493436124051895563619976413559559984357704
def x10_babyjubjub : ℤ := 153240920024090527149238595127650983736082984617707450012091413752625486998
def y10_babyjubjub : ℤ := 4020276081434545615309760015178511782232038136121596626881988383789905359767
def x11_babyjubjub : ℤ := 21605515851820432880964235241069234202284600780825340516808373216881770219365
def y11_babyjubjub : ℤ := 18856460861531942120859708048677603751294231190189224157283439874962410808705
def x12_babyjubjub : ℤ := 13745444942333935831105476262872495530232646590228527111681360848540626474828
def y12_babyjubjub : ℤ := 12593235468414968750242085888471035041062129592669413010808753916989521208231

theorem babyjubjub_3path_11g_and_12g_unified_edwards_cert :
    (x11_babyjubjub * (1 + d_babyjubjub * gx_babyjubjub * x10_babyjubjub * gy_babyjubjub * y10_babyjubjub)) % p_babyjubjub = (gx_babyjubjub * y10_babyjubjub + gy_babyjubjub * x10_babyjubjub) % p_babyjubjub ∧
    (y11_babyjubjub * (1 - d_babyjubjub * gx_babyjubjub * x10_babyjubjub * gy_babyjubjub * y10_babyjubjub)) % p_babyjubjub = (gy_babyjubjub * y10_babyjubjub - a_babyjubjub * gx_babyjubjub * x10_babyjubjub) % p_babyjubjub ∧
    (x11_babyjubjub * (1 + d_babyjubjub * x2_babyjubjub * x9_babyjubjub * y2_babyjubjub * y9_babyjubjub)) % p_babyjubjub = (x2_babyjubjub * y9_babyjubjub + y2_babyjubjub * x9_babyjubjub) % p_babyjubjub ∧
    (y11_babyjubjub * (1 - d_babyjubjub * x2_babyjubjub * x9_babyjubjub * y2_babyjubjub * y9_babyjubjub)) % p_babyjubjub = (y2_babyjubjub * y9_babyjubjub - a_babyjubjub * x2_babyjubjub * x9_babyjubjub) % p_babyjubjub ∧
    (x11_babyjubjub * (1 + d_babyjubjub * x5_babyjubjub * x6_babyjubjub * y5_babyjubjub * y6_babyjubjub)) % p_babyjubjub = (x5_babyjubjub * y6_babyjubjub + y5_babyjubjub * x6_babyjubjub) % p_babyjubjub ∧
    (y11_babyjubjub * (1 - d_babyjubjub * x5_babyjubjub * x6_babyjubjub * y5_babyjubjub * y6_babyjubjub)) % p_babyjubjub = (y5_babyjubjub * y6_babyjubjub - a_babyjubjub * x5_babyjubjub * x6_babyjubjub) % p_babyjubjub ∧
    (a_babyjubjub * x11_babyjubjub ^ 2 + y11_babyjubjub ^ 2) % p_babyjubjub = (1 + d_babyjubjub * x11_babyjubjub ^ 2 * y11_babyjubjub ^ 2) % p_babyjubjub ∧
    (x12_babyjubjub * (1 + d_babyjubjub * x6_babyjubjub ^ 2 * y6_babyjubjub ^ 2)) % p_babyjubjub = (2 * x6_babyjubjub * y6_babyjubjub) % p_babyjubjub ∧
    (y12_babyjubjub * (1 - d_babyjubjub * x6_babyjubjub ^ 2 * y6_babyjubjub ^ 2)) % p_babyjubjub = (y6_babyjubjub ^ 2 - a_babyjubjub * x6_babyjubjub ^ 2) % p_babyjubjub ∧
    (x12_babyjubjub * (1 + d_babyjubjub * gx_babyjubjub * x11_babyjubjub * gy_babyjubjub * y11_babyjubjub)) % p_babyjubjub = (gx_babyjubjub * y11_babyjubjub + gy_babyjubjub * x11_babyjubjub) % p_babyjubjub ∧
    (y12_babyjubjub * (1 - d_babyjubjub * gx_babyjubjub * x11_babyjubjub * gy_babyjubjub * y11_babyjubjub)) % p_babyjubjub = (gy_babyjubjub * y11_babyjubjub - a_babyjubjub * gx_babyjubjub * x11_babyjubjub) % p_babyjubjub ∧
    (x12_babyjubjub * (1 + d_babyjubjub * x5_babyjubjub * x7_babyjubjub * y5_babyjubjub * y7_babyjubjub)) % p_babyjubjub = (x5_babyjubjub * y7_babyjubjub + y5_babyjubjub * x7_babyjubjub) % p_babyjubjub ∧
    (y12_babyjubjub * (1 - d_babyjubjub * x5_babyjubjub * x7_babyjubjub * y5_babyjubjub * y7_babyjubjub)) % p_babyjubjub = (y5_babyjubjub * y7_babyjubjub - a_babyjubjub * x5_babyjubjub * x7_babyjubjub) % p_babyjubjub ∧
    (a_babyjubjub * x12_babyjubjub ^ 2 + y12_babyjubjub ^ 2) % p_babyjubjub = (1 + d_babyjubjub * x12_babyjubjub ^ 2 * y12_babyjubjub ^ 2) % p_babyjubjub := by
  unfold p_babyjubjub a_babyjubjub d_babyjubjub gx_babyjubjub gy_babyjubjub x2_babyjubjub y2_babyjubjub x5_babyjubjub y5_babyjubjub x6_babyjubjub y6_babyjubjub x7_babyjubjub y7_babyjubjub x9_babyjubjub y9_babyjubjub x10_babyjubjub y10_babyjubjub x11_babyjubjub y11_babyjubjub x12_babyjubjub y12_babyjubjub
  norm_num

end B65C_2
