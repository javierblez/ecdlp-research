import Mathlib.Tactic.NormNum

namespace B70C_2

def p_jubjub : ℤ := 52435875175126190479447740508185965837690552500527637822603658699938581184513
def a_jubjub : ℤ := -1
def d_jubjub : ℤ := 19257038036680949359750312669786877991949435402254120286184196891950884077233
def gx_jubjub : ℤ := 8076246640662884909881801758704306714034609987455869804520522091855516602923
def gy_jubjub : ℤ := 13262374693698910701929044844600465831413122818447359594527400194675274060458
def x2_jubjub : ℤ := 29927994414980659866747158113976867771786823169860303107907009997724489194957
def y2_jubjub : ℤ := 462950763047385854792912911337076492277172577361226262929952084963852328241
def x6_jubjub : ℤ := 33227030221777490710068853687074321051209691081825063321040726419944992699697
def y6_jubjub : ℤ := 38837466634664543098556025294342129434176083501181844249531373652692076948779
def x7_jubjub : ℤ := 48221275125183893145840582936760315282837790232081549967399412516012150044703
def y7_jubjub : ℤ := 27268168097608886988572881467743815156050084741958874611405633236616759765488
def x8_jubjub : ℤ := 52363696936650001301287582521711853146588465673974699354184720335305084401224
def y8_jubjub : ℤ := 12024993157431732930272824407495979791132374572895036891122288541794509830761
def x11_jubjub : ℤ := 8489005941766114157001724650034876216787398582446652673064238544741738744641
def y11_jubjub : ℤ := 16436455783964635607598314210688987818952941708872589426054913223602748388868
def x12_jubjub : ℤ := 12404320578648943806908772229227406233204911383402157608293912519824446588858
def y12_jubjub : ℤ := 7400432285880155083830159462654847440651637297118534303526465832986078068926
def x13_jubjub : ℤ := 17212024921386407740693473751619831290488498904864453719353594547587162388146
def y13_jubjub : ℤ := 26899324552169533898174063312251286847411516698743602786518246380444759539238
def x14_jubjub : ℤ := 43300012511996379185208755640768909595307742205591168875868580012861915336620
def y14_jubjub : ℤ := 43541438966787698894726855833094335552607148229774119243092590428063443088420

theorem jubjub_3path_13g_and_14g_unified_edwards_cert :
    (a_jubjub * x13_jubjub ^ 2 + y13_jubjub ^ 2 - (1 + d_jubjub * x13_jubjub ^ 2 * y13_jubjub ^ 2)) % p_jubjub = 0 ∧
    (x13_jubjub * (1 + d_jubjub * gx_jubjub * x12_jubjub * gy_jubjub * y12_jubjub) - (gx_jubjub * y12_jubjub + gy_jubjub * x12_jubjub)) % p_jubjub = 0 ∧
    (y13_jubjub * (1 - d_jubjub * gx_jubjub * x12_jubjub * gy_jubjub * y12_jubjub) - (gy_jubjub * y12_jubjub - a_jubjub * gx_jubjub * x12_jubjub)) % p_jubjub = 0 ∧
    (x13_jubjub * (1 + d_jubjub * x2_jubjub * x11_jubjub * y2_jubjub * y11_jubjub) - (x2_jubjub * y11_jubjub + y2_jubjub * x11_jubjub)) % p_jubjub = 0 ∧
    (y13_jubjub * (1 - d_jubjub * x2_jubjub * x11_jubjub * y2_jubjub * y11_jubjub) - (y2_jubjub * y11_jubjub - a_jubjub * x2_jubjub * x11_jubjub)) % p_jubjub = 0 ∧
    (x13_jubjub * (1 + d_jubjub * x6_jubjub * x7_jubjub * y6_jubjub * y7_jubjub) - (x6_jubjub * y7_jubjub + y6_jubjub * x7_jubjub)) % p_jubjub = 0 ∧
    (y13_jubjub * (1 - d_jubjub * x6_jubjub * x7_jubjub * y6_jubjub * y7_jubjub) - (y6_jubjub * y7_jubjub - a_jubjub * x6_jubjub * x7_jubjub)) % p_jubjub = 0 ∧
    (a_jubjub * x14_jubjub ^ 2 + y14_jubjub ^ 2 - (1 + d_jubjub * x14_jubjub ^ 2 * y14_jubjub ^ 2)) % p_jubjub = 0 ∧
    (x14_jubjub * (1 + d_jubjub * x7_jubjub * x7_jubjub * y7_jubjub * y7_jubjub) - (x7_jubjub * y7_jubjub + y7_jubjub * x7_jubjub)) % p_jubjub = 0 ∧
    (y14_jubjub * (1 - d_jubjub * x7_jubjub * x7_jubjub * y7_jubjub * y7_jubjub) - (y7_jubjub * y7_jubjub - a_jubjub * x7_jubjub * x7_jubjub)) % p_jubjub = 0 ∧
    (x14_jubjub * (1 + d_jubjub * gx_jubjub * x13_jubjub * gy_jubjub * y13_jubjub) - (gx_jubjub * y13_jubjub + gy_jubjub * x13_jubjub)) % p_jubjub = 0 ∧
    (y14_jubjub * (1 - d_jubjub * gx_jubjub * x13_jubjub * gy_jubjub * y13_jubjub) - (gy_jubjub * y13_jubjub - a_jubjub * gx_jubjub * x13_jubjub)) % p_jubjub = 0 ∧
    (x14_jubjub * (1 + d_jubjub * x6_jubjub * x8_jubjub * y6_jubjub * y8_jubjub) - (x6_jubjub * y8_jubjub + y6_jubjub * x8_jubjub)) % p_jubjub = 0 ∧
    (y14_jubjub * (1 - d_jubjub * x6_jubjub * x8_jubjub * y6_jubjub * y8_jubjub) - (y6_jubjub * y8_jubjub - a_jubjub * x6_jubjub * x8_jubjub)) % p_jubjub = 0 := by
  unfold p_jubjub a_jubjub d_jubjub gx_jubjub gy_jubjub x2_jubjub y2_jubjub x6_jubjub y6_jubjub x7_jubjub y7_jubjub x8_jubjub y8_jubjub x11_jubjub y11_jubjub x12_jubjub y12_jubjub x13_jubjub y13_jubjub x14_jubjub y14_jubjub
  norm_num

def p_babyjubjub : ℤ := 21888242871839275222246405745257275088548364400416034343698204186575808495617
def a_babyjubjub : ℤ := 168700
def d_babyjubjub : ℤ := 168696
def gx_babyjubjub : ℤ := 5299619240641551281634865583518297030282874472190772894086521144482721001553
def gy_babyjubjub : ℤ := 16950150798460657717958625567821834550301663161624707787222815936182638968203
def x2_babyjubjub : ℤ := 10031262171927540148667355526369034398030886437092045105752248699557385197826
def y2_babyjubjub : ℤ := 633281375905621697187330766174974863687049529291089048651929454608812697683
def x6_babyjubjub : ℤ := 10483991165196995731760716870725509190315033255344071753161464961897900552628
def y6_babyjubjub : ℤ := 16822899191463256771813724222715007505997804748105685077895991386716774358231
def x7_babyjubjub : ℤ := 20092560661213339045022877747484245238324772779820628739268223482659246842641
def y7_babyjubjub : ℤ := 12112450042127193446189577552007703839818242727902437791835414514847797088033
def x8_babyjubjub : ℤ := 7582035475627193640797276505418002166691739036475590846121162698650004832581
def y8_babyjubjub : ℤ := 7801528930831391612913542953849263092120765287178679640990215688947513841260
def x11_babyjubjub : ℤ := 21605515851820432880964235241069234202284600780825340516808373216881770219365
def y11_babyjubjub : ℤ := 18856460861531942120859708048677603751294231190189224157283439874962410808705
def x12_babyjubjub : ℤ := 13745444942333935831105476262872495530232646590228527111681360848540626474828
def y12_babyjubjub : ℤ := 12593235468414968750242085888471035041062129592669413010808753916989521208231
def x13_babyjubjub : ℤ := 2645068156583085050795409844793952496341966587935372213947442411891928926825
def y13_babyjubjub : ℤ := 18721023485287444620535873833099074300132272004358512346950884094158923211889
def x14_babyjubjub : ℤ := 6271573312546148160329629673815240458676221818610765478794395550121752710497
def y14_babyjubjub : ℤ := 20729133862440981855920571719405839551572203482913253618619962546642052100217

theorem babyjubjub_3path_13g_and_14g_unified_edwards_cert :
    (a_babyjubjub * x13_babyjubjub ^ 2 + y13_babyjubjub ^ 2 - (1 + d_babyjubjub * x13_babyjubjub ^ 2 * y13_babyjubjub ^ 2)) % p_babyjubjub = 0 ∧
    (x13_babyjubjub * (1 + d_babyjubjub * gx_babyjubjub * x12_babyjubjub * gy_babyjubjub * y12_babyjubjub) - (gx_babyjubjub * y12_babyjubjub + gy_babyjubjub * x12_babyjubjub)) % p_babyjubjub = 0 ∧
    (y13_babyjubjub * (1 - d_babyjubjub * gx_babyjubjub * x12_babyjubjub * gy_babyjubjub * y12_babyjubjub) - (gy_babyjubjub * y12_babyjubjub - a_babyjubjub * gx_babyjubjub * x12_babyjubjub)) % p_babyjubjub = 0 ∧
    (x13_babyjubjub * (1 + d_babyjubjub * x2_babyjubjub * x11_babyjubjub * y2_babyjubjub * y11_babyjubjub) - (x2_babyjubjub * y11_babyjubjub + y2_babyjubjub * x11_babyjubjub)) % p_babyjubjub = 0 ∧
    (y13_babyjubjub * (1 - d_babyjubjub * x2_babyjubjub * x11_babyjubjub * y2_babyjubjub * y11_babyjubjub) - (y2_babyjubjub * y11_babyjubjub - a_babyjubjub * x2_babyjubjub * x11_babyjubjub)) % p_babyjubjub = 0 ∧
    (x13_babyjubjub * (1 + d_babyjubjub * x6_babyjubjub * x7_babyjubjub * y6_babyjubjub * y7_babyjubjub) - (x6_babyjubjub * y7_babyjubjub + y6_babyjubjub * x7_babyjubjub)) % p_babyjubjub = 0 ∧
    (y13_babyjubjub * (1 - d_babyjubjub * x6_babyjubjub * x7_babyjubjub * y6_babyjubjub * y7_babyjubjub) - (y6_babyjubjub * y7_babyjubjub - a_babyjubjub * x6_babyjubjub * x7_babyjubjub)) % p_babyjubjub = 0 ∧
    (a_babyjubjub * x14_babyjubjub ^ 2 + y14_babyjubjub ^ 2 - (1 + d_babyjubjub * x14_babyjubjub ^ 2 * y14_babyjubjub ^ 2)) % p_babyjubjub = 0 ∧
    (x14_babyjubjub * (1 + d_babyjubjub * x7_babyjubjub * x7_babyjubjub * y7_babyjubjub * y7_babyjubjub) - (x7_babyjubjub * y7_babyjubjub + y7_babyjubjub * x7_babyjubjub)) % p_babyjubjub = 0 ∧
    (y14_babyjubjub * (1 - d_babyjubjub * x7_babyjubjub * x7_babyjubjub * y7_babyjubjub * y7_babyjubjub) - (y7_babyjubjub * y7_babyjubjub - a_babyjubjub * x7_babyjubjub * x7_babyjubjub)) % p_babyjubjub = 0 ∧
    (x14_babyjubjub * (1 + d_babyjubjub * gx_babyjubjub * x13_babyjubjub * gy_babyjubjub * y13_babyjubjub) - (gx_babyjubjub * y13_babyjubjub + gy_babyjubjub * x13_babyjubjub)) % p_babyjubjub = 0 ∧
    (y14_babyjubjub * (1 - d_babyjubjub * gx_babyjubjub * x13_babyjubjub * gy_babyjubjub * y13_babyjubjub) - (gy_babyjubjub * y13_babyjubjub - a_babyjubjub * gx_babyjubjub * x13_babyjubjub)) % p_babyjubjub = 0 ∧
    (x14_babyjubjub * (1 + d_babyjubjub * x6_babyjubjub * x8_babyjubjub * y6_babyjubjub * y8_babyjubjub) - (x6_babyjubjub * y8_babyjubjub + y6_babyjubjub * x8_babyjubjub)) % p_babyjubjub = 0 ∧
    (y14_babyjubjub * (1 - d_babyjubjub * x6_babyjubjub * x8_babyjubjub * y6_babyjubjub * y8_babyjubjub) - (y6_babyjubjub * y8_babyjubjub - a_babyjubjub * x6_babyjubjub * x8_babyjubjub)) % p_babyjubjub = 0 := by
  unfold p_babyjubjub a_babyjubjub d_babyjubjub gx_babyjubjub gy_babyjubjub x2_babyjubjub y2_babyjubjub x6_babyjubjub y6_babyjubjub x7_babyjubjub y7_babyjubjub x8_babyjubjub y8_babyjubjub x11_babyjubjub y11_babyjubjub x12_babyjubjub y12_babyjubjub x13_babyjubjub y13_babyjubjub x14_babyjubjub y14_babyjubjub
  norm_num

end B70C_2
