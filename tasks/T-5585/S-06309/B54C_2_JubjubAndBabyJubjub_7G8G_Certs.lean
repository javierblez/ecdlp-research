import Mathlib.Tactic.NormNum

namespace B54C_2

def p_jubjub : ℤ := 52435875175126190479447740508185965837690552500527637822603658699938581184513
def a_jubjub : ℤ := -1
def d_jubjub : ℤ := 19257038036680949359750312669786877991949435402254120286184196891950884077233
def gx_jubjub : ℤ := 8076246640662884909881801758704306714034609987455869804520522091855516602923
def gy_jubjub : ℤ := 13262374693698910701929044844600465831413122818447359594527400194675274060458
def x2_jubjub : ℤ := 29927994414980659866747158113976867771786823169860303107907009997724489194957
def y2_jubjub : ℤ := 462950763047385854792912911337076492277172577361226262929952084963852328241
def x3_jubjub : ℤ := 45763976842262823160295807685326507554022491488280968540559802656136203717715
def y3_jubjub : ℤ := 28613822079681605882499475341323216283573790414551935851064205296797669937565
def x4_jubjub : ℤ := 32115573435314937928227076035681086916064300749612637821795269871776819204895
def y4_jubjub : ℤ := 1801272703800920695837479905177281238188941696380344796437716739095085778888
def x5_jubjub : ℤ := 40134466168188403712396453092328897984452658040457075574932724693722028011694
def y5_jubjub : ℤ := 37500573824998473681420982187479351988501722210924681659640667018284673357470
def x6_jubjub : ℤ := 33227030221777490710068853687074321051209691081825063321040726419944992699697
def y6_jubjub : ℤ := 38837466634664543098556025294342129434176083501181844249531373652692076948779
def x7_jubjub : ℤ := 48221275125183893145840582936760315282837790232081549967399412516012150044703
def y7_jubjub : ℤ := 27268168097608886988572881467743815156050084741958874611405633236616759765488
def x8_jubjub : ℤ := 52363696936650001301287582521711853146588465673974699354184720335305084401224
def y8_jubjub : ℤ := 12024993157431732930272824407495979791132374572895036891122288541794509830761

theorem jubjub_3path_7g_and_8g_cert :
    (x7_jubjub * (1 + d_jubjub * gx_jubjub * x6_jubjub * gy_jubjub * y6_jubjub) - (gx_jubjub * y6_jubjub + gy_jubjub * x6_jubjub)) % p_jubjub = 0 ∧
    (y7_jubjub * (1 - d_jubjub * gx_jubjub * x6_jubjub * gy_jubjub * y6_jubjub) - (gy_jubjub * y6_jubjub - a_jubjub * gx_jubjub * x6_jubjub)) % p_jubjub = 0 ∧
    (x7_jubjub * (1 + d_jubjub * x2_jubjub * x5_jubjub * y2_jubjub * y5_jubjub) - (x2_jubjub * y5_jubjub + y2_jubjub * x5_jubjub)) % p_jubjub = 0 ∧
    (y7_jubjub * (1 - d_jubjub * x2_jubjub * x5_jubjub * y2_jubjub * y5_jubjub) - (y2_jubjub * y5_jubjub - a_jubjub * x2_jubjub * x5_jubjub)) % p_jubjub = 0 ∧
    (x7_jubjub * (1 + d_jubjub * x3_jubjub * x4_jubjub * y3_jubjub * y4_jubjub) - (x3_jubjub * y4_jubjub + y3_jubjub * x4_jubjub)) % p_jubjub = 0 ∧
    (y7_jubjub * (1 - d_jubjub * x3_jubjub * x4_jubjub * y3_jubjub * y4_jubjub) - (y3_jubjub * y4_jubjub - a_jubjub * x3_jubjub * x4_jubjub)) % p_jubjub = 0 ∧
    (a_jubjub * x7_jubjub ^ 2 + y7_jubjub ^ 2 - (1 + d_jubjub * x7_jubjub ^ 2 * y7_jubjub ^ 2)) % p_jubjub = 0 ∧
    (x8_jubjub * (1 + d_jubjub * x4_jubjub ^ 2 * y4_jubjub ^ 2) - 2 * x4_jubjub * y4_jubjub) % p_jubjub = 0 ∧
    (y8_jubjub * (1 - d_jubjub * x4_jubjub ^ 2 * y4_jubjub ^ 2) - (y4_jubjub ^ 2 - a_jubjub * x4_jubjub ^ 2)) % p_jubjub = 0 ∧
    (x8_jubjub * (1 + d_jubjub * gx_jubjub * x7_jubjub * gy_jubjub * y7_jubjub) - (gx_jubjub * y7_jubjub + gy_jubjub * x7_jubjub)) % p_jubjub = 0 ∧
    (y8_jubjub * (1 - d_jubjub * gx_jubjub * x7_jubjub * gy_jubjub * y7_jubjub) - (gy_jubjub * y7_jubjub - a_jubjub * gx_jubjub * x7_jubjub)) % p_jubjub = 0 ∧
    (x8_jubjub * (1 + d_jubjub * x3_jubjub * x5_jubjub * y3_jubjub * y5_jubjub) - (x3_jubjub * y5_jubjub + y3_jubjub * x5_jubjub)) % p_jubjub = 0 ∧
    (y8_jubjub * (1 - d_jubjub * x3_jubjub * x5_jubjub * y3_jubjub * y5_jubjub) - (y3_jubjub * y5_jubjub - a_jubjub * x3_jubjub * x5_jubjub)) % p_jubjub = 0 ∧
    (a_jubjub * x8_jubjub ^ 2 + y8_jubjub ^ 2 - (1 + d_jubjub * x8_jubjub ^ 2 * y8_jubjub ^ 2)) % p_jubjub = 0 := by
  unfold p_jubjub a_jubjub d_jubjub gx_jubjub gy_jubjub x2_jubjub y2_jubjub x3_jubjub y3_jubjub x4_jubjub y4_jubjub x5_jubjub y5_jubjub x6_jubjub y6_jubjub x7_jubjub y7_jubjub x8_jubjub y8_jubjub
  norm_num

def p_babyjubjub : ℤ := 21888242871839275222246405745257275088548364400416034343698204186575808495617
def a_babyjubjub : ℤ := 168700
def d_babyjubjub : ℤ := 168696
def gx_babyjubjub : ℤ := 5299619240641551281634865583518297030282874472190772894086521144482721001553
def gy_babyjubjub : ℤ := 16950150798460657717958625567821834550301663161624707787222815936182638968203
def x2_babyjubjub : ℤ := 10031262171927540148667355526369034398030886437092045105752248699557385197826
def y2_babyjubjub : ℤ := 633281375905621697187330766174974863687049529291089048651929454608812697683
def x3_babyjubjub : ℤ := 2763488322167937039616325905516046217694264098671987087929565332380420898366
def y3_babyjubjub : ℤ := 15305195750036305661220525648961313310481046260814497672243197092298550508693
def x4_babyjubjub : ℤ := 12252886604826192316928789929706397349846234911198931249025449955069330867144
def y4_babyjubjub : ℤ := 1286140751908834028607023759717162073146610688084909004843365841635476459484
def x5_babyjubjub : ℤ := 11480966271046430430613841218147196773252373073876138147006741179837832100836
def y5_babyjubjub : ℤ := 15148236048131954717802795400425086368006776860859772698778589175317365693546
def x6_babyjubjub : ℤ := 10483991165196995731760716870725509190315033255344071753161464961897900552628
def y6_babyjubjub : ℤ := 16822899191463256771813724222715007505997804748105685077895991386716774358231
def x7_babyjubjub : ℤ := 20092560661213339045022877747484245238324772779820628739268223482659246842641
def y7_babyjubjub : ℤ := 12112450042127193446189577552007703839818242727902437791835414514847797088033
def x8_babyjubjub : ℤ := 7582035475627193640797276505418002166691739036475590846121162698650004832581
def y8_babyjubjub : ℤ := 7801528930831391612913542953849263092120765287178679640990215688947513841260

theorem babyjubjub_3path_7g_and_8g_cert :
    (x7_babyjubjub * (1 + d_babyjubjub * gx_babyjubjub * x6_babyjubjub * gy_babyjubjub * y6_babyjubjub) - (gx_babyjubjub * y6_babyjubjub + gy_babyjubjub * x6_babyjubjub)) % p_babyjubjub = 0 ∧
    (y7_babyjubjub * (1 - d_babyjubjub * gx_babyjubjub * x6_babyjubjub * gy_babyjubjub * y6_babyjubjub) - (gy_babyjubjub * y6_babyjubjub - a_babyjubjub * gx_babyjubjub * x6_babyjubjub)) % p_babyjubjub = 0 ∧
    (x7_babyjubjub * (1 + d_babyjubjub * x2_babyjubjub * x5_babyjubjub * y2_babyjubjub * y5_babyjubjub) - (x2_babyjubjub * y5_babyjubjub + y2_babyjubjub * x5_babyjubjub)) % p_babyjubjub = 0 ∧
    (y7_babyjubjub * (1 - d_babyjubjub * x2_babyjubjub * x5_babyjubjub * y2_babyjubjub * y5_babyjubjub) - (y2_babyjubjub * y5_babyjubjub - a_babyjubjub * x2_babyjubjub * x5_babyjubjub)) % p_babyjubjub = 0 ∧
    (x7_babyjubjub * (1 + d_babyjubjub * x3_babyjubjub * x4_babyjubjub * y3_babyjubjub * y4_babyjubjub) - (x3_babyjubjub * y4_babyjubjub + y3_babyjubjub * x4_babyjubjub)) % p_babyjubjub = 0 ∧
    (y7_babyjubjub * (1 - d_babyjubjub * x3_babyjubjub * x4_babyjubjub * y3_babyjubjub * y4_babyjubjub) - (y3_babyjubjub * y4_babyjubjub - a_babyjubjub * x3_babyjubjub * x4_babyjubjub)) % p_babyjubjub = 0 ∧
    (a_babyjubjub * x7_babyjubjub ^ 2 + y7_babyjubjub ^ 2 - (1 + d_babyjubjub * x7_babyjubjub ^ 2 * y7_babyjubjub ^ 2)) % p_babyjubjub = 0 ∧
    (x8_babyjubjub * (1 + d_babyjubjub * x4_babyjubjub ^ 2 * y4_babyjubjub ^ 2) - 2 * x4_babyjubjub * y4_babyjubjub) % p_babyjubjub = 0 ∧
    (y8_babyjubjub * (1 - d_babyjubjub * x4_babyjubjub ^ 2 * y4_babyjubjub ^ 2) - (y4_babyjubjub ^ 2 - a_babyjubjub * x4_babyjubjub ^ 2)) % p_babyjubjub = 0 ∧
    (x8_babyjubjub * (1 + d_babyjubjub * gx_babyjubjub * x7_babyjubjub * gy_babyjubjub * y7_babyjubjub) - (gx_babyjubjub * y7_babyjubjub + gy_babyjubjub * x7_babyjubjub)) % p_babyjubjub = 0 ∧
    (y8_babyjubjub * (1 - d_babyjubjub * gx_babyjubjub * x7_babyjubjub * gy_babyjubjub * y7_babyjubjub) - (gy_babyjubjub * y7_babyjubjub - a_babyjubjub * gx_babyjubjub * x7_babyjubjub)) % p_babyjubjub = 0 ∧
    (x8_babyjubjub * (1 + d_babyjubjub * x3_babyjubjub * x5_babyjubjub * y3_babyjubjub * y5_babyjubjub) - (x3_babyjubjub * y5_babyjubjub + y3_babyjubjub * x5_babyjubjub)) % p_babyjubjub = 0 ∧
    (y8_babyjubjub * (1 - d_babyjubjub * x3_babyjubjub * x5_babyjubjub * y3_babyjubjub * y5_babyjubjub) - (y3_babyjubjub * y5_babyjubjub - a_babyjubjub * x3_babyjubjub * x5_babyjubjub)) % p_babyjubjub = 0 ∧
    (a_babyjubjub * x8_babyjubjub ^ 2 + y8_babyjubjub ^ 2 - (1 + d_babyjubjub * x8_babyjubjub ^ 2 * y8_babyjubjub ^ 2)) % p_babyjubjub = 0 := by
  unfold p_babyjubjub a_babyjubjub d_babyjubjub gx_babyjubjub gy_babyjubjub x2_babyjubjub y2_babyjubjub x3_babyjubjub y3_babyjubjub x4_babyjubjub y4_babyjubjub x5_babyjubjub y5_babyjubjub x6_babyjubjub y6_babyjubjub x7_babyjubjub y7_babyjubjub x8_babyjubjub y8_babyjubjub
  norm_num

end B54C_2
