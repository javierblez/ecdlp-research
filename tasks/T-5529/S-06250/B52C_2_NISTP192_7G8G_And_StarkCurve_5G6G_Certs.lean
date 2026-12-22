import Mathlib.Tactic.NormNum

namespace B52C_2

def p_nist_p192 : ℤ := 6277101735386680763835789423207666416083908700390324961279
def a_nist_p192 : ℤ := -3
def b_nist_p192 : ℤ := 2455155546008943817740293915197451784769108058161191238065
def gx_nist_p192 : ℤ := 602046282375688656758213480587526111916698976636884684818
def gy_nist_p192 : ℤ := 174050332293622031404857552280219410364023488927386650641
def x2_nist_p192 : ℤ := 5369744403678710563432458361254544170966096384586764429448
def y2_nist_p192 : ℤ := 5429234379789071039750654906915254128254326554272718558123
def x3_nist_p192 : ℤ := 2915109630280678890720206779706963455590627465886103135194
def y3_nist_p192 : ℤ := 2946626711558792003980654088990112021985937607003425539581
def x4_nist_p192 : ℤ := 1305994880430903997305943738697779408316929565234787837114
def y4_nist_p192 : ℤ := 3981863977451150342116987835776121688410789618551673306674
def x5_nist_p192 : ℤ := 410283251116784874018993562136566870110676706936762660240
def y5_nist_p192 : ℤ := 1206654674899825246688205669651974202006189255452737318561
def x6_nist_p192 : ℤ := 4008504146453526025173196900303594155799995627910231899946
def y6_nist_p192 : ℤ := 3263759301305176906990806636587838100022690095020155627760
def l7a_nist_p192 : ℤ := 134440896701588198474389730639356759181145872152586791942
def l7b_nist_p192 : ℤ := 2716113717808964692228422963349899141713487498731754985714
def l7c_nist_p192 : ℤ := 1276660539833289117996378270611028591332701335822526075180
def x7_nist_p192 : ℤ := 3473339081378406123852871299395262476289672479707038350589
def y7_nist_p192 : ℤ := 2152713176906603604200842901176476029776544337891569565621
def l8a_nist_p192 : ℤ := 4831461257031901618814035489977740864619606542042938691512
def l8b_nist_p192 : ℤ := 2378081032251346210312626566782432041545745830625721326256
def x8_nist_p192 : ℤ := 1167950611014894512313033362696697441497340081390841490910
def y8_nist_p192 : ℤ := 4002177906111215127148483369584652296488769677804145538752

theorem nist_p192_3path_7g_and_8g_cert :
    ((x6_nist_p192 - gx_nist_p192) * l7a_nist_p192) % p_nist_p192 = (y6_nist_p192 - gy_nist_p192) % p_nist_p192 ∧
    x7_nist_p192 = (l7a_nist_p192 ^ 2 - gx_nist_p192 - x6_nist_p192) % p_nist_p192 ∧
    y7_nist_p192 = (l7a_nist_p192 * (gx_nist_p192 - x7_nist_p192) - gy_nist_p192) % p_nist_p192 ∧
    ((x5_nist_p192 - x2_nist_p192) * l7b_nist_p192) % p_nist_p192 = (y5_nist_p192 - y2_nist_p192) % p_nist_p192 ∧
    x7_nist_p192 = (l7b_nist_p192 ^ 2 - x2_nist_p192 - x5_nist_p192) % p_nist_p192 ∧
    y7_nist_p192 = (l7b_nist_p192 * (x2_nist_p192 - x7_nist_p192) - y2_nist_p192) % p_nist_p192 ∧
    ((x4_nist_p192 - x3_nist_p192) * l7c_nist_p192) % p_nist_p192 = (y4_nist_p192 - y3_nist_p192) % p_nist_p192 ∧
    x7_nist_p192 = (l7c_nist_p192 ^ 2 - x3_nist_p192 - x4_nist_p192) % p_nist_p192 ∧
    y7_nist_p192 = (l7c_nist_p192 * (x3_nist_p192 - x7_nist_p192) - y3_nist_p192) % p_nist_p192 ∧
    y7_nist_p192 ^ 2 % p_nist_p192 = (x7_nist_p192 ^ 3 + a_nist_p192 * x7_nist_p192 + b_nist_p192) % p_nist_p192 ∧
    (2 * y4_nist_p192 * l8a_nist_p192) % p_nist_p192 = (3 * x4_nist_p192 ^ 2 + a_nist_p192) % p_nist_p192 ∧
    x8_nist_p192 = (l8a_nist_p192 ^ 2 - 2 * x4_nist_p192) % p_nist_p192 ∧
    y8_nist_p192 = (l8a_nist_p192 * (x4_nist_p192 - x8_nist_p192) - y4_nist_p192) % p_nist_p192 ∧
    ((x7_nist_p192 - gx_nist_p192) * l8b_nist_p192) % p_nist_p192 = (y7_nist_p192 - gy_nist_p192) % p_nist_p192 ∧
    x8_nist_p192 = (l8b_nist_p192 ^ 2 - gx_nist_p192 - x7_nist_p192) % p_nist_p192 ∧
    y8_nist_p192 = (l8b_nist_p192 * (gx_nist_p192 - x8_nist_p192) - gy_nist_p192) % p_nist_p192 ∧
    y8_nist_p192 ^ 2 % p_nist_p192 = (x8_nist_p192 ^ 3 + a_nist_p192 * x8_nist_p192 + b_nist_p192) % p_nist_p192 := by
  unfold p_nist_p192 a_nist_p192 b_nist_p192 gx_nist_p192 gy_nist_p192 x2_nist_p192 y2_nist_p192 x3_nist_p192 y3_nist_p192 x4_nist_p192 y4_nist_p192 x5_nist_p192 y5_nist_p192 x6_nist_p192 y6_nist_p192 l7a_nist_p192 l7b_nist_p192 l7c_nist_p192 x7_nist_p192 y7_nist_p192 l8a_nist_p192 l8b_nist_p192 x8_nist_p192 y8_nist_p192
  norm_num

def p_starkcurve : ℤ := 3618502788666131213697322783095070105623107215331596699973092056135872020481
def a_starkcurve : ℤ := 1
def b_starkcurve : ℤ := 3141592653589793238462643383279502884197169399375105820974944592307816406665
def gx_starkcurve : ℤ := 874739451078007766457464989774322083649278607533249481151382481072868806602
def gy_starkcurve : ℤ := 152666792071518830868575557812948353041420400780739481342941381225525861407
def x2_starkcurve : ℤ := 3324833730090626974525872402899302150520188025637965566623476530814354734325
def y2_starkcurve : ℤ := 3147007486456030910661996439995670279305852583596209647900952752170983517249
def x3_starkcurve : ℤ := 1839793652349538280924927302501143912227271479439798783640887258675143576352
def y3_starkcurve : ℤ := 3564972295958783757568195431080951091358810058262272733141798511604612925062
def x4_starkcurve : ℤ := 296568192680735721663075531306405401515803196637037431012739700151231900092
def y4_starkcurve : ℤ := 2496008012906462030584867856951610048657271546413643307709739611216909709750
def l5a_starkcurve : ℤ := 2966103606689842128037823739910584860858454750741219946074145552890781641562
def l5b_starkcurve : ℤ := 120366390627179457481247682924058452800749014197397022528264373827951414323
def x5_starkcurve : ℤ := 3406946075390113347849186141614382943859026331139362801098460541807050012492
def y5_starkcurve : ℤ := 553286918727390295085862184332748643124765280169853477022816811418017247627
def l6a_starkcurve : ℤ := 2163934138536384620424411623332982192528156381845672142875400571705092739419
def l6b_starkcurve : ℤ := 1504763322933765923027422562153540891349597880183511705395202516736541221313
def l6c_starkcurve : ℤ := 2825954243140730540009589188955337771574691876337709436777353367009505142539
def x6_starkcurve : ℤ := 875940955200611947500760302054417515671876219465574517800446702396947535610
def y6_starkcurve : ℤ := 2976950011013311701273347535189853905279003536832852550673682997603920566673

theorem starkcurve_5g_and_3path_6g_cert :
    ((x4_starkcurve - gx_starkcurve) * l5a_starkcurve) % p_starkcurve = (y4_starkcurve - gy_starkcurve) % p_starkcurve ∧
    x5_starkcurve = (l5a_starkcurve ^ 2 - gx_starkcurve - x4_starkcurve) % p_starkcurve ∧
    y5_starkcurve = (l5a_starkcurve * (gx_starkcurve - x5_starkcurve) - gy_starkcurve) % p_starkcurve ∧
    ((x3_starkcurve - x2_starkcurve) * l5b_starkcurve) % p_starkcurve = (y3_starkcurve - y2_starkcurve) % p_starkcurve ∧
    x5_starkcurve = (l5b_starkcurve ^ 2 - x2_starkcurve - x3_starkcurve) % p_starkcurve ∧
    y5_starkcurve = (l5b_starkcurve * (x2_starkcurve - x5_starkcurve) - y2_starkcurve) % p_starkcurve ∧
    y5_starkcurve ^ 2 % p_starkcurve = (x5_starkcurve ^ 3 + a_starkcurve * x5_starkcurve + b_starkcurve) % p_starkcurve ∧
    (2 * y3_starkcurve * l6a_starkcurve) % p_starkcurve = (3 * x3_starkcurve ^ 2 + a_starkcurve) % p_starkcurve ∧
    x6_starkcurve = (l6a_starkcurve ^ 2 - 2 * x3_starkcurve) % p_starkcurve ∧
    y6_starkcurve = (l6a_starkcurve * (x3_starkcurve - x6_starkcurve) - y3_starkcurve) % p_starkcurve ∧
    ((x5_starkcurve - gx_starkcurve) * l6b_starkcurve) % p_starkcurve = (y5_starkcurve - gy_starkcurve) % p_starkcurve ∧
    x6_starkcurve = (l6b_starkcurve ^ 2 - gx_starkcurve - x5_starkcurve) % p_starkcurve ∧
    y6_starkcurve = (l6b_starkcurve * (gx_starkcurve - x6_starkcurve) - gy_starkcurve) % p_starkcurve ∧
    ((x4_starkcurve - x2_starkcurve) * l6c_starkcurve) % p_starkcurve = (y4_starkcurve - y2_starkcurve) % p_starkcurve ∧
    x6_starkcurve = (l6c_starkcurve ^ 2 - x2_starkcurve - x4_starkcurve) % p_starkcurve ∧
    y6_starkcurve = (l6c_starkcurve * (x2_starkcurve - x6_starkcurve) - y2_starkcurve) % p_starkcurve ∧
    y6_starkcurve ^ 2 % p_starkcurve = (x6_starkcurve ^ 3 + a_starkcurve * x6_starkcurve + b_starkcurve) % p_starkcurve := by
  unfold p_starkcurve a_starkcurve b_starkcurve gx_starkcurve gy_starkcurve x2_starkcurve y2_starkcurve x3_starkcurve y3_starkcurve x4_starkcurve y4_starkcurve l5a_starkcurve l5b_starkcurve x5_starkcurve y5_starkcurve l6a_starkcurve l6b_starkcurve l6c_starkcurve x6_starkcurve y6_starkcurve
  norm_num

end B52C_2
