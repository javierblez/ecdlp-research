import Mathlib.Tactic.NormNum

namespace B58C_2

def p_nist_p192 : ℤ := 6277101735386680763835789423207666416083908700390324961279
def a_nist_p192 : ℤ := -3
def b_nist_p192 : ℤ := 2455155546008943817740293915197451784769108058161191238065
def gx_nist_p192 : ℤ := 602046282375688656758213480587526111916698976636884684818
def gy_nist_p192 : ℤ := 174050332293622031404857552280219410364023488927386650641
def x2_nist_p192 : ℤ := 5369744403678710563432458361254544170966096384586764429448
def y2_nist_p192 : ℤ := 5429234379789071039750654906915254128254326554272718558123
def x4_nist_p192 : ℤ := 1305994880430903997305943738697779408316929565234787837114
def y4_nist_p192 : ℤ := 3981863977451150342116987835776121688410789618551673306674
def x5_nist_p192 : ℤ := 410283251116784874018993562136566870110676706936762660240
def y5_nist_p192 : ℤ := 1206654674899825246688205669651974202006189255452737318561
def x6_nist_p192 : ℤ := 4008504146453526025173196900303594155799995627910231899946
def y6_nist_p192 : ℤ := 3263759301305176906990806636587838100022690095020155627760
def x7_nist_p192 : ℤ := 3473339081378406123852871299395262476289672479707038350589
def y7_nist_p192 : ℤ := 2152713176906603604200842901176476029776544337891569565621
def x8_nist_p192 : ℤ := 1167950611014894512313033362696697441497340081390841490910
def y8_nist_p192 : ℤ := 4002177906111215127148483369584652296488769677804145538752
def l9a_nist_p192 : ℤ := 1765410240369623129411929565777444107698223032587394734483
def l9b_nist_p192 : ℤ := 3700494355332747021811357187953947177863986989453744032017
def l9c_nist_p192 : ℤ := 2082983315946989351645635619543578533850564175392268293961
def x9_nist_p192 : ℤ := 3176317450453705650283775811228493626776489433309636475023
def y9_nist_p192 : ℤ := 44601893774669384766793803854980115179612118075017062201
def l10a_nist_p192 : ℤ := 4632778676176528669157227331080823021035439766092916778100
def l10b_nist_p192 : ℤ := 786581806297393950256131724541184509568232289548388654894
def l10c_nist_p192 : ℤ := 6121997119235465254070324589975958105590381664992441687640
def x10_nist_p192 : ℤ := 4180294501348368083809563235021370057375591405930992803205
def y10_nist_p192 : ℤ := 1227781623738814009517798297176766391967714436501424281520

theorem nist_p192_3path_9g_and_10g_cert :
    ((x8_nist_p192 - gx_nist_p192) * l9a_nist_p192) % p_nist_p192 = (y8_nist_p192 - gy_nist_p192) % p_nist_p192 ∧
    x9_nist_p192 = (l9a_nist_p192 ^ 2 - gx_nist_p192 - x8_nist_p192) % p_nist_p192 ∧
    y9_nist_p192 = (l9a_nist_p192 * (gx_nist_p192 - x9_nist_p192) - gy_nist_p192) % p_nist_p192 ∧
    ((x7_nist_p192 - x2_nist_p192) * l9b_nist_p192) % p_nist_p192 = (y7_nist_p192 - y2_nist_p192) % p_nist_p192 ∧
    x9_nist_p192 = (l9b_nist_p192 ^ 2 - x2_nist_p192 - x7_nist_p192) % p_nist_p192 ∧
    y9_nist_p192 = (l9b_nist_p192 * (x2_nist_p192 - x9_nist_p192) - y2_nist_p192) % p_nist_p192 ∧
    ((x5_nist_p192 - x4_nist_p192) * l9c_nist_p192) % p_nist_p192 = (y5_nist_p192 - y4_nist_p192) % p_nist_p192 ∧
    x9_nist_p192 = (l9c_nist_p192 ^ 2 - x4_nist_p192 - x5_nist_p192) % p_nist_p192 ∧
    y9_nist_p192 = (l9c_nist_p192 * (x4_nist_p192 - x9_nist_p192) - y4_nist_p192) % p_nist_p192 ∧
    y9_nist_p192 ^ 2 % p_nist_p192 = (x9_nist_p192 ^ 3 + a_nist_p192 * x9_nist_p192 + b_nist_p192) % p_nist_p192 ∧
    (2 * y5_nist_p192 * l10a_nist_p192) % p_nist_p192 = (3 * x5_nist_p192 ^ 2 + a_nist_p192) % p_nist_p192 ∧
    x10_nist_p192 = (l10a_nist_p192 ^ 2 - 2 * x5_nist_p192) % p_nist_p192 ∧
    y10_nist_p192 = (l10a_nist_p192 * (x5_nist_p192 - x10_nist_p192) - y5_nist_p192) % p_nist_p192 ∧
    ((x9_nist_p192 - gx_nist_p192) * l10b_nist_p192) % p_nist_p192 = (y9_nist_p192 - gy_nist_p192) % p_nist_p192 ∧
    x10_nist_p192 = (l10b_nist_p192 ^ 2 - gx_nist_p192 - x9_nist_p192) % p_nist_p192 ∧
    y10_nist_p192 = (l10b_nist_p192 * (gx_nist_p192 - x10_nist_p192) - gy_nist_p192) % p_nist_p192 ∧
    ((x6_nist_p192 - x4_nist_p192) * l10c_nist_p192) % p_nist_p192 = (y6_nist_p192 - y4_nist_p192) % p_nist_p192 ∧
    x10_nist_p192 = (l10c_nist_p192 ^ 2 - x4_nist_p192 - x6_nist_p192) % p_nist_p192 ∧
    y10_nist_p192 = (l10c_nist_p192 * (x4_nist_p192 - x10_nist_p192) - y4_nist_p192) % p_nist_p192 ∧
    y10_nist_p192 ^ 2 % p_nist_p192 = (x10_nist_p192 ^ 3 + a_nist_p192 * x10_nist_p192 + b_nist_p192) % p_nist_p192 := by
  unfold p_nist_p192 a_nist_p192 b_nist_p192 gx_nist_p192 gy_nist_p192 x2_nist_p192 y2_nist_p192 x4_nist_p192 y4_nist_p192 x5_nist_p192 y5_nist_p192 x6_nist_p192 y6_nist_p192 x7_nist_p192 y7_nist_p192 x8_nist_p192 y8_nist_p192 l9a_nist_p192 l9b_nist_p192 l9c_nist_p192 x9_nist_p192 y9_nist_p192 l10a_nist_p192 l10b_nist_p192 l10c_nist_p192 x10_nist_p192 y10_nist_p192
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
def x5_starkcurve : ℤ := 3406946075390113347849186141614382943859026331139362801098460541807050012492
def y5_starkcurve : ℤ := 553286918727390295085862184332748643124765280169853477022816811418017247627
def x6_starkcurve : ℤ := 875940955200611947500760302054417515671876219465574517800446702396947535610
def y6_starkcurve : ℤ := 2976950011013311701273347535189853905279003536832852550673682997603920566673
def l7a_starkcurve : ℤ := 146436084409759734459648154689207064453379522987539182783867762392386830097
def l7b_starkcurve : ℤ := 6286720860648146431413603733959975169616648584028673487075576511110331074
def l7c_starkcurve : ℤ := 3511194752525929514384978721899927684405880886790012034513154810542492076419
def x7_starkcurve : ℤ := 3285470181182513595299391888669018264373825695633626141263541088056464172983
def y7_starkcurve : ℤ := 407217118062758744964593760322705378299439026911040607736478266570367095223
def l8a_starkcurve : ℤ := 2287756236311160824205889561030539683360208459516257326571547604233359386763
def l8b_starkcurve : ℤ := 1194239742871577364017314678347943677153089806101041283177598373381726823922
def l8c_starkcurve : ℤ := 1739330888707664750364469660337286500700515942149833371616607631033437258779
def x8_starkcurve : ℤ := 3136030469135674343172465880817263454880219855664441593466904169223571314065
def y8_starkcurve : ℤ := 3230850854683103635133032411878658931556916918508772276704988424959453909526

theorem starkcurve_3path_7g_and_8g_cert :
    ((x6_starkcurve - gx_starkcurve) * l7a_starkcurve) % p_starkcurve = (y6_starkcurve - gy_starkcurve) % p_starkcurve ∧
    x7_starkcurve = (l7a_starkcurve ^ 2 - gx_starkcurve - x6_starkcurve) % p_starkcurve ∧
    y7_starkcurve = (l7a_starkcurve * (gx_starkcurve - x7_starkcurve) - gy_starkcurve) % p_starkcurve ∧
    ((x5_starkcurve - x2_starkcurve) * l7b_starkcurve) % p_starkcurve = (y5_starkcurve - y2_starkcurve) % p_starkcurve ∧
    x7_starkcurve = (l7b_starkcurve ^ 2 - x2_starkcurve - x5_starkcurve) % p_starkcurve ∧
    y7_starkcurve = (l7b_starkcurve * (x2_starkcurve - x7_starkcurve) - y2_starkcurve) % p_starkcurve ∧
    ((x4_starkcurve - x3_starkcurve) * l7c_starkcurve) % p_starkcurve = (y4_starkcurve - y3_starkcurve) % p_starkcurve ∧
    x7_starkcurve = (l7c_starkcurve ^ 2 - x3_starkcurve - x4_starkcurve) % p_starkcurve ∧
    y7_starkcurve = (l7c_starkcurve * (x3_starkcurve - x7_starkcurve) - y3_starkcurve) % p_starkcurve ∧
    y7_starkcurve ^ 2 % p_starkcurve = (x7_starkcurve ^ 3 + a_starkcurve * x7_starkcurve + b_starkcurve) % p_starkcurve ∧
    (2 * y4_starkcurve * l8a_starkcurve) % p_starkcurve = (3 * x4_starkcurve ^ 2 + a_starkcurve) % p_starkcurve ∧
    x8_starkcurve = (l8a_starkcurve ^ 2 - 2 * x4_starkcurve) % p_starkcurve ∧
    y8_starkcurve = (l8a_starkcurve * (x4_starkcurve - x8_starkcurve) - y4_starkcurve) % p_starkcurve ∧
    ((x7_starkcurve - gx_starkcurve) * l8b_starkcurve) % p_starkcurve = (y7_starkcurve - gy_starkcurve) % p_starkcurve ∧
    x8_starkcurve = (l8b_starkcurve ^ 2 - gx_starkcurve - x7_starkcurve) % p_starkcurve ∧
    y8_starkcurve = (l8b_starkcurve * (gx_starkcurve - x8_starkcurve) - gy_starkcurve) % p_starkcurve ∧
    ((x5_starkcurve - x3_starkcurve) * l8c_starkcurve) % p_starkcurve = (y5_starkcurve - y3_starkcurve) % p_starkcurve ∧
    x8_starkcurve = (l8c_starkcurve ^ 2 - x3_starkcurve - x5_starkcurve) % p_starkcurve ∧
    y8_starkcurve = (l8c_starkcurve * (x3_starkcurve - x8_starkcurve) - y3_starkcurve) % p_starkcurve ∧
    y8_starkcurve ^ 2 % p_starkcurve = (x8_starkcurve ^ 3 + a_starkcurve * x8_starkcurve + b_starkcurve) % p_starkcurve := by
  unfold p_starkcurve a_starkcurve b_starkcurve gx_starkcurve gy_starkcurve x2_starkcurve y2_starkcurve x3_starkcurve y3_starkcurve x4_starkcurve y4_starkcurve x5_starkcurve y5_starkcurve x6_starkcurve y6_starkcurve l7a_starkcurve l7b_starkcurve l7c_starkcurve x7_starkcurve y7_starkcurve l8a_starkcurve l8b_starkcurve l8c_starkcurve x8_starkcurve y8_starkcurve
  norm_num

end B58C_2
