import Mathlib.Tactic.NormNum

namespace B69C_2

def p_nist_p192 : ℤ := 6277101735386680763835789423207666416083908700390324961279
def a_nist_p192 : ℤ := -3
def b_nist_p192 : ℤ := 2455155546008943817740293915197451784769108058161191238065
def gx_nist_p192 : ℤ := 602046282375688656758213480587526111916698976636884684818
def gy_nist_p192 : ℤ := 174050332293622031404857552280219410364023488927386650641
def x2_nist_p192 : ℤ := 5369744403678710563432458361254544170966096384586764429448
def y2_nist_p192 : ℤ := 5429234379789071039750654906915254128254326554272718558123
def x6_nist_p192 : ℤ := 4008504146453526025173196900303594155799995627910231899946
def y6_nist_p192 : ℤ := 3263759301305176906990806636587838100022690095020155627760
def x7_nist_p192 : ℤ := 3473339081378406123852871299395262476289672479707038350589
def y7_nist_p192 : ℤ := 2152713176906603604200842901176476029776544337891569565621
def x8_nist_p192 : ℤ := 1167950611014894512313033362696697441497340081390841490910
def y8_nist_p192 : ℤ := 4002177906111215127148483369584652296488769677804145538752
def x11_nist_p192 : ℤ := 701246008878745881955106362813975335913475994566313681578
def y11_nist_p192 : ℤ := 5862504000586036904137784111819119357991480972474652990468
def x12_nist_p192 : ℤ := 401629160612362988480648207587723247847427026171477276843
def y12_nist_p192 : ℤ := 2207396948372169770500650183616837914516487320984174930239
def l13a_nist_p192 : ℤ := 5016072729657329404230274555297132159803789106029384516359
def l13b_nist_p192 : ℤ := 3586745149858972725494844529124095790993684139017554320531
def l13c_nist_p192 : ℤ := 134805965300914352329149031088680607966171689970528975587
def x13_nist_p192 : ℤ := 420951852918919539819612834376055698295474178066815256842
def y13_nist_p192 : ℤ := 2698412698688357409961393305195305773566297426026390297630
def l14a_nist_p192 : ℤ := 2067825741491482889382085834285604782260065203705585616057
def l14b_nist_p192 : ℤ := 2067460672892156735527326533836280933475039385887643432412
def l14c_nist_p192 : ℤ := 6101287341328405641379638421350195915979373945622776043022
def x14_nist_p192 : ℤ := 483616466364928114541206883759096004675594331059204948417
def y14_nist_p192 : ℤ := 756757368814351101810884180971179455774286100839289775796

theorem nist_p192_3path_13g_and_14g_cert :
    (y13_nist_p192 ^ 2 - (x13_nist_p192 ^ 3 + a_nist_p192 * x13_nist_p192 + b_nist_p192)) % p_nist_p192 = 0 ∧
    (l13a_nist_p192 * (x12_nist_p192 - gx_nist_p192) - (y12_nist_p192 - gy_nist_p192)) % p_nist_p192 = 0 ∧
    (l13a_nist_p192 ^ 2 - gx_nist_p192 - x12_nist_p192 - x13_nist_p192) % p_nist_p192 = 0 ∧
    (l13a_nist_p192 * (gx_nist_p192 - x13_nist_p192) - gy_nist_p192 - y13_nist_p192) % p_nist_p192 = 0 ∧
    (l13b_nist_p192 * (x11_nist_p192 - x2_nist_p192) - (y11_nist_p192 - y2_nist_p192)) % p_nist_p192 = 0 ∧
    (l13b_nist_p192 ^ 2 - x2_nist_p192 - x11_nist_p192 - x13_nist_p192) % p_nist_p192 = 0 ∧
    (l13b_nist_p192 * (x2_nist_p192 - x13_nist_p192) - y2_nist_p192 - y13_nist_p192) % p_nist_p192 = 0 ∧
    (l13c_nist_p192 * (x7_nist_p192 - x6_nist_p192) - (y7_nist_p192 - y6_nist_p192)) % p_nist_p192 = 0 ∧
    (l13c_nist_p192 ^ 2 - x6_nist_p192 - x7_nist_p192 - x13_nist_p192) % p_nist_p192 = 0 ∧
    (l13c_nist_p192 * (x6_nist_p192 - x13_nist_p192) - y6_nist_p192 - y13_nist_p192) % p_nist_p192 = 0 ∧
    (y14_nist_p192 ^ 2 - (x14_nist_p192 ^ 3 + a_nist_p192 * x14_nist_p192 + b_nist_p192)) % p_nist_p192 = 0 ∧
    (l14a_nist_p192 * (2 * y7_nist_p192) - (3 * x7_nist_p192 ^ 2 + a_nist_p192)) % p_nist_p192 = 0 ∧
    (l14a_nist_p192 ^ 2 - 2 * x7_nist_p192 - x14_nist_p192) % p_nist_p192 = 0 ∧
    (l14a_nist_p192 * (x7_nist_p192 - x14_nist_p192) - y7_nist_p192 - y14_nist_p192) % p_nist_p192 = 0 ∧
    (l14b_nist_p192 * (x13_nist_p192 - gx_nist_p192) - (y13_nist_p192 - gy_nist_p192)) % p_nist_p192 = 0 ∧
    (l14b_nist_p192 ^ 2 - gx_nist_p192 - x13_nist_p192 - x14_nist_p192) % p_nist_p192 = 0 ∧
    (l14b_nist_p192 * (gx_nist_p192 - x14_nist_p192) - gy_nist_p192 - y14_nist_p192) % p_nist_p192 = 0 ∧
    (l14c_nist_p192 * (x8_nist_p192 - x6_nist_p192) - (y8_nist_p192 - y6_nist_p192)) % p_nist_p192 = 0 ∧
    (l14c_nist_p192 ^ 2 - x6_nist_p192 - x8_nist_p192 - x14_nist_p192) % p_nist_p192 = 0 ∧
    (l14c_nist_p192 * (x6_nist_p192 - x14_nist_p192) - y6_nist_p192 - y14_nist_p192) % p_nist_p192 = 0 := by
  unfold p_nist_p192 a_nist_p192 b_nist_p192 gx_nist_p192 gy_nist_p192 x2_nist_p192 y2_nist_p192 x6_nist_p192 y6_nist_p192 x7_nist_p192 y7_nist_p192 x8_nist_p192 y8_nist_p192 x11_nist_p192 y11_nist_p192 x12_nist_p192 y12_nist_p192 l13a_nist_p192 l13b_nist_p192 l13c_nist_p192 x13_nist_p192 y13_nist_p192 l14a_nist_p192 l14b_nist_p192 l14c_nist_p192 x14_nist_p192 y14_nist_p192
  norm_num

def p_starkcurve : ℤ := 3618502788666131213697322783095070105623107215331596699973092056135872020481
def a_starkcurve : ℤ := 1
def b_starkcurve : ℤ := 3141592653589793238462643383279502884197169399375105820974944592307816406665
def gx_starkcurve : ℤ := 874739451078007766457464989774322083649278607533249481151382481072868806602
def gy_starkcurve : ℤ := 152666792071518830868575557812948353041420400780739481342941381225525861407
def x2_starkcurve : ℤ := 3324833730090626974525872402899302150520188025637965566623476530814354734325
def y2_starkcurve : ℤ := 3147007486456030910661996439995670279305852583596209647900952752170983517249
def x5_starkcurve : ℤ := 3406946075390113347849186141614382943859026331139362801098460541807050012492
def y5_starkcurve : ℤ := 553286918727390295085862184332748643124765280169853477022816811418017247627
def x6_starkcurve : ℤ := 875940955200611947500760302054417515671876219465574517800446702396947535610
def y6_starkcurve : ℤ := 2976950011013311701273347535189853905279003536832852550673682997603920566673
def x7_starkcurve : ℤ := 3285470181182513595299391888669018264373825695633626141263541088056464172983
def y7_starkcurve : ℤ := 407217118062758744964593760322705378299439026911040607736478266570367095223
def x9_starkcurve : ℤ := 944745129853146482146311827146531433242387523423467361347719369673366386761
def y9_starkcurve : ℤ := 2394221861052833782597287772330532919046009427329165562185942323334687758988
def x10_starkcurve : ℤ := 1414904107774701420161054128842762567969139319263736734867498960113151564766
def y10_starkcurve : ℤ := 3337252540928200396650014175361215244917634305439052419173253778806545007479
def l11a_starkcurve : ℤ := 2762786667203056231957082541280817637778551381087426643035057307865894008497
def l11b_starkcurve : ℤ := 718535689745830048013470278136241998792163122902081520908064436187597487448
def l11c_starkcurve : ℤ := 638678696573516703165304623009788088696005950717705293742681008803053063892
def x11_starkcurve : ℤ := 1825044824267003615638373110904209640139566204494220120660074112157498504754
def y11_starkcurve : ℤ := 2806073496589763486159133123292931531221247217479322984751676581971468843299
def l12a_starkcurve : ℤ := 3215485469693588507720922643895429874441393274609568953898130930324136094750
def l12b_starkcurve : ℤ := 463067307387706513885717799944112571471877988743778665577560382121752231690
def l12c_starkcurve : ℤ := 955309919551463482591374268264693595714504416473944776536373628532418465485
def x12_starkcurve : ℤ := 2887847313723422212839457588089656810396956397841585991334919802801880312483
def y12_starkcurve : ℤ := 2501556980703804021276245589869491645101270896766087242305155821365213528106

theorem starkcurve_3path_11g_and_12g_cert :
    (y11_starkcurve ^ 2 - (x11_starkcurve ^ 3 + a_starkcurve * x11_starkcurve + b_starkcurve)) % p_starkcurve = 0 ∧
    (l11a_starkcurve * (x10_starkcurve - gx_starkcurve) - (y10_starkcurve - gy_starkcurve)) % p_starkcurve = 0 ∧
    (l11a_starkcurve ^ 2 - gx_starkcurve - x10_starkcurve - x11_starkcurve) % p_starkcurve = 0 ∧
    (l11a_starkcurve * (gx_starkcurve - x11_starkcurve) - gy_starkcurve - y11_starkcurve) % p_starkcurve = 0 ∧
    (l11b_starkcurve * (x9_starkcurve - x2_starkcurve) - (y9_starkcurve - y2_starkcurve)) % p_starkcurve = 0 ∧
    (l11b_starkcurve ^ 2 - x2_starkcurve - x9_starkcurve - x11_starkcurve) % p_starkcurve = 0 ∧
    (l11b_starkcurve * (x2_starkcurve - x11_starkcurve) - y2_starkcurve - y11_starkcurve) % p_starkcurve = 0 ∧
    (l11c_starkcurve * (x6_starkcurve - x5_starkcurve) - (y6_starkcurve - y5_starkcurve)) % p_starkcurve = 0 ∧
    (l11c_starkcurve ^ 2 - x5_starkcurve - x6_starkcurve - x11_starkcurve) % p_starkcurve = 0 ∧
    (l11c_starkcurve * (x5_starkcurve - x11_starkcurve) - y5_starkcurve - y11_starkcurve) % p_starkcurve = 0 ∧
    (y12_starkcurve ^ 2 - (x12_starkcurve ^ 3 + a_starkcurve * x12_starkcurve + b_starkcurve)) % p_starkcurve = 0 ∧
    (l12a_starkcurve * (2 * y6_starkcurve) - (3 * x6_starkcurve ^ 2 + a_starkcurve)) % p_starkcurve = 0 ∧
    (l12a_starkcurve ^ 2 - 2 * x6_starkcurve - x12_starkcurve) % p_starkcurve = 0 ∧
    (l12a_starkcurve * (x6_starkcurve - x12_starkcurve) - y6_starkcurve - y12_starkcurve) % p_starkcurve = 0 ∧
    (l12b_starkcurve * (x11_starkcurve - gx_starkcurve) - (y11_starkcurve - gy_starkcurve)) % p_starkcurve = 0 ∧
    (l12b_starkcurve ^ 2 - gx_starkcurve - x11_starkcurve - x12_starkcurve) % p_starkcurve = 0 ∧
    (l12b_starkcurve * (gx_starkcurve - x12_starkcurve) - gy_starkcurve - y12_starkcurve) % p_starkcurve = 0 ∧
    (l12c_starkcurve * (x7_starkcurve - x5_starkcurve) - (y7_starkcurve - y5_starkcurve)) % p_starkcurve = 0 ∧
    (l12c_starkcurve ^ 2 - x5_starkcurve - x7_starkcurve - x12_starkcurve) % p_starkcurve = 0 ∧
    (l12c_starkcurve * (x5_starkcurve - x12_starkcurve) - y5_starkcurve - y12_starkcurve) % p_starkcurve = 0 := by
  unfold p_starkcurve a_starkcurve b_starkcurve gx_starkcurve gy_starkcurve x2_starkcurve y2_starkcurve x5_starkcurve y5_starkcurve x6_starkcurve y6_starkcurve x7_starkcurve y7_starkcurve x9_starkcurve y9_starkcurve x10_starkcurve y10_starkcurve l11a_starkcurve l11b_starkcurve l11c_starkcurve x11_starkcurve y11_starkcurve l12a_starkcurve l12b_starkcurve l12c_starkcurve x12_starkcurve y12_starkcurve
  norm_num

end B69C_2
