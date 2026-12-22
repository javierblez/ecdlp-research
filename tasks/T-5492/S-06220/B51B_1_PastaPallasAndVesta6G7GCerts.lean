import Mathlib.Tactic.NormNum

namespace B51B_1

def p_pallas : ℤ := 28948022309329048855892746252171976963363056481941560715954676764349967630337
def b_pallas : ℤ := 5
def gx_pallas : ℤ := 28948022309329048855892746252171976963363056481941560715954676764349967630336
def gy_pallas : ℤ := 2
def x2_pallas : ℤ := 12664759760331458874453076485325239921471337210849432813230171084403110838275
def y2_pallas : ℤ := 19449452489080454700052938888178047022259553573804486106032048451047634501628
def x3_pallas : ℤ := 4027241023027617754036171531542546502751647131375064771810253584944963179107
def y3_pallas : ℤ := 21762326383673887073830845720227757791980770399450032709429395080608314263493
def x4_pallas : ℤ := 11243455893615716207662144731749459758841590577319495902546571423530851534588
def y4_pallas : ℤ := 6078496166120664816967351280336455629289322619776110368436087018765939928226
def x5_pallas : ℤ := 23086803432884955728087073312209723542120506047735460087757239757681103736529
def y5_pallas : ℤ := 2008260733349480776792597907324841974075376177005355926586073894450279518853
def l6a_pallas : ℤ := 26689062100441410219051726177736907608735718783388034666432622816216717392251
def l6b_pallas : ℤ := 16512198619838739553392386318606326661055339520027007392611017932238323457228
def l6c_pallas : ℤ := 5452996418039538515014523419357416704460237116572649725617458785184562604697
def x6_pallas : ℤ := 2274619373220190436256495040531339969935416455443540984450055240890829907179
def y6_pallas : ℤ := 16754399692241798562280402524654916083213439751910085043274896830629926084270
def l7a_pallas : ℤ := 21628626451681298861330122587521058729885020641791981208318290816551727799884
def l7b_pallas : ℤ := 1955797184858727344856576090912414186736539559392037705985962793352591719190
def l7c_pallas : ℤ := 21622127434189481671066628073354813112307488334138810272593420211968533351493
def x7_pallas : ℤ := 11597971188910290580510217765257817734852330887059848818989398919746936474521
def y7_pallas : ℤ := 16072930402498746743190202080148926785915484279186972392222802455510868042413

theorem pallas_3path_6g_and_7g_cert :
    (2 * y3_pallas * l6a_pallas) % p_pallas = (3 * x3_pallas ^ 2) % p_pallas ∧
    x6_pallas = (l6a_pallas ^ 2 - 2 * x3_pallas) % p_pallas ∧
    y6_pallas = (l6a_pallas * (x3_pallas - x6_pallas) - y3_pallas) % p_pallas ∧
    ((x5_pallas - gx_pallas) * l6b_pallas) % p_pallas = (y5_pallas - gy_pallas) % p_pallas ∧
    x6_pallas = (l6b_pallas ^ 2 - gx_pallas - x5_pallas) % p_pallas ∧
    y6_pallas = (l6b_pallas * (gx_pallas - x6_pallas) - gy_pallas) % p_pallas ∧
    ((x4_pallas - x2_pallas) * l6c_pallas) % p_pallas = (y4_pallas - y2_pallas) % p_pallas ∧
    x6_pallas = (l6c_pallas ^ 2 - x2_pallas - x4_pallas) % p_pallas ∧
    y6_pallas = (l6c_pallas * (x2_pallas - x6_pallas) - y2_pallas) % p_pallas ∧
    y6_pallas ^ 2 % p_pallas = (x6_pallas ^ 3 + b_pallas) % p_pallas ∧
    ((x6_pallas - gx_pallas) * l7a_pallas) % p_pallas = (y6_pallas - gy_pallas) % p_pallas ∧
    x7_pallas = (l7a_pallas ^ 2 - gx_pallas - x6_pallas) % p_pallas ∧
    y7_pallas = (l7a_pallas * (gx_pallas - x7_pallas) - gy_pallas) % p_pallas ∧
    ((x5_pallas - x2_pallas) * l7b_pallas) % p_pallas = (y5_pallas - y2_pallas) % p_pallas ∧
    x7_pallas = (l7b_pallas ^ 2 - x2_pallas - x5_pallas) % p_pallas ∧
    y7_pallas = (l7b_pallas * (x2_pallas - x7_pallas) - y2_pallas) % p_pallas ∧
    ((x4_pallas - x3_pallas) * l7c_pallas) % p_pallas = (y4_pallas - y3_pallas) % p_pallas ∧
    x7_pallas = (l7c_pallas ^ 2 - x3_pallas - x4_pallas) % p_pallas ∧
    y7_pallas = (l7c_pallas * (x3_pallas - x7_pallas) - y3_pallas) % p_pallas ∧
    y7_pallas ^ 2 % p_pallas = (x7_pallas ^ 3 + b_pallas) % p_pallas := by
  unfold p_pallas b_pallas gx_pallas gy_pallas x2_pallas y2_pallas x3_pallas y3_pallas x4_pallas y4_pallas x5_pallas y5_pallas l6a_pallas l6b_pallas l6c_pallas x6_pallas y6_pallas l7a_pallas l7b_pallas l7c_pallas x7_pallas y7_pallas
  norm_num

def p_vesta : ℤ := 28948022309329048855892746252171976963363056481941647379679742748393362948097
def b_vesta : ℤ := 5
def gx_vesta : ℤ := 28948022309329048855892746252171976963363056481941647379679742748393362948096
def gy_vesta : ℤ := 2
def x2_vesta : ℤ := 12664759760331458874453076485325239921471337210849470728609887452422096289795
def y2_vesta : ℤ := 19449452489080454700052938888178047022259553573804544333222327159076790730748
def x3_vesta : ℤ := 25090067966472946007446590780583652548116456464496053869245354133418193309279
def y3_vesta : ℤ := 14485812765332067710838382555935059365898177416503303828814702067459945738374
def x4_vesta : ℤ := 19854910500573200512339582194154955528918440804243592068462903079623024152823
def y4_vesta : ℤ := 16960521322884809878044599033411521270391479287305859812093887754866781405585
def x5_vesta : ℤ := 16241998224848963697534040939054242891348667990412206130676890557825054638164
def y5_vesta : ℤ := 8852641440972255144560153048590117478494792912798781293235608235251408842164
def l6a_vesta : ℤ := 26407332313451005345694151224531945200176640178960097759773866914180295992318
def l6b_vesta : ℤ := 5326703480832352728749642072816516365239623283203163642411345900765741002848
def l6c_vesta : ℤ := 28030064039894427281427210688867379248840195896054212725763512764573202706306
def x6_vesta : ℤ := 8842036037485253936442846749079999380918536918382955869646244827208145409530
def y6_vesta : ℤ := 21146611187194000221494006943009760729687981713741577580169564945030054958012
def l7a_vesta : ℤ := 25464925975335576425213165719553213879356525889985775852404985638969546376470
def l7b_vesta : ℤ := 23554623878835666939989621229326736003755385052703527649896395852636946642293
def l7c_vesta : ℤ := 25181792756544135746710190381076948992977591981333903641025592118929942339683
def x7_vesta : ℤ := 25239266693512118316897230459878239393039601456471569695166164382595970610905
def y7_vesta : ℤ := 11285412150649616874720335020355225107778890555574340278102540384742252572629

theorem vesta_3path_6g_and_7g_cert :
    (2 * y3_vesta * l6a_vesta) % p_vesta = (3 * x3_vesta ^ 2) % p_vesta ∧
    x6_vesta = (l6a_vesta ^ 2 - 2 * x3_vesta) % p_vesta ∧
    y6_vesta = (l6a_vesta * (x3_vesta - x6_vesta) - y3_vesta) % p_vesta ∧
    ((x5_vesta - gx_vesta) * l6b_vesta) % p_vesta = (y5_vesta - gy_vesta) % p_vesta ∧
    x6_vesta = (l6b_vesta ^ 2 - gx_vesta - x5_vesta) % p_vesta ∧
    y6_vesta = (l6b_vesta * (gx_vesta - x6_vesta) - gy_vesta) % p_vesta ∧
    ((x4_vesta - x2_vesta) * l6c_vesta) % p_vesta = (y4_vesta - y2_vesta) % p_vesta ∧
    x6_vesta = (l6c_vesta ^ 2 - x2_vesta - x4_vesta) % p_vesta ∧
    y6_vesta = (l6c_vesta * (x2_vesta - x6_vesta) - y2_vesta) % p_vesta ∧
    y6_vesta ^ 2 % p_vesta = (x6_vesta ^ 3 + b_vesta) % p_vesta ∧
    ((x6_vesta - gx_vesta) * l7a_vesta) % p_vesta = (y6_vesta - gy_vesta) % p_vesta ∧
    x7_vesta = (l7a_vesta ^ 2 - gx_vesta - x6_vesta) % p_vesta ∧
    y7_vesta = (l7a_vesta * (gx_vesta - x7_vesta) - gy_vesta) % p_vesta ∧
    ((x5_vesta - x2_vesta) * l7b_vesta) % p_vesta = (y5_vesta - y2_vesta) % p_vesta ∧
    x7_vesta = (l7b_vesta ^ 2 - x2_vesta - x5_vesta) % p_vesta ∧
    y7_vesta = (l7b_vesta * (x2_vesta - x7_vesta) - y2_vesta) % p_vesta ∧
    ((x4_vesta - x3_vesta) * l7c_vesta) % p_vesta = (y4_vesta - y3_vesta) % p_vesta ∧
    x7_vesta = (l7c_vesta ^ 2 - x3_vesta - x4_vesta) % p_vesta ∧
    y7_vesta = (l7c_vesta * (x3_vesta - x7_vesta) - y3_vesta) % p_vesta ∧
    y7_vesta ^ 2 % p_vesta = (x7_vesta ^ 3 + b_vesta) % p_vesta := by
  unfold p_vesta b_vesta gx_vesta gy_vesta x2_vesta y2_vesta x3_vesta y3_vesta x4_vesta y4_vesta x5_vesta y5_vesta l6a_vesta l6b_vesta l6c_vesta x6_vesta y6_vesta l7a_vesta l7b_vesta l7c_vesta x7_vesta y7_vesta
  norm_num

end B51B_1
