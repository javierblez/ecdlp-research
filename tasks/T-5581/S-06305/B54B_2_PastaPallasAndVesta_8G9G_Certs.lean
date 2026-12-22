import Mathlib.Tactic.NormNum

namespace B54B_2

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
def x7_pallas : ℤ := 11597971188910290580510217765257817734852330887059848818989398919746936474521
def y7_pallas : ℤ := 16072930402498746743190202080148926785915484279186972392222802455510868042413
def l8a_pallas : ℤ := 2744905487490751023003201847978703980247304824224345419915518678377174244074
def l8b_pallas : ℤ := 7818339171234496761251794466527044094253067581126740749479591887208552733223
def l8c_pallas : ℤ := 4314640920561868400830352623915795958951837716292957794123225290793387399325
def x8_pallas : ℤ := 23686218472178956684327111513331667318282741155102961083547769930529021161223
def y8_pallas : ℤ := 10898968315798671114733894951172948603083998704708209971575195416760053048348
def l9a_pallas : ℤ := 15836451690073812293758730985821811285947776572846299185393573557572105067355
def l9b_pallas : ℤ := 16417785283976046841037338889305861139360080033487649755884496253693165892993
def l9c_pallas : ℤ := 22403553802031502141166609170006430981949419680039612093313982191915548256375
def x9_pallas : ℤ := 5793177352912282367229209468712475583714722259169534460134001538762434943865
def y9_pallas : ℤ := 17947525600979679361940255575104310840748337046471491623781294339891983203771

theorem pallas_3path_8g_and_9g_cert :
    (2 * y4_pallas * l8a_pallas) % p_pallas = (3 * x4_pallas ^ 2) % p_pallas ∧
    x8_pallas = (l8a_pallas ^ 2 - 2 * x4_pallas) % p_pallas ∧
    y8_pallas = (l8a_pallas * (x4_pallas - x8_pallas) - y4_pallas) % p_pallas ∧
    ((x7_pallas - gx_pallas) * l8b_pallas) % p_pallas = (y7_pallas - gy_pallas) % p_pallas ∧
    x8_pallas = (l8b_pallas ^ 2 - gx_pallas - x7_pallas) % p_pallas ∧
    y8_pallas = (l8b_pallas * (gx_pallas - x8_pallas) - gy_pallas) % p_pallas ∧
    ((x5_pallas - x3_pallas) * l8c_pallas) % p_pallas = (y5_pallas - y3_pallas) % p_pallas ∧
    x8_pallas = (l8c_pallas ^ 2 - x3_pallas - x5_pallas) % p_pallas ∧
    y8_pallas = (l8c_pallas * (x3_pallas - x8_pallas) - y3_pallas) % p_pallas ∧
    y8_pallas ^ 2 % p_pallas = (x8_pallas ^ 3 + b_pallas) % p_pallas ∧
    ((x8_pallas - gx_pallas) * l9a_pallas) % p_pallas = (y8_pallas - gy_pallas) % p_pallas ∧
    x9_pallas = (l9a_pallas ^ 2 - gx_pallas - x8_pallas) % p_pallas ∧
    y9_pallas = (l9a_pallas * (gx_pallas - x9_pallas) - gy_pallas) % p_pallas ∧
    ((x7_pallas - x2_pallas) * l9b_pallas) % p_pallas = (y7_pallas - y2_pallas) % p_pallas ∧
    x9_pallas = (l9b_pallas ^ 2 - x2_pallas - x7_pallas) % p_pallas ∧
    y9_pallas = (l9b_pallas * (x2_pallas - x9_pallas) - y2_pallas) % p_pallas ∧
    ((x5_pallas - x4_pallas) * l9c_pallas) % p_pallas = (y5_pallas - y4_pallas) % p_pallas ∧
    x9_pallas = (l9c_pallas ^ 2 - x4_pallas - x5_pallas) % p_pallas ∧
    y9_pallas = (l9c_pallas * (x4_pallas - x9_pallas) - y4_pallas) % p_pallas ∧
    y9_pallas ^ 2 % p_pallas = (x9_pallas ^ 3 + b_pallas) % p_pallas := by
  unfold p_pallas b_pallas gx_pallas gy_pallas x2_pallas y2_pallas x3_pallas y3_pallas x4_pallas y4_pallas x5_pallas y5_pallas x7_pallas y7_pallas l8a_pallas l8b_pallas l8c_pallas x8_pallas y8_pallas l9a_pallas l9b_pallas l9c_pallas x9_pallas y9_pallas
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
def x7_vesta : ℤ := 25239266693512118316897230459878239393039601456471569695166164382595970610905
def y7_vesta : ℤ := 11285412150649616874720335020355225107778890555574340278102540384742252572629
def l8a_vesta : ℤ := 12726738080706397028542286921768204204953641870941016859822039010099060610956
def l8b_vesta : ℤ := 14235410856404707306029223103699465298531623977219083189949707325389018300378
def l8c_vesta : ℤ := 9476837476554506286088658305682557167067879225216525902703196893413158199578
def x8_vesta : ℤ := 10441725354122388884561634229256094652931052245422053954645753006234897493163
def y8_vesta : ℤ := 25114645334828932759257048043706376747247294656674473830477811315744834943260
def l9a_vesta : ℤ := 25167248779168262219763547054517888742213610139047476642338639608655549028234
def l9b_vesta : ℤ := 3217631748911658455926837343002382836541413513839500607688668498552863643490
def l9c_vesta : ℤ := 7953620723480322481655078797192235822725915276652032573888576067848807198707
def x9_vesta : ℤ := 8009350088878675064670374767695621411749168879378164812188340295328450660986
def y9_vesta : ℤ := 2573474411838466897370324659506815655417810987018366805501717389714446507192

theorem vesta_3path_8g_and_9g_cert :
    (2 * y4_vesta * l8a_vesta) % p_vesta = (3 * x4_vesta ^ 2) % p_vesta ∧
    x8_vesta = (l8a_vesta ^ 2 - 2 * x4_vesta) % p_vesta ∧
    y8_vesta = (l8a_vesta * (x4_vesta - x8_vesta) - y4_vesta) % p_vesta ∧
    ((x7_vesta - gx_vesta) * l8b_vesta) % p_vesta = (y7_vesta - gy_vesta) % p_vesta ∧
    x8_vesta = (l8b_vesta ^ 2 - gx_vesta - x7_vesta) % p_vesta ∧
    y8_vesta = (l8b_vesta * (gx_vesta - x8_vesta) - gy_vesta) % p_vesta ∧
    ((x5_vesta - x3_vesta) * l8c_vesta) % p_vesta = (y5_vesta - y3_vesta) % p_vesta ∧
    x8_vesta = (l8c_vesta ^ 2 - x3_vesta - x5_vesta) % p_vesta ∧
    y8_vesta = (l8c_vesta * (x3_vesta - x8_vesta) - y3_vesta) % p_vesta ∧
    y8_vesta ^ 2 % p_vesta = (x8_vesta ^ 3 + b_vesta) % p_vesta ∧
    ((x8_vesta - gx_vesta) * l9a_vesta) % p_vesta = (y8_vesta - gy_vesta) % p_vesta ∧
    x9_vesta = (l9a_vesta ^ 2 - gx_vesta - x8_vesta) % p_vesta ∧
    y9_vesta = (l9a_vesta * (gx_vesta - x9_vesta) - gy_vesta) % p_vesta ∧
    ((x7_vesta - x2_vesta) * l9b_vesta) % p_vesta = (y7_vesta - y2_vesta) % p_vesta ∧
    x9_vesta = (l9b_vesta ^ 2 - x2_vesta - x7_vesta) % p_vesta ∧
    y9_vesta = (l9b_vesta * (x2_vesta - x9_vesta) - y2_vesta) % p_vesta ∧
    ((x5_vesta - x4_vesta) * l9c_vesta) % p_vesta = (y5_vesta - y4_vesta) % p_vesta ∧
    x9_vesta = (l9c_vesta ^ 2 - x4_vesta - x5_vesta) % p_vesta ∧
    y9_vesta = (l9c_vesta * (x4_vesta - x9_vesta) - y4_vesta) % p_vesta ∧
    y9_vesta ^ 2 % p_vesta = (x9_vesta ^ 3 + b_vesta) % p_vesta := by
  unfold p_vesta b_vesta gx_vesta gy_vesta x2_vesta y2_vesta x3_vesta y3_vesta x4_vesta y4_vesta x5_vesta y5_vesta x7_vesta y7_vesta l8a_vesta l8b_vesta l8c_vesta x8_vesta y8_vesta l9a_vesta l9b_vesta l9c_vesta x9_vesta y9_vesta
  norm_num

end B54B_2
