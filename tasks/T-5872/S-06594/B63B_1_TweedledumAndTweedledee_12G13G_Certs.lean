import Mathlib.Tactic.NormNum

namespace B63B_1

def p_tweedledum : ℤ := 28948022309329048855892746252171976963322203655955319056773317069363642105857
def b_tweedledum : ℤ := 5
def gx_tweedledum : ℤ := 28948022309329048855892746252171976963322203655955319056773317069363642105856
def gy_tweedledum : ℤ := 2
def x2_tweedledum : ℤ := 12664759760331458874453076485325239921453464099480452087338326217846593421315
def y2_tweedledum : ℤ := 19449452489080454700052938888178047022232105581344979991269572405978697039868
def x5_tweedledum : ℤ := 21750931734356941121080046321781457143576159125578336385627345491650749267524
def y5_tweedledum : ℤ := 3356820448322701880289951541198307668407902554474266164363542170436299452987
def x6_tweedledum : ℤ := 7448215134134337430211129162286014801053402126813551559258476377144745979275
def y6_tweedledum : ℤ := 495946144973379530378735989749892473716611788163246013752532448551538506572
def x7_tweedledum : ℤ := 5639906123795824734838985971534477663199544430328451149275431378057147929739
def y7_tweedledum : ℤ := 7786999473722480032269495639777658611749877587406498905761883048846174806998
def x11_tweedledum : ℤ := 26026269005055495170316241003894547564493530801014593998135954426101670094500
def y11_tweedledum : ℤ := 7630840817584829574526532808588034034965425038558046390309290774915394812921
def l12a_tweedledum : ℤ := 20671033103953063364109600612539537470134678318132465953527883046422896559528
def l12b_tweedledum : ℤ := 23590623294046760626132151197457320493244011660802095787251814133358224755701
def l12c_tweedledum : ℤ := 27836384701995902033273718565963101603284094089337312901250875999355443645630
def x12_tweedledum : ℤ := 6715443315145620073138708535102340647172901953777935479390747788244776252801
def y12_tweedledum : ℤ := 21680474014943321415355490773391511401369404064367903190378030382979033844142
def l13a_tweedledum : ℤ := 13738319959711484575413715249765923992795884002497428987999311935678564289265
def l13b_tweedledum : ℤ := 1143915367096934131679933632008273281887141093355375954284479732332236412644
def l13c_tweedledum : ℤ := 4980606920644539570129249135399490256950661314510729965194403361777673188598
def x13_tweedledum : ℤ := 1399461335261579853267057775680046792766303476591597065828087969563653328958
def y13_tweedledum : ℤ := 14094883973312442653430085805695059788893246647185980295474518126274152135847

theorem tweedledum_3path_12g_and_13g_cert :
    (2 * y6_tweedledum * l12a_tweedledum) % p_tweedledum = (3 * x6_tweedledum ^ 2) % p_tweedledum ∧
    x12_tweedledum = (l12a_tweedledum ^ 2 - 2 * x6_tweedledum) % p_tweedledum ∧
    y12_tweedledum = (l12a_tweedledum * (x6_tweedledum - x12_tweedledum) - y6_tweedledum) % p_tweedledum ∧
    ((x11_tweedledum - gx_tweedledum) * l12b_tweedledum) % p_tweedledum = (y11_tweedledum - gy_tweedledum) % p_tweedledum ∧
    x12_tweedledum = (l12b_tweedledum ^ 2 - gx_tweedledum - x11_tweedledum) % p_tweedledum ∧
    y12_tweedledum = (l12b_tweedledum * (gx_tweedledum - x12_tweedledum) - gy_tweedledum) % p_tweedledum ∧
    ((x7_tweedledum - x5_tweedledum) * l12c_tweedledum) % p_tweedledum = (y7_tweedledum - y5_tweedledum) % p_tweedledum ∧
    x12_tweedledum = (l12c_tweedledum ^ 2 - x5_tweedledum - x7_tweedledum) % p_tweedledum ∧
    y12_tweedledum = (l12c_tweedledum * (x5_tweedledum - x12_tweedledum) - y5_tweedledum) % p_tweedledum ∧
    y12_tweedledum ^ 2 % p_tweedledum = (x12_tweedledum ^ 3 + b_tweedledum) % p_tweedledum ∧
    ((x12_tweedledum - gx_tweedledum) * l13a_tweedledum) % p_tweedledum = (y12_tweedledum - gy_tweedledum) % p_tweedledum ∧
    x13_tweedledum = (l13a_tweedledum ^ 2 - gx_tweedledum - x12_tweedledum) % p_tweedledum ∧
    y13_tweedledum = (l13a_tweedledum * (gx_tweedledum - x13_tweedledum) - gy_tweedledum) % p_tweedledum ∧
    ((x11_tweedledum - x2_tweedledum) * l13b_tweedledum) % p_tweedledum = (y11_tweedledum - y2_tweedledum) % p_tweedledum ∧
    x13_tweedledum = (l13b_tweedledum ^ 2 - x2_tweedledum - x11_tweedledum) % p_tweedledum ∧
    y13_tweedledum = (l13b_tweedledum * (x2_tweedledum - x13_tweedledum) - y2_tweedledum) % p_tweedledum ∧
    ((x7_tweedledum - x6_tweedledum) * l13c_tweedledum) % p_tweedledum = (y7_tweedledum - y6_tweedledum) % p_tweedledum ∧
    x13_tweedledum = (l13c_tweedledum ^ 2 - x6_tweedledum - x7_tweedledum) % p_tweedledum ∧
    y13_tweedledum = (l13c_tweedledum * (x6_tweedledum - x13_tweedledum) - y6_tweedledum) % p_tweedledum ∧
    y13_tweedledum ^ 2 % p_tweedledum = (x13_tweedledum ^ 3 + b_tweedledum) % p_tweedledum := by
  unfold p_tweedledum b_tweedledum gx_tweedledum gy_tweedledum x2_tweedledum y2_tweedledum x5_tweedledum y5_tweedledum x6_tweedledum y6_tweedledum x7_tweedledum y7_tweedledum x11_tweedledum y11_tweedledum l12a_tweedledum l12b_tweedledum l12c_tweedledum x12_tweedledum y12_tweedledum l13a_tweedledum l13b_tweedledum l13c_tweedledum x13_tweedledum y13_tweedledum
  norm_num

def p_tweedledee : ℤ := 28948022309329048855892746252171976963322203655954433126947083963168578338817
def b_tweedledee : ℤ := 5
def gx_tweedledee : ℤ := 28948022309329048855892746252171976963322203655954433126947083963168578338816
def gy_tweedledee : ℤ := 2
def x2_tweedledee : ℤ := 12664759760331458874453076485325239921453464099480064493039349233886253023235
def y2_tweedledee : ℤ := 19449452489080454700052938888178047022232105581344384757167572037753888571388
def x5_tweedledee : ℤ := 7020159533105471532850125512833106489958777053887656865621639869276766980621
def y5_tweedledee : ℤ := 14154772649574531842821904904807317226556503682224377363677872427462847605200
def x6_tweedledee : ℤ := 6287320179575559087940346409289509656573342916495303779269823352215191343791
def y6_tweedledee : ℤ := 11684751901699261017042598048216061673609179919499587151636944049955779208112
def x7_tweedledee : ℤ := 11224403330347994390733525462491685278621489130149768278826416371573621763711
def y7_tweedledee : ℤ := 12269451273191888672771807619277456733274295172474106850116220528263642159903
def x11_tweedledee : ℤ := 20527999879446447631415686467556377930011663425922314618559647604827081642177
def y11_tweedledee : ℤ := 25129373880088074644054983258056380228021758495269101098151072753396116650061
def l12a_tweedledee : ℤ := 28526235768740972990538140290783332965094771655431296909264059675241329814100
def l12b_tweedledee : ℤ := 7573253532849387925645747512242284822546760895281806082694035076138495749624
def l12c_tweedledee : ℤ := 14684149240926294689316313012604769230813244456043638781850142887386366864775
def x12_tweedledee : ℤ := 3730291915178218289583338033195408547080542264577501012692486339661470273530
def y12_tweedledee : ℤ := 8528678951033619228407294729806003076466339083999304811025381840554502384555
def l13a_tweedledee : ℤ := 8870936706807284572411374747049822663218093200191162831525593152218239523243
def l13b_tweedledee : ℤ := 9207184662324410284083935696249113244934303181484360632482857237564590688162
def l13c_tweedledee : ℤ := 1200998206438542172686488131785742457216861122828969639735686826439334595976
def x13_tweedledee : ℤ := 27546473283507948030468362342369537865925934944954330285025193086458047080016
def y13_tweedledee : ℤ := 2804596816055610867692473413026307161460646003839878733297996798583305225755

theorem tweedledee_3path_12g_and_13g_cert :
    (2 * y6_tweedledee * l12a_tweedledee) % p_tweedledee = (3 * x6_tweedledee ^ 2) % p_tweedledee ∧
    x12_tweedledee = (l12a_tweedledee ^ 2 - 2 * x6_tweedledee) % p_tweedledee ∧
    y12_tweedledee = (l12a_tweedledee * (x6_tweedledee - x12_tweedledee) - y6_tweedledee) % p_tweedledee ∧
    ((x11_tweedledee - gx_tweedledee) * l12b_tweedledee) % p_tweedledee = (y11_tweedledee - gy_tweedledee) % p_tweedledee ∧
    x12_tweedledee = (l12b_tweedledee ^ 2 - gx_tweedledee - x11_tweedledee) % p_tweedledee ∧
    y12_tweedledee = (l12b_tweedledee * (gx_tweedledee - x12_tweedledee) - gy_tweedledee) % p_tweedledee ∧
    ((x7_tweedledee - x5_tweedledee) * l12c_tweedledee) % p_tweedledee = (y7_tweedledee - y5_tweedledee) % p_tweedledee ∧
    x12_tweedledee = (l12c_tweedledee ^ 2 - x5_tweedledee - x7_tweedledee) % p_tweedledee ∧
    y12_tweedledee = (l12c_tweedledee * (x5_tweedledee - x12_tweedledee) - y5_tweedledee) % p_tweedledee ∧
    y12_tweedledee ^ 2 % p_tweedledee = (x12_tweedledee ^ 3 + b_tweedledee) % p_tweedledee ∧
    ((x12_tweedledee - gx_tweedledee) * l13a_tweedledee) % p_tweedledee = (y12_tweedledee - gy_tweedledee) % p_tweedledee ∧
    x13_tweedledee = (l13a_tweedledee ^ 2 - gx_tweedledee - x12_tweedledee) % p_tweedledee ∧
    y13_tweedledee = (l13a_tweedledee * (gx_tweedledee - x13_tweedledee) - gy_tweedledee) % p_tweedledee ∧
    ((x11_tweedledee - x2_tweedledee) * l13b_tweedledee) % p_tweedledee = (y11_tweedledee - y2_tweedledee) % p_tweedledee ∧
    x13_tweedledee = (l13b_tweedledee ^ 2 - x2_tweedledee - x11_tweedledee) % p_tweedledee ∧
    y13_tweedledee = (l13b_tweedledee * (x2_tweedledee - x13_tweedledee) - y2_tweedledee) % p_tweedledee ∧
    ((x7_tweedledee - x6_tweedledee) * l13c_tweedledee) % p_tweedledee = (y7_tweedledee - y6_tweedledee) % p_tweedledee ∧
    x13_tweedledee = (l13c_tweedledee ^ 2 - x6_tweedledee - x7_tweedledee) % p_tweedledee ∧
    y13_tweedledee = (l13c_tweedledee * (x6_tweedledee - x13_tweedledee) - y6_tweedledee) % p_tweedledee ∧
    y13_tweedledee ^ 2 % p_tweedledee = (x13_tweedledee ^ 3 + b_tweedledee) % p_tweedledee := by
  unfold p_tweedledee b_tweedledee gx_tweedledee gy_tweedledee x2_tweedledee y2_tweedledee x5_tweedledee y5_tweedledee x6_tweedledee y6_tweedledee x7_tweedledee y7_tweedledee x11_tweedledee y11_tweedledee l12a_tweedledee l12b_tweedledee l12c_tweedledee x12_tweedledee y12_tweedledee l13a_tweedledee l13b_tweedledee l13c_tweedledee x13_tweedledee y13_tweedledee
  norm_num

end B63B_1
