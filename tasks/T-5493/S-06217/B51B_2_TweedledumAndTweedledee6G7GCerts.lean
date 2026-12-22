import Mathlib.Tactic.NormNum

namespace B51B_2

def p_tweedledum : ℤ := 28948022309329048855892746252171976963322203655955319056773317069363642105857
def b_tweedledum : ℤ := 5
def gx_tweedledum : ℤ := 28948022309329048855892746252171976963322203655955319056773317069363642105856
def gy_tweedledum : ℤ := 2
def x2_tweedledum : ℤ := 12664759760331458874453076485325239921453464099480452087338326217846593421315
def y2_tweedledum : ℤ := 19449452489080454700052938888178047022232105581344979991269572405978697039868
def x3_tweedledum : ℤ := 26586918612200025172663574889652563637597247063518212393170691946747032331143
def y3_tweedledum : ℤ := 3576904064972091952554328254785285344757641953309388400080693193037794205553
def x4_tweedledum : ℤ := 12642270855151957312990459446454921000663643656467594045830233922602880859868
def y4_tweedledum : ℤ := 16966508911081835361965818106291496570136930840594624195491587663034100291892
def x5_tweedledum : ℤ := 21750931734356941121080046321781457143576159125578336385627345491650749267524
def y5_tweedledum : ℤ := 3356820448322701880289951541198307668407902554474266164363542170436299452987
def l6a_tweedledum : ℤ := 10676040724998941888763720269473075707088858520851557305019132816131383176079
def l6b_tweedledum : ℤ := 7646075431733798182665438428157558375807113121368692867282467503892692640440
def l6c_tweedledum : ℤ := 13965028972327876758113559882454916456508152782677555130434812675322195972106
def x6_tweedledum : ℤ := 7448215134134337430211129162286014801053402126813551559258476377144745979275
def y6_tweedledum : ℤ := 495946144973379530378735989749892473716611788163246013752532448551538506572
def l7a_tweedledum : ℤ := 480723833690959513501320474733994242657697350163845919559474550960145554338
def l7b_tweedledum : ℤ := 889793688092495482193572339848558377634259557543709022648612787511927668313
def l7c_tweedledum : ℤ := 27269218829011090370058596898721233827655071927804064316371940840342551406672
def x7_tweedledum : ℤ := 5639906123795824734838985971534477663199544430328451149275431378057147929739
def y7_tweedledum : ℤ := 7786999473722480032269495639777658611749877587406498905761883048846174806998

theorem tweedledum_3path_6g_and_7g_cert :
    (2 * y3_tweedledum * l6a_tweedledum) % p_tweedledum = (3 * x3_tweedledum ^ 2) % p_tweedledum ∧
    x6_tweedledum = (l6a_tweedledum ^ 2 - 2 * x3_tweedledum) % p_tweedledum ∧
    y6_tweedledum = (l6a_tweedledum * (x3_tweedledum - x6_tweedledum) - y3_tweedledum) % p_tweedledum ∧
    ((x5_tweedledum - gx_tweedledum) * l6b_tweedledum) % p_tweedledum = (y5_tweedledum - gy_tweedledum) % p_tweedledum ∧
    x6_tweedledum = (l6b_tweedledum ^ 2 - gx_tweedledum - x5_tweedledum) % p_tweedledum ∧
    y6_tweedledum = (l6b_tweedledum * (gx_tweedledum - x6_tweedledum) - gy_tweedledum) % p_tweedledum ∧
    ((x4_tweedledum - x2_tweedledum) * l6c_tweedledum) % p_tweedledum = (y4_tweedledum - y2_tweedledum) % p_tweedledum ∧
    x6_tweedledum = (l6c_tweedledum ^ 2 - x2_tweedledum - x4_tweedledum) % p_tweedledum ∧
    y6_tweedledum = (l6c_tweedledum * (x2_tweedledum - x6_tweedledum) - y2_tweedledum) % p_tweedledum ∧
    y6_tweedledum ^ 2 % p_tweedledum = (x6_tweedledum ^ 3 + b_tweedledum) % p_tweedledum ∧
    ((x6_tweedledum - gx_tweedledum) * l7a_tweedledum) % p_tweedledum = (y6_tweedledum - gy_tweedledum) % p_tweedledum ∧
    x7_tweedledum = (l7a_tweedledum ^ 2 - gx_tweedledum - x6_tweedledum) % p_tweedledum ∧
    y7_tweedledum = (l7a_tweedledum * (gx_tweedledum - x7_tweedledum) - gy_tweedledum) % p_tweedledum ∧
    ((x5_tweedledum - x2_tweedledum) * l7b_tweedledum) % p_tweedledum = (y5_tweedledum - y2_tweedledum) % p_tweedledum ∧
    x7_tweedledum = (l7b_tweedledum ^ 2 - x2_tweedledum - x5_tweedledum) % p_tweedledum ∧
    y7_tweedledum = (l7b_tweedledum * (x2_tweedledum - x7_tweedledum) - y2_tweedledum) % p_tweedledum ∧
    ((x4_tweedledum - x3_tweedledum) * l7c_tweedledum) % p_tweedledum = (y4_tweedledum - y3_tweedledum) % p_tweedledum ∧
    x7_tweedledum = (l7c_tweedledum ^ 2 - x3_tweedledum - x4_tweedledum) % p_tweedledum ∧
    y7_tweedledum = (l7c_tweedledum * (x3_tweedledum - x7_tweedledum) - y3_tweedledum) % p_tweedledum ∧
    y7_tweedledum ^ 2 % p_tweedledum = (x7_tweedledum ^ 3 + b_tweedledum) % p_tweedledum := by
  unfold p_tweedledum b_tweedledum gx_tweedledum gy_tweedledum x2_tweedledum y2_tweedledum x3_tweedledum y3_tweedledum x4_tweedledum y4_tweedledum x5_tweedledum y5_tweedledum l6a_tweedledum l6b_tweedledum l6c_tweedledum x6_tweedledum y6_tweedledum l7a_tweedledum l7b_tweedledum l7c_tweedledum x7_tweedledum y7_tweedledum
  norm_num

def p_tweedledee : ℤ := 28948022309329048855892746252171976963322203655954433126947083963168578338817
def b_tweedledee : ℤ := 5
def gx_tweedledee : ℤ := 28948022309329048855892746252171976963322203655954433126947083963168578338816
def gy_tweedledee : ℤ := 2
def x2_tweedledee : ℤ := 12664759760331458874453076485325239921453464099480064493039349233886253023235
def y2_tweedledee : ℤ := 19449452489080454700052938888178047022232105581344384757167572037753888571388
def x3_tweedledee : ℤ := 19904549658061278899373467259880639130828501990582395692705381832477255773753
def y3_tweedledee : ℤ := 19248348842401057686384651544564088509087795749268216915608386489902851277546
def x4_tweedledee : ℤ := 1240957519352747692685994303053533087155538457086757873748695101180709969401
def y4_tweedledee : ℤ := 15983715995879671463671614047852707635064783451011157398870467318278308188569
def x5_tweedledee : ℤ := 7020159533105471532850125512833106489958777053887656865621639869276766980621
def y5_tweedledee : ℤ := 14154772649574531842821904904807317226556503682224377363677872427462847605200
def l6a_tweedledee : ℤ := 25661197028013375731685541089529917707801959962463885265234755297964826156273
def l6b_tweedledee : ℤ := 22354087741295037089041199627868849436814476533405831973640049213165271792042
def l6c_tweedledee : ℤ := 6549990578667341621893590080341716082504759369233333212662673880544967255168
def x6_tweedledee : ℤ := 6287320179575559087940346409289509656573342916495303779269823352215191343791
def y6_tweedledee : ℤ := 11684751901699261017042598048216061673609179919499587151636944049955779208112
def l7a_tweedledee : ℤ := 7248151959780666534370280653875436207773800076839056974106882037851656402550
def l7b_tweedledee : ℤ := 22365234123743441409438293718701291403757725696256280666010160260224783609887
def l7c_tweedledee : ℤ := 5291486859829384150365563721517492393161946968226131329289491771325155461664
def x7_tweedledee : ℤ := 11224403330347994390733525462491685278621489130149768278826416371573621763711
def y7_tweedledee : ℤ := 12269451273191888672771807619277456733274295172474106850116220528263642159903

theorem tweedledee_3path_6g_and_7g_cert :
    (2 * y3_tweedledee * l6a_tweedledee) % p_tweedledee = (3 * x3_tweedledee ^ 2) % p_tweedledee ∧
    x6_tweedledee = (l6a_tweedledee ^ 2 - 2 * x3_tweedledee) % p_tweedledee ∧
    y6_tweedledee = (l6a_tweedledee * (x3_tweedledee - x6_tweedledee) - y3_tweedledee) % p_tweedledee ∧
    ((x5_tweedledee - gx_tweedledee) * l6b_tweedledee) % p_tweedledee = (y5_tweedledee - gy_tweedledee) % p_tweedledee ∧
    x6_tweedledee = (l6b_tweedledee ^ 2 - gx_tweedledee - x5_tweedledee) % p_tweedledee ∧
    y6_tweedledee = (l6b_tweedledee * (gx_tweedledee - x6_tweedledee) - gy_tweedledee) % p_tweedledee ∧
    ((x4_tweedledee - x2_tweedledee) * l6c_tweedledee) % p_tweedledee = (y4_tweedledee - y2_tweedledee) % p_tweedledee ∧
    x6_tweedledee = (l6c_tweedledee ^ 2 - x2_tweedledee - x4_tweedledee) % p_tweedledee ∧
    y6_tweedledee = (l6c_tweedledee * (x2_tweedledee - x6_tweedledee) - y2_tweedledee) % p_tweedledee ∧
    y6_tweedledee ^ 2 % p_tweedledee = (x6_tweedledee ^ 3 + b_tweedledee) % p_tweedledee ∧
    ((x6_tweedledee - gx_tweedledee) * l7a_tweedledee) % p_tweedledee = (y6_tweedledee - gy_tweedledee) % p_tweedledee ∧
    x7_tweedledee = (l7a_tweedledee ^ 2 - gx_tweedledee - x6_tweedledee) % p_tweedledee ∧
    y7_tweedledee = (l7a_tweedledee * (gx_tweedledee - x7_tweedledee) - gy_tweedledee) % p_tweedledee ∧
    ((x5_tweedledee - x2_tweedledee) * l7b_tweedledee) % p_tweedledee = (y5_tweedledee - y2_tweedledee) % p_tweedledee ∧
    x7_tweedledee = (l7b_tweedledee ^ 2 - x2_tweedledee - x5_tweedledee) % p_tweedledee ∧
    y7_tweedledee = (l7b_tweedledee * (x2_tweedledee - x7_tweedledee) - y2_tweedledee) % p_tweedledee ∧
    ((x4_tweedledee - x3_tweedledee) * l7c_tweedledee) % p_tweedledee = (y4_tweedledee - y3_tweedledee) % p_tweedledee ∧
    x7_tweedledee = (l7c_tweedledee ^ 2 - x3_tweedledee - x4_tweedledee) % p_tweedledee ∧
    y7_tweedledee = (l7c_tweedledee * (x3_tweedledee - x7_tweedledee) - y3_tweedledee) % p_tweedledee ∧
    y7_tweedledee ^ 2 % p_tweedledee = (x7_tweedledee ^ 3 + b_tweedledee) % p_tweedledee := by
  unfold p_tweedledee b_tweedledee gx_tweedledee gy_tweedledee x2_tweedledee y2_tweedledee x3_tweedledee y3_tweedledee x4_tweedledee y4_tweedledee x5_tweedledee y5_tweedledee l6a_tweedledee l6b_tweedledee l6c_tweedledee x6_tweedledee y6_tweedledee l7a_tweedledee l7b_tweedledee l7c_tweedledee x7_tweedledee y7_tweedledee
  norm_num

end B51B_2
