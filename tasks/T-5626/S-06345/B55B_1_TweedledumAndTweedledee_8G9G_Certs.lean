import Mathlib.Tactic.NormNum

namespace B55B_1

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
def x7_tweedledum : ℤ := 5639906123795824734838985971534477663199544430328451149275431378057147929739
def y7_tweedledum : ℤ := 7786999473722480032269495639777658611749877587406498905761883048846174806998
def l8a_tweedledum : ℤ := 16132226969502418676129192660959937077215876638380931852786376989715556355697
def l8b_tweedledum : ℤ := 1698576179499188194169785859896516334974492309743525501394419745485624378627
def l8c_tweedledum : ℤ := 15411835890583937774807074741277397841097973662249897790420686147057761927168
def x8_tweedledum : ℤ := 3991546381628739989696525379227041447421325622587385664112444644393244541182
def y8_tweedledum : ℤ := 27667310058437711608541229532546791303568876492213684323141861465234420064677
def l9a_tweedledum : ℤ := 4670231473545735808489267494569544033731492571687589610622649149950691285137
def l9b_tweedledum : ℤ := 28079824385041710644578613043595043091197637623397604404597056697459047243156
def l9c_tweedledum : ℤ := 7246499325121813695197152138189128789415778634770829436063351700895833782703
def x9_tweedledum : ℤ := 24573008257732528159649685371314205700596676019151960781536654354975745480279
def y9_tweedledum : ℤ := 19782676579725919791324659596911410268327887625332913850732352981297506562254

theorem tweedledum_3path_8g_and_9g_cert :
    (2 * y4_tweedledum * l8a_tweedledum) % p_tweedledum = (3 * x4_tweedledum ^ 2) % p_tweedledum ∧
    x8_tweedledum = (l8a_tweedledum ^ 2 - 2 * x4_tweedledum) % p_tweedledum ∧
    y8_tweedledum = (l8a_tweedledum * (x4_tweedledum - x8_tweedledum) - y4_tweedledum) % p_tweedledum ∧
    ((x7_tweedledum - gx_tweedledum) * l8b_tweedledum) % p_tweedledum = (y7_tweedledum - gy_tweedledum) % p_tweedledum ∧
    x8_tweedledum = (l8b_tweedledum ^ 2 - gx_tweedledum - x7_tweedledum) % p_tweedledum ∧
    y8_tweedledum = (l8b_tweedledum * (gx_tweedledum - x8_tweedledum) - gy_tweedledum) % p_tweedledum ∧
    ((x5_tweedledum - x3_tweedledum) * l8c_tweedledum) % p_tweedledum = (y5_tweedledum - y3_tweedledum) % p_tweedledum ∧
    x8_tweedledum = (l8c_tweedledum ^ 2 - x3_tweedledum - x5_tweedledum) % p_tweedledum ∧
    y8_tweedledum = (l8c_tweedledum * (x3_tweedledum - x8_tweedledum) - y3_tweedledum) % p_tweedledum ∧
    y8_tweedledum ^ 2 % p_tweedledum = (x8_tweedledum ^ 3 + b_tweedledum) % p_tweedledum ∧
    ((x8_tweedledum - gx_tweedledum) * l9a_tweedledum) % p_tweedledum = (y8_tweedledum - gy_tweedledum) % p_tweedledum ∧
    x9_tweedledum = (l9a_tweedledum ^ 2 - gx_tweedledum - x8_tweedledum) % p_tweedledum ∧
    y9_tweedledum = (l9a_tweedledum * (gx_tweedledum - x9_tweedledum) - gy_tweedledum) % p_tweedledum ∧
    ((x7_tweedledum - x2_tweedledum) * l9b_tweedledum) % p_tweedledum = (y7_tweedledum - y2_tweedledum) % p_tweedledum ∧
    x9_tweedledum = (l9b_tweedledum ^ 2 - x2_tweedledum - x7_tweedledum) % p_tweedledum ∧
    y9_tweedledum = (l9b_tweedledum * (x2_tweedledum - x9_tweedledum) - y2_tweedledum) % p_tweedledum ∧
    ((x5_tweedledum - x4_tweedledum) * l9c_tweedledum) % p_tweedledum = (y5_tweedledum - y4_tweedledum) % p_tweedledum ∧
    x9_tweedledum = (l9c_tweedledum ^ 2 - x4_tweedledum - x5_tweedledum) % p_tweedledum ∧
    y9_tweedledum = (l9c_tweedledum * (x4_tweedledum - x9_tweedledum) - y4_tweedledum) % p_tweedledum ∧
    y9_tweedledum ^ 2 % p_tweedledum = (x9_tweedledum ^ 3 + b_tweedledum) % p_tweedledum := by
  unfold p_tweedledum b_tweedledum gx_tweedledum gy_tweedledum x2_tweedledum y2_tweedledum x3_tweedledum y3_tweedledum x4_tweedledum y4_tweedledum x5_tweedledum y5_tweedledum x7_tweedledum y7_tweedledum l8a_tweedledum l8b_tweedledum l8c_tweedledum x8_tweedledum y8_tweedledum l9a_tweedledum l9b_tweedledum l9c_tweedledum x9_tweedledum y9_tweedledum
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
def x7_tweedledee : ℤ := 11224403330347994390733525462491685278621489130149768278826416371573621763711
def y7_tweedledee : ℤ := 12269451273191888672771807619277456733274295172474106850116220528263642159903
def l8a_tweedledee : ℤ := 16691125529340665760500361469315681677112151166717796142794457403312201068822
def l8b_tweedledee : ℤ := 10069478488146890869932309517514073843041813613614042596610027233309794365500
def l8c_tweedledee : ℤ := 23928056933271708273472296223515705349682926832024064405140123346463109779333
def x8_tweedledee : ℤ := 16569190584097246694103035863620394537030482977756511852689287370791669587469
def y8_tweedledee : ℤ := 13204216337836832018328348654076525905197975477080209835589051155989322166581
def l9a_tweedledee : ℤ := 23428527734641329932131350555232639746139825802008877274012291106786980126610
def l9b_tweedledee : ℤ := 26261000645455958588090473509703719348351088501634311588885547349304629907405
def l9c_tweedledee : ℤ := 19738722539948380089913388756860483573408939562956130769100268888758762808784
def x9_tweedledee : ℤ := 10242506723066063214723383846458108035078771339462229140055708715121544398627
def y9_tweedledee : ℤ := 1196305922159887725503678486179269404406543436211749264861912671372933874654

theorem tweedledee_3path_8g_and_9g_cert :
    (2 * y4_tweedledee * l8a_tweedledee) % p_tweedledee = (3 * x4_tweedledee ^ 2) % p_tweedledee ∧
    x8_tweedledee = (l8a_tweedledee ^ 2 - 2 * x4_tweedledee) % p_tweedledee ∧
    y8_tweedledee = (l8a_tweedledee * (x4_tweedledee - x8_tweedledee) - y4_tweedledee) % p_tweedledee ∧
    ((x7_tweedledee - gx_tweedledee) * l8b_tweedledee) % p_tweedledee = (y7_tweedledee - gy_tweedledee) % p_tweedledee ∧
    x8_tweedledee = (l8b_tweedledee ^ 2 - gx_tweedledee - x7_tweedledee) % p_tweedledee ∧
    y8_tweedledee = (l8b_tweedledee * (gx_tweedledee - x8_tweedledee) - gy_tweedledee) % p_tweedledee ∧
    ((x5_tweedledee - x3_tweedledee) * l8c_tweedledee) % p_tweedledee = (y5_tweedledee - y3_tweedledee) % p_tweedledee ∧
    x8_tweedledee = (l8c_tweedledee ^ 2 - x3_tweedledee - x5_tweedledee) % p_tweedledee ∧
    y8_tweedledee = (l8c_tweedledee * (x3_tweedledee - x8_tweedledee) - y3_tweedledee) % p_tweedledee ∧
    y8_tweedledee ^ 2 % p_tweedledee = (x8_tweedledee ^ 3 + b_tweedledee) % p_tweedledee ∧
    ((x8_tweedledee - gx_tweedledee) * l9a_tweedledee) % p_tweedledee = (y8_tweedledee - gy_tweedledee) % p_tweedledee ∧
    x9_tweedledee = (l9a_tweedledee ^ 2 - gx_tweedledee - x8_tweedledee) % p_tweedledee ∧
    y9_tweedledee = (l9a_tweedledee * (gx_tweedledee - x9_tweedledee) - gy_tweedledee) % p_tweedledee ∧
    ((x7_tweedledee - x2_tweedledee) * l9b_tweedledee) % p_tweedledee = (y7_tweedledee - y2_tweedledee) % p_tweedledee ∧
    x9_tweedledee = (l9b_tweedledee ^ 2 - x2_tweedledee - x7_tweedledee) % p_tweedledee ∧
    y9_tweedledee = (l9b_tweedledee * (x2_tweedledee - x9_tweedledee) - y2_tweedledee) % p_tweedledee ∧
    ((x5_tweedledee - x4_tweedledee) * l9c_tweedledee) % p_tweedledee = (y5_tweedledee - y4_tweedledee) % p_tweedledee ∧
    x9_tweedledee = (l9c_tweedledee ^ 2 - x4_tweedledee - x5_tweedledee) % p_tweedledee ∧
    y9_tweedledee = (l9c_tweedledee * (x4_tweedledee - x9_tweedledee) - y4_tweedledee) % p_tweedledee ∧
    y9_tweedledee ^ 2 % p_tweedledee = (x9_tweedledee ^ 3 + b_tweedledee) % p_tweedledee := by
  unfold p_tweedledee b_tweedledee gx_tweedledee gy_tweedledee x2_tweedledee y2_tweedledee x3_tweedledee y3_tweedledee x4_tweedledee y4_tweedledee x5_tweedledee y5_tweedledee x7_tweedledee y7_tweedledee l8a_tweedledee l8b_tweedledee l8c_tweedledee x8_tweedledee y8_tweedledee l9a_tweedledee l9b_tweedledee l9c_tweedledee x9_tweedledee y9_tweedledee
  norm_num

end B55B_1
