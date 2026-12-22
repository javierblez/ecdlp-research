import Mathlib.Tactic.NormNum

namespace B59B_1

def p_tweedledum : ℤ := 28948022309329048855892746252171976963322203655955319056773317069363642105857
def b_tweedledum : ℤ := 5
def gx_tweedledum : ℤ := 28948022309329048855892746252171976963322203655955319056773317069363642105856
def gy_tweedledum : ℤ := 2
def x2_tweedledum : ℤ := 12664759760331458874453076485325239921453464099480452087338326217846593421315
def y2_tweedledum : ℤ := 19449452489080454700052938888178047022232105581344979991269572405978697039868
def x4_tweedledum : ℤ := 12642270855151957312990459446454921000663643656467594045830233922602880859868
def y4_tweedledum : ℤ := 16966508911081835361965818106291496570136930840594624195491587663034100291892
def x5_tweedledum : ℤ := 21750931734356941121080046321781457143576159125578336385627345491650749267524
def y5_tweedledum : ℤ := 3356820448322701880289951541198307668407902554474266164363542170436299452987
def x6_tweedledum : ℤ := 7448215134134337430211129162286014801053402126813551559258476377144745979275
def y6_tweedledum : ℤ := 495946144973379530378735989749892473716611788163246013752532448551538506572
def x9_tweedledum : ℤ := 24573008257732528159649685371314205700596676019151960781536654354975745480279
def y9_tweedledum : ℤ := 19782676579725919791324659596911410268327887625332913850732352981297506562254
def l10a_tweedledum : ℤ := 7371703285458889067730987806957039531333035089457127510171187190402793620070
def l10b_tweedledum : ℤ := 13681163078263416161955143686108263063448847029983990101453509928277373695498
def l10c_tweedledum : ℤ := 13281586971651431674486857396139833477057512543386126670234394125280514837761
def x10_tweedledum : ℤ := 20097950529937618158784982244644996059884856700629440747538686729699081811475
def y10_tweedledum : ℤ := 16920664477755941567735967305513018563964222639329327484429761969709489109206
def l11a_tweedledum : ℤ := 5000857387915010035577338464440294197171857810610628390669816730447263464637
def l11b_tweedledum : ℤ := 11445014888846163983559295587505563019790153926605788727929997391383726633670
def l11c_tweedledum : ℤ := 4726485241640100920642887843239775352697779778699063033558536416957364444267
def x11_tweedledum : ℤ := 26026269005055495170316241003894547564493530801014593998135954426101670094500
def y11_tweedledum : ℤ := 7630840817584829574526532808588034034965425038558046390309290774915394812921

theorem tweedledum_3path_10g_and_11g_cert :
    (2 * y5_tweedledum * l10a_tweedledum) % p_tweedledum = (3 * x5_tweedledum ^ 2) % p_tweedledum ∧
    x10_tweedledum = (l10a_tweedledum ^ 2 - 2 * x5_tweedledum) % p_tweedledum ∧
    y10_tweedledum = (l10a_tweedledum * (x5_tweedledum - x10_tweedledum) - y5_tweedledum) % p_tweedledum ∧
    ((x9_tweedledum - gx_tweedledum) * l10b_tweedledum) % p_tweedledum = (y9_tweedledum - gy_tweedledum) % p_tweedledum ∧
    x10_tweedledum = (l10b_tweedledum ^ 2 - gx_tweedledum - x9_tweedledum) % p_tweedledum ∧
    y10_tweedledum = (l10b_tweedledum * (gx_tweedledum - x10_tweedledum) - gy_tweedledum) % p_tweedledum ∧
    ((x6_tweedledum - x4_tweedledum) * l10c_tweedledum) % p_tweedledum = (y6_tweedledum - y4_tweedledum) % p_tweedledum ∧
    x10_tweedledum = (l10c_tweedledum ^ 2 - x4_tweedledum - x6_tweedledum) % p_tweedledum ∧
    y10_tweedledum = (l10c_tweedledum * (x4_tweedledum - x10_tweedledum) - y4_tweedledum) % p_tweedledum ∧
    y10_tweedledum ^ 2 % p_tweedledum = (x10_tweedledum ^ 3 + b_tweedledum) % p_tweedledum ∧
    ((x10_tweedledum - gx_tweedledum) * l11a_tweedledum) % p_tweedledum = (y10_tweedledum - gy_tweedledum) % p_tweedledum ∧
    x11_tweedledum = (l11a_tweedledum ^ 2 - gx_tweedledum - x10_tweedledum) % p_tweedledum ∧
    y11_tweedledum = (l11a_tweedledum * (gx_tweedledum - x11_tweedledum) - gy_tweedledum) % p_tweedledum ∧
    ((x9_tweedledum - x2_tweedledum) * l11b_tweedledum) % p_tweedledum = (y9_tweedledum - y2_tweedledum) % p_tweedledum ∧
    x11_tweedledum = (l11b_tweedledum ^ 2 - x2_tweedledum - x9_tweedledum) % p_tweedledum ∧
    y11_tweedledum = (l11b_tweedledum * (x2_tweedledum - x11_tweedledum) - y2_tweedledum) % p_tweedledum ∧
    ((x6_tweedledum - x5_tweedledum) * l11c_tweedledum) % p_tweedledum = (y6_tweedledum - y5_tweedledum) % p_tweedledum ∧
    x11_tweedledum = (l11c_tweedledum ^ 2 - x5_tweedledum - x6_tweedledum) % p_tweedledum ∧
    y11_tweedledum = (l11c_tweedledum * (x5_tweedledum - x11_tweedledum) - y5_tweedledum) % p_tweedledum ∧
    y11_tweedledum ^ 2 % p_tweedledum = (x11_tweedledum ^ 3 + b_tweedledum) % p_tweedledum := by
  unfold p_tweedledum b_tweedledum gx_tweedledum gy_tweedledum x2_tweedledum y2_tweedledum x4_tweedledum y4_tweedledum x5_tweedledum y5_tweedledum x6_tweedledum y6_tweedledum x9_tweedledum y9_tweedledum l10a_tweedledum l10b_tweedledum l10c_tweedledum x10_tweedledum y10_tweedledum l11a_tweedledum l11b_tweedledum l11c_tweedledum x11_tweedledum y11_tweedledum
  norm_num

def p_tweedledee : ℤ := 28948022309329048855892746252171976963322203655954433126947083963168578338817
def b_tweedledee : ℤ := 5
def gx_tweedledee : ℤ := 28948022309329048855892746252171976963322203655954433126947083963168578338816
def gy_tweedledee : ℤ := 2
def x2_tweedledee : ℤ := 12664759760331458874453076485325239921453464099480064493039349233886253023235
def y2_tweedledee : ℤ := 19449452489080454700052938888178047022232105581344384757167572037753888571388
def x4_tweedledee : ℤ := 1240957519352747692685994303053533087155538457086757873748695101180709969401
def y4_tweedledee : ℤ := 15983715995879671463671614047852707635064783451011157398870467318278308188569
def x5_tweedledee : ℤ := 7020159533105471532850125512833106489958777053887656865621639869276766980621
def y5_tweedledee : ℤ := 14154772649574531842821904904807317226556503682224377363677872427462847605200
def x6_tweedledee : ℤ := 6287320179575559087940346409289509656573342916495303779269823352215191343791
def y6_tweedledee : ℤ := 11684751901699261017042598048216061673609179919499587151636944049955779208112
def x9_tweedledee : ℤ := 10242506723066063214723383846458108035078771339462229140055708715121544398627
def y9_tweedledee : ℤ := 1196305922159887725503678486179269404406543436211749264861912671372933874654
def l10a_tweedledee : ℤ := 12393227022578194938456226442644086929810167381166559398340703176289685262394
def l10b_tweedledee : ℤ := 13035435206663430451261160953471441206244265223980971276946913908871340840258
def l10c_tweedledee : ℤ := 10420070005316773452133350082463075342838728253531270072407133584464831857000
def x10_tweedledee : ℤ := 18873001802959865383844935299812012962261901291107219742012633771391176585285
def y10_tweedledee : ℤ := 13499274837560500108929851662920674923474125888127815667907446814431452890254
def l11a_tweedledee : ℤ := 24319908386574415448625819339462683123044592789840162248562335885975114047349
def l11b_tweedledee : ℤ := 1170315706576534830021047477719153125136103443878092116825394840885731964085
def l11c_tweedledee : ℤ := 14359047667857573298040846154237920616040283637600889673262989849099527517701
def x11_tweedledee : ℤ := 20527999879446447631415686467556377930011663425922314618559647604827081642177
def y11_tweedledee : ℤ := 25129373880088074644054983258056380228021758495269101098151072753396116650061

theorem tweedledee_3path_10g_and_11g_cert :
    (2 * y5_tweedledee * l10a_tweedledee) % p_tweedledee = (3 * x5_tweedledee ^ 2) % p_tweedledee ∧
    x10_tweedledee = (l10a_tweedledee ^ 2 - 2 * x5_tweedledee) % p_tweedledee ∧
    y10_tweedledee = (l10a_tweedledee * (x5_tweedledee - x10_tweedledee) - y5_tweedledee) % p_tweedledee ∧
    ((x9_tweedledee - gx_tweedledee) * l10b_tweedledee) % p_tweedledee = (y9_tweedledee - gy_tweedledee) % p_tweedledee ∧
    x10_tweedledee = (l10b_tweedledee ^ 2 - gx_tweedledee - x9_tweedledee) % p_tweedledee ∧
    y10_tweedledee = (l10b_tweedledee * (gx_tweedledee - x10_tweedledee) - gy_tweedledee) % p_tweedledee ∧
    ((x6_tweedledee - x4_tweedledee) * l10c_tweedledee) % p_tweedledee = (y6_tweedledee - y4_tweedledee) % p_tweedledee ∧
    x10_tweedledee = (l10c_tweedledee ^ 2 - x4_tweedledee - x6_tweedledee) % p_tweedledee ∧
    y10_tweedledee = (l10c_tweedledee * (x4_tweedledee - x10_tweedledee) - y4_tweedledee) % p_tweedledee ∧
    y10_tweedledee ^ 2 % p_tweedledee = (x10_tweedledee ^ 3 + b_tweedledee) % p_tweedledee ∧
    ((x10_tweedledee - gx_tweedledee) * l11a_tweedledee) % p_tweedledee = (y10_tweedledee - gy_tweedledee) % p_tweedledee ∧
    x11_tweedledee = (l11a_tweedledee ^ 2 - gx_tweedledee - x10_tweedledee) % p_tweedledee ∧
    y11_tweedledee = (l11a_tweedledee * (gx_tweedledee - x11_tweedledee) - gy_tweedledee) % p_tweedledee ∧
    ((x9_tweedledee - x2_tweedledee) * l11b_tweedledee) % p_tweedledee = (y9_tweedledee - y2_tweedledee) % p_tweedledee ∧
    x11_tweedledee = (l11b_tweedledee ^ 2 - x2_tweedledee - x9_tweedledee) % p_tweedledee ∧
    y11_tweedledee = (l11b_tweedledee * (x2_tweedledee - x11_tweedledee) - y2_tweedledee) % p_tweedledee ∧
    ((x6_tweedledee - x5_tweedledee) * l11c_tweedledee) % p_tweedledee = (y6_tweedledee - y5_tweedledee) % p_tweedledee ∧
    x11_tweedledee = (l11c_tweedledee ^ 2 - x5_tweedledee - x6_tweedledee) % p_tweedledee ∧
    y11_tweedledee = (l11c_tweedledee * (x5_tweedledee - x11_tweedledee) - y5_tweedledee) % p_tweedledee ∧
    y11_tweedledee ^ 2 % p_tweedledee = (x11_tweedledee ^ 3 + b_tweedledee) % p_tweedledee := by
  unfold p_tweedledee b_tweedledee gx_tweedledee gy_tweedledee x2_tweedledee y2_tweedledee x4_tweedledee y4_tweedledee x5_tweedledee y5_tweedledee x6_tweedledee y6_tweedledee x9_tweedledee y9_tweedledee l10a_tweedledee l10b_tweedledee l10c_tweedledee x10_tweedledee y10_tweedledee l11a_tweedledee l11b_tweedledee l11c_tweedledee x11_tweedledee y11_tweedledee
  norm_num

end B59B_1
