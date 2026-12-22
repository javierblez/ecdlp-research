import Mathlib.Tactic.NormNum

namespace B67B_1

def p_tweedledum : ℤ := 28948022309329048855892746252171976963322203655955319056773317069363642105857
def b_tweedledum : ℤ := 5
def gx_tweedledum : ℤ := 28948022309329048855892746252171976963322203655955319056773317069363642105856
def gy_tweedledum : ℤ := 2
def x2_tweedledum : ℤ := 12664759760331458874453076485325239921453464099480452087338326217846593421315
def y2_tweedledum : ℤ := 19449452489080454700052938888178047022232105581344979991269572405978697039868
def x6_tweedledum : ℤ := 7448215134134337430211129162286014801053402126813551559258476377144745979275
def y6_tweedledum : ℤ := 495946144973379530378735989749892473716611788163246013752532448551538506572
def x7_tweedledum : ℤ := 5639906123795824734838985971534477663199544430328451149275431378057147929739
def y7_tweedledum : ℤ := 7786999473722480032269495639777658611749877587406498905761883048846174806998
def x8_tweedledum : ℤ := 3991546381628739989696525379227041447421325622587385664112444644393244541182
def y8_tweedledum : ℤ := 27667310058437711608541229532546791303568876492213684323141861465234420064677
def x13_tweedledum : ℤ := 1399461335261579853267057775680046792766303476591597065828087969563653328958
def y13_tweedledum : ℤ := 14094883973312442653430085805695059788893246647185980295474518126274152135847
def l14a_tweedledum : ℤ := 2397559562970077544338344112577971858867263826436028026533890619914984859916
def l14b_tweedledum : ℤ := 26845698785345546343603161704084452807896503518044463037672278878461099331513
def l14c_tweedledum : ℤ := 1179707217161848863669878727415449766550468866856348444698945425389506035627
def x14_tweedledum : ℤ := 1191734419379058177316828287603064636104903935629093294476673388603338494007
def y14_tweedledum : ℤ := 9484186838551876324590454440495104094220921859270056806803080457415195221147
def l15a_tweedledum : ℤ := 1302224605944343640021476574608234720730636158702364183091869322747493232058
def l15b_tweedledum : ℤ := 20910917813957627769651451715649693287796588762757997456570818933867682037106
def l15c_tweedledum : ℤ := 2001207989415232990190034827289690244623407675394866708231340197176853713347
def x15_tweedledum : ℤ := 23576158695170141294383092670124755224527856503017082975887563868307766626176
def y15_tweedledum : ℤ := 41195938453621510113069538775864127404357526074152656041861758026472200879

theorem tweedledum_3path_14g_and_15g_cert :
    (y14_tweedledum ^ 2 - (x14_tweedledum ^ 3 + b_tweedledum)) % p_tweedledum = 0 ∧
    (l14a_tweedledum * (2 * y7_tweedledum) - 3 * x7_tweedledum ^ 2) % p_tweedledum = 0 ∧
    (l14a_tweedledum ^ 2 - 2 * x7_tweedledum - x14_tweedledum) % p_tweedledum = 0 ∧
    (l14a_tweedledum * (x7_tweedledum - x14_tweedledum) - y7_tweedledum - y14_tweedledum) % p_tweedledum = 0 ∧
    (l14b_tweedledum * (x13_tweedledum - gx_tweedledum) - (y13_tweedledum - gy_tweedledum)) % p_tweedledum = 0 ∧
    (l14b_tweedledum ^ 2 - gx_tweedledum - x13_tweedledum - x14_tweedledum) % p_tweedledum = 0 ∧
    (l14b_tweedledum * (gx_tweedledum - x14_tweedledum) - gy_tweedledum - y14_tweedledum) % p_tweedledum = 0 ∧
    (l14c_tweedledum * (x8_tweedledum - x6_tweedledum) - (y8_tweedledum - y6_tweedledum)) % p_tweedledum = 0 ∧
    (l14c_tweedledum ^ 2 - x6_tweedledum - x8_tweedledum - x14_tweedledum) % p_tweedledum = 0 ∧
    (l14c_tweedledum * (x6_tweedledum - x14_tweedledum) - y6_tweedledum - y14_tweedledum) % p_tweedledum = 0 ∧
    (y15_tweedledum ^ 2 - (x15_tweedledum ^ 3 + b_tweedledum)) % p_tweedledum = 0 ∧
    (l15a_tweedledum * (x14_tweedledum - gx_tweedledum) - (y14_tweedledum - gy_tweedledum)) % p_tweedledum = 0 ∧
    (l15a_tweedledum ^ 2 - gx_tweedledum - x14_tweedledum - x15_tweedledum) % p_tweedledum = 0 ∧
    (l15a_tweedledum * (gx_tweedledum - x15_tweedledum) - gy_tweedledum - y15_tweedledum) % p_tweedledum = 0 ∧
    (l15b_tweedledum * (x13_tweedledum - x2_tweedledum) - (y13_tweedledum - y2_tweedledum)) % p_tweedledum = 0 ∧
    (l15b_tweedledum ^ 2 - x2_tweedledum - x13_tweedledum - x15_tweedledum) % p_tweedledum = 0 ∧
    (l15b_tweedledum * (x2_tweedledum - x15_tweedledum) - y2_tweedledum - y15_tweedledum) % p_tweedledum = 0 ∧
    (l15c_tweedledum * (x8_tweedledum - x7_tweedledum) - (y8_tweedledum - y7_tweedledum)) % p_tweedledum = 0 ∧
    (l15c_tweedledum ^ 2 - x7_tweedledum - x8_tweedledum - x15_tweedledum) % p_tweedledum = 0 ∧
    (l15c_tweedledum * (x7_tweedledum - x15_tweedledum) - y7_tweedledum - y15_tweedledum) % p_tweedledum = 0 := by
  unfold p_tweedledum b_tweedledum gx_tweedledum gy_tweedledum x2_tweedledum y2_tweedledum x6_tweedledum y6_tweedledum x7_tweedledum y7_tweedledum x8_tweedledum y8_tweedledum x13_tweedledum y13_tweedledum l14a_tweedledum l14b_tweedledum l14c_tweedledum x14_tweedledum y14_tweedledum l15a_tweedledum l15b_tweedledum l15c_tweedledum x15_tweedledum y15_tweedledum
  norm_num

def p_tweedledee : ℤ := 28948022309329048855892746252171976963322203655954433126947083963168578338817
def b_tweedledee : ℤ := 5
def gx_tweedledee : ℤ := 28948022309329048855892746252171976963322203655954433126947083963168578338816
def gy_tweedledee : ℤ := 2
def x2_tweedledee : ℤ := 12664759760331458874453076485325239921453464099480064493039349233886253023235
def y2_tweedledee : ℤ := 19449452489080454700052938888178047022232105581344384757167572037753888571388
def x6_tweedledee : ℤ := 6287320179575559087940346409289509656573342916495303779269823352215191343791
def y6_tweedledee : ℤ := 11684751901699261017042598048216061673609179919499587151636944049955779208112
def x7_tweedledee : ℤ := 11224403330347994390733525462491685278621489130149768278826416371573621763711
def y7_tweedledee : ℤ := 12269451273191888672771807619277456733274295172474106850116220528263642159903
def x8_tweedledee : ℤ := 16569190584097246694103035863620394537030482977756511852689287370791669587469
def y8_tweedledee : ℤ := 13204216337836832018328348654076525905197975477080209835589051155989322166581
def x13_tweedledee : ℤ := 27546473283507948030468362342369537865925934944954330285025193086458047080016
def y13_tweedledee : ℤ := 2804596816055610867692473413026307161460646003839878733297996798583305225755
def l14a_tweedledee : ℤ := 313125419096823533629288734970890764753356204362770312035787338260891878782
def l14b_tweedledee : ℤ := 6360279172438947895313081257060584515310295158372857646406982549673213685356
def l14c_tweedledee : ℤ := 26439821200059648053960006123504230092807546323542217816479726105971332254649
def x14_tweedledee : ℤ := 19364095160524538997660674155220621625716503079985978684934913576567243407673
def y14_tweedledee : ℤ := 26793000222738354327760882105429858553197578588902359837254177750322689965658
def l15a_tweedledee : ℤ := 8345558409431860729565487638581869793906682305726450268721800930863382904597
def l15b_tweedledee : ℤ := 7468832004538546410905382332599460068386426550110699633392012489744452005248
def l15c_tweedledee : ℤ := 27537227649710842249155213108210663678940428552429611111094644998983058756696
def x15_tweedledee : ℤ := 6552808199867972290102609929153677655431453767859000297573056205178048994574
def y15_tweedledee : ℤ := 13672405218756162996041017526263088637348344325000343885188341251333470560108

theorem tweedledee_3path_14g_and_15g_cert :
    (y14_tweedledee ^ 2 - (x14_tweedledee ^ 3 + b_tweedledee)) % p_tweedledee = 0 ∧
    (l14a_tweedledee * (2 * y7_tweedledee) - 3 * x7_tweedledee ^ 2) % p_tweedledee = 0 ∧
    (l14a_tweedledee ^ 2 - 2 * x7_tweedledee - x14_tweedledee) % p_tweedledee = 0 ∧
    (l14a_tweedledee * (x7_tweedledee - x14_tweedledee) - y7_tweedledee - y14_tweedledee) % p_tweedledee = 0 ∧
    (l14b_tweedledee * (x13_tweedledee - gx_tweedledee) - (y13_tweedledee - gy_tweedledee)) % p_tweedledee = 0 ∧
    (l14b_tweedledee ^ 2 - gx_tweedledee - x13_tweedledee - x14_tweedledee) % p_tweedledee = 0 ∧
    (l14b_tweedledee * (gx_tweedledee - x14_tweedledee) - gy_tweedledee - y14_tweedledee) % p_tweedledee = 0 ∧
    (l14c_tweedledee * (x8_tweedledee - x6_tweedledee) - (y8_tweedledee - y6_tweedledee)) % p_tweedledee = 0 ∧
    (l14c_tweedledee ^ 2 - x6_tweedledee - x8_tweedledee - x14_tweedledee) % p_tweedledee = 0 ∧
    (l14c_tweedledee * (x6_tweedledee - x14_tweedledee) - y6_tweedledee - y14_tweedledee) % p_tweedledee = 0 ∧
    (y15_tweedledee ^ 2 - (x15_tweedledee ^ 3 + b_tweedledee)) % p_tweedledee = 0 ∧
    (l15a_tweedledee * (x14_tweedledee - gx_tweedledee) - (y14_tweedledee - gy_tweedledee)) % p_tweedledee = 0 ∧
    (l15a_tweedledee ^ 2 - gx_tweedledee - x14_tweedledee - x15_tweedledee) % p_tweedledee = 0 ∧
    (l15a_tweedledee * (gx_tweedledee - x15_tweedledee) - gy_tweedledee - y15_tweedledee) % p_tweedledee = 0 ∧
    (l15b_tweedledee * (x13_tweedledee - x2_tweedledee) - (y13_tweedledee - y2_tweedledee)) % p_tweedledee = 0 ∧
    (l15b_tweedledee ^ 2 - x2_tweedledee - x13_tweedledee - x15_tweedledee) % p_tweedledee = 0 ∧
    (l15b_tweedledee * (x2_tweedledee - x15_tweedledee) - y2_tweedledee - y15_tweedledee) % p_tweedledee = 0 ∧
    (l15c_tweedledee * (x8_tweedledee - x7_tweedledee) - (y8_tweedledee - y7_tweedledee)) % p_tweedledee = 0 ∧
    (l15c_tweedledee ^ 2 - x7_tweedledee - x8_tweedledee - x15_tweedledee) % p_tweedledee = 0 ∧
    (l15c_tweedledee * (x7_tweedledee - x15_tweedledee) - y7_tweedledee - y15_tweedledee) % p_tweedledee = 0 := by
  unfold p_tweedledee b_tweedledee gx_tweedledee gy_tweedledee x2_tweedledee y2_tweedledee x6_tweedledee y6_tweedledee x7_tweedledee y7_tweedledee x8_tweedledee y8_tweedledee x13_tweedledee y13_tweedledee l14a_tweedledee l14b_tweedledee l14c_tweedledee x14_tweedledee y14_tweedledee l15a_tweedledee l15b_tweedledee l15c_tweedledee x15_tweedledee y15_tweedledee
  norm_num

end B67B_1
