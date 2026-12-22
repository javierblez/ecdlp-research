import Mathlib.Tactic.NormNum

def p_tweedledum : ℤ := (2894802230932904885589274625217197696 * 10 ^ 40 + 3322203655955319056773317069363642105857)
def b_tweedledum : ℤ := 5
def gx_tweedledum : ℤ := (2894802230932904885589274625217197696 * 10 ^ 40 + 3322203655955319056773317069363642105856)
def gy_tweedledum : ℤ := 2
def x2_tweedledum : ℤ := (1266475976033145887445307648532523992 * 10 ^ 40 + 1453464099480452087338326217846593421315)
def y2_tweedledum : ℤ := (1944945248908045470005293888817804702 * 10 ^ 40 + 2232105581344979991269572405978697039868)
def x8_tweedledum : ℤ := (399154638162873998969652537922704144 * 10 ^ 40 + 7421325622587385664112444644393244541182)
def y8_tweedledum : ℤ := (2766731005843771160854122953254679130 * 10 ^ 40 + 3568876492213684323141861465234420064677)
def x9_tweedledum : ℤ := (2457300825773252815964968537131420570 * 10 ^ 40 + 596676019151960781536654354975745480279)
def y9_tweedledum : ℤ := (1978267657972591979132465959691141026 * 10 ^ 40 + 8327887625332913850732352981297506562254)
def x10_tweedledum : ℤ := (2009795052993761815878498224464499605 * 10 ^ 40 + 9884856700629440747538686729699081811475)
def y10_tweedledum : ℤ := (1692066447775594156773596730551301856 * 10 ^ 40 + 3964222639329327484429761969709489109206)
def x17_tweedledum : ℤ := (2806178832606997373128874378580089213 * 10 ^ 40 + 1812491492323008382240308094603078845056)
def y17_tweedledum : ℤ := (2072300861601721528951847741976012409 * 10 ^ 40 + 2765215408706762626756371901085625463838)
def x18_tweedledum : ℤ := (2100713151907096293113215614245690591 * 10 ^ 40 + 8290719176208540615333398374330813448961)
def y18_tweedledum : ℤ := (1831850359083239723603870138010261132 * 10 ^ 40 + 1657213969091836189038542703155956164584)
def x19_tweedledum : ℤ := (345226934618906022628120690428855594 * 10 ^ 40 + 6474870214704366592220391703848098251296)
def y19_tweedledum : ℤ := (233493050557722530762108653752434365 * 10 ^ 40 + 1935415859470174429610872152037438245381)
def l18a_tweedledum : ℤ := (1540658506208437375703108500226917004 * 10 ^ 40 + 5904315943056335494447349633379326909156)
def l18b_tweedledum : ℤ := (214799985234147779531017826207749869 * 10 ^ 40 + 9112679467328713471880651712249712330977)
def l18c_tweedledum : ℤ := (639565345736669340356520881073045101 * 10 ^ 40 + 6186961484759935003616488855052644498795)
def l19a_tweedledum : ℤ := (2108829687954400790776802884697135605 * 10 ^ 40 + 9670069921802694836501232672153020759482)
def l19b_tweedledum : ℤ := (1599929115455322348910502054600586051 * 10 ^ 40 + 7952198475142578544188555117061822563994)
def l19c_tweedledum : ℤ := (2281371886336496550284397016313226304 * 10 ^ 40 + 2125538834875040229495072377254973973140)

theorem tweedledum_3path_18g_and_19g_cert :
    (y18_tweedledum ^ 2 - (x18_tweedledum ^ 3 + b_tweedledum)) % p_tweedledum = 0 ∧
    (y19_tweedledum ^ 2 - (x19_tweedledum ^ 3 + b_tweedledum)) % p_tweedledum = 0 ∧
    (l18a_tweedledum * (2 * y9_tweedledum) - 3 * x9_tweedledum ^ 2) % p_tweedledum = 0 ∧
    (l18a_tweedledum ^ 2 - 2 * x9_tweedledum - x18_tweedledum) % p_tweedledum = 0 ∧
    (l18a_tweedledum * (x9_tweedledum - x18_tweedledum) - y9_tweedledum - y18_tweedledum) % p_tweedledum = 0 ∧
    (2 * y9_tweedledum) % p_tweedledum ≠ 0 ∧
    (l18b_tweedledum * (x17_tweedledum - gx_tweedledum) - (y17_tweedledum - gy_tweedledum)) % p_tweedledum = 0 ∧
    (l18b_tweedledum ^ 2 - gx_tweedledum - x17_tweedledum - x18_tweedledum) % p_tweedledum = 0 ∧
    (l18b_tweedledum * (gx_tweedledum - x18_tweedledum) - gy_tweedledum - y18_tweedledum) % p_tweedledum = 0 ∧
    (x17_tweedledum - gx_tweedledum) % p_tweedledum ≠ 0 ∧
    (l18c_tweedledum * (x10_tweedledum - x8_tweedledum) - (y10_tweedledum - y8_tweedledum)) % p_tweedledum = 0 ∧
    (l18c_tweedledum ^ 2 - x8_tweedledum - x10_tweedledum - x18_tweedledum) % p_tweedledum = 0 ∧
    (l18c_tweedledum * (x8_tweedledum - x18_tweedledum) - y8_tweedledum - y18_tweedledum) % p_tweedledum = 0 ∧
    (x10_tweedledum - x8_tweedledum) % p_tweedledum ≠ 0 ∧
    (l19a_tweedledum * (x18_tweedledum - gx_tweedledum) - (y18_tweedledum - gy_tweedledum)) % p_tweedledum = 0 ∧
    (l19a_tweedledum ^ 2 - gx_tweedledum - x18_tweedledum - x19_tweedledum) % p_tweedledum = 0 ∧
    (l19a_tweedledum * (gx_tweedledum - x19_tweedledum) - gy_tweedledum - y19_tweedledum) % p_tweedledum = 0 ∧
    (x18_tweedledum - gx_tweedledum) % p_tweedledum ≠ 0 ∧
    (l19b_tweedledum * (x17_tweedledum - x2_tweedledum) - (y17_tweedledum - y2_tweedledum)) % p_tweedledum = 0 ∧
    (l19b_tweedledum ^ 2 - x2_tweedledum - x17_tweedledum - x19_tweedledum) % p_tweedledum = 0 ∧
    (l19b_tweedledum * (x2_tweedledum - x19_tweedledum) - y2_tweedledum - y19_tweedledum) % p_tweedledum = 0 ∧
    (x17_tweedledum - x2_tweedledum) % p_tweedledum ≠ 0 ∧
    (l19c_tweedledum * (x10_tweedledum - x9_tweedledum) - (y10_tweedledum - y9_tweedledum)) % p_tweedledum = 0 ∧
    (l19c_tweedledum ^ 2 - x9_tweedledum - x10_tweedledum - x19_tweedledum) % p_tweedledum = 0 ∧
    (l19c_tweedledum * (x9_tweedledum - x19_tweedledum) - y9_tweedledum - y19_tweedledum) % p_tweedledum = 0 ∧
    (x10_tweedledum - x9_tweedledum) % p_tweedledum ≠ 0 := by
  norm_num [p_tweedledum, b_tweedledum, gx_tweedledum, gy_tweedledum, x2_tweedledum, y2_tweedledum, x8_tweedledum, y8_tweedledum, x9_tweedledum, y9_tweedledum, x10_tweedledum, y10_tweedledum, x17_tweedledum, y17_tweedledum, x18_tweedledum, y18_tweedledum, x19_tweedledum, y19_tweedledum, l18a_tweedledum, l18b_tweedledum, l18c_tweedledum, l19a_tweedledum, l19b_tweedledum, l19c_tweedledum]

def p_tweedledee : ℤ := (2894802230932904885589274625217197696 * 10 ^ 40 + 3322203655954433126947083963168578338817)
def b_tweedledee : ℤ := 5
def gx_tweedledee : ℤ := (2894802230932904885589274625217197696 * 10 ^ 40 + 3322203655954433126947083963168578338816)
def gy_tweedledee : ℤ := 2
def x2_tweedledee : ℤ := (1266475976033145887445307648532523992 * 10 ^ 40 + 1453464099480064493039349233886253023235)
def y2_tweedledee : ℤ := (1944945248908045470005293888817804702 * 10 ^ 40 + 2232105581344384757167572037753888571388)
def x8_tweedledee : ℤ := (1656919058409724669410303586362039453 * 10 ^ 40 + 7030482977756511852689287370791669587469)
def y8_tweedledee : ℤ := (1320421633783683201832834865407652590 * 10 ^ 40 + 5197975477080209835589051155989322166581)
def x9_tweedledee : ℤ := (1024250672306606321472338384645810803 * 10 ^ 40 + 5078771339462229140055708715121544398627)
def y9_tweedledee : ℤ := (119630592215988772550367848617926940 * 10 ^ 40 + 4406543436211749264861912671372933874654)
def x10_tweedledee : ℤ := (1887300180295986538384493529981201296 * 10 ^ 40 + 2261901291107219742012633771391176585285)
def y10_tweedledee : ℤ := (1349927483756050010892985166292067492 * 10 ^ 40 + 3474125888127815667907446814431452890254)
def x17_tweedledee : ℤ := (133666894357807608100932250830886202 * 10 ^ 40 + 9019273880409328309610601954912182401284)
def y17_tweedledee : ℤ := (2488551037226720458130296923383859108 * 10 ^ 40 + 1845126263023300648442482891301972312664)
def x18_tweedledee : ℤ := (721483187107671665449610031186986905 * 10 ^ 40 + 7022614261036253201797363051295777660153)
def y18_tweedledee : ℤ := (1913976163979103426314854969021296264 * 10 ^ 40 + 9709032307389836273724746542528420861579)
def x19_tweedledee : ℤ := (305745385825785116314865861448832745 * 10 ^ 40 + 1285313186514403381923902827953384993066)
def y19_tweedledee : ℤ := (2153748389208251765682578009572398066 * 10 ^ 40 + 1743568812122660840338078446016768940433)
def l18a_tweedledee : ℤ := (1392425957486644510808761520701143186 * 10 ^ 40 + 2488111491352927968131501311445324162329)
def l18b_tweedledee : ℤ := (1076643724433036945892294668419683204 * 10 ^ 40 + 8922798018843122269561712503753635586190)
def l18c_tweedledee : ℤ := (2431735210284434458895780480877263040 * 10 ^ 40 + 2383672069380833965196878509360963448681)
def l19a_tweedledee : ℤ := (495124452827429554335721379963784723 * 10 ^ 40 + 6264729576293186118853721215857544365609)
def l19b_tweedledee : ℤ := (848067619527240278830697392079168504 * 10 ^ 40 + 4356976681147700106678662728819035367094)
def l19c_tweedledee : ℤ := (584006889647731020018366805317783789 * 10 ^ 40 + 2508575843665142810038308618431527687680)

theorem tweedledee_3path_18g_and_19g_cert :
    (y18_tweedledee ^ 2 - (x18_tweedledee ^ 3 + b_tweedledee)) % p_tweedledee = 0 ∧
    (y19_tweedledee ^ 2 - (x19_tweedledee ^ 3 + b_tweedledee)) % p_tweedledee = 0 ∧
    (l18a_tweedledee * (2 * y9_tweedledee) - 3 * x9_tweedledee ^ 2) % p_tweedledee = 0 ∧
    (l18a_tweedledee ^ 2 - 2 * x9_tweedledee - x18_tweedledee) % p_tweedledee = 0 ∧
    (l18a_tweedledee * (x9_tweedledee - x18_tweedledee) - y9_tweedledee - y18_tweedledee) % p_tweedledee = 0 ∧
    (2 * y9_tweedledee) % p_tweedledee ≠ 0 ∧
    (l18b_tweedledee * (x17_tweedledee - gx_tweedledee) - (y17_tweedledee - gy_tweedledee)) % p_tweedledee = 0 ∧
    (l18b_tweedledee ^ 2 - gx_tweedledee - x17_tweedledee - x18_tweedledee) % p_tweedledee = 0 ∧
    (l18b_tweedledee * (gx_tweedledee - x18_tweedledee) - gy_tweedledee - y18_tweedledee) % p_tweedledee = 0 ∧
    (x17_tweedledee - gx_tweedledee) % p_tweedledee ≠ 0 ∧
    (l18c_tweedledee * (x10_tweedledee - x8_tweedledee) - (y10_tweedledee - y8_tweedledee)) % p_tweedledee = 0 ∧
    (l18c_tweedledee ^ 2 - x8_tweedledee - x10_tweedledee - x18_tweedledee) % p_tweedledee = 0 ∧
    (l18c_tweedledee * (x8_tweedledee - x18_tweedledee) - y8_tweedledee - y18_tweedledee) % p_tweedledee = 0 ∧
    (x10_tweedledee - x8_tweedledee) % p_tweedledee ≠ 0 ∧
    (l19a_tweedledee * (x18_tweedledee - gx_tweedledee) - (y18_tweedledee - gy_tweedledee)) % p_tweedledee = 0 ∧
    (l19a_tweedledee ^ 2 - gx_tweedledee - x18_tweedledee - x19_tweedledee) % p_tweedledee = 0 ∧
    (l19a_tweedledee * (gx_tweedledee - x19_tweedledee) - gy_tweedledee - y19_tweedledee) % p_tweedledee = 0 ∧
    (x18_tweedledee - gx_tweedledee) % p_tweedledee ≠ 0 ∧
    (l19b_tweedledee * (x17_tweedledee - x2_tweedledee) - (y17_tweedledee - y2_tweedledee)) % p_tweedledee = 0 ∧
    (l19b_tweedledee ^ 2 - x2_tweedledee - x17_tweedledee - x19_tweedledee) % p_tweedledee = 0 ∧
    (l19b_tweedledee * (x2_tweedledee - x19_tweedledee) - y2_tweedledee - y19_tweedledee) % p_tweedledee = 0 ∧
    (x17_tweedledee - x2_tweedledee) % p_tweedledee ≠ 0 ∧
    (l19c_tweedledee * (x10_tweedledee - x9_tweedledee) - (y10_tweedledee - y9_tweedledee)) % p_tweedledee = 0 ∧
    (l19c_tweedledee ^ 2 - x9_tweedledee - x10_tweedledee - x19_tweedledee) % p_tweedledee = 0 ∧
    (l19c_tweedledee * (x9_tweedledee - x19_tweedledee) - y9_tweedledee - y19_tweedledee) % p_tweedledee = 0 ∧
    (x10_tweedledee - x9_tweedledee) % p_tweedledee ≠ 0 := by
  norm_num [p_tweedledee, b_tweedledee, gx_tweedledee, gy_tweedledee, x2_tweedledee, y2_tweedledee, x8_tweedledee, y8_tweedledee, x9_tweedledee, y9_tweedledee, x10_tweedledee, y10_tweedledee, x17_tweedledee, y17_tweedledee, x18_tweedledee, y18_tweedledee, x19_tweedledee, y19_tweedledee, l18a_tweedledee, l18b_tweedledee, l18c_tweedledee, l19a_tweedledee, l19b_tweedledee, l19c_tweedledee]
