import Mathlib.Tactic.NormNum

namespace B38H_2

def pSecq : ℤ := 115792089237316195423570985008687907852837564279074904382605163141518161494337
def gySecq : ℤ := 5647885500061325675748484062311156374277086380342947163834798608016077912256
def betaSecq : ℤ := 37718080363155996902926221483475020450927657555482586988616620542887997980018
def l2Secq : ℤ := 1058978531261498564202840761683341820176953696314302593219024739003014608548
def x2Secq : ℤ := 83225564139321015460691645474994433769226999325585087524997461007966178574053
def y2Secq : ℤ := 11705223536470397973624362384601417680933702016395926059305070293838138241526
def l3Secq : ℤ := 98923723734148741823670882233873478563248772239724108142792456377115797046356
def x3Secq : ℤ := 107179201637817051808368122733632908233185358084185332290201053371578311458495
def y3Secq : ℤ := 84430560273076451572451424219554835060499242511490710062461203544113135917084
def l4aSecq : ℤ := 64201133963252435543623761172443009555643445693319034654561016107212028339461
def l4bSecq : ℤ := 82128477997681387707726704708940780665409191428984133487592747610617407395990
def x4Secq : ℤ := 33947206101646676909722627247319843330178773691403506649102752740619812054269
def y4Secq : ℤ := 53816305821952594794644973007203175267753746889133559605665619277790760620104
def l5aSecq : ℤ := 19055061835058314114860413970557992407423891266160185896663289572397114790873
def l5bSecq : ℤ := 100124561301478203258384277917815431252656128998830016791037012444011507578315
def x5Secq : ℤ := 85951030853288043936394054005878131334698658340993957811113355384036286744862
def y5Secq : ℤ := 83697865689764228170619992374263271038769605005937048766216932076944302817661
def l2PhiSecq : ℤ := 10716925594930914177562925918799663358132013827399163203210784002515769441353
def x2PhiSecq : ℤ := 43727133035809563532693355270922222212003305088147026472007523887084529872785

/-- Concrete Official Nova / Halo 2 `secq256k1` (`y^2 = x^3 + 7 mod n_secp`) `[2]G`..`[5]G`
    Associativity & CM Endomorphism Doubling-Equivariance `[2](φ(G)) = φ([2]G)` Certificate. -/
theorem secq256k1_quad_quint_and_cm_equivariance_cert :
    (gySecq ^ 2 % pSecq = 8 ∧
     (2 * gySecq * l2Secq) % pSecq = 3 ∧
     x2Secq = (l2Secq ^ 2 - 2) % pSecq ∧
     y2Secq = (l2Secq * (1 - x2Secq) - gySecq) % pSecq ∧
     y2Secq ^ 2 % pSecq = (x2Secq ^ 3 + 7) % pSecq ∧
     ((x2Secq - 1) * l3Secq) % pSecq = (y2Secq - gySecq) % pSecq ∧
     x3Secq = (l3Secq ^ 2 - 1 - x2Secq) % pSecq ∧
     y3Secq = (l3Secq * (1 - x3Secq) - gySecq) % pSecq ∧
     y3Secq ^ 2 % pSecq = (x3Secq ^ 3 + 7) % pSecq) ∧
    ((2 * y2Secq * l4aSecq) % pSecq = (3 * x2Secq ^ 2) % pSecq ∧
     x4Secq = (l4aSecq ^ 2 - 2 * x2Secq) % pSecq ∧
     y4Secq = (l4aSecq * (x2Secq - x4Secq) - y2Secq) % pSecq ∧
     ((x3Secq - 1) * l4bSecq) % pSecq = (y3Secq - gySecq) % pSecq ∧
     x4Secq = (l4bSecq ^ 2 - 1 - x3Secq) % pSecq ∧
     y4Secq = (l4bSecq * (1 - x4Secq) - gySecq) % pSecq ∧
     y4Secq ^ 2 % pSecq = (x4Secq ^ 3 + 7) % pSecq ∧
     ((x4Secq - 1) * l5aSecq) % pSecq = (y4Secq - gySecq) % pSecq ∧
     x5Secq = (l5aSecq ^ 2 - 1 - x4Secq) % pSecq ∧
     y5Secq = (l5aSecq * (1 - x5Secq) - gySecq) % pSecq ∧
     ((x3Secq - x2Secq) * l5bSecq) % pSecq = (y3Secq - y2Secq) % pSecq ∧
     x5Secq = (l5bSecq ^ 2 - x2Secq - x3Secq) % pSecq ∧
     y5Secq = (l5bSecq * (x2Secq - x5Secq) - y2Secq) % pSecq ∧
     y5Secq ^ 2 % pSecq = (x5Secq ^ 3 + 7) % pSecq) ∧
    ((betaSecq ^ 2 + betaSecq + 1) % pSecq = 0 ∧
     (2 * gySecq * l2PhiSecq) % pSecq = (3 * betaSecq ^ 2) % pSecq ∧
     x2PhiSecq = (l2PhiSecq ^ 2 - 2 * betaSecq) % pSecq ∧
     y2Secq = (l2PhiSecq * (betaSecq - x2PhiSecq) - gySecq) % pSecq ∧
     x2PhiSecq = (betaSecq * x2Secq) % pSecq) := by
  unfold pSecq gySecq betaSecq l2Secq x2Secq y2Secq l3Secq x3Secq y3Secq
    l4aSecq l4bSecq x4Secq y4Secq l5aSecq l5bSecq x5Secq y5Secq l2PhiSecq x2PhiSecq
  norm_num

end B38H_2
