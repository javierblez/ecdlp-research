import Mathlib

/-!
# Ed25519 quadratic-twist order, cofactor, and rational-torsion arithmetic profile

Standalone arithmetic and rational-torsion profile for Ed25519 over
`F_p`, `p = 2^255 - 19`:

* subgroup prime `l = 2^252 + 27742317777372353535851937790883648493`;
* main-order expression `8 * l` and twist-order expression
  `2 * p + 2 - 8 * l = 4 * Q`;
* Lucas primality certificates for `p`, `l`, and the 253-bit `Q`;
* opposite main/twist Frobenius traces and explicit `255`/`253`-bit size
  windows;
* the coprime cofactor split `(4, Q)`, `(8, l)` and `8 ∤ twistOrder`;
* explicit rational `2`-torsion and `4`-torsion points on the quadratic twist
  short Weierstrass model, with the exact doubling relation `P4 + P4 = P2`.

This is an arithmetic and rational-torsion comparison profile only.  It does
not prove the twist point count from the curve model, does not establish an
attack, and makes no Ed25519 security claim.
-/

open WeierstrassCurve

namespace ECDLP.Ed25519Twist

/-! ## Arithmetic constants and order expressions -/

/-- The Ed25519 field prime `2^255 - 19`. -/
def p : ℕ := 2 ^ 255 - 19

/-- The Ed25519 prime-subgroup order. -/
def l : ℕ := 2 ^ 252 + 27742317777372353535851937790883648493

/-- The large prime factor of the Ed25519 quadratic-twist order. -/
def Q : ℕ :=
  14474011154664524427946373126085988481603263447650325797860494125407373907997

/-- The Ed25519 main-order expression `8 * l`. -/
def mainOrder : ℕ := 8 * l

/-- The Ed25519 quadratic-twist order expression `2 * p + 2 - 8 * l`. -/
def twistOrder : ℕ := 2 * p + 2 - 8 * l

/-- The main-order Frobenius trace expression `p + 1 - 8 * l`. -/
def mainTrace : ℤ := (p : ℤ) + 1 - (mainOrder : ℤ)

/-- The twist-order Frobenius trace expression `p + 1 - twistOrder`. -/
def twistTrace : ℤ := (p : ℤ) + 1 - (twistOrder : ℤ)

/-! ## Prime certificates -/

theorem p_prime : Nat.Prime p := by
  rw [show p =
    57896044618658097711785492504343953926634992332820282019728792003956564819949
      by norm_num [p]]
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 65147, 74058212732561358302231226437062788676166966415465897661863160754340907] },
    .lucas { root := 2, primeFactors := [2, 32573] },
    .lucas { root := 2, primeFactors := [2, 17, 479] },
    .lucas { root := 2, primeFactors := [2, 3, 353, 57467, 132049, 1923133, 31757755568855353, 75445702479781427272750846543864801] },
    .lucas { root := 2, primeFactors := [2, 59, 487] },
    .lucas { root := 26, primeFactors := [2, 3, 7, 131] },
    .lucas { root := 2, primeFactors := [2, 3, 43, 3727] },
    .lucas { root := 3, primeFactors := [2, 3, 23] },
    .lucas { root := 10, primeFactors := [2, 3, 31, 107, 223, 4153, 430751] },
    .lucas { root := 5, primeFactors := [2, 3, 173] },
    .lucas { root := 17, primeFactors := [2, 5, 1723] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 41] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 75707, 72106336199, 1919519569386763] },
    .lucas { root := 2, primeFactors := [2, 37853] },
    .lucas { root := 2, primeFactors := [2, 9463] },
    .lucas { root := 3, primeFactors := [2, 3, 19, 83] },
    .lucas { root := 7, primeFactors := [2, 13, 2773320623] },
    .lucas { root := 5, primeFactors := [2, 2437, 569003] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 29] },
    .lucas { root := 2, primeFactors := [2, 7, 97, 419] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 19, 47, 127, 8574133] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 103, 991] },
  ])

instance fact_p_prime : Fact p.Prime := ⟨p_prime⟩

theorem l_prime : Nat.Prime l := by
  rw [show l =
    7237005577332262213973186563042994240857116359379907606001950938285454250989
      by norm_num [l]]
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 11, 198211423230930754013084525763697, 276602624281642239937218680557139826668747] },
    .lucas { root := 5, primeFactors := [2, 3, 23, 58964693, 3044861653679985063343] },
    .lucas { root := 2, primeFactors := [2, 14741173] },
    .lucas { root := 2, primeFactors := [2, 3, 409477] },
    .lucas { root := 2, primeFactors := [2, 3, 34123] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 47] },
    .lucas { root := 5, primeFactors := [2, 3, 11, 30703, 82163, 137849, 132667] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 17, 43] },
    .lucas { root := 2, primeFactors := [2, 41081] },
    .lucas { root := 3, primeFactors := [2, 5, 13, 79] },
    .lucas { root := 3, primeFactors := [2, 17231] },
    .lucas { root := 13, primeFactors := [2, 5, 1723] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 41] },
    .lucas { root := 5, primeFactors := [2, 3, 22111] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 11, 67] },
    .lucas { root := 2, primeFactors := [2, 7, 19757330305831588566944191468367130476339] },
    .lucas { root := 2, primeFactors := [2, 269, 213441916511, 172054593956031949258510691] },
    .lucas { root := 13, primeFactors := [2, 5, 73, 292386187] },
    .lucas { root := 2, primeFactors := [2, 3, 307, 5879] },
    .lucas { root := 11, primeFactors := [2, 2939] },
    .lucas { root := 2, primeFactors := [2, 13, 113] },
    .lucas { root := 2, primeFactors := [2, 5, 1361, 2851, 4434155615661930479] },
    .lucas { root := 3, primeFactors := [2, 5, 17] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 19] },
    .lucas { root := 17, primeFactors := [2, 41, 43, 1257559732178653] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 23, 1224481, 531581] },
    .lucas { root := 13, primeFactors := [2, 3, 5, 2551] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 17] },
    .lucas { root := 2, primeFactors := [2, 5, 7, 3797] },
    .lucas { root := 2, primeFactors := [2, 13, 73] },
  ])

instance fact_l_prime : Fact l.Prime := ⟨l_prime⟩

set_option maxRecDepth 4096 in
theorem Q_prime : Nat.Prime Q := by
  unfold Q
  primality (cert := .witnesses [
    .lucas { root := 6, primeFactors := [2, 3, 5, 31] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 2791] },
    .lucas { root := 5, primeFactors := [2, 3, 17, 23] },
    .lucas { root := 2, primeFactors := [2, 19, 84457] },
    .lucas { root := 5, primeFactors := [2, 31, 101] },
    .lucas { root := 5, primeFactors := [2, 6263] },
    .lucas { root := 7, primeFactors := [2, 7, 13, 487, 12527] },
    .lucas { root := 23, primeFactors := [2, 1110318119] },
    .lucas { root := 2, primeFactors := [2, 3, 727] },
    .lucas { root := 2, primeFactors := [2, 3, 101] },
    .lucas { root := 7, primeFactors := [2, 5, 227] },
    .lucas { root := 6, primeFactors := [2, 3, 3637, 11351] },
    .lucas { root := 13, primeFactors := [2, 5, 17, 23] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 61] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 383, 3911, 8053] },
    .lucas { root := 3, primeFactors := [2, 13, 19, 23] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 19] },
    .lucas { root := 2, primeFactors := [2, 47, 307] },
    .lucas { root := 5, primeFactors := [2, 7, 31, 181, 2281, 28859] },
    .lucas { root := 3, primeFactors := [2, 3, 727169, 5171003929967] },
    .lucas { root := 2, primeFactors := [2, 3, 743104567, 1013266244677, 22561162540501040539] },
    .lucas { root := 2, primeFactors := [2, 5, 11, 467, 203852586375664218368381551393371968928013] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 4363, 104719073621178708975837602950775180438320278101] },
    .lucas { root := 2, primeFactors := [2, 79, 117223, 6418733, 2220636239, 27413359092552162435694767700453926735143482401279781] },
  ])

/-! ## Order, trace, size, and cofactor arithmetic -/

theorem twistOrder_eq_four_mul_Q : twistOrder = 4 * Q := by
  unfold twistOrder p l Q
  norm_num

theorem twistOrder_eq_two_p_add_two : twistOrder = 2 * p + 2 - mainOrder := by
  unfold twistOrder mainOrder
  rfl

theorem twistOrder_add_mainOrder : twistOrder + mainOrder = 2 * p + 2 := by
  unfold twistOrder mainOrder p l
  norm_num

theorem mainTrace_eq : mainTrace = -221938542218978828286815502327069187962 := by
  unfold mainTrace mainOrder p l
  norm_num

theorem twistTrace_eq : twistTrace = 221938542218978828286815502327069187962 := by
  unfold twistTrace twistOrder p l
  norm_num

theorem twistTrace_eq_neg_mainTrace : twistTrace = -mainTrace := by
  rw [mainTrace_eq, twistTrace_eq]
  norm_num

theorem twistOrder_eq_trace_add : (twistOrder : ℤ) = (p : ℤ) + 1 + mainTrace := by
  rw [mainTrace_eq]
  unfold twistOrder p l
  norm_num

theorem two_pow_254_lt_p : 2 ^ 254 < p := by
  unfold p
  norm_num

theorem p_lt_two_pow_255 : p < 2 ^ 255 := by
  unfold p
  norm_num

theorem two_pow_252_lt_l : 2 ^ 252 < l := by
  unfold l
  norm_num

theorem l_lt_two_pow_253 : l < 2 ^ 253 := by
  unfold l
  norm_num

theorem two_pow_252_lt_Q : 2 ^ 252 < Q := by
  unfold Q
  norm_num

theorem Q_lt_two_pow_253 : Q < 2 ^ 253 := by
  unfold Q
  norm_num

theorem two_pow_254_lt_twistOrder : 2 ^ 254 < twistOrder := by
  rw [twistOrder_eq_four_mul_Q]
  unfold Q
  norm_num

theorem twistOrder_lt_two_pow_255 : twistOrder < 2 ^ 255 := by
  rw [twistOrder_eq_four_mul_Q]
  unfold Q
  norm_num

theorem l_odd : Odd l := by
  unfold l
  decide

theorem Q_odd : Odd Q :=
  Q_prime.odd_of_ne_two (by unfold Q; norm_num)

theorem coprime_eight_l : Nat.Coprime 8 l := by
  have h2 : Nat.Coprime 2 l := Nat.coprime_two_left.mpr l_odd
  simpa using h2.pow_left 3

theorem coprime_four_Q : Nat.Coprime 4 Q := by
  rw [Nat.coprime_comm]
  unfold Q
  decide

theorem four_dvd_twistOrder : 4 ∣ twistOrder := by
  rw [twistOrder_eq_four_mul_Q]
  exact dvd_mul_right 4 Q

theorem twistOrder_mod_eight : twistOrder % 8 = 4 := by
  unfold twistOrder p l
  norm_num

theorem not_eight_dvd_twistOrder : ¬ 8 ∣ twistOrder := by
  intro h
  rw [twistOrder_eq_four_mul_Q] at h
  have h2 : 2 ∣ Q := by
    have h' : 4 * 2 ∣ 4 * Q := by simpa using h
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 4)).mp h'
  exact (Nat.not_even_iff_odd.mpr Q_odd) (even_iff_two_dvd.mpr h2)

/-! ## Ed25519 quadratic-twist short Weierstrass model and rational torsion -/

/-- Integral `a₄` coefficient of the scaled Ed25519 short Weierstrass model. -/
def shortA4Int : ℤ := 27 * (-486664 : ℤ) ^ 2 * (3 - (486662 : ℤ) ^ 2)

/-- Integral `a₆` coefficient of the scaled Ed25519 short Weierstrass model. -/
def shortA6Int : ℤ :=
  27 * (486662 : ℤ) * (-486664 : ℤ) ^ 3 * (2 * (486662 : ℤ) ^ 2 - 9)

/-- The quadratic-twist short Weierstrass model `y² = x³ + 4 a₄ x + 8 a₆`. -/
def Wtwist : WeierstrassCurve (ZMod p) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := ((4 * shortA4Int : ℤ) : ZMod p)
  a₆ := ((8 * shortA6Int : ℤ) : ZMod p)

theorem Wtwist_delta_ne_zero : Wtwist.Δ ≠ 0 := by
  unfold Wtwist shortA4Int shortA6Int
  decide

instance Wtwist_isElliptic : Wtwist.IsElliptic :=
  ⟨by rw [isUnit_iff_ne_zero]; exact Wtwist_delta_ne_zero⟩



/-- `x`-coordinate of an explicit rational `2`-torsion point on the twist. -/
def twistTorsion2X : ZMod p := -1421045253408

theorem twistTorsion2_equation :
    Affine.Equation Wtwist twistTorsion2X 0 := by
  rw [Affine.equation_iff]
  unfold Wtwist twistTorsion2X shortA4Int shortA6Int
  decide

theorem twistTorsion2_nonsingular :
    Affine.Nonsingular Wtwist twistTorsion2X 0 :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero Wtwist_delta_ne_zero).mp
    twistTorsion2_equation

/-- The explicit rational `2`-torsion point on the Ed25519 twist. -/
noncomputable def twistTorsion2 : Affine.Point Wtwist :=
  Affine.Point.some twistTorsion2X 0 twistTorsion2_nonsingular

theorem twistTorsion2_ne_zero : twistTorsion2 ≠ 0 :=
  Affine.Point.some_ne_zero _

theorem twistTorsion2_add_self : twistTorsion2 + twistTorsion2 = 0 := by
  rw [twistTorsion2]
  exact Affine.Point.add_self_of_Y_eq (W := Wtwist) (x₁ := twistTorsion2X) (y₁ := 0)
    (h₁ := twistTorsion2_nonsingular) (by
      simp [Wtwist, Affine.negY])

theorem twistTorsion2_two_nsmul : (2 : ℕ) • twistTorsion2 = 0 := by
  simpa [two_nsmul] using twistTorsion2_add_self

/-- Coordinates of an explicit rational `4`-torsion point on the twist. -/
def twistTorsion4X : ZMod p := -1421036493456

def twistTorsion4Y : ZMod p :=
  26055112261112442687307428143986484350843444809434932773392435474245342789190

theorem twistTorsion4_equation :
    Affine.Equation Wtwist twistTorsion4X twistTorsion4Y := by
  rw [Affine.equation_iff]
  unfold Wtwist twistTorsion4X twistTorsion4Y shortA4Int shortA6Int
  decide

theorem twistTorsion4_nonsingular :
    Affine.Nonsingular Wtwist twistTorsion4X twistTorsion4Y :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero Wtwist_delta_ne_zero).mp
    twistTorsion4_equation

/-- The explicit rational `4`-torsion point on the Ed25519 twist. -/
noncomputable def twistTorsion4 : Affine.Point Wtwist :=
  Affine.Point.some twistTorsion4X twistTorsion4Y twistTorsion4_nonsingular

theorem twistTorsion4_ne_zero : twistTorsion4 ≠ 0 :=
  Affine.Point.some_ne_zero _

theorem twistTorsion4_Y_ne_negY :
    twistTorsion4Y ≠ Affine.negY Wtwist twistTorsion4X twistTorsion4Y := by
  unfold Wtwist twistTorsion4X twistTorsion4Y Affine.negY
  decide

theorem twistTorsion4_add_self : twistTorsion4 + twistTorsion4 = twistTorsion2 := by
  have hy := twistTorsion4_Y_ne_negY
  change Affine.Point.some twistTorsion4X twistTorsion4Y twistTorsion4_nonsingular +
      Affine.Point.some twistTorsion4X twistTorsion4Y twistTorsion4_nonsingular =
      Affine.Point.some twistTorsion2X 0 twistTorsion2_nonsingular
  rw [Affine.Point.add_self_of_Y_ne hy]
  rw [Affine.Point.some.injEq]
  constructor
  · have htwo : (1 - -1 : ZMod p) ≠ 0 := by
      decide
    have hy0 : twistTorsion4Y ≠ 0 := by
      unfold twistTorsion4Y
      decide
    have hprod : twistTorsion4Y ^ 2 * (1 - -1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hy0) (pow_ne_zero 2 htwo)
    rw [Affine.slope_of_Y_ne rfl hy]
    unfold Wtwist
    simp only [Affine.addX, Affine.negY, zero_mul, sub_zero]
    field_simp [htwo, hy0, hprod]
    unfold twistTorsion4X twistTorsion4Y twistTorsion2X shortA4Int
    decide
  · have htwo : (1 - -1 : ZMod p) ≠ 0 := by
      decide
    have hy0 : twistTorsion4Y ≠ 0 := by
      unfold twistTorsion4Y
      decide
    have hprod : twistTorsion4Y ^ 2 * (1 - -1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hy0) (pow_ne_zero 2 htwo)
    rw [Affine.slope_of_Y_ne rfl hy]
    unfold Wtwist
    simp only [Affine.addY, Affine.negY, Affine.addX, Affine.negAddY,
      zero_mul, sub_zero]
    field_simp [htwo, hy0, hprod]
    unfold twistTorsion4X twistTorsion4Y shortA4Int
    decide

theorem twistTorsion4_two_nsmul : (2 : ℕ) • twistTorsion4 = twistTorsion2 := by
  simpa [two_nsmul] using twistTorsion4_add_self

theorem twistTorsion4_two_nsmul_ne_zero : (2 : ℕ) • twistTorsion4 ≠ 0 := by
  rw [twistTorsion4_two_nsmul]
  exact twistTorsion2_ne_zero

theorem twistTorsion4_four_nsmul : (4 : ℕ) • twistTorsion4 = 0 := by
  calc (4 : ℕ) • twistTorsion4 = (2 * 2 : ℕ) • twistTorsion4 := by norm_num
    _ = (2 : ℕ) • ((2 : ℕ) • twistTorsion4) := by rw [mul_nsmul]
    _ = (2 : ℕ) • twistTorsion2 := by rw [twistTorsion4_two_nsmul]
    _ = 0 := twistTorsion2_two_nsmul

/-- Packaged Ed25519 twist arithmetic and rational-torsion profile. -/
theorem ed25519TwistProfile :
    (Nat.Prime p) ∧ (Nat.Prime l) ∧ (Nat.Prime Q) ∧
    (twistOrder = 4 * Q) ∧
    ((twistOrder : ℤ) = (p : ℤ) + 1 + mainTrace) ∧
    (twistTrace = -mainTrace) ∧
    (2 ^ 254 < twistOrder ∧ twistOrder < 2 ^ 255) ∧
    (Nat.Coprime 4 Q) ∧ (Nat.Coprime 8 l) ∧
    (¬ 8 ∣ twistOrder) ∧
    twistTorsion2 ≠ 0 ∧ (2 : ℕ) • twistTorsion2 = 0 ∧
    twistTorsion4 ≠ 0 ∧ (2 : ℕ) • twistTorsion4 = twistTorsion2 ∧
    (4 : ℕ) • twistTorsion4 = 0 := by
  refine ⟨p_prime, l_prime, Q_prime, twistOrder_eq_four_mul_Q,
    twistOrder_eq_trace_add, twistTrace_eq_neg_mainTrace,
    ⟨two_pow_254_lt_twistOrder, twistOrder_lt_two_pow_255⟩,
    coprime_four_Q, coprime_eight_l, not_eight_dvd_twistOrder,
    twistTorsion2_ne_zero, twistTorsion2_two_nsmul,
    twistTorsion4_ne_zero, twistTorsion4_two_nsmul, twistTorsion4_four_nsmul⟩

end ECDLP.Ed25519Twist
