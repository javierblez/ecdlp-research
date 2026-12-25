import Mathlib.Tactic

namespace ECDLP.R1069

/-- Projective Montgomery ladder xDBL numerator: (X + Z)^2 * (X - Z)^2 = (X^2 - Z^2)^2. -/
def montLadderDblX {R : Type*} [CommRing R] (X Z : R) : R :=
  (X + Z) ^ 2 * (X - Z) ^ 2

/-- Projective Montgomery ladder xDBL denominator (RFC 7748 form with 4 * A24 = A + 2). -/
def montLadderDblZ {R : Type*} [CommRing R] (A24 X Z : R) : R :=
  ((X + Z) ^ 2 - (X - Z) ^ 2) * ((X - Z) ^ 2 + A24 * ((X + Z) ^ 2 - (X - Z) ^ 2))

/-- Cleared-denominator Montgomery doubling identity over an arbitrary commutative ring R
(requires neither Field nor 2 ≠ 0 nor nonvanishing hypotheses). -/
theorem mont_dbl_poly_identity {R : Type*} [CommRing R] {A B u v lam : R}
    (hM : B * v ^ 2 = u ^ 3 + A * u ^ 2 + u)
    (hlam : lam * (2 * B * v) = 3 * u ^ 2 + 2 * A * u + 1) :
    4 * u * (u ^ 2 + A * u + 1) * (B * lam ^ 2 - A - 2 * u) = (u ^ 2 - 1) ^ 2 := by
  linear_combination
    -4 * B * lam ^ 2 * hM +
    (lam * (2 * B * v) + (3 * u ^ 2 + 2 * A * u + 1)) * hlam

/-- Automatic denominator nonvanishing: on B v^2 = u^3 + A u^2 + u over a field F,
B ≠ 0 and v ≠ 0 force both u ≠ 0 and u^2 + A u + 1 ≠ 0. -/
theorem mont_denom_ne_zero {F : Type*} [Field F] {A B u v : F}
    (hB : B ≠ 0) (hv : v ≠ 0) (hM : B * v ^ 2 = u ^ 3 + A * u ^ 2 + u) :
    u ≠ 0 ∧ u ^ 2 + A * u + 1 ≠ 0 := by
  have hprod : u * (u ^ 2 + A * u + 1) = B * v ^ 2 := by linear_combination -hM
  have hne : u * (u ^ 2 + A * u + 1) ≠ 0 := by
    rw [hprod]
    exact mul_ne_zero hB (pow_ne_zero 2 hv)
  exact mul_ne_zero_iff.mp hne

/-- Reduction contract ECDLP.R1069.H3: for any field F with (2 : F) ≠ 0 and
B ≠ 0, v ≠ 0, B v^2 = u^3 + A u^2 + u, lam * (2 B v) = 3 u^2 + 2 A u + 1,
the doubled u-coordinate equals the B-independent Kummer-line rational function
(u^2 - 1)^2 / (4 u (u^2 + A u + 1)). -/
theorem H3 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (A B u v lam : F)
    (hB : B ≠ 0) (hv : v ≠ 0)
    (hM : B * v ^ 2 = u ^ 3 + A * u ^ 2 + u)
    (hlam : lam * (2 * B * v) = 3 * u ^ 2 + 2 * A * u + 1) :
    B * lam ^ 2 - A - 2 * u = (u ^ 2 - 1) ^ 2 / (4 * u * (u ^ 2 + A * u + 1)) := by
  obtain ⟨hu, hq⟩ := mont_denom_ne_zero hB hv hM
  have h4 : (4 : F) ≠ 0 := by
    have h : (4 : F) = 2 ^ 2 := by norm_num
    rw [h]
    exact pow_ne_zero 2 h2
  have hden : 4 * u * (u ^ 2 + A * u + 1) ≠ 0 := mul_ne_zero (mul_ne_zero h4 hu) hq
  have hpoly := mont_dbl_poly_identity hM hlam
  rw [eq_div_iff hden]
  linear_combination hpoly

/-- Projective RFC 7748 Montgomery ladder xDBL polynomial identities over any CommRing R
when 4 * A24 = A + 2. -/
theorem mont_ladder_dbl_poly {R : Type*} [CommRing R] {A A24 : R} (hA : 4 * A24 = A + 2)
    (X Z : R) :
    montLadderDblX X Z = (X ^ 2 - Z ^ 2) ^ 2 ∧
    montLadderDblZ A24 X Z = 4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2) := by
  unfold montLadderDblX montLadderDblZ
  exact ⟨by ring, by linear_combination 4 * X ^ 2 * Z ^ 2 * hA⟩

/-- Projective Montgomery ladder xDBL matches affine Kummer-line doubling for X = u Z (Z ≠ 0). -/
theorem mont_ladder_dbl_eq_affine {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {A A24 u Z : F} (hA : 4 * A24 = A + 2)
    (hZ : Z ≠ 0) (hu : u ≠ 0) (hq : u ^ 2 + A * u + 1 ≠ 0) :
    montLadderDblX (u * Z) Z / montLadderDblZ A24 (u * Z) Z =
      (u ^ 2 - 1) ^ 2 / (4 * u * (u ^ 2 + A * u + 1)) := by
  obtain ⟨hX, hZpoly⟩ := mont_ladder_dbl_poly hA (u * Z) Z
  rw [hX, hZpoly]
  have h4 : (4 : F) ≠ 0 := by
    have h : (4 : F) = 2 ^ 2 := by norm_num
    rw [h]
    exact pow_ne_zero 2 h2
  have hden1 : 4 * (u * Z) * Z * ((u * Z) ^ 2 + A * (u * Z) * Z + Z ^ 2) ≠ 0 := by
    have hfac : 4 * (u * Z) * Z * ((u * Z) ^ 2 + A * (u * Z) * Z + Z ^ 2) =
        4 * u * (u ^ 2 + A * u + 1) * Z ^ 4 := by ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hu) hq) (pow_ne_zero 4 hZ)
  have hden2 : 4 * u * (u ^ 2 + A * u + 1) ≠ 0 := mul_ne_zero (mul_ne_zero h4 hu) hq
  field_simp [hden1, hden2]

/-- Exact 4-torsion characterization on Montgomery curves: the doubled u-coordinate
vanishes (landing on the 2-torsion point (0, 0)) iff u = 1 or u = -1. -/
theorem mont_dbl_eq_zero_iff_four_torsion {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {A B u v lam : F} (hB : B ≠ 0) (hv : v ≠ 0)
    (hM : B * v ^ 2 = u ^ 3 + A * u ^ 2 + u)
    (hlam : lam * (2 * B * v) = 3 * u ^ 2 + 2 * A * u + 1) :
    B * lam ^ 2 - A - 2 * u = 0 ↔ u = 1 ∨ u = -1 := by
  rw [H3 h2 A B u v lam hB hv hM hlam]
  obtain ⟨hu, hq⟩ := mont_denom_ne_zero hB hv hM
  have h4 : (4 : F) ≠ 0 := by
    have h : (4 : F) = 2 ^ 2 := by norm_num
    rw [h]
    exact pow_ne_zero 2 h2
  have hden : 4 * u * (u ^ 2 + A * u + 1) ≠ 0 := mul_ne_zero (mul_ne_zero h4 hu) hq
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with hnum | hden0
    · have hu2 : (u - 1) * (u + 1) = 0 := by
        have hsq : u ^ 2 - 1 = 0 := sq_eq_zero_iff.mp hnum
        linear_combination hsq
      rcases mul_eq_zero.mp hu2 with h1 | hm1
      · left; linear_combination h1
      · right; linear_combination hm1
    · exact absurd hden0 hden
  · intro h
    left
    rcases h with rfl | rfl <;> ring

/-- Montgomery Kummer-line differential-addition (xADD) identity over any field F:
for distinct u₁ ≠ u₂ on B v^2 = u^3 + A u^2 + u, the sum u_plus = x(P₁ + P₂) and
difference u_minus = x(P₁ - P₂) satisfy (u₁ - u₂)^2 * u_plus * u_minus = (u₁ u₂ - 1)^2
independently of the twisting parameter B. -/
theorem mont_kummer_xadd {F : Type*} [Field F]
    {A B u₁ v₁ u₂ v₂ lam_p lam_m u_plus u_minus : F}
    (hu : u₁ ≠ u₂)
    (h1 : B * v₁ ^ 2 = u₁ ^ 3 + A * u₁ ^ 2 + u₁)
    (h2 : B * v₂ ^ 2 = u₂ ^ 3 + A * u₂ ^ 2 + u₂)
    (hlp : lam_p * (u₂ - u₁) = v₂ - v₁)
    (hup : u_plus = B * lam_p ^ 2 - A - u₁ - u₂)
    (hlm : lam_m * (u₂ - u₁) = -v₂ - v₁)
    (hum : u_minus = B * lam_m ^ 2 - A - u₁ - u₂) :
    (u₁ - u₂) ^ 2 * u_plus * u_minus = (u₁ * u₂ - 1) ^ 2 := by
  have hp_scaled : (u₂ - u₁) ^ 2 * u_plus =
      (u₁ * u₂ + 1) * (u₁ + u₂) + 2 * A * u₁ * u₂ - 2 * B * v₁ * v₂ := by
    linear_combination
      (u₂ - u₁) ^ 2 * hup + B * (lam_p * (u₂ - u₁) + (v₂ - v₁)) * hlp + h1 + h2
  have hm_scaled : (u₂ - u₁) ^ 2 * u_minus =
      (u₁ * u₂ + 1) * (u₁ + u₂) + 2 * A * u₁ * u₂ + 2 * B * v₁ * v₂ := by
    linear_combination
      (u₂ - u₁) ^ 2 * hum + B * (lam_m * (u₂ - u₁) + (-v₂ - v₁)) * hlm + h1 + h2
  have hprod4 : ((u₂ - u₁) ^ 2 * u_plus) * ((u₂ - u₁) ^ 2 * u_minus) =
      (u₂ - u₁) ^ 2 * (u₁ * u₂ - 1) ^ 2 := by
    rw [hp_scaled, hm_scaled]
    linear_combination -4 * (B * v₂ ^ 2) * h1 - 4 * (u₁ ^ 3 + A * u₁ ^ 2 + u₁) * h2
  have hne : (u₂ - u₁) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hu))
  have hmul : (u₂ - u₁) ^ 2 * ((u₁ - u₂) ^ 2 * u_plus * u_minus) =
      (u₂ - u₁) ^ 2 * (u₁ * u₂ - 1) ^ 2 := by
    linear_combination hprod4
  exact mul_left_cancel₀ hne hmul

end ECDLP.R1069
