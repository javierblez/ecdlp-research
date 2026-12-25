import Mathlib.Tactic

namespace ECDLP.R1069

/-- Short-Weierstrass coefficient a = (3 - A^2) / (3 B^2) associated to Montgomery (A, B). -/
def montToSW_a {F : Type*} [Field F] (A B : F) : F :=
  (3 - A ^ 2) / (3 * B ^ 2)

/-- Short-Weierstrass coefficient b = (2 A^3 - 9 A) / (27 B^3) associated to Montgomery (A, B). -/
def montToSW_b {F : Type*} [Field F] (A B : F) : F :=
  (2 * A ^ 3 - 9 * A) / (27 * B ^ 3)

/-- Standard short-Weierstrass discriminant Δ_{a,b} = -16 (4 a^3 + 27 b^2). -/
def swDisc {R : Type*} [CommRing R] (a b : R) : R :=
  -16 * (4 * a ^ 3 + 27 * b ^ 2)

/-- Short-Weierstrass j-invariant j(a, b) = -1728 * (4 a)^3 / Δ_{a,b}. -/
def swJInv {F : Type*} [Field F] (a b : F) : F :=
  -1728 * (4 * a) ^ 3 / swDisc a b

/-- Montgomery j-invariant j_M(A) = 256 (A^2 - 3)^3 / (A^2 - 4). -/
def montJInv {F : Type*} [Field F] (A : F) : F :=
  256 * (A ^ 2 - 3) ^ 3 / (A ^ 2 - 4)

/-- Helper: (3 : F) ≠ 0 implies (27 : F) ≠ 0. -/
theorem twentyseven_ne_zero {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) : (27 : F) ≠ 0 := by
  have h27 : (27 : F) = 3 ^ 3 := by norm_num
  rw [h27]
  exact pow_ne_zero 3 h3

/-- Unconditional cleared-denominator CommRing identity underlying Montgomery discriminant scaling:
4 (3 - A^2)^3 + (2 A^3 - 9 A)^2 = -27 (A^2 - 4). -/
theorem mont_disc_poly_identity {R : Type*} [CommRing R] (A : R) :
    4 * (3 - A ^ 2) ^ 3 + (2 * A ^ 3 - 9 * A) ^ 2 = -27 * (A ^ 2 - 4) := by
  ring

/-- Reduction contract ECDLP.R1069.H2: for any field F with (3 : F) ≠ 0 and A, B ∈ F with B ≠ 0,
with a = (3 - A^2)/(3 B^2) and b = (2 A^3 - 9 A)/(27 B^3),
-16 (4 a^3 + 27 b^2) = 16 (A^2 - 4) / B^6. -/
theorem H2 {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) (A B : F) (hB : B ≠ 0) :
    -16 * (4 * ((3 - A ^ 2) / (3 * B ^ 2)) ^ 3 +
      27 * ((2 * A ^ 3 - 9 * A) / (27 * B ^ 3)) ^ 2) =
      16 * (A ^ 2 - 4) / B ^ 6 := by
  have h27 : (27 : F) ≠ 0 := twentyseven_ne_zero h3
  field_simp [h3, h27, hB]
  ring

/-- Equivalent named-definition form of ECDLP.R1069.H2. -/
theorem swDisc_montToSW {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) (A B : F) (hB : B ≠ 0) :
    swDisc (montToSW_a A B) (montToSW_b A B) = 16 * (A ^ 2 - 4) / B ^ 6 := by
  unfold swDisc montToSW_a montToSW_b
  exact H2 h3 A B hB

/-- Nonsingularity equivalence: when char(F) ∉ {2, 3} and B ≠ 0, the short-Weierstrass image
of Montgomery (A, B) is nonsingular iff A^2 - 4 ≠ 0 (equivalently A ≠ 2 ∧ A ≠ -2). -/
theorem mont_nonsingular_iff {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (A B : F) (hB : B ≠ 0) :
    swDisc (montToSW_a A B) (montToSW_b A B) ≠ 0 ↔ A ^ 2 - 4 ≠ 0 := by
  rw [swDisc_montToSW h3 A B hB]
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2
  have hB6 : B ^ 6 ≠ 0 := pow_ne_zero 6 hB
  constructor
  · intro hne h0
    apply hne
    rw [h0, mul_zero, zero_div]
  · intro hA
    exact div_ne_zero (mul_ne_zero h16 hA) hB6

/-- Smoothness boundary characterization: A^2 - 4 ≠ 0 ↔ A ≠ 2 ∧ A ≠ -2 over any field F. -/
theorem mont_smooth_param_iff {F : Type*} [Field F] (A : F) :
    A ^ 2 - 4 ≠ 0 ↔ A ≠ 2 ∧ A ≠ -2 := by
  have hfac : A ^ 2 - 4 = (A - 2) * (A + 2) := by ring
  rw [hfac, mul_ne_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨sub_ne_zero.mp h1, fun h => h2 (by rw [h]; ring)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨sub_ne_zero.mpr h1, ?_⟩
    intro h
    apply h2
    linear_combination h

/-- Exact j-invariant preservation: for char(F) ∉ {2, 3}, B ≠ 0, and A^2 - 4 ≠ 0,
swJInv(montToSW_a A B, montToSW_b A B) = 256 (A^2 - 3)^3 / (A^2 - 4). -/
theorem mont_j_invariant_eq {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (A B : F) (hB : B ≠ 0) (hA : A ^ 2 - 4 ≠ 0) :
    swJInv (montToSW_a A B) (montToSW_b A B) = montJInv A := by
  unfold swJInv montJInv
  rw [swDisc_montToSW h3 A B hB]
  unfold montToSW_a
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2
  field_simp [h3, h16, hB, hA]
  ring

/-- Complete B-independence of j-invariant: any two B₁, B₂ ≠ 0 yield the same j-invariant
(quadratic twists over F). -/
theorem mont_j_invariant_independent_of_B {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (A B₁ B₂ : F)
    (hB₁ : B₁ ≠ 0) (hB₂ : B₂ ≠ 0) (hA : A ^ 2 - 4 ≠ 0) :
    swJInv (montToSW_a A B₁) (montToSW_b A B₁) =
      swJInv (montToSW_a A B₂) (montToSW_b A B₂) := by
  rw [mont_j_invariant_eq h2 h3 A B₁ hB₁ hA, mont_j_invariant_eq h2 h3 A B₂ hB₂ hA]

/-- Weight-6 discriminant scaling under quadratic twist B ↦ d * B:
Δ(A, d B) = Δ(A, B) / d^6. -/
theorem mont_disc_twist_scaling {F : Type*} [Field F]
    (h3 : (3 : F) ≠ 0) (A B d : F) (hB : B ≠ 0) (hd : d ≠ 0) :
    swDisc (montToSW_a A (d * B)) (montToSW_b A (d * B)) =
      swDisc (montToSW_a A B) (montToSW_b A B) / d ^ 6 := by
  rw [swDisc_montToSW h3 A (d * B) (mul_ne_zero hd hB), swDisc_montToSW h3 A B hB]
  field_simp [hB, hd]

/-- Exact j = 1728 locus polynomial identity over any CommRing R:
256 (A^2 - 3)^3 - 1728 (A^2 - 4) = 64 A^2 (2 A^2 - 9)^2,
showing j_M(A) = 1728 occurs at A = 0 and 2 A^2 = 9. -/
theorem mont_j_1728_poly_identity {R : Type*} [CommRing R] (A : R) :
    256 * (A ^ 2 - 3) ^ 3 - 1728 * (A ^ 2 - 4) = 64 * A ^ 2 * (2 * A ^ 2 - 9) ^ 2 := by
  ring

/-- Polynomial discriminant of the Montgomery 2-torsion cubic f(u) = u^3 + A u^2 + u:
disc(f) = A^2 - 4 (matching the numerator of Δ_{a,b} = 16(A^2 - 4)/B^6). -/
theorem mont_cubic_disc_identity {R : Type*} [CommRing R] (A : R) :
    A ^ 2 * 1 ^ 2 - 4 * 1 ^ 3 - 4 * A ^ 3 * 0 - 27 * 0 ^ 2 + 18 * A * 1 * 0 = A ^ 2 - 4 := by
  ring

/-- Concrete integer specialization for Curve25519 (A = 486662, B = 1):
16 * (A^2 - 4) = 3789438435840. -/
theorem curve25519_disc_value :
    (16 : ℤ) * (486662 ^ 2 - 4) = 3789438435840 := by
  norm_num

end ECDLP.R1069
