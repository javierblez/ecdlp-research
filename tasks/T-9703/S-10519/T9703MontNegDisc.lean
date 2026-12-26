import Mathlib.Tactic

/-!
# T-9703 (Wave R1080 Step 3): Negation-Equivariance & Exact Discriminant Identity

Standalone zero-sorry Lean 4 formalization in `namespace R1080` over any `{K : Type*} [Field K]`,
matching `T-9701` (`R1080.H1`) definitions verbatim.

Proves `theorem h3_proof {K : Type*} [Field K] : R1080.H3 K`:
for all `A B x y : K` with `(3 : K) ≠ 0` and `B ≠ 0`,
1. `montToSWY B (-y) = -montToSWY B y`,
2. `4 * (swA A B) ^ 3 + 27 * (swB A B) ^ 2 = (4 - A ^ 2) / B ^ 6`,
plus purely constructive `CommRing` cleared-denominator identities, nonsingularity
characterization `A ≠ 2 ∧ A ≠ -2`, weight-6 quadratic-twist scaling, exact `j`-invariant
formula and `B`-independence, and `j = 1728` factorization.
-/

namespace R1080

/-- Montgomery curve predicate `M_{A,B} : B * y^2 = x^3 + A * x^2 + x`. -/
def OnMont {K : Type*} [Field K] (A B x y : K) : Prop :=
  B * y ^ 2 = x ^ 3 + A * x ^ 2 + x

/-- Short-Weierstrass curve predicate `E_{a,b} : v^2 = u^3 + a * u + b`. -/
def OnSW {K : Type*} [Field K] (a b u v : K) : Prop :=
  v ^ 2 = u ^ 3 + a * u + b

/-- Short-Weierstrass coefficient `a = (3 - A^2) / (3 * B^2)`. -/
def swA {K : Type*} [Field K] (A B : K) : K :=
  (3 - A ^ 2) / (3 * B ^ 2)

/-- Short-Weierstrass coefficient `b = (2 * A^3 - 9 * A) / (27 * B^3)`. -/
def swB {K : Type*} [Field K] (A B : K) : K :=
  (2 * A ^ 3 - 9 * A) / (27 * B ^ 3)

/-- Forward map x-coordinate `u = (3 * x + A) / (3 * B)`. -/
def montToSWX {K : Type*} [Field K] (A B x : K) : K :=
  (3 * x + A) / (3 * B)

/-- Forward map y-coordinate `v = y / B`. -/
def montToSWY {K : Type*} [Field K] (B y : K) : K :=
  y / B

/-- Inverse map y-coordinate `y = B * v`. -/
def swToMontY {K : Type*} [Field K] (B v : K) : K :=
  B * v

/-- Short-Weierstrass inner discriminant `4 * a^3 + 27 * b^2`. -/
def swInnerDisc {K : Type*} [Field K] (a b : K) : K :=
  4 * a ^ 3 + 27 * b ^ 2

/-- Short-Weierstrass `j`-invariant `1728 * 4 * a^3 / (4 * a^3 + 27 * b^2)`. -/
def swJInv {K : Type*} [Field K] (a b : K) : K :=
  1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2)

/-- H3 (R1080): negation-equivariance and exact discriminant identity. -/
def H3 (K : Type*) [Field K] : Prop :=
  ∀ A B x y : K, (3 : K) ≠ 0 → B ≠ 0 →
    montToSWY B (-y) = -montToSWY B y ∧
    4 * (swA A B) ^ 3 + 27 * (swB A B) ^ 2 = (4 - A ^ 2) / B ^ 6

/-- Purely constructive `CommRing` cleared-denominator discriminant identity. -/
theorem disc_cleared_commRing {R : Type*} [CommRing R] (A : R) :
    4 * (3 - A ^ 2) ^ 3 + (2 * A ^ 3 - 9 * A) ^ 2 = 27 * (4 - A ^ 2) := by
  ring

/-- Purely constructive `CommRing` `j = 1728` factorization for Montgomery curves. -/
theorem j1728_factor_commRing {R : Type*} [CommRing R] (A : R) :
    256 * (A ^ 2 - 3) ^ 3 - 1728 * (A ^ 2 - 4) = 64 * A ^ 2 * (2 * A ^ 2 - 9) ^ 2 := by
  ring

/-- Negation equivariance of `montToSWY`. -/
theorem montToSWY_neg {K : Type*} [Field K] (B y : K) :
    montToSWY B (-y) = -montToSWY B y := by
  unfold montToSWY
  exact neg_div B y

/-- Negation equivariance of `swToMontY`. -/
theorem swToMontY_neg {K : Type*} [Field K] (B v : K) :
    swToMontY B (-v) = -swToMontY B v := by
  unfold swToMontY
  ring

/-- Exact discriminant identity `4 * a^3 + 27 * b^2 = (4 - A^2) / B^6`. -/
theorem mont_disc_identity {K : Type*} [Field K] {A B : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0) :
    4 * (swA A B) ^ 3 + 27 * (swB A B) ^ 2 = (4 - A ^ 2) / B ^ 6 := by
  have h27 : (27 : K) ≠ 0 := by
    have hpow : (27 : K) = (3 : K) ^ 3 := by norm_num
    rw [hpow]
    exact pow_ne_zero 3 h3
  unfold swA swB
  field_simp [h3, h27, hB]
  ring

/-- **Target reduction contract `R1080.H3`**: negation-equivariance and exact discriminant
    identity over any field `K` with `3 ≠ 0` and `B ≠ 0`. -/
theorem h3_proof {K : Type*} [Field K] : R1080.H3 K := by
  intro A B _x y h3 hB
  exact ⟨montToSWY_neg B y, mont_disc_identity h3 hB⟩

/-- Full Weierstrass discriminant `-16 * (4a^3 + 27b^2) = 16 * (A^2 - 4) / B^6`. -/
theorem mont_weier_disc {K : Type*} [Field K] {A B : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0) :
    -16 * (4 * (swA A B) ^ 3 + 27 * (swB A B) ^ 2) = 16 * (A ^ 2 - 4) / B ^ 6 := by
  rw [mont_disc_identity h3 hB]
  ring

/-- Nonsingularity equivalence: `4 * a^3 + 27 * b^2 ≠ 0 ↔ A ≠ 2 ∧ A ≠ -2`. -/
theorem mont_nonsingular_iff {K : Type*} [Field K] {A B : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0) :
    4 * (swA A B) ^ 3 + 27 * (swB A B) ^ 2 ≠ 0 ↔ A ≠ 2 ∧ A ≠ -2 := by
  rw [mont_disc_identity h3 hB]
  have hB6 : B ^ 6 ≠ 0 := pow_ne_zero 6 hB
  have hfac : (4 - A ^ 2 : K) = (2 - A) * (2 + A) := by ring
  rw [div_ne_zero_iff, and_iff_left hB6, hfac, mul_ne_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (by rw [h]; ring), fun h => h2 (by rw [h]; ring)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (by linear_combination -h), fun h => h2 (by linear_combination h)⟩

/-- Weight-6 quadratic-twist discriminant scaling under `B ↦ d * B`. -/
theorem mont_disc_twist_scale {K : Type*} [Field K] {A B d : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0) (hd : d ≠ 0) :
    swInnerDisc (swA A (d * B)) (swB A (d * B)) =
      swInnerDisc (swA A B) (swB A B) / d ^ 6 := by
  unfold swInnerDisc
  rw [mont_disc_identity h3 (mul_ne_zero hd hB), mont_disc_identity h3 hB]
  field_simp [hB, hd]

/-- Exact `j`-invariant formula `swJInv (swA A B) (swB A B) = 256 * (A^2 - 3)^3 / (A^2 - 4)`. -/
theorem mont_j_invariant_eq {K : Type*} [Field K] {A B : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0) (hA : A ^ 2 - 4 ≠ 0) :
    swJInv (swA A B) (swB A B) = 256 * (A ^ 2 - 3) ^ 3 / (A ^ 2 - 4) := by
  have h27 : (27 : K) ≠ 0 := by
    have hpow : (27 : K) = (3 : K) ^ 3 := by norm_num
    rw [hpow]
    exact pow_ne_zero 3 h3
  have h4A : (4 - A ^ 2 : K) ≠ 0 := by
    intro h
    apply hA
    linear_combination -h
  unfold swJInv
  rw [mont_disc_identity h3 hB]
  unfold swA
  field_simp [h3, h27, hB, hA, h4A]
  ring

/-- Quadratic-twist invariance of `j`: independent of `B ≠ 0`. -/
theorem mont_j_twist_invariant {K : Type*} [Field K] {A B1 B2 : K}
    (h3 : (3 : K) ≠ 0) (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) (hA : A ^ 2 - 4 ≠ 0) :
    swJInv (swA A B1) (swB A B1) = swJInv (swA A B2) (swB A B2) := by
  rw [mont_j_invariant_eq h3 hB1 hA, mont_j_invariant_eq h3 hB2 hA]

end R1080
