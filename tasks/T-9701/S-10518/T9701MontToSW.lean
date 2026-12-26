import Mathlib.Tactic

/-!
# T-9701 (Wave R1080 Step 1): Forward Soundness of the Montgomery-to-Short-Weierstrass Map

Standalone zero-sorry Lean 4 formalization in `namespace R1080` proving `H1` over any
`{K : Type*} [Field K]`:
for all `A B x y : K` with `(3 : K) ≠ 0` and `B ≠ 0`,
  `OnMont A B x y → OnSW (swA A B) (swB A B) (montToSWX A B x) (montToSWY B y)`,
together with a purely constructive `CommRing` cleared-denominator identity, exact `iff`
correspondence, injectivity, negation-equivariance, 2-torsion preservation, inverse
roundtrips, and the exact discriminant identity `4 * swA^3 + 27 * swB^2 = (4 - A^2) / B^6`.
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

/-- Inverse map x-coordinate `x = B * u - A / 3`. -/
def swToMontX {K : Type*} [Field K] (A B u : K) : K :=
  B * u - A / 3

/-- Inverse map y-coordinate `y = B * v`. -/
def swToMontY {K : Type*} [Field K] (B v : K) : K :=
  B * v

/-- H1 (R1080): forward soundness of `Φ(x, y) = ((3x + A)/(3B), y/B)` from `M_{A,B}` to `E_{a,b}`. -/
def H1 (K : Type*) [Field K] : Prop :=
  ∀ A B x y : K, (3 : K) ≠ 0 → B ≠ 0 → OnMont A B x y →
    OnSW (swA A B) (swB A B) (montToSWX A B x) (montToSWY B y)

/-- Purely constructive `CommRing` cleared-denominator identity underlying `M_{A,B} → E_{a,b}`. -/
theorem montToSW_cleared {R : Type*} [CommRing R] (A B x y : R)
    (h : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    27 * B * y ^ 2 =
      (3 * x + A) ^ 3 + 3 * (3 - A ^ 2) * (3 * x + A) + (2 * A ^ 3 - 9 * A) := by
  linear_combination 27 * h

/-- Exact difference polynomial between short-Weierstrass and Montgomery equations. -/
theorem montToSW_diff {K : Type*} [Field K] {A B x y : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0) :
    montToSWY B y ^ 2 -
      (montToSWX A B x ^ 3 + swA A B * montToSWX A B x + swB A B) =
    (B * y ^ 2 - (x ^ 3 + A * x ^ 2 + x)) / B ^ 3 := by
  have h27 : (27 : K) ≠ 0 := by
    have hpow : (27 : K) = (3 : K) ^ 3 := by norm_num
    rw [hpow]
    exact pow_ne_zero 3 h3
  unfold montToSWY montToSWX swA swB
  field_simp [h3, h27, hB]
  ring

/-- **Target reduction contract `R1080.H1`**: forward soundness of `Φ : M_{A,B} → E_{a,b}`
    over any field `K` with `3 ≠ 0` and `B ≠ 0`. -/
theorem h1_proof {K : Type*} [Field K] : R1080.H1 K := by
  intro A B x y h3 hB hon
  unfold OnMont at hon
  unfold OnSW
  have hdiff := montToSW_diff (A := A) (B := B) (x := x) (y := y) h3 hB
  have hzero : B * y ^ 2 - (x ^ 3 + A * x ^ 2 + x) = 0 := sub_eq_zero.mpr hon
  rw [hzero, zero_div] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Exact biconditional: `(x, y) ∈ M_{A,B}` iff `Φ(x, y) ∈ E_{a,b}` (for `3 ≠ 0, B ≠ 0`). -/
theorem montToSW_iff {K : Type*} [Field K] {A B x y : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0) :
    OnMont A B x y ↔ OnSW (swA A B) (swB A B) (montToSWX A B x) (montToSWY B y) := by
  unfold OnMont OnSW
  have hdiff := montToSW_diff (A := A) (B := B) (x := x) (y := y) h3 hB
  have hB3 : B ^ 3 ≠ 0 := pow_ne_zero 3 hB
  constructor
  · intro hon
    have hzero : B * y ^ 2 - (x ^ 3 + A * x ^ 2 + x) = 0 := sub_eq_zero.mpr hon
    rw [hzero, zero_div] at hdiff
    exact sub_eq_zero.mp hdiff
  · intro hon
    have hzero : montToSWY B y ^ 2 -
        (montToSWX A B x ^ 3 + swA A B * montToSWX A B x + swB A B) = 0 := sub_eq_zero.mpr hon
    rw [hzero] at hdiff
    have hnum : B * y ^ 2 - (x ^ 3 + A * x ^ 2 + x) = 0 := (div_eq_zero_iff.mp hdiff.symm).resolve_right hB3
    exact sub_eq_zero.mp hnum

/-- Negation equivariance of the forward map: `Φ(x, -y) = (u, -v)`. -/
theorem montToSW_neg_equiv {K : Type*} [Field K] (A B x y : K) :
    montToSWX A B x = montToSWX A B x ∧ montToSWY B (-y) = -montToSWY B y := by
  refine ⟨rfl, ?_⟩
  unfold montToSWY
  exact neg_div B y

/-- The canonical order-2 point `(0, 0) ∈ M_{A,B}` maps to `(A / (3 * B), 0) ∈ E_{a,b}`. -/
theorem montToSW_origin_twoTorsion {K : Type*} [Field K] {A B : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0) :
    OnMont A B 0 0 ∧
    montToSWX A B 0 = A / (3 * B) ∧
    montToSWY B 0 = 0 ∧
    OnSW (swA A B) (swB A B) (A / (3 * B)) 0 := by
  have horig : OnMont A B 0 0 := by
    unfold OnMont
    ring
  have hx : montToSWX A B 0 = A / (3 * B) := by
    unfold montToSWX
    ring
  have hy : montToSWY B 0 = 0 := by
    unfold montToSWY
    exact zero_div B
  have hsw := h1_proof A B 0 0 h3 hB horig
  rw [hx, hy] at hsw
  exact ⟨horig, hx, hy, hsw⟩

/-- Two-sided inverse roundtrips between `Φ` and `Φ⁻¹(u, v) = (B * u - A / 3, B * v)`. -/
theorem montToSW_roundtrip {K : Type*} [Field K] {A B x y u v : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0) :
    swToMontX A B (montToSWX A B x) = x ∧
    swToMontY B (montToSWY B y) = y ∧
    montToSWX A B (swToMontX A B u) = u ∧
    montToSWY B (swToMontY B v) = v := by
  unfold swToMontX swToMontY montToSWX montToSWY
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [h3, hB]; ring
  · exact mul_div_cancel₀ y hB
  · field_simp [h3, hB]; ring
  · exact mul_div_cancel_left₀ v hB

/-- Injectivity of `Φ` on affine coordinates when `3 ≠ 0` and `B ≠ 0`. -/
theorem montToSW_injective {K : Type*} [Field K] {A B x1 y1 x2 y2 : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0)
    (hx : montToSWX A B x1 = montToSWX A B x2)
    (hy : montToSWY B y1 = montToSWY B y2) :
    x1 = x2 ∧ y1 = y2 := by
  have r1 := montToSW_roundtrip (A := A) (B := B) (x := x1) (y := y1) (u := 0) (v := 0) h3 hB
  have r2 := montToSW_roundtrip (A := A) (B := B) (x := x2) (y := y2) (u := 0) (v := 0) h3 hB
  constructor
  · calc x1 = swToMontX A B (montToSWX A B x1) := r1.1.symm
      _ = swToMontX A B (montToSWX A B x2) := by rw [hx]
      _ = x2 := r2.1
  · calc y1 = swToMontY B (montToSWY B y1) := r1.2.1.symm
      _ = swToMontY B (montToSWY B y2) := by rw [hy]
      _ = y2 := r2.2.1

/-- Exact discriminant correspondence: `4 * a^3 + 27 * b^2 = (4 - A^2) / B^6`. -/
theorem montToSW_discriminant {K : Type*} [Field K] {A B : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0) :
    4 * swA A B ^ 3 + 27 * swB A B ^ 2 = (4 - A ^ 2) / B ^ 6 := by
  have h27 : (27 : K) ≠ 0 := by
    have hpow : (27 : K) = (3 : K) ^ 3 := by norm_num
    rw [hpow]
    exact pow_ne_zero 3 h3
  unfold swA swB
  field_simp [h3, h27, hB]
  ring

end R1080
