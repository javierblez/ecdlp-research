import Mathlib.Tactic

/-!
# T-9702 (Wave R1080 Step 2): Two-Sided Inverse and Backward Soundness of `Ψ : E_{a,b} → M_{A,B}`

Standalone zero-sorry Lean 4 formalization in `namespace R1080` proving `H2` over any
`{K : Type*} [Field K]` with `(3 : K) ≠ 0` and `B ≠ 0`:
1. `swToMontX A B (montToSWX A B x) = x` and `swToMontY B (montToSWY B y) = y`,
2. `montToSWX A B (swToMontX A B u) = u` and `montToSWY B (swToMontY B v) = v`,
3. `OnSW (swA A B) (swB A B) u v → OnMont A B (swToMontX A B u) (swToMontY B v)`,
together with a purely constructive `CommRing` cleared-denominator identity, exact `iff`
correspondence, negation equivariance, injectivity, `(A/(3B), 0) ↦ (0, 0)` 2-torsion map,
and affine `x`-difference scaling `swToMontX A B u2 - swToMontX A B u1 = B * (u2 - u1)`.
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

/-- Forward map `x`-coordinate `u = (3 * x + A) / (3 * B)`. -/
def montToSWX {K : Type*} [Field K] (A B x : K) : K :=
  (3 * x + A) / (3 * B)

/-- Forward map `y`-coordinate `v = y / B`. -/
def montToSWY {K : Type*} [Field K] (B y : K) : K :=
  y / B

/-- Inverse map `x`-coordinate `x = B * u - A / 3`. -/
def swToMontX {K : Type*} [Field K] (A B u : K) : K :=
  B * u - A / 3

/-- Inverse map `y`-coordinate `y = B * v`. -/
def swToMontY {K : Type*} [Field K] (B v : K) : K :=
  B * v

/-- Target contract `R1080.H2`: exact two-sided inverse and backward soundness `E_{a,b} → M_{A,B}`. -/
def H2 (K : Type*) [Field K] : Prop :=
  ∀ A B x y u v : K, (3 : K) ≠ 0 → B ≠ 0 →
    swToMontX A B (montToSWX A B x) = x ∧
    swToMontY B (montToSWY B y) = y ∧
    montToSWX A B (swToMontX A B u) = u ∧
    montToSWY B (swToMontY B v) = v ∧
    (OnSW (swA A B) (swB A B) u v → OnMont A B (swToMontX A B u) (swToMontY B v))

/-- Purely constructive `[CommRing R]` cleared-denominator backward polynomial identity. -/
theorem swToMont_cleared_ring {R : Type*} [CommRing R] (A B u v : R) :
    27 * B * (B * v) ^ 2 -
      ((3 * B * u - A) ^ 3 + 3 * A * (3 * B * u - A) ^ 2 + 9 * (3 * B * u - A)) =
    27 * B ^ 3 * (v ^ 2 - u ^ 3) - 9 * B * (3 - A ^ 2) * u - (2 * A ^ 3 - 9 * A) := by
  ring

/-- Exact backward residual identity over any `[Field K]` with `3 ≠ 0` and `B ≠ 0`. -/
theorem swToMont_diff {K : Type*} [Field K] {A B u v : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0) :
    B * (swToMontY B v) ^ 2 -
      ((swToMontX A B u) ^ 3 + A * (swToMontX A B u) ^ 2 + swToMontX A B u) =
    B ^ 3 * (v ^ 2 - (u ^ 3 + swA A B * u + swB A B)) := by
  have h27 : (27 : K) ≠ 0 := by
    have hpow : (27 : K) = (3 : K) ^ 3 := by norm_num
    rw [hpow]
    exact pow_ne_zero 3 h3
  unfold swToMontX swToMontY swA swB
  field_simp [h3, h27, hB]
  ring

/-- Backward curve soundness: `Ψ(u, v) = (B * u - A / 3, B * v)` maps `E_{a,b}` into `M_{A,B}`. -/
theorem swToMont_sound {K : Type*} [Field K] {A B u v : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0) (hon : OnSW (swA A B) (swB A B) u v) :
    OnMont A B (swToMontX A B u) (swToMontY B v) := by
  unfold OnSW at hon
  unfold OnMont
  have hdiff := swToMont_diff (A := A) (B := B) (u := u) (v := v) h3 hB
  have hzero : v ^ 2 - (u ^ 3 + swA A B * u + swB A B) = 0 := sub_eq_zero.mpr hon
  rw [hzero, mul_zero] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Exact biconditional: `(u, v) ∈ E_{a,b}` iff `Ψ(u, v) ∈ M_{A,B}` for `3 ≠ 0, B ≠ 0`. -/
theorem swToMont_iff {K : Type*} [Field K] {A B u v : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0) :
    OnSW (swA A B) (swB A B) u v ↔ OnMont A B (swToMontX A B u) (swToMontY B v) := by
  constructor
  · exact swToMont_sound h3 hB
  · intro hon
    unfold OnMont at hon
    unfold OnSW
    have hdiff := swToMont_diff (A := A) (B := B) (u := u) (v := v) h3 hB
    have hzero : B * (swToMontY B v) ^ 2 -
        ((swToMontX A B u) ^ 3 + A * (swToMontX A B u) ^ 2 + swToMontX A B u) = 0 :=
      sub_eq_zero.mpr hon
    rw [hzero] at hdiff
    have hfac : v ^ 2 - (u ^ 3 + swA A B * u + swB A B) = 0 :=
      (mul_eq_zero.mp hdiff.symm).resolve_left (pow_ne_zero 3 hB)
    exact sub_eq_zero.mp hfac

/-- Four two-sided inverse identities between `Φ` and `Ψ`. -/
theorem swToMont_roundtrips {K : Type*} [Field K] {A B x y u v : K}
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

/-- Exact Wave R1080 Step 2 target theorem over any `[Field K]`. -/
theorem h2_proof {K : Type*} [Field K] : R1080.H2 K := by
  intro A B x y u v h3 hB
  obtain ⟨r1, r2, r3, r4⟩ := swToMont_roundtrips (A := A) (B := B) (x := x) (y := y) (u := u) (v := v) h3 hB
  exact ⟨r1, r2, r3, r4, swToMont_sound h3 hB⟩

/-- Negation equivariance of `Ψ`: `Ψ(u, -v) = (x, -y)`. -/
theorem swToMont_neg_equiv {K : Type*} [Field K] (A B u v : K) :
    swToMontX A B u = swToMontX A B u ∧ swToMontY B (-v) = -(swToMontY B v) := by
  unfold swToMontY
  exact ⟨rfl, by ring⟩

/-- Injectivity of `Ψ` on affine coordinates when `3 ≠ 0` and `B ≠ 0`. -/
theorem swToMont_injective {K : Type*} [Field K] {A B u1 v1 u2 v2 : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0)
    (hu : swToMontX A B u1 = swToMontX A B u2)
    (hv : swToMontY B v1 = swToMontY B v2) :
    u1 = u2 ∧ v1 = v2 := by
  have r1 := swToMont_roundtrips (A := A) (B := B) (x := 0) (y := 0) (u := u1) (v := v1) h3 hB
  have r2 := swToMont_roundtrips (A := A) (B := B) (x := 0) (y := 0) (u := u2) (v := v2) h3 hB
  constructor
  · calc u1 = montToSWX A B (swToMontX A B u1) := r1.2.2.1.symm
      _ = montToSWX A B (swToMontX A B u2) := by rw [hu]
      _ = u2 := r2.2.2.1
  · calc v1 = montToSWY B (swToMontY B v1) := r1.2.2.2.symm
      _ = montToSWY B (swToMontY B v2) := by rw [hv]
      _ = v2 := r2.2.2.2

/-- The order-2 point `(A / (3 * B), 0) ∈ E_{a,b}` maps back to `(0, 0) ∈ M_{A,B}`. -/
theorem swToMont_twoTorsion {K : Type*} [Field K] {A B : K}
    (h3 : (3 : K) ≠ 0) (hB : B ≠ 0) :
    swToMontX A B (A / (3 * B)) = 0 ∧
    swToMontY B 0 = 0 ∧
    OnMont A B (swToMontX A B (A / (3 * B))) (swToMontY B 0) := by
  have hx : swToMontX A B (A / (3 * B)) = 0 := by
    unfold swToMontX
    field_simp [h3, hB]
    ring
  have hy : swToMontY B 0 = 0 := by
    unfold swToMontY
    ring
  refine ⟨hx, hy, ?_⟩
  rw [hx, hy]
  unfold OnMont
  ring

/-- Affine `x`-difference scaling `swToMontX A B u2 - swToMontX A B u1 = B * (u2 - u1)`. -/
theorem swToMont_x_diff {K : Type*} [Field K] (A B u1 u2 : K) :
    swToMontX A B u2 - swToMontX A B u1 = B * (u2 - u1) := by
  unfold swToMontX
  ring

end R1080
