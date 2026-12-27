import Mathlib.Tactic

/-!
# T-9725 (Wave R983 Step 1): Sextic Scaling Isomorphism Soundness and Exact Two-Sided Inverse

In `namespace R983`, we define `OnE0`, `scaleX`, `scaleY`, and `H1` matching the R983
reduction on `T-0104`, and prove `theorem h1_proof {K : Type*} [Field K] : R983.H1 K`
for an arbitrary `[Field K]` (all characteristics), together with the purely constructive
`CommRing` cofactor identity, `K^×` action composition/identity laws, injectivity, and
weight-12 discriminant scaling.
-/

namespace R983

/-- `j = 0` curve predicate `E_b : y^2 = x^3 + b`. -/
def OnE0 {R : Type*} [CommRing R] (b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- Sextic scaling `x`-map `x ↦ u^2 * x`. -/
def scaleX {R : Type*} [CommRing R] (u x : R) : R :=
  u ^ 2 * x

/-- Sextic scaling `y`-map `y ↦ u^3 * y`. -/
def scaleY {R : Type*} [CommRing R] (u y : R) : R :=
  u ^ 3 * y

/-- Target contract `R983.H1`: curve equivalence and all four two-sided inverse identities. -/
def H1 (K : Type*) [Field K] : Prop :=
  ∀ (b u x y : K), u ≠ 0 →
    (OnE0 b x y ↔ OnE0 (u ^ 6 * b) (scaleX u x) (scaleY u y)) ∧
    scaleX u⁻¹ (scaleX u x) = x ∧
    scaleY u⁻¹ (scaleY u y) = y ∧
    scaleX u (scaleX u⁻¹ x) = x ∧
    scaleY u (scaleY u⁻¹ y) = y

/-- Purely constructive `CommRing` weight-6 cofactor identity. -/
theorem scale_cofactor_ring {R : Type*} [CommRing R] (b u x y : R) :
    (scaleY u y) ^ 2 - ((scaleX u x) ^ 3 + u ^ 6 * b) =
      u ^ 6 * (y ^ 2 - (x ^ 3 + b)) := by
  unfold scaleX scaleY
  ring

/-- Forward soundness of `ψ_u` over any `[CommRing R]` (no side conditions). -/
theorem scale_onE0_fwd {R : Type*} [CommRing R] {b u x y : R}
    (h : OnE0 b x y) : OnE0 (u ^ 6 * b) (scaleX u x) (scaleY u y) := by
  unfold OnE0 scaleX scaleY at *
  linear_combination u ^ 6 * h

/-- Exact `iff` curve preservation for `u ≠ 0` over any `[Field K]`. -/
theorem scale_onE0_iff {K : Type*} [Field K] {b u x y : K} (hu : u ≠ 0) :
    OnE0 b x y ↔ OnE0 (u ^ 6 * b) (scaleX u x) (scaleY u y) := by
  constructor
  · exact scale_onE0_fwd
  · intro h
    have hu6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
    have hmul : u ^ 6 * (y ^ 2 - (x ^ 3 + b)) = 0 := by
      unfold OnE0 scaleX scaleY at h
      linear_combination h
    have hzero : y ^ 2 - (x ^ 3 + b) = 0 := (mul_eq_zero.mp hmul).resolve_left hu6
    unfold OnE0
    linear_combination hzero

/-- Four two-sided inverse identities for `ψ_u` and `ψ_{u⁻¹}` when `u ≠ 0`. -/
theorem scale_inv_roundtrips {K : Type*} [Field K] {u x y : K} (hu : u ≠ 0) :
    scaleX u⁻¹ (scaleX u x) = x ∧
    scaleY u⁻¹ (scaleY u y) = y ∧
    scaleX u (scaleX u⁻¹ x) = x ∧
    scaleY u (scaleY u⁻¹ y) = y := by
  unfold scaleX scaleY
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hu]

/-- Exact R983 Step 1 target theorem over any `[Field K]`. -/
theorem h1_proof {K : Type*} [Field K] : R983.H1 K := by
  intro b u x y hu
  obtain ⟨h1, h2, h3, h4⟩ := scale_inv_roundtrips (x := x) (y := y) hu
  exact ⟨scale_onE0_iff hu, h1, h2, h3, h4⟩

/-- `K^×` group-action composition and identity laws (purely constructive `CommRing`). -/
theorem scale_comp {R : Type*} [CommRing R] (u v x y : R) :
    scaleX v (scaleX u x) = scaleX (v * u) x ∧
    scaleY v (scaleY u y) = scaleY (v * u) y := by
  unfold scaleX scaleY
  exact ⟨by ring, by ring⟩

theorem scale_one {R : Type*} [CommRing R] (x y : R) :
    scaleX 1 x = x ∧ scaleY 1 y = y := by
  unfold scaleX scaleY
  exact ⟨by ring, by ring⟩

/-- Injectivity of `ψ_u` for `u ≠ 0`. -/
theorem scale_injective {K : Type*} [Field K] {u x1 y1 x2 y2 : K} (hu : u ≠ 0)
    (hx : scaleX u x1 = scaleX u x2) (hy : scaleY u y1 = scaleY u y2) :
    x1 = x2 ∧ y1 = y2 := by
  unfold scaleX at hx
  unfold scaleY at hy
  exact ⟨mul_left_cancel₀ (pow_ne_zero 2 hu) hx, mul_left_cancel₀ (pow_ne_zero 3 hu) hy⟩

/-- Weight-12 discriminant scaling for `E_b : y^2 = x^3 + b` (`Δ = -16 * 27 * b^2`). -/
theorem scale_discriminant {R : Type*} [CommRing R] (b u : R) :
    -432 * (u ^ 6 * b) ^ 2 = u ^ 12 * (-432 * b ^ 2) := by
  ring

end R983
