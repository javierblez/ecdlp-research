import Mathlib.Tactic

/-!
# T-9644 (Wave R980 Step 2): x-Coordinate Distinctness of `φ(P)` and `φ^2(P)` off `x = 0`

In `namespace R980`, we define `R980.H2` matching the R980 reduction contract on `T-0104`
and prove `theorem h2_proof {K : Type*} [Field K] : R980.H2 K`, together with full
pairwise distinctness and exact cardinality 3 of the `φ`-orbit `{x, β*x, β^2*x}` for
`x ≠ 0`, valid in every field characteristic (including char 2 and char 3).
-/

namespace R980

/-- Target contract `R980.H2`: chord denominator `β^2 * x - β * x ≠ 0` off `x = 0`. -/
def H2 (K : Type*) [Field K] : Prop :=
  ∀ (β x : K), β ^ 2 + β + 1 = 0 → β ≠ 1 → x ≠ 0 → β ^ 2 * x - β * x ≠ 0

/-- Any root of `β^2 + β + 1 = 0` in a nontrivial commutative ring is nonzero. -/
theorem beta_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {β : R}
    (hβ : β ^ 2 + β + 1 = 0) : β ≠ 0 := by
  intro h0
  rw [h0] at hβ
  have h10 : (1 : R) = 0 := by linear_combination hβ
  exact one_ne_zero h10

/-- Any root of `β^2 + β + 1 = 0` satisfies `β^3 = 1` (characteristic-free). -/
theorem beta_cube_eq_one {R : Type*} [CommRing R] {β : R}
    (hβ : β ^ 2 + β + 1 = 0) : β ^ 3 = 1 := by
  linear_combination (β - 1) * hβ

/-- Any primitive root (`β ≠ 1`) of `β^2 + β + 1 = 0` in an integral domain satisfies `β^2 ≠ 1`. -/
theorem beta_sq_ne_one {R : Type*} [CommRing R] [IsDomain R] {β : R}
    (hβ : β ^ 2 + β + 1 = 0) (hβ1 : β ≠ 1) : β ^ 2 ≠ 1 := by
  intro hsq
  have hfac : (β - 1) * (β + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with hm | hp
  · exact hβ1 (sub_eq_zero.mp hm)
  · have h10 : (1 : R) = 0 := by linear_combination hβ - β * hp
    exact one_ne_zero h10

/-- Integral-domain generalization of `R980.H2` (purely constructive). -/
theorem h2_domain {R : Type*} [CommRing R] [IsDomain R] (β x : R)
    (hβ : β ^ 2 + β + 1 = 0) (hβ1 : β ≠ 1) (hx : x ≠ 0) :
    β ^ 2 * x - β * x ≠ 0 := by
  have hβ0 : β ≠ 0 := beta_ne_zero hβ
  have hsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  have hprod : β * (β - 1) * x ≠ 0 := mul_ne_zero (mul_ne_zero hβ0 hsub) hx
  have heq : β ^ 2 * x - β * x = β * (β - 1) * x := by ring
  rw [heq]
  exact hprod

/-- Exact R980 Step 2 reduction target over any `[Field K]`. -/
theorem h2_proof {K : Type*} [Field K] : R980.H2 K := by
  intro β x hβ hβ1 hx
  exact h2_domain β x hβ hβ1 hx

/-- Exact `iff` characterization: `β^2 * x - β * x ≠ 0 ↔ x ≠ 0`. -/
theorem phi_diff_ne_zero_iff {K : Type*} [Field K] {β x : K}
    (hβ : β ^ 2 + β + 1 = 0) (hβ1 : β ≠ 1) :
    β ^ 2 * x - β * x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro hne hx0
    apply hne
    rw [hx0]
    ring
  · intro hx
    exact h2_proof β x hβ hβ1 hx

/-- All three `φ`-orbit `x`-coordinates `x`, `β * x`, `β^2 * x` are pairwise distinct for `x ≠ 0`. -/
theorem phi_orbit_pairwise_distinct {K : Type*} [Field K] {β x : K}
    (hβ : β ^ 2 + β + 1 = 0) (hβ1 : β ≠ 1) (hx : x ≠ 0) :
    β * x ≠ x ∧ β ^ 2 * x ≠ x ∧ β ^ 2 * x ≠ β * x := by
  have h1 : β * x ≠ x := by
    intro heq
    have hmul : (β - 1) * x = 0 := by linear_combination heq
    exact mul_ne_zero (sub_ne_zero.mpr hβ1) hx hmul
  have h2 : β ^ 2 * x ≠ x := by
    intro heq
    have hmul : (β ^ 2 - 1) * x = 0 := by linear_combination heq
    exact mul_ne_zero (sub_ne_zero.mpr (beta_sq_ne_one hβ hβ1)) hx hmul
  have h3 : β ^ 2 * x ≠ β * x :=
    sub_ne_zero.mp (h2_proof β x hβ hβ1 hx)
  exact ⟨h1, h2, h3⟩

/-- Fixed-point characterization: `φ` fixes `x` iff `x = 0`, and `φ^2` fixes `x` iff `x = 0`. -/
theorem phi_fixed_iff_x_zero {K : Type*} [Field K] {β x : K}
    (hβ : β ^ 2 + β + 1 = 0) (hβ1 : β ≠ 1) :
    (β * x = x ↔ x = 0) ∧ (β ^ 2 * x = x ↔ x = 0) := by
  constructor
  · constructor
    · intro h
      by_contra hx
      exact (phi_orbit_pairwise_distinct hβ hβ1 hx).1 h
    · intro hx; rw [hx]; ring
  · constructor
    · intro h
      by_contra hx
      exact (phi_orbit_pairwise_distinct hβ hβ1 hx).2.1 h
    · intro hx; rw [hx]; ring

/-- Exact cardinality 3 of the `φ`-orbit `{x, β * x, β^2 * x}` for every `x ≠ 0`. -/
theorem phi_orbit_card_three {K : Type*} [Field K] [DecidableEq K] {β x : K}
    (hβ : β ^ 2 + β + 1 = 0) (hβ1 : β ≠ 1) (hx : x ≠ 0) :
    ({x, β * x, β ^ 2 * x} : Finset K).card = 3 := by
  obtain ⟨h1, h2, h3⟩ := phi_orbit_pairwise_distinct hβ hβ1 hx
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [Ne.symm h3]
  · simp [Ne.symm h1, Ne.symm h2]

end R980
