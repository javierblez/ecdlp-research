import Mathlib.Tactic

/-!
# T-9720 (Wave R982 Step 2): Jacobian CM Endomorphism Soundness and Order-6 Periodicity of `τ`

In `namespace R982`, we define `OnJac0`, `tau`, and `H2` matching the R982 reduction on
`T-0104` and prove `theorem h2_proof {K : Type*} [Field K] : R982.H2 K` (purely constructive,
zero `Classical.choice`), together with exact functional iterate identities `τ^[6] = id`,
`τ^[3] = neg`, `τ^[2] = φ^2`, exact order-6 non-degeneracy off `X = 0` and `Y = 0` (when
`2 ≠ 0` and `β ≠ 1`), and commutation with weighted Jacobian scaling.
-/

namespace R982

/-- Jacobian projective curve predicate for `a = 0` (`j = 0`): `Y^2 = X^3 + b * Z^6`. -/
def OnJac0 {R : Type*} [CommRing R] (b X Y Z : R) : Prop :=
  Y ^ 2 = X ^ 3 + b * Z ^ 6

/-- Order-6 Jacobian automorphism `τ(X, Y, Z) = (β * X, -Y, Z)`. -/
def tau {R : Type*} [CommRing R] (β : R) (P : R × R × R) : R × R × R :=
  (β * P.1, -P.2.1, P.2.2)

/-- Target contract `R982.H2` over an arbitrary `[Field K]`. -/
def H2 (K : Type*) [Field K] : Prop :=
  ∀ (β b X Y Z : K), β ^ 2 + β + 1 = 0 →
    (OnJac0 b X Y Z → OnJac0 b (β * X) Y Z) ∧
    (β ^ 6 * X = X ∧ (-1 : K) ^ 6 * Y = Y)

/-- Any root of `β^2 + β + 1 = 0` satisfies `β^3 = 1` over any `[CommRing R]`. -/
theorem beta_cube_eq_one {R : Type*} [CommRing R] {β : R}
    (hβ : β ^ 2 + β + 1 = 0) : β ^ 3 = 1 := by
  linear_combination (β - 1) * hβ

/-- Any root of `β^2 + β + 1 = 0` satisfies `β^6 = 1` over any `[CommRing R]`. -/
theorem beta_six_eq_one {R : Type*} [CommRing R] {β : R}
    (hβ : β ^ 2 + β + 1 = 0) : β ^ 6 = 1 := by
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one hβ
  linear_combination (β ^ 3 + 1) * hβ3

/-- `φ(X, Y, Z) = (β * X, Y, Z)` preserves `OnJac0 b` over any `[CommRing R]`. -/
theorem phi_preserves_onJac0 {R : Type*} [CommRing R] {β b X Y Z : R}
    (hβ : β ^ 2 + β + 1 = 0) (h : OnJac0 b X Y Z) : OnJac0 b (β * X) Y Z := by
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one hβ
  unfold OnJac0 at *
  linear_combination h - X ^ 3 * hβ3

/-- `τ(X, Y, Z) = (β * X, -Y, Z)` preserves `OnJac0 b` over any `[CommRing R]`. -/
theorem tau_preserves_onJac0 {R : Type*} [CommRing R] {β b X Y Z : R}
    (hβ : β ^ 2 + β + 1 = 0) (h : OnJac0 b X Y Z) : OnJac0 b (β * X) (-Y) Z := by
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one hβ
  unfold OnJac0 at *
  linear_combination h - X ^ 3 * hβ3

/-- Exact R982 Step 2 target theorem over any `[Field K]` (purely constructive). -/
theorem h2_proof {K : Type*} [Field K] : R982.H2 K := by
  intro β b X Y Z hβ
  refine ⟨fun h => phi_preserves_onJac0 hβ h, ?_, ?_⟩
  · have hβ6 : β ^ 6 = 1 := beta_six_eq_one hβ
    linear_combination X * hβ6
  · ring

/-- Exact functional iterate `τ^[2](X, Y, Z) = (β^2 * X, Y, Z)`. -/
theorem tau_iter_two {R : Type*} [CommRing R] (β X Y Z : R) :
    (tau β)^[2] (X, Y, Z) = (β ^ 2 * X, Y, Z) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, tau]
  exact Prod.ext (by ring) (Prod.ext (by ring) rfl)

/-- Exact half-period negation: `τ^[3](X, Y, Z) = (X, -Y, Z)`. -/
theorem tau_iter_three_neg {R : Type*} [CommRing R] {β : R}
    (hβ : β ^ 2 + β + 1 = 0) (X Y Z : R) :
    (tau β)^[3] (X, Y, Z) = (X, -Y, Z) := by
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one hβ
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, tau]
  exact Prod.ext (by linear_combination X * hβ3) (Prod.ext (by ring) rfl)

/-- Exact order-6 functional periodicity: `τ^[6](X, Y, Z) = (X, Y, Z)`. -/
theorem tau_iter_six {R : Type*} [CommRing R] {β : R}
    (hβ : β ^ 2 + β + 1 = 0) (X Y Z : R) :
    (tau β)^[6] (X, Y, Z) = (X, Y, Z) := by
  have hβ6 : β ^ 6 = 1 := beta_six_eq_one hβ
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, tau]
  exact Prod.ext (by linear_combination X * hβ6) (Prod.ext (by ring) rfl)

/-- Commutation of `τ` with weighted Jacobian scaling `(u^2 X, u^3 Y, u Z)`. -/
theorem tau_scale_comm {R : Type*} [CommRing R] (β u X Y Z : R) :
    tau β (u ^ 2 * X, u ^ 3 * Y, u * Z) =
      (u ^ 2 * (tau β (X, Y, Z)).1, u ^ 3 * (tau β (X, Y, Z)).2.1, u * (tau β (X, Y, Z)).2.2) := by
  simp only [tau]
  exact Prod.ext (by ring) (Prod.ext (by ring) rfl)

/-- Exact order-6 non-degeneracy: `τ^[k](X, Y, Z) ≠ (X, Y, Z)` for all `k ∈ {1, 2, 3, 4, 5}`
    whenever `2 ≠ 0`, `β ≠ 1`, `X ≠ 0`, and `Y ≠ 0`. -/
theorem tau_exact_order6 {K : Type*} [Field K] {β X Y Z : K}
    (h2 : (2 : K) ≠ 0) (hβ : β ^ 2 + β + 1 = 0) (hβ1 : β ≠ 1) (hX : X ≠ 0) (hY : Y ≠ 0) :
    (tau β)^[1] (X, Y, Z) ≠ (X, Y, Z) ∧
    (tau β)^[2] (X, Y, Z) ≠ (X, Y, Z) ∧
    (tau β)^[3] (X, Y, Z) ≠ (X, Y, Z) ∧
    (tau β)^[4] (X, Y, Z) ≠ (X, Y, Z) ∧
    (tau β)^[5] (X, Y, Z) ≠ (X, Y, Z) := by
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one hβ
  have hnegY : -Y ≠ Y := by
    intro h
    have h2Y : (2 : K) * Y = 0 := by linear_combination -h
    exact mul_ne_zero h2 hY h2Y
  have hβsq : β ^ 2 ≠ 1 := by
    intro hsq
    have hfac : (β - 1) * (β + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with hm | hp
    · exact hβ1 (sub_eq_zero.mp hm)
    · have h10 : (1 : K) = 0 := by linear_combination hβ - β * hp
      exact one_ne_zero h10
  have hβX : β * X ≠ X := by
    intro h
    exact mul_ne_zero (sub_ne_zero.mpr hβ1) hX (by linear_combination h)
  have hβ2X : β ^ 2 * X ≠ X := by
    intro h
    exact mul_ne_zero (sub_ne_zero.mpr hβsq) hX (by linear_combination h)
  have h4X : β * (β * (β * (β * X))) = β * X := by linear_combination β * X * hβ3
  have h5X : β * (β * (β * (β * (β * X)))) = β ^ 2 * X := by linear_combination β ^ 2 * X * hβ3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, tau]
    intro h; exact hnegY (congrArg (fun p => p.2.1) h)
  · rw [tau_iter_two]
    intro h; exact hβ2X (congrArg Prod.fst h)
  · rw [tau_iter_three_neg hβ]
    intro h; exact hnegY (congrArg (fun p => p.2.1) h)
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, tau]
    intro h
    have hfst : β * (β * (β * (β * X))) = X := congrArg Prod.fst h
    rw [h4X] at hfst
    exact hβX hfst
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, tau]
    intro h
    have hfst : β * (β * (β * (β * (β * X)))) = X := congrArg Prod.fst h
    rw [h5X] at hfst
    exact hβ2X hfst

end R982
