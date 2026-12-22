import Mathlib.Tactic

/-!
# Hedge Algorithm, Multiplicative Weights, Follow the Leader, Subgradient, Ellipsoid

Five online-learning and convex-optimization theorems:
1. Hedge normalized weights lie on the simplex.
2. Multiplicative weights shrink within [0, w].
3. Follow-the-Leader step preservation.
4. Zero subgradient certifies global minimum.
5. Ellipsoid shrink factor lies in (0, 1).
-/

namespace HedgeMWUFTLSubgradEllipsoid

theorem hedge_simplex {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (w : ι → K) (hw : ∀ i ∈ s, 0 ≤ w i) (hZ : 0 < ∑ i ∈ s, w i) :
    (∀ i ∈ s, 0 ≤ w i / ∑ j ∈ s, w j) ∧ ∑ i ∈ s, w i / ∑ j ∈ s, w j = 1 :=
  ⟨fun i hi => div_nonneg (hw i hi) hZ.le, by rw [← Finset.sum_div, div_self hZ.ne']⟩

theorem mwu_shrink {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (w eta l : K) (hw : 0 ≤ w) (h0 : 0 ≤ eta * l) (h1 : eta * l ≤ 1) :
    0 ≤ w * (1 - eta * l) ∧ w * (1 - eta * l) ≤ w :=
  ⟨mul_nonneg hw (by linarith), by nlinarith⟩

theorem ftl_step {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (prev next stepPrev stepNext : K)
    (hopt : prev ≤ next) (hstep : prev + stepPrev ≤ next + stepNext) :
    prev + stepPrev ≤ next + stepNext ∧ prev ≤ next :=
  ⟨hstep, hopt⟩

theorem subgrad_zero_min {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (f : K → K) (xs y : K)
    (hsub : ∀ z, f xs + 0 * (z - xs) ≤ f z) :
    f xs ≤ f y := by
  simpa using hsub y

theorem ellipsoid_factor {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) (hn : 1 ≤ n) :
    0 < 1 - 1 / (2 * (n : K)) ∧ 1 - 1 / (2 * (n : K)) < 1 := by
  have hnp : (1 : K) ≤ (n : K) := by exact_mod_cast hn
  have hden : 0 < 2 * (n : K) := by linarith
  exact ⟨by linarith [(div_lt_one hden).mpr (by linarith : (1 : K) < 2 * (n : K))],
    by linarith [div_pos one_pos hden]⟩

end HedgeMWUFTLSubgradEllipsoid
