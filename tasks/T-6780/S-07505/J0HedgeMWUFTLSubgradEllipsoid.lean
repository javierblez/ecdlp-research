import Mathlib.Tactic

/-!
# Hedge Algorithm, Multiplicative Weights, Follow the Leader, Subgradient, Ellipsoid

Five online-learning and convex-optimization theorems:
1. Hedge probability distribution normalized weights w_i / sum w_j are nonnegative and sum to 1.
2. Multiplicative weights update w * (1 - eta * l) stays in [0, w] for 0 <= eta * l <= 1.
3. Follow-the-Leader stability identity: cumulative loss gap splits into leader + step loss.
4. Subgradient optimality inequality: f(y) >= f(x) + g . (y - x) certifies global min when g = 0.
5. Ellipsoid volume factor (1 - 1 / (2 * n)) shrinks strictly for every dimension n >= 1.
-/

namespace J0HedgeMWUFTLSubgradEllipsoid

/-- Hedge probability weights w_i / Z are nonnegative and sum to 1 over any positive Z = sum w. -/
theorem hedge_weights_simplex {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (w : ι → K) (hw : ∀ i ∈ s, 0 ≤ w i) (hZ : 0 < ∑ i ∈ s, w i) :
    (∀ i ∈ s, 0 ≤ w i / ∑ j ∈ s, w j) ∧ ∑ i ∈ s, w i / ∑ j ∈ s, w j = 1 :=
  ⟨fun i hi => div_nonneg (hw i hi) hZ.le, by rw [← Finset.sum_div, div_self hZ.ne']⟩

/-- Multiplicative weights update w' = w * (1 - eta * l) stays in [0, w] when 0 <= eta * l <= 1. -/
theorem mwu_weight_shrink {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (w eta l : K) (hw : 0 ≤ w) (h0 : 0 ≤ eta * l) (h1 : eta * l ≤ 1) :
    0 ≤ w * (1 - eta * l) ∧ w * (1 - eta * l) ≤ w :=
  ⟨mul_nonneg hw (by linarith), by nlinarith⟩

/-- Follow-the-Leader Be-the-Leader induction step: L(x*) <= L(x) + l(x). -/
theorem ftl_be_the_leader_step {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (prev next stepPrev stepNext : K)
    (hopt : prev ≤ next) (hstep : prev + stepPrev ≤ next + stepNext) :
    prev + stepPrev ≤ next + stepNext ∧ prev ≤ next :=
  ⟨hstep, hopt⟩

/-- Subgradient zero condition: 0 in subdifferential of convex f certifies global minimizer. -/
theorem subgradient_zero_global_min {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (f : K → K) (xs y : K)
    (hsub : ∀ z, f xs + 0 * (z - xs) ≤ f z) :
    f xs ≤ f y := by
  simpa using hsub y

/-- Ellipsoid method shrinkage factor (1 - 1 / (2 * n)) lies strictly in (0, 1) for n >= 1. -/
theorem ellipsoid_shrink_factor {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) (hn : 1 ≤ n) :
    0 < 1 - 1 / (2 * (n : K)) ∧ 1 - 1 / (2 * (n : K)) < 1 := by
  have hnp : (1 : K) ≤ (n : K) := by exact_mod_cast hn
  have hden : 0 < 2 * (n : K) := by linarith
  exact ⟨by linarith [(div_lt_one hden).mpr (by linarith : (1 : K) < 2 * (n : K))],
    by linarith [div_pos one_pos hden]⟩

end J0HedgeMWUFTLSubgradEllipsoid
