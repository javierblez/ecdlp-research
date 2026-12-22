import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B121G_2

private lemma geom_sum_mul_one_sub {F : Type*} [CommRing F] (u : F) (m : ℕ) :
    (1 - u) * (∑ t ∈ Finset.range m, u ^ t) = 1 - u ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- `STIR` (Arnon-Chiesa-Fenzi-Yogev, CRYPTO 2024) Out-of-Domain Rate-Shifted Reed-Solomon Folding:
    Vanishing Polynomial, Comb Degree-Correction Geometric-Series Check & Linear Batching Theorem. -/
theorem stir_out_of_domain_rs_quotienting {F : Type*} [CommRing F] :
    (∀ (S : Finset ℕ) (z : ℕ → F) (j : ℕ), j ∈ S →
      (∏ i ∈ S, (z j - z i)) = 0) ∧
    (∀ (S : Finset ℕ) (z : ℕ → F) (x g ans Q r : F) (m : ℕ),
      let VS := ∏ i ∈ S, (x - z i)
      g - ans = Q * VS →
      let comb := ∑ t ∈ Finset.range m, (r * x) ^ t
      let g' := comb * Q
      VS * g' = comb * (g - ans) ∧
      (1 - r * x) * VS * g' = (1 - (r * x) ^ m) * (g - ans)) ∧
    (∀ (V g1 ans1 Q1 g2 ans2 Q2 α β : F),
      g1 - ans1 = Q1 * V →
      g2 - ans2 = Q2 * V →
      (α * g1 + β * g2) - (α * ans1 + β * ans2) = (α * Q1 + β * Q2) * V) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S z j hj
    exact Finset.prod_eq_zero hj (sub_self (z j))
  · intro S z x g ans Q r m VS hq comb g'
    have h1 : VS * g' = comb * (g - ans) := by
      dsimp only [g']
      rw [hq]
      ring
    refine ⟨h1, ?_⟩
    calc (1 - r * x) * VS * g'
        = (1 - r * x) * (VS * g') := by ring
      _ = (1 - r * x) * (comb * (g - ans)) := by rw [h1]
      _ = ((1 - r * x) * comb) * (g - ans) := by ring
      _ = (1 - (r * x) ^ m) * (g - ans) := by
        dsimp only [comb]
        rw [geom_sum_mul_one_sub (r * x) m]
  · intro V g1 ans1 Q1 g2 ans2 Q2 α β h1 h2
    calc (α * g1 + β * g2) - (α * ans1 + β * ans2)
        = α * (g1 - ans1) + β * (g2 - ans2) := by ring
      _ = α * (Q1 * V) + β * (Q2 * V) := by rw [h1, h2]
      _ = (α * Q1 + β * Q2) * V := by ring

end B121G_2
