import Mathlib.Tactic

/-!
# Bandit Regret Bound, Online Convex Opt, Cutting Plane, TD3, and DDPG

Five bandit, convex-optimization, and continuous-control RL theorems:
1. Bandit pseudo-regret nonnegativity and zero iff optimal.
2. Online convex optimization cumulative linear regret bound.
3. Cutting-plane separating hyperplane soundness.
4. TD3 clipped double Q-learning bound.
5. DDPG Polyak target update convex bounds.
-/

namespace BanditRegretOCOCuttingPlaneTD3DDPG

theorem bandit_regret_zero {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (mu : ι → K) (muStar : K) (hopt : ∀ t ∈ s, mu t ≤ muStar) :
    0 ≤ ∑ t ∈ s, (muStar - mu t) ∧
      (∑ t ∈ s, (muStar - mu t) = 0 ↔ ∀ t ∈ s, mu t = muStar) := by
  have hnn : ∀ t ∈ s, 0 ≤ muStar - mu t := fun t ht => sub_nonneg.mpr (hopt t ht)
  refine ⟨Finset.sum_nonneg hnn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  exact ⟨fun h t ht => (sub_eq_zero.mp (h t ht)).symm, fun h t ht => by simp [h t ht]⟩

theorem oco_regret_sum {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (fx fy lin : ι → K) (hconv : ∀ t ∈ s, fx t - fy t ≤ lin t) :
    ∑ t ∈ s, (fx t - fy t) ≤ ∑ t ∈ s, lin t :=
  Finset.sum_le_sum hconv

theorem cutting_plane_sound {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a x xs b : K) (hxs : a * xs ≤ b) (hcut : b < a * x) : xs ≠ x := by
  intro heq; subst heq; linarith

theorem td3_q_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (q1 q2 : K) :
    min q1 q2 ≤ (q1 + q2) / 2 ∧ (q1 + q2) / 2 ≤ max q1 q2 :=
  ⟨by linarith [min_le_left q1 q2, min_le_right q1 q2],
    by linarith [le_max_left q1 q2, le_max_right q1 q2]⟩

theorem ddpg_polyak_range {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (tau w tgt : K) (h0 : 0 ≤ tau) (h1 : tau ≤ 1) :
    min w tgt ≤ tau * w + (1 - tau) * tgt ∧ tau * w + (1 - tau) * tgt ≤ max w tgt :=
  ⟨by nlinarith [min_le_left w tgt, min_le_right w tgt],
    by nlinarith [le_max_left w tgt, le_max_right w tgt]⟩

end BanditRegretOCOCuttingPlaneTD3DDPG
