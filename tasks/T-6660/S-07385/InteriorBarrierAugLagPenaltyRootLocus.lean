import Mathlib.Tactic

/-!
# Interior Point, Barrier Method, Augmented Lagrangian, Penalty Method, and Root Locus

Five constrained-optimization and feedback-stability theorems:
1. Interior-point duality gap monotonicity.
2. Barrier method centrality equivalence.
3. Augmented Lagrangian monotonicity and feasibility identity.
4. Quadratic penalty monotonicity.
5. Root-locus quadratic positivity in right half-plane.
-/

namespace InteriorBarrierAugLagPenaltyRootLocus

theorem ip_gap_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (m mu1 mu2 : K) (hm : 0 < m) (h1 : 0 < mu1) (hlt : mu1 < mu2) :
    0 < m * mu1 ∧ m * mu1 < m * mu2 :=
  ⟨mul_pos hm h1, mul_lt_mul_of_pos_left hlt hm⟩

theorem barrier_central_iff {K : Type*} [Field K] (x g mu : K) (hx : x ≠ 0) :
    g - mu / x = 0 ↔ x * g = mu := by
  constructor
  · intro h; rw [sub_eq_zero.mp h]; field_simp [hx]
  · intro h; field_simp [hx]; linear_combination h

theorem aug_lag_props {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f lam rho1 rho2 c : K) (hr : rho1 ≤ rho2) :
    let L (r : K) := f + lam * c + (r / 2) * c ^ 2
    L rho1 ≤ L rho2 ∧ (c = 0 → L rho1 = f) := by
  dsimp only
  exact ⟨by nlinarith [sq_nonneg c], fun hc => by simp [hc]⟩

theorem penalty_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f rho1 rho2 c : K) (h1 : 0 ≤ rho1) (hr : rho1 ≤ rho2) :
    f ≤ f + (rho1 / 2) * c ^ 2 ∧ f + (rho1 / 2) * c ^ 2 ≤ f + (rho2 / 2) * c ^ 2 :=
  ⟨by nlinarith [sq_nonneg c], by nlinarith [sq_nonneg c]⟩

theorem root_locus_rhp {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b s : K) (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) :
    0 < s ^ 2 + a * s + b := by
  nlinarith [sq_nonneg s]

end InteriorBarrierAugLagPenaltyRootLocus
