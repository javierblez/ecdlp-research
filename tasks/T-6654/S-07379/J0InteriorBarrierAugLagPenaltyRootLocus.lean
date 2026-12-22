import Mathlib.Tactic

/-!
# Interior Point, Barrier Method, Augmented Lagrangian, Penalty Method, and Root Locus

Five constrained-optimization and feedback-stability theorems:
1. Interior-point duality gap mu * m shrinks monotonically to 0 as barrier weight mu -> 0.
2. Barrier optimality residual g - mu / x = 0 gives exact centrality x * g = mu.
3. Augmented Lagrangian objective f + lam * c + (rho / 2) * c^2 dominates f when c = 0.
4. Quadratic penalty method f + (rho / 2) * c^2 is monotone increasing in penalty rho >= 0.
5. Root-locus characteristic polynomial s^2 + a*s + b stability condition (a > 0, b > 0).
-/

namespace J0InteriorBarrierAugLagPenaltyRootLocus

/-- Interior-point centrality gap m * mu decreases strictly as barrier parameter mu drops. -/
theorem interior_point_gap_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (m mu1 mu2 : K) (hm : 0 < m) (h1 : 0 < mu1) (hlt : mu1 < mu2) :
    0 < m * mu1 ∧ m * mu1 < m * mu2 :=
  ⟨mul_pos hm h1, mul_lt_mul_of_pos_left hlt hm⟩

/-- Barrier method KKT centrality equation: g - mu / x = 0 iff x * g = mu for x != 0. -/
theorem barrier_centrality_iff {K : Type*} [Field K] (x g mu : K) (hx : x ≠ 0) :
    g - mu / x = 0 ↔ x * g = mu := by
  constructor
  · intro h
    have : g = mu / x := sub_eq_zero.mp h
    rw [this]; field_simp [hx]
  · intro h
    field_simp [hx]
    linear_combination h

/-- Augmented Lagrangian equals primal objective on feasible points c = 0 and grows for rho. -/
theorem augmented_lagrangian_props {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f lam rho1 rho2 c : K) (hr : rho1 ≤ rho2) :
    let L (r : K) := f + lam * c + (r / 2) * c ^ 2
    L rho1 ≤ L rho2 ∧ (c = 0 → L rho1 = f) := by
  dsimp only
  refine ⟨?_, fun hc => by simp [hc]⟩
  have hsq : 0 ≤ c ^ 2 := sq_nonneg c
  nlinarith

/-- Quadratic penalty method f + (rho / 2) * c^2 >= f and monotone in rho. -/
theorem penalty_method_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f rho1 rho2 c : K) (h1 : 0 ≤ rho1) (hr : rho1 ≤ rho2) :
    f ≤ f + (rho1 / 2) * c ^ 2 ∧ f + (rho1 / 2) * c ^ 2 ≤ f + (rho2 / 2) * c ^ 2 := by
  have hsq : 0 ≤ c ^ 2 := sq_nonneg c
  exact ⟨by nlinarith, by nlinarith⟩

/-- Root-locus quadratic s^2 + a*s + b has strictly positive value for all s >= 0 when a, b > 0. -/
theorem root_locus_pos_rhp {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b s : K) (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) :
    0 < s ^ 2 + a * s + b := by
  nlinarith [sq_nonneg s]

end J0InteriorBarrierAugLagPenaltyRootLocus
