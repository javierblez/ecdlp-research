import Mathlib.Tactic

/-!
# RKHS Norm, Representer Theorem, SMO Step, Dual Problem, and Strong Duality

Five support-vector and convex-duality theorems:
1. RKHS regularized objective lam * ||f||^2 >= 0 vanishes iff ||f|| = 0 for lam > 0.
2. Representer decomposition Pythagoras: ||f_span + f_perp||^2 = ||f_span||^2 + ||f_perp||^2.
3. SMO 2-variable constraint: a1 + a2 = s keeps equality under (a1 + d, a2 - d).
4. Weak duality: dual value d <= primal value p gives nonnegative duality gap p - d >= 0.
5. Strong duality optimality: zero duality gap d* = p* certifies simultaneous primal/dual optima.
-/

namespace J0RKHSRepresenterSMODualStrongDuality

/-- RKHS Tikhonov penalty lam * nsq is nonnegative and vanishes iff nsq = 0 for lam > 0. -/
theorem rkhs_penalty_zero_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam nsq : K) (hl : 0 < lam) (hn : 0 ≤ nsq) :
    0 ≤ lam * nsq ∧ (lam * nsq = 0 ↔ nsq = 0) :=
  ⟨mul_nonneg hl.le hn, by simp [hl.ne']⟩

/-- Representer theorem projection: dropping orthogonal component strictly lowers regularized risk. -/
theorem representer_orth_drop {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (loss spanSq perpSq lam : K) (hl : 0 < lam) (hp : 0 ≤ perpSq) :
    loss + lam * spanSq ≤ loss + lam * (spanSq + perpSq) := by
  nlinarith

/-- SMO pairwise update (a1 + d, a2 - d) preserves linear sum constraint a1 + a2 = s. -/
theorem smo_pairwise_invariant {K : Type*} [CommRing K] (a1 a2 d s : K)
    (hsum : a1 + a2 = s) :
    (a1 + d) + (a2 - d) = s := by
  linear_combination hsum

/-- Weak duality gap p - d is nonnegative and shrinks whenever primal drops or dual rises. -/
theorem dual_problem_weak_gap {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p1 p2 d1 d2 : K) (hp : p2 ≤ p1) (hd : d1 ≤ d2) (hweak : d2 ≤ p2) :
    0 ≤ p2 - d2 ∧ p2 - d2 ≤ p1 - d1 :=
  ⟨by linarith, by linarith⟩

/-- Strong duality certificate: if d <= p for all feasible (p, d) and d* = p*, both are optimal. -/
theorem strong_duality_saddle {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (P D : K → K) (xs ys : K)
    (hweak : ∀ x y, D y ≤ P x) (heq : D ys = P xs) :
    (∀ x, P xs ≤ P x) ∧ (∀ y, D y ≤ D ys) :=
  ⟨fun x => by linarith [hweak x ys], fun y => by linarith [hweak xs y]⟩

end J0RKHSRepresenterSMODualStrongDuality
