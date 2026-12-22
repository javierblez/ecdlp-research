import Mathlib.Tactic

/-!
# RKHS Norm, Representer Theorem, SMO Step, Dual Problem, and Strong Duality

Five support-vector and convex-duality theorems:
1. RKHS Tikhonov penalty zero iff.
2. Representer orthogonal projection drops regularized objective.
3. SMO pairwise update preserves sum constraint.
4. Weak duality gap nonnegativity and shrinkage.
5. Strong duality saddle optimality.
-/

namespace RKHSRepresenterSMODualStrongDuality

theorem rkhs_pen_zero {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam nsq : K) (hl : 0 < lam) (hn : 0 ≤ nsq) :
    0 ≤ lam * nsq ∧ (lam * nsq = 0 ↔ nsq = 0) :=
  ⟨mul_nonneg hl.le hn, by simp [hl.ne']⟩

theorem representer_drop {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (loss spanSq perpSq lam : K) (hl : 0 < lam) (hp : 0 ≤ perpSq) :
    loss + lam * spanSq ≤ loss + lam * (spanSq + perpSq) := by
  nlinarith

theorem smo_sum_inv {K : Type*} [CommRing K] (a1 a2 d s : K) (hsum : a1 + a2 = s) :
    (a1 + d) + (a2 - d) = s := by
  linear_combination hsum

theorem weak_duality_gap {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p1 p2 d1 d2 : K) (hp : p2 ≤ p1) (hd : d1 ≤ d2) (hweak : d2 ≤ p2) :
    0 ≤ p2 - d2 ∧ p2 - d2 ≤ p1 - d1 :=
  ⟨by linarith, by linarith⟩

theorem strong_duality_opt {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (P D : K → K) (xs ys : K)
    (hweak : ∀ x y, D y ≤ P x) (heq : D ys = P xs) :
    (∀ x, P xs ≤ P x) ∧ (∀ y, D y ≤ D ys) :=
  ⟨fun x => by linarith [hweak x ys], fun y => by linarith [hweak xs y]⟩

end RKHSRepresenterSMODualStrongDuality
