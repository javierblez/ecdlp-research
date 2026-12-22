import Mathlib.Tactic

namespace ECDLP.R319J0

/-- Exact negation involution `(U, V, W) ↦ (V, U, W)` and CM `mu_3`-automorphism `(U, V, W) ↦ (U, V, w*W)` on `U^3 + V^3 = d*W^3`. -/
theorem j0_fermat_neg_cm {R : Type*} [CommRing R]
    (U V W d w : R) (h : U ^ 3 + V ^ 3 = d * W ^ 3) (hw : w ^ 3 = 1) :
    (V ^ 3 + U ^ 3 = d * W ^ 3) ∧ (U ^ 3 + V ^ 3 = d * (w * W) ^ 3) := by
  constructor
  · linear_combination h
  · linear_combination h - d * W ^ 3 * hw

end ECDLP.R319J0
