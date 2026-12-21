import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Group

namespace R178_j0_1

/-- Bilinear pairing scaling: if e is additive-to-multiplicative in both arguments
    (e(a•P, Q) = e(P,Q)^a and e(P, b•Q) = e(P,Q)^b), then e(a•P, b•Q) = e(P,Q)^(a*b). -/
theorem weil_bilinear_zsmul {G T : Type*} [AddCommGroup G] [CommGroup T]
    (e : G → G → T)
    (hleft : ∀ (a : ℤ) (U V : G), e (a • U) V = (e U V) ^ a)
    (hright : ∀ (b : ℤ) (U V : G), e U (b • V) = (e U V) ^ b)
    (P Q : G) (a b : ℤ) :
    e (a • P) (b • Q) = (e P Q) ^ (a * b) := by
  rw [hleft, hright, ← zpow_mul, mul_comm]

end R178_j0_1
