import Mathlib.Tactic

namespace ECDLP.R312

/-- Exact equivalence-class `{P, -P}` negation-map Kangaroo mirror collision extraction `(-(b + dT + dW)) • G0 = Q`. -/
theorem kangaroo_neg_symmetry {G : Type*} [AddCommGroup G]
    (G0 Q T W : G) (b dT dW : ℤ)
    (hT : T = (b + dT) • G0) (hW : W = Q + dW • G0) (hcol : T = -W) :
    (-(b + dT + dW)) • G0 = Q := by
  have h0 : (b + dT) • G0 = -(Q + dW • G0) := by rw [← hT, hcol, hW]
  calc (-(b + dT + dW)) • G0 = -((b + dT) • G0) - dW • G0 := by
        rw [neg_zsmul, add_zsmul]; abel
    _ = -(-(Q + dW • G0)) - dW • G0 := by rw [h0]
    _ = Q := by abel

end ECDLP.R312
