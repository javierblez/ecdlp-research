import Mathlib.Tactic

namespace ECDLP.R312

/-- Exact Pollard's Kangaroo tame/wild collision discrete-log extraction `(b + dT - dW) • G0 = Q`. -/
theorem kangaroo_tame_wild_extract {G : Type*} [AddCommGroup G]
    (G0 Q T W : G) (b dT dW k : ℤ)
    (hT : T = (b + dT) • G0) (hW : W = Q + dW • G0)
    (hQ : Q = k • G0) (hcol : T = W) :
    ((b + dT - dW) • G0 = Q) ∧ (((b + dT - dW) - k) • G0 = 0) := by
  have h1 : (b + dT - dW) • G0 = Q := by
    calc (b + dT - dW) • G0 = (b + dT) • G0 - dW • G0 := by rw [sub_zsmul, sub_eq_add_neg]
      _ = T - dW • G0 := by rw [hT]
      _ = W - dW • G0 := by rw [hcol]
      _ = Q := by rw [hW]; abel
  refine ⟨h1, ?_⟩
  rw [sub_zsmul, h1, hQ]
  abel

end ECDLP.R312
