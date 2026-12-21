import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R188_1

/-- Completeness of Chaum-Pedersen DLEQ sigma-protocol: for witness x with Y = x•P, Z = x•H,
    nonce r, challenge c, and response s = r + c*x, both verification equations hold. -/
theorem dleq_completeness_pair {G : Type*} [AddCommGroup G] (P H : G) (x r c : ℤ) :
    let Y := x • P
    let Z := x • H
    let A := r • P
    let B := r • H
    let s := r + c * x
    s • P = A + c • Y ∧ s • H = B + c • Z := by
  dsimp only
  constructor <;> rw [add_zsmul, mul_zsmul]

end R188_1
