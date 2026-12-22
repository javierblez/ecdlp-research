import Mathlib.Tactic

namespace ECDLP.R260J0

/-- 4-element Montgomery prefix-product and backward-sweep batch inversion:
    from `u4 * (a * b * c * d) = 1`, the backward sweep
    `u3 = u4 * d`, `u2 = u3 * c`, `d_inv = u4*(a*b*c)`, `c_inv = u3*(a*b)`, `b_inv = u2*a`, `a_inv = u2*b`
    recovers all 4 exact inverses using only 1 inversion and 9 multiplications. -/
theorem montgomery_batch_inv4_sweep {R : Type*} [CommRing R]
    (a b c d u4 : R)
    (hinv : u4 * (a * b * c * d) = 1) :
    let u3 := u4 * d
    let u2 := u3 * c
    (a * (u2 * b) = 1) ∧
    (b * (u2 * a) = 1) ∧
    (c * (u3 * (a * b)) = 1) ∧
    (d * (u4 * (a * b * c)) = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linear_combination hinv

end ECDLP.R260J0
