import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace R212_2

/-- RFC 9497 OPRF modular unblinding correctness over any AddCommGroup:
    if q•P = 0 and r_inv * r = 1 + m * q, then r_inv•(k•(r•P)) = k•P. -/
theorem oprf_unblind_correct {G : Type*} [AddCommGroup G] (P : G) (k r r_inv m q : ℤ)
    (hord : q • P = 0) (hinv : r_inv * r = 1 + m * q) :
    r_inv • (k • (r • P)) = k • P := by
  have hmul : r_inv * k * r = k + (k * m) * q := by
    calc r_inv * k * r = k * (r_inv * r) := by ring
      _ = k * (1 + m * q) := by rw [hinv]
      _ = k + (k * m) * q := by ring
  rw [← mul_zsmul, ← mul_zsmul, hmul, add_zsmul, mul_zsmul, hord, zsmul_zero, add_zero]

end R212_2
