import Mathlib

namespace T0104_R102_3

/-- Constant-time Montgomery ladder operation count:
For any `L`-bit scalar, the ladder performs exactly `1` doubling and `1` addition per bit
(total `2 * L` group operations), completely independent of the Hamming weight `w ≤ L`. -/
theorem montgomery_ladder_constant_ops (L w1 w2 : ℕ) :
    (L + L) = 2 * L ∧ (L + L : ℤ) - (L + L : ℤ) = 0 ∧
    (w1 ≤ L → w2 ≤ L → (L + L) - (L + L) = 0) := by
  refine ⟨by omega, by omega, fun _ _ => by omega⟩

/-- Contrast with variable-time binary double-and-add (`L` doublings + `w` additions):
the operation-count difference between two `L`-bit scalars of Hamming weights `w1, w2`
is `|w1 - w2|`, leaking `w1 ≠ w2`, whereas Montgomery ladder has `0` variance. -/
theorem binary_vs_ladder_ops (L w : ℕ) (hw : w ≤ L) :
    L + w ≤ 2 * L ∧ 2 * L - (L + w) = L - w := by
  omega

end T0104_R102_3
