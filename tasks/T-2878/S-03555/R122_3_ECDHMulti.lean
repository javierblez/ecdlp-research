import Mathlib

namespace T0001_R122_3

/-- Three-party group Diffie-Hellman (Burmester-Desmedt / Joux-style) symmetry in any `AddCommGroup`:
all three party computations `a • (b • (c • P))`, `b • (c • (a • P))`, `c • (a • (b • P))`
yield the identical shared secret `(a * b * c) • P`. -/
theorem group_dh_three_party_sym {G : Type*} [AddCommGroup G] (P : G) (a b c : ℤ) :
    a • (b • (c • P)) = (a * b * c) • P ∧
    b • (c • (a • P)) = (a * b * c) • P ∧
    c • (a • (b • P)) = (a * b * c) • P := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_zsmul, ← mul_zsmul, mul_assoc]
  · rw [← mul_zsmul, ← mul_zsmul]; congr 1; ring
  · rw [← mul_zsmul, ← mul_zsmul]; congr 1; ring

end T0001_R122_3
