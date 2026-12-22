import Mathlib.Tactic

namespace FeldmanVSSVerify

theorem feldman_vss_verify {G : Type*} [AddCommGroup G]
    (s a1 a2 x : ℤ) (G0 : G) :
    (s + a1 * x + a2 * x ^ 2) • G0 =
    s • G0 + x • (a1 • G0) + (x ^ 2) • (a2 • G0) := by
  rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul]
  congr 1
  ring

end FeldmanVSSVerify
