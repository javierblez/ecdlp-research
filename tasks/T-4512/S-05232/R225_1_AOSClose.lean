import Mathlib.Tactic

namespace RingSigAOSClose

theorem aos_ring_close {G : Type*} [AddCommGroup G] (x k c : ℤ) (G0 : G) :
    (k - c * x) • G0 + c • (x • G0) = k • G0 := by
  rw [← mul_zsmul, ← add_zsmul]
  congr 1
  ring

end RingSigAOSClose
