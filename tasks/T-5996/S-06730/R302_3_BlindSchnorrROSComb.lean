import Mathlib.Tactic

namespace ECDLP.R302

/-- Parallel Blind Schnorr ROS linear-combination homomorphism `(s1 + w*s2) • G0 = (R1 + w • R2) + (c1 + w*c2) • Y`. -/
theorem blind_schnorr_ros_comb {G : Type*} [AddCommGroup G]
    (G0 Y R1 R2 : G) (s1 s2 c1 c2 w : ℤ)
    (h1 : s1 • G0 = R1 + c1 • Y)
    (h2 : s2 • G0 = R2 + c2 • Y) :
    (s1 + w * s2) • G0 = (R1 + w • R2) + (c1 + w * c2) • Y := by
  rw [add_zsmul, mul_zsmul, h1, h2, smul_add, add_zsmul, ← mul_zsmul]
  abel

end ECDLP.R302
