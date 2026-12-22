import Mathlib.Tactic

namespace MQVSideComp

theorem mqv_alice_side {G : Type*} [AddCommGroup G]
    (sA rB eB dB : ℤ) (G0 : G) :
    sA • (rB • G0 + eB • (dB • G0)) = (sA * (rB + eB * dB)) • G0 := by
  rw [← mul_zsmul, ← add_zsmul, ← mul_zsmul]

end MQVSideComp
