import Mathlib.Tactic

namespace MQVSharedSecret

theorem mqv_shared_secret_eq {G : Type*} [AddCommGroup G]
    (rA eA dA rB eB dB : ℤ) (G0 : G) :
    (rA + eA * dA) • (rB • G0 + eB • (dB • G0)) =
    (rB + eB * dB) • (rA • G0 + eA • (dA • G0)) := by
  have hA : (rA + eA * dA) • (rB • G0 + eB • (dB • G0)) =
      ((rA + eA * dA) * (rB + eB * dB)) • G0 := by
    rw [← mul_zsmul, ← add_zsmul, ← mul_zsmul]
  have hB : (rB + eB * dB) • (rA • G0 + eA • (dA • G0)) =
      ((rB + eB * dB) * (rA + eA * dA)) • G0 := by
    rw [← mul_zsmul, ← add_zsmul, ← mul_zsmul]
  rw [hA, hB]
  congr 1
  ring

end MQVSharedSecret
