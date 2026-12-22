import Mathlib.Tactic

namespace StealthECDHComm

theorem ecdh_shared_secret_comm {G : Type*} [AddCommGroup G] (r a : ℤ) (G0 : G) :
    r • (a • G0) = a • (r • G0) := by
  rw [← mul_zsmul, ← mul_zsmul, mul_comm]

end StealthECDHComm
