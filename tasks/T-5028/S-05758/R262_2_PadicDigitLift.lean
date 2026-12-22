import Mathlib.Tactic

namespace ECDLP.R262

/-- Pohlig-Hellman prime-power digit lifting:
    if `Q = k • P` and `k = k0 + pe * k1`, then `Q - k0 • P = k1 • (pe • P)`. -/
theorem pohlig_padic_digit_lift {G : Type*} [AddCommGroup G]
    (P Q : G) (k k0 k1 pe : ℤ)
    (hQ : Q = k • P)
    (hk : k = k0 + pe * k1) :
    Q - k0 • P = k1 • (pe • P) := by
  rw [hQ, hk, add_zsmul, add_sub_cancel_left, mul_comm pe k1, mul_zsmul]

end ECDLP.R262
