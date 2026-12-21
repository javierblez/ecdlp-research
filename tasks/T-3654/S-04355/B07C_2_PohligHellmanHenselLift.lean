import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B07C_2

/-- Pohlig-Hellman prime-power `p^e` Hensel digit projection: given `Q = x•P`, `(p^e)•P = 0`,
    and `k < e` with `x = xk + p^k * (dk + p * q)`, multiplying the shifted residual `Q - xk•P`
    by `p^(e - 1 - k)` isolates the `k`-th base-`p` digit `dk` in the order-`p` subgroup `⟨p^(e-1)•P⟩`. -/
theorem ph_prime_power_digit_project {G : Type*} [AddCommGroup G]
    (P Q : G) (p x xk dk q : ℤ) (e k : ℕ)
    (hk : k < e)
    (hQ : Q = x • P)
    (hord : (p ^ e) • P = 0)
    (hdecomp : x = xk + p ^ k * (dk + p * q)) :
    (p ^ (e - 1 - k)) • (Q - xk • P) = dk • ((p ^ (e - 1)) • P) := by
  have he1 : (e - 1 - k) + k = e - 1 := by omega
  have he2 : (e - 1) + 1 = e := by omega
  have hpow1 : p ^ (e - 1 - k) * p ^ k = p ^ (e - 1) := by
    rw [← pow_add, he1]
  have hpow2 : p ^ (e - 1) * p = p ^ e := by
    rw [← pow_succ, he2]
  have hres : Q - xk • P = (p ^ k * (dk + p * q)) • P := by
    rw [hQ, hdecomp, add_zsmul, add_sub_cancel_left]
  rw [hres, ← mul_zsmul, ← mul_zsmul]
  have hcoeff : p ^ (e - 1 - k) * (p ^ k * (dk + p * q)) = dk * p ^ (e - 1) + q * p ^ e := by
    calc
      p ^ (e - 1 - k) * (p ^ k * (dk + p * q))
          = (p ^ (e - 1 - k) * p ^ k) * (dk + p * q) := by ring
      _ = p ^ (e - 1) * (dk + p * q) := by rw [hpow1]
      _ = dk * p ^ (e - 1) + q * (p ^ (e - 1) * p) := by ring
      _ = dk * p ^ (e - 1) + q * p ^ e := by rw [hpow2]
  rw [hcoeff, add_zsmul, mul_zsmul P q (p ^ e), hord, zsmul_zero, add_zero]

/-- Inductive base-`p` congruence lift: updating `x_{k+1} = xk + dk * p^k` advances accuracy
    from `mod p^k` to `mod p^(k+1)`. -/
theorem ph_prime_power_lift_step (p x xk dk q : ℤ) (k : ℕ)
    (hdecomp : x = xk + p ^ k * (dk + p * q)) :
    p ^ (k + 1) ∣ x - (xk + dk * p ^ k) := by
  refine ⟨q, ?_⟩
  rw [hdecomp, pow_succ]
  ring

end B07C_2
