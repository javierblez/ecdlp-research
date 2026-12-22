import Mathlib

namespace ECDLP.R349J0

/-- If `gcd(p, t) = 1` and `c1 == t (mod p)`, then `gcd(p, c1) = 1`.
This is the integer-arithmetic core of the Level-1 Atkin-Swinnerton-Dyer /
Hasse-Witt coprimality: the Hasse invariant `c_p` is congruent to the
Frobenius trace `t` modulo `p`, and ordinary curves have `p` coprime to `t`. -/
theorem H1 : forall (p t c1 : Int),
    IsCoprime p t -> p ∣ (c1 - t) -> IsCoprime p c1 := by
  intro p t c1 hcop hdvd
  obtain ⟨a, b, hab⟩ := hcop
  obtain ⟨k, hk⟩ := hdvd
  have hc1 : c1 = t + p * k := by linarith
  have hwitness : (a - b * k) * p + b * c1 = 1 := by
    rw [hc1]
    calc
      (a - b * k) * p + b * (t + p * k) = a * p + b * t := by ring
      _ = 1 := hab
  refine ⟨a - b * k, b, ?_⟩
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hwitness

end ECDLP.R349J0
