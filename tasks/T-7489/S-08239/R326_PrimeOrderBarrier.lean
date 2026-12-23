import Mathlib.Tactic

namespace ECDLP.R326

/-- `ECDLP.R326.H3`: a prime order `r = a * b` has no nontrivial proper
factorization, so either `a = 1` or `b = 1`. -/
theorem H3 (r a b : ℕ) (hr : r.Prime) (hab : r = a * b) :
    a = 1 ∨ b = 1 := by
  have ha_dvd : a ∣ r := ⟨b, hab⟩
  have hrpos : 0 < r := hr.pos
  rcases hr.eq_one_or_self_of_dvd a ha_dvd with ha1 | har
  · exact Or.inl ha1
  · apply Or.inr
    rw [har] at hab
    have hmul : r * b = r * 1 := by
      rw [mul_one]
      exact hab.symm
    exact Nat.eq_of_mul_eq_mul_left hrpos hmul

/-- Prime-order subgroup barrier in divisor form: for prime `r`, every
divisor `d` of `r` is `1` or `r`. -/
theorem divisor_eq_one_or_self (r d : ℕ) (hr : r.Prime) (hd : d ∣ r) :
    d = 1 ∨ d = r :=
  hr.eq_one_or_self_of_dvd d hd

/-- `ECDLP.R326.main`: packaged prime-order barrier: no nontrivial proper
factorization of the prime subgroup order, and every divisor is trivial. -/
theorem main (r a b d : ℕ) (hr : r.Prime) (hab : r = a * b) (hd : d ∣ r) :
    (a = 1 ∨ b = 1) ∧ (d = 1 ∨ d = r) := by
  exact ⟨H3 r a b hr hab, divisor_eq_one_or_self r d hr hd⟩

end ECDLP.R326
