import Mathlib

namespace ECDLP.R1095

set_option linter.unusedVariables false

theorem dvd_of_ne_prime {p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r) (h : p ≠ r) :
    ¬ r ∣ p := by
  intro hd
  rw [Nat.prime_def] at hp
  rcases hp with ⟨_, hfac⟩
  rcases hfac r hd with h1 | h1
  · exact hr.ne_one h1
  · exact h h1.symm

theorem coprime_of_ne {p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r) (h : p ≠ r) :
    Nat.Coprime r p := by
  rw [Nat.coprime_comm]
  exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => dvd_of_ne_prime hr hp h.symm hd)

theorem trace_ne_one {p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r) (h : p ≠ r) :
    (p : ℤ) + 1 - (r : ℤ) ≠ 1 := by
  intro ht
  have hpz : (p : ℤ) = (r : ℤ) := by omega
  have : p = r := by exact_mod_cast hpz
  exact h this

theorem hom_zmod_zero {p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r) (h : p ≠ r)
    (φ : ZMod r →+ ZMod p) (x : ZMod r) : φ x = 0 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : Fact (Nat.Prime r) := ⟨hr⟩
  have hx : r • x = 0 := by
    have hself : (r : ZMod r) = 0 := by simp
    simpa [nsmul_eq_mul, hself] using (show (r : ZMod r) * x = 0 by rw [hself]; ring)
  have hry : r • φ x = 0 := by
    rw [← φ.map_nsmul r x, hx, map_zero]
  have hr0 : (r : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp hz
    exact dvd_of_ne_prime hr hp h.symm hdvd
  have hmul : (r : ZMod p) * φ x = 0 := by
    simpa [nsmul_eq_mul] using hry
  exact (mul_eq_zero.mp hmul).resolve_left hr0

end ECDLP.R1095