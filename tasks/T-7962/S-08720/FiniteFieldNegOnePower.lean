import Mathlib

namespace FiniteFieldNegOnePower

lemma two_ne_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hpge : 2 ≤ p := hp.out.two_le
  omega

lemma neg_one_ne_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (-1 : ZMod p) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod p) = 0 := by linear_combination -h
  exact two_ne_zero hp2 h2

theorem neg_one_sq (p : ℕ) : (-1 : ZMod p) ^ 2 = 1 := by
  ring

theorem neg_one_pow_two_mul {p : ℕ} (m : ℕ) :
    (-1 : ZMod p) ^ (2 * m) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]

theorem neg_one_pow_eq_one_iff_even {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    (-1 : ZMod p) ^ k = 1 ↔ Even k := by
  constructor
  · intro h
    by_contra hodd
    have hodd' : Odd k := Nat.not_even_iff_odd.mp hodd
    rcases hodd' with ⟨m, rfl⟩
    have hpow : (-1 : ZMod p) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, neg_one_pow_two_mul]
      ring
    rw [hpow] at h
    exact neg_one_ne_one hp2 h
  · rintro ⟨m, rfl⟩
    rw [← two_mul]
    exact neg_one_pow_two_mul (p := p) m

theorem neg_one_pow_eq_neg_one_iff_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    (-1 : ZMod p) ^ k = -1 ↔ Odd k := by
  constructor
  · intro h
    by_contra hnotodd
    have heven : Even k := Nat.not_odd_iff_even.mp hnotodd
    have h1 := (neg_one_pow_eq_one_iff_even hp2 k).mpr heven
    exact neg_one_ne_one hp2 (h.symm.trans h1)
  · rintro ⟨m, rfl⟩
    rw [pow_succ, neg_one_pow_two_mul]
    ring

end FiniteFieldNegOnePower
