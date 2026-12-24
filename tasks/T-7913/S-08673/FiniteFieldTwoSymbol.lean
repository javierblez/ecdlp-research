import Mathlib

namespace FiniteFieldTwoSymbol

lemma two_cast_ne_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ((2 : ℤ) : ZMod p) ≠ 0 := by
  intro h
  have hnat : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hnat
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hpge : 2 ≤ p := hp.out.two_le
  omega

lemma neg_two_cast_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((-2 : ℤ) : ZMod p) ≠ 0 := by
  have h2 : ((2 : ℤ) : ZMod p) ≠ 0 := two_cast_ne_zero (p := p) hp2
  have hcast : ((-2 : ℤ) : ZMod p) = -((2 : ℤ) : ZMod p) := by norm_num
  rw [hcast]
  exact neg_ne_zero.mpr h2

/-- `(2 / p) = 1` exactly for `p = 1 or 7 mod 8`. -/
theorem legendre_two_eq_one_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p 2 = 1 ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  rw [legendreSym.eq_one_iff (p := p) (a := 2) (two_cast_ne_zero hp2)]
  have hcast : ((2 : ℤ) : ZMod p) = (2 : ZMod p) := by norm_num
  rw [hcast]
  exact ZMod.exists_sq_eq_two_iff hp2

/-- `(2 / p) = -1` exactly for `p = 3 or 5 mod 8`. -/
theorem legendre_two_eq_neg_one_iff {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p 2 = -1 ↔ p % 8 = 3 ∨ p % 8 = 5 := by
  rw [legendreSym.eq_neg_one_iff]
  have hcast : ((2 : ℤ) : ZMod p) = (2 : ZMod p) := by norm_num
  rw [hcast, ZMod.exists_sq_eq_two_iff hp2]
  have hodd : p % 2 = 1 := by
    have h := (Fact.out : p.Prime).odd_of_ne_two hp2
    simpa [Nat.odd_iff] using h
  have hmod : p % 8 < 8 := Nat.mod_lt p (by norm_num)
  constructor <;> intro h <;> omega

/-- `(-2 / p) = 1` exactly for `p = 1 or 3 mod 8`. -/
theorem legendre_neg_two_eq_one_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-2) = 1 ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  rw [legendreSym.eq_one_iff (p := p) (a := -2) (neg_two_cast_ne_zero hp2)]
  have hcast : ((-2 : ℤ) : ZMod p) = (-2 : ZMod p) := by norm_num
  rw [hcast]
  exact ZMod.exists_sq_eq_neg_two_iff hp2

/-- `(-2 / p) = -1` exactly for `p = 5 or 7 mod 8`. -/
theorem legendre_neg_two_eq_neg_one_iff {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-2) = -1 ↔ p % 8 = 5 ∨ p % 8 = 7 := by
  rw [legendreSym.eq_neg_one_iff]
  have hcast : ((-2 : ℤ) : ZMod p) = (-2 : ZMod p) := by norm_num
  rw [hcast, ZMod.exists_sq_eq_neg_two_iff hp2]
  have hodd : p % 2 = 1 := by
    have h := (Fact.out : p.Prime).odd_of_ne_two hp2
    simpa [Nat.odd_iff] using h
  have hmod : p % 8 < 8 := Nat.mod_lt p (by norm_num)
  constructor <;> intro h <;> omega

end FiniteFieldTwoSymbol
