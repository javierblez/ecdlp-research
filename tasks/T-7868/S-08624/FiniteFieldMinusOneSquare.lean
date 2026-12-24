import Mathlib

namespace FiniteFieldMinusOneSquare

/-- `-1` is a square in `ZMod p` iff `p % 4 != 3`. -/
theorem zmod_neg_one_isSquare_iff {p : ℕ} [Fact p.Prime] :
    IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 :=
  ZMod.exists_sq_eq_neg_one_iff

/-- The Legendre symbol of `-1` is `-1` exactly when `p % 4 = 3`. -/
theorem legendre_neg_one_eq_neg_one_iff {p : ℕ} [Fact p.Prime] :
    legendreSym p (-1) = -1 ↔ p % 4 = 3 := by
  rw [legendreSym.eq_neg_one_iff]
  have hcast : ((-1 : ℤ) : ZMod p) = (-1 : ZMod p) := by norm_num
  rw [hcast, ZMod.exists_sq_eq_neg_one_iff]
  constructor
  · intro h
    by_contra hne
    exact h hne
  · intro h hne
    exact hne h

/-- The Legendre symbol of `-1` is `1` exactly when `p % 4 != 3`. -/
theorem legendre_neg_one_eq_one_iff {p : ℕ} [hp : Fact p.Prime] :
    legendreSym p (-1) = 1 ↔ p % 4 ≠ 3 := by
  have hneg : ((-1 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have h1 : (1 : ZMod p) = 0 := by linear_combination -h
    have hd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa only [Nat.cast_one] using h1)
    have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) hd
    have hpge : 2 ≤ p := hp.out.two_le
    omega
  rw [legendreSym.eq_one_iff (p := p) (a := -1) hneg]
  have hcast : ((-1 : ℤ) : ZMod p) = (-1 : ZMod p) := by norm_num
  rw [hcast, ZMod.exists_sq_eq_neg_one_iff]

/-- If `p % 4 = 3`, then `legendreSym p (-1) = -1`. -/
theorem legendre_neg_one_of_three_mod_four {p : ℕ} [Fact p.Prime] (h : p % 4 = 3) :
    legendreSym p (-1) = -1 :=
  (legendre_neg_one_eq_neg_one_iff).mpr h

/-- If `p % 4 = 1`, then `legendreSym p (-1) = 1`. -/
theorem legendre_neg_one_of_one_mod_four {p : ℕ} [Fact p.Prime] (h : p % 4 = 1) :
    legendreSym p (-1) = 1 :=
  (legendre_neg_one_eq_one_iff).mpr (by omega)

end FiniteFieldMinusOneSquare
