import Mathlib

/-- Cubic residue character `a ↦ a^((p-1)/3)` on `ZMod p`. -/
def chi3 (p : ℕ) (a : ZMod p) : ZMod p := a ^ ((p - 1) / 3)

/-- Sextic residue character `a ↦ a^((p-1)/6)` on `ZMod p`. -/
def chi6 (p : ℕ) (a : ZMod p) : ZMod p := a ^ ((p - 1) / 6)

theorem chi3_mul (p : ℕ) (a b : ZMod p) : chi3 p (a * b) = chi3 p a * chi3 p b := by
  simp [chi3, mul_pow]

theorem chi3_cube_root {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) {a : ZMod p} (ha : a ≠ 0) :
    chi3 p a ^ 3 = 1 := by
  have hdiv : 3 ∣ p - 1 := by
    have : p % 3 = 1 := hp
    omega
  have hexp : ((p - 1) / 3) * 3 = p - 1 := Nat.div_mul_cancel hdiv
  calc
    chi3 p a ^ 3 = a ^ (((p - 1) / 3) * 3) := by
      simp [chi3, pow_mul]
    _ = a ^ (p - 1) := by rw [hexp]
    _ = 1 := ZMod.pow_card_sub_one_eq_one ha

theorem chi3_on_cubes {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) {a : ZMod p} (ha : a ≠ 0) :
    chi3 p (a ^ 3) = 1 := by
  have hdiv : 3 ∣ p - 1 := by omega
  have hexp : 3 * ((p - 1) / 3) = p - 1 := Nat.mul_div_cancel' hdiv
  calc
    chi3 p (a ^ 3) = a ^ (3 * ((p - 1) / 3)) := by
      simp [chi3, pow_mul]
    _ = a ^ (p - 1) := by rw [hexp]
    _ = 1 := ZMod.pow_card_sub_one_eq_one ha

theorem chi3_neg_one {p : ℕ} (hp : p % 6 = 1) : chi3 p (-1) = 1 := by
  have heven : Even ((p - 1) / 3) := by
    rw [even_iff_two_dvd]
    omega
  simpa [chi3] using heven.neg_one_pow (α := ZMod p)

/-- Quadratic residue character `a ↦ a^((p-1)/2)` on `ZMod p`. -/
def chi2 (p : ℕ) (a : ZMod p) : ZMod p := a ^ ((p - 1) / 2)

theorem chi6_sq {p : ℕ} (hp : p % 6 = 1) (a : ZMod p) : chi6 p a ^ 2 = chi3 p a := by
  have h : ((p - 1) / 6) * 2 = (p - 1) / 3 := by omega
  rw [chi6, chi3, ← pow_mul, h]

theorem chi6_cube {p : ℕ} (hp : p % 6 = 1) (a : ZMod p) : chi6 p a ^ 3 = chi2 p a := by
  have h : ((p - 1) / 6) * 3 = (p - 1) / 2 := by omega
  rw [chi6, chi2, ← pow_mul, h]

theorem chi6_six {p : ℕ} [Fact p.Prime] (hp : p % 6 = 1) {a : ZMod p} (ha : a ≠ 0) :
    chi6 p a ^ 6 = 1 := by
  have hdiv : 6 ∣ p - 1 := by omega
  have hexp : ((p - 1) / 6) * 6 = p - 1 := Nat.div_mul_cancel hdiv
  calc
    chi6 p a ^ 6 = a ^ (((p - 1) / 6) * 6) := by
      simp [chi6, pow_mul]
    _ = a ^ (p - 1) := by rw [hexp]
    _ = 1 := ZMod.pow_card_sub_one_eq_one ha

/-- Scaling the j = 0 coefficient by a sixth power does not change the sextic character. -/
theorem chi6_sixth_power_invariant {p : ℕ} [Fact p.Prime] (hp : p % 6 = 1)
    {b u : ZMod p} (_hb : b ≠ 0) (hu : u ≠ 0) :
    chi6 p (b * u ^ 6) = chi6 p b := by
  have hu6 : chi6 p (u ^ 6) = 1 := by
    have hdiv : 6 ∣ p - 1 := by omega
    have hexp : 6 * ((p - 1) / 6) = p - 1 := Nat.mul_div_cancel' hdiv
    calc
      chi6 p (u ^ 6) = u ^ (6 * ((p - 1) / 6)) := by simp [chi6, pow_mul]
      _ = u ^ (p - 1) := by rw [hexp]
      _ = 1 := ZMod.pow_card_sub_one_eq_one hu
  calc
    chi6 p (b * u ^ 6) = chi6 p b * chi6 p (u ^ 6) := by simp [chi6, mul_pow]
    _ = chi6 p b * 1 := by rw [hu6]
    _ = chi6 p b := by ring
