import Mathlib.Tactic

/-!
# Primary Eisenstein Integers & Cubic Reciprocity Normalization Laws in `ℤ[ω]` (D-06)

Original Lean 4 + Mathlib formalization of the exact primary-normalization
algebra of Eisenstein (1844) underlying cubic reciprocity and canonical prime
selection in `ℤ[ω]` (`a + b*ω` primary iff `a ≡ 2 (mod 3)` and `b ≡ 0 (mod 3)`, `T-0104`).
-/

namespace J0CubicRecipLaws

/-- Eisenstein multiplication. -/
def em (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Primary predicate: `a ≡ 2 (mod 3)` and `b ≡ 0 (mod 3)`. -/
def isPrimary (x : ℤ × ℤ) : Prop :=
  x.1 % 3 = 2 ∧ x.2 % 3 = 0

/-- **1. Negated multiplicative closure of primary Eisenstein integers**:
since `2 * 2 = 4 ≡ 1 (mod 3)`, `x, y` primary implies `-(x * y)` is primary
(`(x * y).1 % 3 = 1`, `(x * y).2 % 3 = 0`, matching `(-1)*(-1) = +1`)! -/
theorem eis_primary_mul_closed {x y : ℤ × ℤ} (hx : isPrimary x) (hy : isPrimary y) :
    (em x y).1 % 3 = 1 ∧ (em x y).2 % 3 = 0 ∧
      isPrimary (-(em x y).1, -(em x y).2) := by
  rcases hx with ⟨hx1', hx2'⟩
  rcases hy with ⟨hy1', hy2'⟩
  have hx1 : x.1 = 3 * (x.1 / 3) + 2 := by
    have h := Int.mul_ediv_add_emod x.1 3; rw [hx1'] at h; exact h.symm
  have hx2 : x.2 = 3 * (x.2 / 3) := by
    have h := Int.mul_ediv_add_emod x.2 3; rw [hx2'] at h; omega
  have hy1 : y.1 = 3 * (y.1 / 3) + 2 := by
    have h := Int.mul_ediv_add_emod y.1 3; rw [hy1'] at h; exact h.symm
  have hy2 : y.2 = 3 * (y.2 / 3) := by
    have h := Int.mul_ediv_add_emod y.2 3; rw [hy2'] at h; omega
  set q1 := x.1 / 3; set p1 := x.2 / 3; set q2 := y.1 / 3; set p2 := y.2 / 3
  unfold isPrimary em; dsimp only
  rw [hx1, hx2, hy1, hy2]
  have h1 : (3 * q1 + 2) * (3 * q2 + 2) - 3 * p1 * (3 * p2) =
      3 * (3 * q1 * q2 + 2 * q1 + 2 * q2 - 3 * p1 * p2 + 1) + 1 := by ring
  have h2 : (3 * q1 + 2) * (3 * p2) + 3 * p1 * (3 * q2 + 2) - 3 * p1 * (3 * p2) =
      3 * (3 * q1 * p2 + 2 * p2 + 3 * p1 * q2 + 2 * p1 - 3 * p1 * p2) := by ring
  rw [h1, h2]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **2. `-1` is primary** (whereas `+1` is not!). -/
theorem eis_primary_neg_one : isPrimary (-1, 0) ∧ ¬ isPrimary (1, 0) := by
  unfold isPrimary; decide

/-- **3. Existence of a primary associate** among the 6 unit multiples when `(a + b) % 3 ≠ 0`. -/
theorem eis_primary_exists_associate (a b : ℤ) (hndvd : (a + b) % 3 ≠ 0) :
    isPrimary (a, b) ∨ isPrimary (-a, -b) ∨
      isPrimary (em (0, 1) (a, b)) ∨ isPrimary (em (0, -1) (a, b)) ∨
      isPrimary (em (-1, -1) (a, b)) ∨ isPrimary (em (1, 1) (a, b)) := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  set qa := a / 3; set qb := b / 3
  have had : a = 3 * qa + a % 3 := (Int.mul_ediv_add_emod a 3).symm
  have hbd : b = 3 * qb + b % 3 := (Int.mul_ediv_add_emod b 3).symm
  unfold isPrimary em; dsimp only
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · exfalso; omega
  · right; right; right; right; right
    rw [ha] at had; rw [hb] at hbd; rw [had, hbd]; constructor
    · rw [show 1 * (3 * qa + 0) - 1 * (3 * qb + 1) = 3 * (qa - qb - 1) + 2 by ring]; omega
    · rw [show 1 * (3 * qb + 1) + 1 * (3 * qa + 0) - 1 * (3 * qb + 1) = 3 * qa by ring]; omega
  · right; right; right; right; left
    rw [ha] at had; rw [hb] at hbd; rw [had, hbd]; constructor
    · rw [show (-1) * (3 * qa + 0) - (-1) * (3 * qb + 2) = 3 * (qb - qa) + 2 by ring]; omega
    · rw [show (-1) * (3 * qb + 2) + (-1) * (3 * qa + 0) - (-1) * (3 * qb + 2) = 3 * (-qa) by ring]; omega
  · right; left
    rw [ha] at had; rw [hb] at hbd; rw [had, hbd]; constructor <;> omega
  · right; right; left
    rw [ha] at had; rw [hb] at hbd; rw [had, hbd]; constructor
    · rw [show 0 * (3 * qa + 1) - 1 * (3 * qb + 1) = 3 * (-qb - 1) + 2 by ring]; omega
    · rw [show 0 * (3 * qb + 1) + 1 * (3 * qa + 1) - 1 * (3 * qb + 1) = 3 * (qa - qb) by ring]; omega
  · exfalso; omega
  · left
    rw [ha] at had; rw [hb] at hbd; rw [had, hbd]; constructor <;> omega
  · exfalso; omega
  · right; right; right; left
    rw [ha] at had; rw [hb] at hbd; rw [had, hbd]; constructor
    · rw [show 0 * (3 * qa + 2) - (-1) * (3 * qb + 2) = 3 * qb + 2 by ring]; omega
    · rw [show 0 * (3 * qb + 2) + (-1) * (3 * qa + 2) - (-1) * (3 * qb + 2) = 3 * (qb - qa) by ring]; omega

/-- **4. Uniqueness among the 6 units**: only `u = (1, 0)` maps primary `(-1, 0)` to primary. -/
theorem eis_primary_unit_unique :
    isPrimary (em (1, 0) (-1, 0)) ∧
      ¬ isPrimary (em (-1, 0) (-1, 0)) ∧
      ¬ isPrimary (em (0, 1) (-1, 0)) ∧
      ¬ isPrimary (em (0, -1) (-1, 0)) ∧
      ¬ isPrimary (em (1, 1) (-1, 0)) ∧
      ¬ isPrimary (em (-1, -1) (-1, 0)) := by
  unfold isPrimary em; decide

/-- **5. Every primary Eisenstein integer has `N(a, b) ≡ 1 (mod 3)`**. -/
theorem eis_primary_norm_1mod3 {x : ℤ × ℤ} (hx : isPrimary x) :
    (x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2) % 3 = 1 := by
  rcases hx with ⟨h1, h2⟩
  have hx1 : x.1 = 3 * (x.1 / 3) + 2 := by
    have h := Int.mul_ediv_add_emod x.1 3; rw [h1] at h; exact h.symm
  have hx2 : x.2 = 3 * (x.2 / 3) := by
    have h := Int.mul_ediv_add_emod x.2 3; rw [h2] at h; omega
  set q := x.1 / 3; set p := x.2 / 3
  rw [hx1, hx2]
  have heq : (3 * q + 2) ^ 2 - (3 * q + 2) * (3 * p) + (3 * p) ^ 2 =
      3 * (3 * q ^ 2 + 4 * q - 3 * q * p - 2 * p + 3 * p ^ 2 + 1) + 1 := by ring
  rw [heq]; omega

/-- **6. Conjugation preserves primariness**. -/
theorem eis_primary_conj_closed {x : ℤ × ℤ} (hx : isPrimary x) :
    isPrimary (x.1 - x.2, -x.2) := by
  rcases hx with ⟨h1, h2⟩
  unfold isPrimary; dsimp only
  constructor <;> omega

end J0CubicRecipLaws
