import Mathlib.Tactic.Ring

namespace B14H_2

def eNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/-- Ramified-prime `√(-3)` norm-3 factorization in `Z[ω]`: whenever `a + b = 3*s`,
    `N(a, b) = 3 * N(2*s - b, s)` identically over `ℤ`. -/
theorem eisenstein_ramified_div3_factor (a b s : ℤ) (hs : a + b = 3 * s) :
    eNorm a b = 3 * eNorm (2 * s - b) s := by
  have ha : a = 3 * s - b := by
    have := congrArg (· - b) hs
    calc a = (a + b) - b := by ring
      _ = 3 * s - b := this
  unfold eNorm
  rw [ha]
  ring

/-- Exact mod-9 Eisenstein norm ramification theorem: `9 ∣ N(a, b)` holds IF AND ONLY IF
    BOTH `3 ∣ a` and `3 ∣ b` (certifying that `9 ∣ #E(F_p)` on a `j = 0` curve forces `π ≡ 1 (mod 3)`,
    i.e., full rational 3-torsion `E[3](F_p) ≅ Z/3 × Z/3`!). -/
theorem eNorm_div9_iff (a b : ℤ) :
    eNorm a b % 9 = 0 ↔ a % 3 = 0 ∧ b % 3 = 0 := by
  unfold eNorm
  set qa := a / 3
  set qb := b / 3
  have ha : a = 3 * qa ∨ a = 3 * qa + 1 ∨ a = 3 * qa + 2 := by omega
  have hb : b = 3 * qb ∨ b = 3 * qb + 1 ∨ b = 3 * qb + 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb]
  · have h : (3 * qa) ^ 2 - 3 * qa * (3 * qb) + (3 * qb) ^ 2 =
        9 * (qa ^ 2 - qa * qb + qb ^ 2) := by ring
    rw [h]; omega
  · have h : (3 * qa) ^ 2 - 3 * qa * (3 * qb + 1) + (3 * qb + 1) ^ 2 =
        3 * (3 * qa ^ 2 - 3 * qa * qb - qa + 3 * qb ^ 2 + 2 * qb) + 1 := by ring
    rw [h]; omega
  · have h : (3 * qa) ^ 2 - 3 * qa * (3 * qb + 2) + (3 * qb + 2) ^ 2 =
        3 * (3 * qa ^ 2 - 3 * qa * qb - 2 * qa + 3 * qb ^ 2 + 4 * qb + 1) + 1 := by ring
    rw [h]; omega
  · have h : (3 * qa + 1) ^ 2 - (3 * qa + 1) * (3 * qb) + (3 * qb) ^ 2 =
        3 * (3 * qa ^ 2 + 2 * qa - 3 * qa * qb - qb + 3 * qb ^ 2) + 1 := by ring
    rw [h]; omega
  · have h : (3 * qa + 1) ^ 2 - (3 * qa + 1) * (3 * qb + 1) + (3 * qb + 1) ^ 2 =
        3 * (3 * qa ^ 2 + qa - 3 * qa * qb + qb + 3 * qb ^ 2) + 1 := by ring
    rw [h]; omega
  · have h : (3 * qa + 1) ^ 2 - (3 * qa + 1) * (3 * qb + 2) + (3 * qb + 2) ^ 2 =
        9 * (qa ^ 2 - qa * qb + qb ^ 2 + qb) + 3 := by ring
    rw [h]; omega
  · have h : (3 * qa + 2) ^ 2 - (3 * qa + 2) * (3 * qb) + (3 * qb) ^ 2 =
        3 * (3 * qa ^ 2 + 4 * qa + 1 - 3 * qa * qb - 2 * qb + 3 * qb ^ 2) + 1 := by ring
    rw [h]; omega
  · have h : (3 * qa + 2) ^ 2 - (3 * qa + 2) * (3 * qb + 1) + (3 * qb + 1) ^ 2 =
        9 * (qa ^ 2 + qa - qa * qb + qb ^ 2) + 3 := by ring
    rw [h]; omega
  · have h : (3 * qa + 2) ^ 2 - (3 * qa + 2) * (3 * qb + 2) + (3 * qb + 2) ^ 2 =
        3 * (3 * qa ^ 2 + 2 * qa - 3 * qa * qb + 2 * qb + 3 * qb ^ 2 + 1) + 1 := by ring
    rw [h]; omega

end B14H_2
