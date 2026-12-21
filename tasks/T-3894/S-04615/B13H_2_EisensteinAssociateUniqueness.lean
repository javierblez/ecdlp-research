import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B13H_2

def eNorm (a : ℤ × ℤ) : ℤ := a.1 ^ 2 - a.1 * a.2 + a.2 ^ 2
def eMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1 - a.2 * b.2)
def eConj (a : ℤ × ℤ) : ℤ × ℤ := (a.1 - a.2, -a.2)

/-- Exact classification of norm-1 Eisenstein units `G_6`: `N(u) = 1` iff
    `u ∈ {(1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1)}`. -/
theorem eisenstein_norm_one_units (u : ℤ × ℤ) (hu : eNorm u = 1) :
    u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) ∨ u = (1, 1) ∨ u = (-1, -1) := by
  rcases u with ⟨x, y⟩
  unfold eNorm at hu
  have h4 : (2 * x - y) ^ 2 + 3 * y ^ 2 = 4 := by linarith
  have hy_bd : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (2 * x - y)]
  have hx_bd : -1 ≤ x ∧ x ≤ 1 := by
    have h4x : (2 * y - x) ^ 2 + 3 * x ^ 2 = 4 := by linarith
    constructor <;> nlinarith [sq_nonneg (2 * y - x)]
  have hy3 : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  have hx3 : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases hx3 with rfl | rfl | rfl <;> rcases hy3 with rfl | rfl | rfl <;> simp_all

/-- Equal-norm divisibility uniqueness in `Z[ω]`: if `N(α) = N(β) > 0` and `β = u * α`,
    then `u` MUST be one of the 6 units `G_6` (`N(u) = 1`), certifying uniqueness of the
    Frobenius splitting `p = π * conj(π)` up to the 6 sextic twists. -/
theorem eisenstein_equal_norm_associate (u a b : ℤ × ℤ)
    (hpos : 0 < eNorm a) (heq : eNorm a = eNorm b) (hdiv : b = eMul u a) :
    eNorm u = 1 ∧
    (u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) ∨ u = (1, 1) ∨ u = (-1, -1)) := by
  have hmul : eNorm (eMul u a) = eNorm u * eNorm a := by
    rcases u with ⟨u0, u1⟩; rcases a with ⟨a0, a1⟩
    unfold eNorm eMul; ring
  have hu1 : eNorm u = 1 := by
    rw [hdiv, hmul] at heq
    nlinarith
  exact ⟨hu1, eisenstein_norm_one_units u hu1⟩

/-- Exact Frobenius trace-norm and conjugate-product identities in `Z[ω]`:
    `π * conj(π) = (N(π), 0)` and `N(π - 1) = N(π) + 1 - (2*c - d)`. -/
theorem eisenstein_frobenius_norm_trace (c d : ℤ) :
    eMul (c, d) (eConj (c, d)) = (eNorm (c, d), 0) ∧
    eNorm (c - 1, d) = eNorm (c, d) + 1 - (2 * c - d) := by
  unfold eMul eConj eNorm
  exact ⟨Prod.ext (by ring) (by ring), by ring⟩

end B13H_2
