import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B33E_1

def dot2 (u v : ℤ × ℤ) : ℤ := u.1 * v.1 + u.2 * v.2
def norm2 (u : ℤ × ℤ) : ℤ := u.1 ^ 2 + u.2 ^ 2
def det2 (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

/-- 2D Gauss-Lagrange Reduced Lattice Basis Hermite-Minkowski Bound (`3*|u|^4 ≤ 4*det^2`) & Global
    Shortest-Vector Optimality Theorem over `ℤ`. -/
theorem gauss_lagrange_minkowski_2d_and_shortest_vector (u v : ℤ × ℤ)
    (hord : norm2 u ≤ norm2 v)
    (hlo : -norm2 u ≤ 2 * dot2 u v)
    (hhi : 2 * dot2 u v ≤ norm2 u) :
    (norm2 u * norm2 v = (dot2 u v) ^ 2 + (det2 u v) ^ 2) ∧
    (3 * norm2 u * norm2 v ≤ 4 * (det2 u v) ^ 2) ∧
    (3 * (norm2 u) ^ 2 ≤ 4 * (det2 u v) ^ 2) ∧
    (∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
      norm2 u ≤ norm2 (a * u.1 + b * v.1, a * u.2 + b * v.2)) := by
  have hlag : norm2 u * norm2 v = (dot2 u v) ^ 2 + (det2 u v) ^ 2 := by
    rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
    unfold norm2 dot2 det2; dsimp only; ring
  have hnu_nn : 0 ≤ norm2 u := by unfold norm2; nlinarith
  have h4dot : 4 * (dot2 u v) ^ 2 ≤ (norm2 u) ^ 2 := by nlinarith
  have hdot_uv : 4 * (dot2 u v) ^ 2 ≤ norm2 u * norm2 v := by nlinarith
  have hherm : 3 * norm2 u * norm2 v ≤ 4 * (det2 u v) ^ 2 := by linarith
  have hmink : 3 * (norm2 u) ^ 2 ≤ 4 * (det2 u v) ^ 2 := by nlinarith
  refine ⟨hlag, hherm, hmink, ?_⟩
  intro a b hab
  have hexp : norm2 (a * u.1 + b * v.1, a * u.2 + b * v.2) =
      a ^ 2 * norm2 u + 2 * a * b * dot2 u v + b ^ 2 * norm2 v := by
    unfold norm2 dot2; dsimp only; ring
  rw [hexp]
  have hab_bound : -(a ^ 2 + b ^ 2) * norm2 u ≤ 2 * a * b * (2 * dot2 u v) := by
    have h1 : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have h2 : -(a ^ 2 + b ^ 2) ≤ 2 * (a * b) := by nlinarith [sq_nonneg (a + b)]
    by_cases hsign : 0 ≤ a * b
    · have : (-norm2 u) * (2 * a * b) ≤ (2 * dot2 u v) * (2 * a * b) := by nlinarith
      nlinarith
    · have : (2 * dot2 u v) * (2 * a * b) ≥ (norm2 u) * (2 * a * b) := by nlinarith
      nlinarith
  by_cases ha0 : a = 0
  · subst ha0
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr rfl)
    have hcase : b ≤ -1 ∨ 1 ≤ b := by omega
    have hb2 : 1 ≤ b ^ 2 := by rcases hcase with h | h <;> nlinarith
    nlinarith
  · by_cases hb0 : b = 0
    · subst hb0
      have hcase : a ≤ -1 ∨ 1 ≤ a := by omega
      have ha2 : 1 ≤ a ^ 2 := by rcases hcase with h | h <;> nlinarith
      nlinarith
    · have hca : a ≤ -1 ∨ 1 ≤ a := by omega
      have hcb : b ≤ -1 ∨ 1 ≤ b := by omega
      have ha2 : 1 ≤ a ^ 2 := by rcases hca with h | h <;> nlinarith
      have hb2 : 1 ≤ b ^ 2 := by rcases hcb with h | h <;> nlinarith
      have hab2 : 2 ≤ a ^ 2 + b ^ 2 := by linarith
      have h2ge : 2 * (a ^ 2 * norm2 u + 2 * a * b * dot2 u v + b ^ 2 * norm2 v) ≥
          (a ^ 2 + b ^ 2) * norm2 u := by
        have hbv : b ^ 2 * norm2 u ≤ b ^ 2 * norm2 v := by nlinarith
        linarith
      nlinarith

end B33E_1
