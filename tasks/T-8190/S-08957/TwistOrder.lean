import Mathlib.Tactic

/-!
# T-8190 companion: quadratic twist order complementarity and Hasse product bound

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R357`
proving `ECDLP.R357.H3`: for `N = p + 1 - t` and `N' = p + 1 + t`,
`N + N' = 2*(p + 1)`, `N*N' = (p + 1)^2 - t^2`, and under the Hasse bound
`t^2 <= 4*p`, `(p - 1)^2 <= N*N'`.
-/

namespace ECDLP.R357

/-- **T-8190 target theorem `ECDLP.R357.H3`**: twist order complementarity,
exact product formula, and the Hasse product lower bound. -/
theorem H3 (p t : ℤ) (hHasse : t ^ 2 ≤ 4 * p) :
    let N : ℤ := p + 1 - t
    let N' : ℤ := p + 1 + t
    N + N' = 2 * (p + 1) ∧
    N * N' = (p + 1) ^ 2 - t ^ 2 ∧
    (p - 1) ^ 2 ≤ N * N' := by
  intro N N'
  refine ⟨by dsimp only [N, N']; ring, by dsimp only [N, N']; ring, ?_⟩
  dsimp only [N, N']
  have hsquare : (p - 1) ^ 2 = (p + 1) ^ 2 - 4 * p := by ring
  rw [hsquare]
  linarith

end ECDLP.R357
