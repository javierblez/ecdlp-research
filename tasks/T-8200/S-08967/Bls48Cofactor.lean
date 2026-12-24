import Mathlib.Tactic

/-!
# T-8200 companion: BLS48 G1 cofactor factorization and z ≡ 1 (mod 3) integrality

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R390J0`
proving `ECDLP.R390J0.H2`: with `R_48(z) = z^16 - z^8 + 1` and
`P_{48,3}(z) = (z-1)^2 * R_48(z) + 3*z`,
`P_{48,3}(z) + 3 - 3*(z+1) = (z-1)^2 * R_48(z)`, and `3 | (z-1)` implies both
`3 | P_{48,3}(z)` and `3 | ((z-1)*(2*z^8 - 1))`, giving integral `p(z), y(z)`
and the G1 cofactor `h1(z) = (z-1)^2/3`.
-/

namespace ECDLP.R390J0

/-- BLS48 subgroup order polynomial `R_48(z) = z^16 - z^8 + 1`. -/
def R48 (z : ℤ) : ℤ := z ^ 16 - z ^ 8 + 1

/-- Cleared BLS48 prime polynomial `P_{48,3}(z) = 3 p(z) = (z-1)^2 R_48(z) + 3 z`. -/
def P483 (z : ℤ) : ℤ := (z - 1) ^ 2 * R48 z + 3 * z

/-- **T-8200 target theorem `ECDLP.R390J0.H2`**: G1 cofactor factorization and
`z ≡ 1 (mod 3)` integrality. -/
theorem H2 (z : ℤ) :
    P483 z + 3 - 3 * (z + 1) = (z - 1) ^ 2 * R48 z ∧
    (3 ∣ (z - 1) → 3 ∣ P483 z ∧ 3 ∣ ((z - 1) * (2 * z ^ 8 - 1))) := by
  constructor
  · dsimp only [P483]
    ring
  · intro h
    rcases h with ⟨k, hk⟩
    have hz : z = 3 * k + 1 := by linarith
    have hP : P483 z = 3 * (3 * k ^ 2 * R48 z + z) := by
      dsimp only [P483]
      rw [show z - 1 = 3 * k by linarith]
      ring
    refine ⟨⟨3 * k ^ 2 * R48 z + z, hP⟩, ?_⟩
    refine ⟨k * (2 * z ^ 8 - 1), ?_⟩
    rw [show z - 1 = 3 * k by linarith]
    ring

end ECDLP.R390J0
