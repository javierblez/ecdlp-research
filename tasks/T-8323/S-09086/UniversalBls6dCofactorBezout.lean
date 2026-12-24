import Mathlib.Tactic

/-!
# T-8323 companion: universal BLS-6d G_1 cofactor, z = 1 mod 3 integrality, and Bezout coprimality

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R400J0`
proving `ECDLP.R400J0.H2`: for all `d : ℕ` and `z : ℤ`,
`P_{3,d}(z) + 3 - 3(z + 1) = (z - 1)^2 R_d(z)`,
`3 | (z - 1) -> 3 | P_{3,d}(z) ∧ 3 | Y_{3,d}(z)`, and
`R_d(z) - z^d(z^d - 1) = 1` (certifying `gcd(r, z) = gcd(r, z - 1) = 1`).
-/

namespace ECDLP.R400J0

/-- BLS-6d subgroup-order cyclotomic polynomial `R_d(z) = z^(2d) - z^d + 1`. -/
def blsR (d : ℕ) (z : ℤ) : ℤ := z ^ (2 * d) - z ^ d + 1

/-- Cleared BLS-6d base-field prime polynomial `P_{3,d}(z) = 3 p(z)`. -/
def blsP3 (d : ℕ) (z : ℤ) : ℤ := (z - 1) ^ 2 * blsR d z + 3 * z

/-- Cleared BLS-6d Cornacchia `y`-polynomial `Y_{3,d}(z) = 3 y(z)`. -/
def blsY3 (d : ℕ) (z : ℤ) : ℤ := (z - 1) * (2 * z ^ d - 1)

/-- **T-8323 target theorem `ECDLP.R400J0.H2`**: universal BLS-6d cofactor
factorization, `z = 1 mod 3` integrality, and Bezout coprimality. -/
theorem H2 (d : ℕ) (z : ℤ) :
    blsP3 d z + 3 - 3 * (z + 1) = (z - 1) ^ 2 * blsR d z ∧
    (3 ∣ (z - 1) → 3 ∣ blsP3 d z ∧ 3 ∣ blsY3 d z) ∧
    blsR d z - z ^ d * (z ^ d - 1) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [blsP3]
    ring
  · rintro ⟨k, hk⟩
    constructor
    · refine ⟨3 * k ^ 2 * blsR d z + z, ?_⟩
      dsimp only [blsP3]
      rw [hk]
      ring
    · refine ⟨k * (2 * z ^ d - 1), ?_⟩
      dsimp only [blsY3]
      rw [hk]
      ring
  · dsimp only [blsR]
    have hsq : z ^ (2 * d) = (z ^ d) ^ 2 := by
      rw [show 2 * d = d + d by omega, pow_add, sq]
    rw [hsq]
    ring

end ECDLP.R400J0
