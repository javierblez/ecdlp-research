import Mathlib.Tactic

/-!
# T-8279 companion: explicit Bezout coprimality gcd(r(z), h1(z)) = 1 for BLS12 G1

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R396J0`
proving `ECDLP.R396J0.H2`: for BLS12 `r(z) = z^4 - z^2 + 1`,
`r(z) - (z^3 + z^2)*(z - 1) = 1` and
`r(z)*(r(z) - 2*(z^3 + z^2)*(z - 1)) + (z^3 + z^2)^2*(z - 1)^2 = 1`,
certifying coprimality of `r(z)` with `(z - 1)^2` and with the integral G1
cofactor `h1 = (z - 1)^2 / 3` for all `z` with `z = 1 mod 3`.
-/

namespace ECDLP.R396J0

/-- BLS12 prime subgroup order polynomial `r(z) = z^4 - z^2 + 1`. -/
def bls12R (z : ℤ) : ℤ := z ^ 4 - z ^ 2 + 1

/-- **T-8279 target theorem `ECDLP.R396J0.H2`**: explicit Bezout identities for
`r(z)` and `(z - 1)`. -/
theorem H2 (z : ℤ) :
    (z ^ 4 - z ^ 2 + 1) - (z ^ 3 + z ^ 2) * (z - 1) = 1 ∧
    (z ^ 4 - z ^ 2 + 1) *
        ((z ^ 4 - z ^ 2 + 1) - 2 * (z ^ 3 + z ^ 2) * (z - 1)) +
      (z ^ 3 + z ^ 2) ^ 2 * (z - 1) ^ 2 = 1 := by
  constructor <;> ring

/-- Coprimality of `r(z)` and `z - 1`. -/
theorem isCoprime_r_zminus1 (z : ℤ) : IsCoprime (bls12R z) (z - 1) := by
  refine ⟨1, -(z ^ 3 + z ^ 2), ?_⟩
  dsimp only [bls12R]
  have h := (H2 z).1
  linear_combination h

/-- Coprimality of `r(z)` and `(z - 1)^2`, via the squared Bezout identity. -/
theorem isCoprime_r_zminus1_sq (z : ℤ) : IsCoprime (bls12R z) ((z - 1) ^ 2) := by
  have h1 := (H2 z).2
  refine ⟨bls12R z - 2 * (z ^ 3 + z ^ 2) * (z - 1),
    (z ^ 3 + z ^ 2) ^ 2, ?_⟩
  dsimp only [bls12R]
  linear_combination h1

/-- Explicit Bezout coprimality of `r(z)` with the integral BLS12 G1 cofactor
`h1 = (z - 1)^2 / 3 = 3*k^2` when `z = 3*k + 1`. -/
theorem isCoprime_r_h1 (k : ℤ) :
    let z : ℤ := 3 * k + 1
    let r : ℤ := bls12R z
    let h1 : ℤ := 3 * k ^ 2
    r * (1 - 3 * (z ^ 3 + z ^ 2) * k) + (3 * (z ^ 3 + z ^ 2) ^ 2) * h1 = 1 ∧
    IsCoprime r h1 := by
  intro z r h1
  have hbez : r * (1 - 3 * (z ^ 3 + z ^ 2) * k) +
      (3 * (z ^ 3 + z ^ 2) ^ 2) * h1 = 1 := by
    dsimp only [z, r, h1, bls12R]
    ring
  have hbez' : (1 - 3 * (z ^ 3 + z ^ 2) * k) * r +
      (3 * (z ^ 3 + z ^ 2) ^ 2) * h1 = 1 := by
    rw [mul_comm (1 - 3 * (z ^ 3 + z ^ 2) * k) r]
    exact hbez
  exact ⟨hbez, ⟨1 - 3 * (z ^ 3 + z ^ 2) * k, 3 * (z ^ 3 + z ^ 2) ^ 2, hbez'⟩⟩

end ECDLP.R396J0
