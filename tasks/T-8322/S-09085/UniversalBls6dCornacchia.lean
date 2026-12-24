import Mathlib.Tactic

/-!
# T-8322 companion: universal BLS-6d Cornacchia j = 0 CM norm identity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R400J0`
proving `ECDLP.R400J0.H1`: for all `d : ℕ` and `z : ℤ`, with
`R_d(z) = z^(2d) - z^d + 1` and `P_{3,d}(z) = (z - 1)^2 R_d(z) + 3z`,
`4 P_{3,d}(z) - 3(z + 1)^2 = ((z - 1)(2 z^d - 1))^2`, certifying
`4 p(z) - t(z)^2 = 3 y(z)^2` across the entire infinite BLS-6d tower.
-/

namespace ECDLP.R400J0

/-- BLS-6d subgroup-order cyclotomic polynomial `R_d(z) = z^(2d) - z^d + 1`. -/
def blsR (d : ℕ) (z : ℤ) : ℤ := z ^ (2 * d) - z ^ d + 1

/-- Cleared BLS-6d base-field prime polynomial `P_{3,d}(z) = 3 p(z)`. -/
def blsP3 (d : ℕ) (z : ℤ) : ℤ := (z - 1) ^ 2 * blsR d z + 3 * z

/-- Cleared BLS-6d Cornacchia `y`-polynomial `Y_{3,d}(z) = 3 y(z)`. -/
def blsY3 (d : ℕ) (z : ℤ) : ℤ := (z - 1) * (2 * z ^ d - 1)

/-- **T-8322 target theorem `ECDLP.R400J0.H1`**: universal BLS-6d Cornacchia
CM discriminant identity for every `d : ℕ` and `z : ℤ`. -/
theorem H1 (d : ℕ) (z : ℤ) :
    4 * blsP3 d z - 3 * (z + 1) ^ 2 = (blsY3 d z) ^ 2 := by
  dsimp only [blsP3, blsR, blsY3]
  have hsq : z ^ (2 * d) = (z ^ d) ^ 2 := by
    rw [show 2 * d = d + d by omega, pow_add, sq]
  rw [hsq]
  ring

/-- Integral Cornacchia form: when `z = 1 mod 3`, dividing by 3 gives the
exact `4 p - t^2 = 3 y^2` identity for `p = P_{3,d}(z)/3`, `t = z + 1`,
`y = Y_{3,d}(z)/3`. -/
theorem integral_cornacchia (d : ℕ) (z k : ℤ) (hz : z = 1 + 3 * k) :
    let p : ℤ := 3 * k ^ 2 * blsR d z + z
    let t : ℤ := z + 1
    let y : ℤ := k * (2 * z ^ d - 1)
    3 * p = blsP3 d z ∧
    3 * y = blsY3 d z ∧
    4 * p - t ^ 2 = 3 * y ^ 2 := by
  intro p t y
  have hz1 : z - 1 = 3 * k := by linarith
  have hp : 3 * p = blsP3 d z := by
    dsimp only [p, blsP3]
    rw [hz1]
    ring
  have hy : 3 * y = blsY3 d z := by
    dsimp only [y, blsY3]
    calc
      3 * (k * (2 * z ^ d - 1)) = (3 * k) * (2 * z ^ d - 1) := by ring
      _ = (z - 1) * (2 * z ^ d - 1) := by rw [← hz1]
  refine ⟨hp, hy, ?_⟩
  have h1 := H1 d z
  have hp2 : 4 * blsP3 d z = 12 * p := by linarith
  have hy2 : (blsY3 d z) ^ 2 = 9 * y ^ 2 := by
    have : blsY3 d z = 3 * y := hy.symm
    rw [this]
    ring
  linarith

end ECDLP.R400J0
