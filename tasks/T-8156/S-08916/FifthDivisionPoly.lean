import Mathlib.Tactic

/-!
# T-8156 companion: 5th division polynomial ψ_5(x) = Q_5(b, x^3) on j = 0 curves

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R387J0`
proving `ECDLP.R387J0.H1`: for any point `(x, y)` on `E_b : y^2 = x^3 + b`,
with `ψ_2 = 2*y`, `ψ_3 = 3*x^4 + 12*b*x`, and
`ψ_4 = 4*y*(x^6 + 20*b*x^3 - 8*b^2)`,

`ψ_4 * ψ_2^3 - ψ_3^3 = 5*x^12 + 380*b*x^9 - 240*b^2*x^6 - 1600*b^3*x^3 - 256*b^4`.
-/

namespace ECDLP.R387J0

/-- **T-8156 target theorem `ECDLP.R387J0.H1`**: the j = 0 fifth division
polynomial identity `ψ_4 * ψ_2^3 - ψ_3^3 = Q_5(b, x^3)`. -/
theorem H1 {R : Type*} [CommRing R] (x y b : R) (hE : y ^ 2 = x ^ 3 + b) :
    let psi2 : R := 2 * y
    let psi3 : R := 3 * x ^ 4 + 12 * b * x
    let psi4 : R := 4 * y * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2)
    psi4 * psi2 ^ 3 - psi3 ^ 3 =
      5 * x ^ 12 + 380 * b * x ^ 9 - 240 * b ^ 2 * x ^ 6 -
        1600 * b ^ 3 * x ^ 3 - 256 * b ^ 4 := by
  intro psi2 psi3 psi4
  have hy4 : y ^ 4 = (x ^ 3 + b) ^ 2 := by
    calc
      y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (x ^ 3 + b) ^ 2 := by rw [hE]
  calc
    psi4 * psi2 ^ 3 - psi3 ^ 3 =
        32 * y ^ 4 * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) -
          (3 * x ^ 4 + 12 * b * x) ^ 3 := by
      dsimp only [psi2, psi3, psi4]
      ring
    _ = 32 * (x ^ 3 + b) ^ 2 * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) -
          (3 * x ^ 4 + 12 * b * x) ^ 3 := by
      rw [hy4]
    _ = 5 * x ^ 12 + 380 * b * x ^ 9 - 240 * b ^ 2 * x ^ 6 -
          1600 * b ^ 3 * x ^ 3 - 256 * b ^ 4 := by
      ring

end ECDLP.R387J0
