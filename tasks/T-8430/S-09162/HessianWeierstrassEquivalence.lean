import Mathlib.Tactic

/-!
# T-8430 companion: Hessian-to-Weierstrass birational equivalence

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R371`
proving `ECDLP.R371.H3`: for any integers `d, x, y` on the affine Hessian
curve `x^3 + y^3 + 1 = 3 d x y`, the short Weierstrass parameters
`A = -27 d (d^3 + 8)` and `B = 54 (d^6 - 20 d^3 - 8)` satisfy
`4 A^3 + 27 B^2 = -5038848 (d^3 - 1)^3`, and the cleared-denominator map
`s = d + x + y`, `U = 12(d^3 - 1) - 9 d^2 s`, `V = 36(d^3 - 1)(y - x)`
satisfies `V^2 s = U^3 + A U s^2 + B s^3`.
-/

namespace ECDLP.R371

/-- **T-8430 target theorem `ECDLP.R371.H3`**: Weierstrass discriminant
identity and cleared-denominator Hessian-to-Weierstrass curve equation. -/
theorem H3 (d x y : ℤ)
    (h : x ^ 3 + y ^ 3 + 1 = 3 * d * x * y) :
    let A : ℤ := -27 * d * (d ^ 3 + 8)
    let B : ℤ := 54 * (d ^ 6 - 20 * d ^ 3 - 8)
    let s : ℤ := d + x + y
    let U : ℤ := 12 * (d ^ 3 - 1) - 9 * d ^ 2 * s
    let V : ℤ := 36 * (d ^ 3 - 1) * (y - x)
    4 * A ^ 3 + 27 * B ^ 2 = -5038848 * (d ^ 3 - 1) ^ 3 ∧
    V ^ 2 * s = U ^ 3 + A * U * s ^ 2 + B * s ^ 3 := by
  intro A B s U V
  constructor
  · dsimp only [A, B]
    ring
  · dsimp only [A, B, s, U, V]
    linear_combination 1728 * (d ^ 3 - 1) ^ 2 * h

end ECDLP.R371
