import Mathlib.Tactic

/-!
# T-8154 companion: Decaf/Ristretto Jacobi-quartic quotient

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R354`
proving `ECDLP.R354.H3`: for any point `(x, y)` on the twisted Edwards curve
`y^2 - x^2 = 1 + d*x^2*y^2`, setting `u = x*y` and `v = y^2 + x^2` gives the
Jacobi-quartic identity `v^2 = d^2*u^4 + 2*(d+2)*u^2 + 1`, invariance of `(u, v)`
under `(-x, -y)`, and negation `(u, v) -> (-u, -v)` under `(i*y, i*x)` when
`i^2 = -1`.
-/

namespace ECDLP.R354

/-- **T-8154 target theorem `ECDLP.R354.H3`**: Jacobi-quartic identity,
`(-x,-y)` invariance, and `(i*y, i*x)` negation. -/
theorem H3 {R : Type*} [CommRing R] (x y d i : R)
    (hE : y ^ 2 - x ^ 2 = 1 + d * x ^ 2 * y ^ 2)
    (hi : i ^ 2 = -1) :
    let u : R := x * y
    let v : R := y ^ 2 + x ^ 2
    v ^ 2 = d ^ 2 * u ^ 4 + 2 * (d + 2) * u ^ 2 + 1 ∧
    ((-x) * (-y) = u ∧ ((-y) ^ 2 + (-x) ^ 2) = v) ∧
    ((i * y) * (i * x) = -u ∧ (i * x) ^ 2 + (i * y) ^ 2 = -v) := by
  intro u v
  refine ⟨?_, ⟨by ring, by ring⟩, ⟨?_, ?_⟩⟩
  · dsimp only [u, v]
    linear_combination (y ^ 2 - x ^ 2 + 1 + d * x ^ 2 * y ^ 2) * hE
  · dsimp only [u]
    linear_combination (x * y) * hi
  · dsimp only [v]
    linear_combination (x ^ 2 + y ^ 2) * hi

end ECDLP.R354
