import Mathlib.Tactic

/-!
# T-8089 companion: Karabina cubic-tower norm reduction modulo `v^3 - xi`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the exact reduction of
the unitary norm polynomial `g_0(v)^2 - v g_1(v)^2` modulo `v^3 - xi`.

For `g_0(v) = a0 + a1 v + a2 v^2` and `g_1(v) = b0 + b1 v + b2 v^2`, the
reduced norm coefficients are

- `c0 = a0^2 + 2 xi a1 a2 - xi (2 b0 b2 + b1^2)`,
- `c1 = 2 a0 a1 + xi a2^2 - (b0^2 + 2 xi b1 b2)`,
- `c2 = 2 a0 a2 + a1^2 - (2 b0 b1 + xi b2^2)`,

with exact quotient

`Q = 2 a1 a2 - 2 b0 b2 - b1^2 + (a2^2 - 2 b1 b2) v - b2^2 v^2`.

`H3` proves the exact polynomial identity

`g0^2 - v*g1^2 = Q * (v^3 - xi) + c0 + c1 v + c2 v^2`
over any commutative ring.
-/

namespace ECDLP.R382J0

/-- **T-8089 target theorem `ECDLP.R382J0.H3`**: exact reduction of the
unitary norm polynomial `g0(v)^2 - v g1(v)^2` modulo `v^3 - xi` to
`c0 + c1 v + c2 v^2` with the explicit quotient `Q`. -/
theorem H3 {R : Type*} [CommRing R]
    (a0 a1 a2 b0 b1 b2 v xi : R) :
    let g0 : R := a0 + a1 * v + a2 * v ^ 2
    let g1 : R := b0 + b1 * v + b2 * v ^ 2
    let c0 : R := a0 ^ 2 + 2 * xi * a1 * a2 - xi * (2 * b0 * b2 + b1 ^ 2)
    let c1 : R := 2 * a0 * a1 + xi * a2 ^ 2 - (b0 ^ 2 + 2 * xi * b1 * b2)
    let c2 : R := 2 * a0 * a2 + a1 ^ 2 - (2 * b0 * b1 + xi * b2 ^ 2)
    let Q : R := 2 * a1 * a2 - 2 * b0 * b2 - b1 ^ 2 +
      (a2 ^ 2 - 2 * b1 * b2) * v - b2 ^ 2 * v ^ 2
    g0 ^ 2 - v * g1 ^ 2 = Q * (v ^ 3 - xi) + (c0 + c1 * v + c2 * v ^ 2) := by
  dsimp only
  ring

/-- Corollary in unitary form: if the reduced coefficients are
`(c0, c1, c2) = (1, 0, 0)`, then `g0^2 - v g1^2 = 1 + Q (v^3 - xi)`. -/
theorem H3_unitary_reduction {R : Type*} [CommRing R]
    (a0 a1 a2 b0 b1 b2 v xi : R)
    (hc0 : a0 ^ 2 + 2 * xi * a1 * a2 - xi * (2 * b0 * b2 + b1 ^ 2) = 1)
    (hc1 : 2 * a0 * a1 + xi * a2 ^ 2 - (b0 ^ 2 + 2 * xi * b1 * b2) = 0)
    (hc2 : 2 * a0 * a2 + a1 ^ 2 - (2 * b0 * b1 + xi * b2 ^ 2) = 0) :
    let g0 : R := a0 + a1 * v + a2 * v ^ 2
    let g1 : R := b0 + b1 * v + b2 * v ^ 2
    let Q : R := 2 * a1 * a2 - 2 * b0 * b2 - b1 ^ 2 +
      (a2 ^ 2 - 2 * b1 * b2) * v - b2 ^ 2 * v ^ 2
    g0 ^ 2 - v * g1 ^ 2 = Q * (v ^ 3 - xi) + 1 := by
  have h := H3 a0 a1 a2 b0 b1 b2 v xi
  dsimp only at h ⊢
  rw [h, hc0, hc1, hc2]
  ring

end ECDLP.R382J0
