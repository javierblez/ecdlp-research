import Mathlib.Tactic

/-!
# T-8153 companion: RFC 9496 Ristretto255 coset-equality criterion

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R354`
proving `ECDLP.R354.H2`: the Ristretto255 equality criterion
`(x1*y2 - y1*x2) * (y1*y2 - x1*x2)` vanishes identically for all four coset
representatives `(x1,y1)`, `(-x1,-y1)`, `(i*y1, i*x1)`, `(-i*y1, -i*x1)`.
-/

namespace ECDLP.R354

/-- **T-8153 target theorem `ECDLP.R354.H2`**: the RFC 9496 Ristretto255 coset
equality criterion vanishes identically for all four 4-torsion coset
representatives. -/
theorem H2 {R : Type*} [CommRing R] (x y i : R) :
    (x * y - y * x) * (y * y - x * x) = 0 ∧
    (x * (-y) - y * (-x)) * (y * (-y) - x * (-x)) = 0 ∧
    (x * (i * x) - y * (i * y)) * (y * (i * x) - x * (i * y)) = 0 ∧
    (x * (-(i * y)) - y * (-(i * x))) *
      (y * (-(i * y)) - x * (-(i * x))) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end ECDLP.R354
