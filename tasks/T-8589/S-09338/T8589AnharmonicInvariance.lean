import Mathlib.Tactic

/-!
# T-8589 (`ECDLP.R376.H2`): `S_3` anharmonic cross-ratio `j`-invariance

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R376`.  Defines the `j`-invariant numerator and denominator
`P(λ) = (λ^2 - λ + 1)^3`, `Q(λ) = λ^2(λ - 1)^2` and proves over any
commutative ring:
- `P(1 - λ) = P(λ)` and `Q(1 - λ) = Q(λ)`;
- if `λ * μ = 1`, then `P(μ) * Q(λ) = P(λ) * Q(μ)`;
- if `λ * μ = λ - 1`, then `P(μ) * Q(λ) = P(λ) * Q(μ)`.
-/

namespace ECDLP.R376

/-- Legendre `j`-numerator polynomial `P(λ) = (λ^2 - λ + 1)^3`. -/
def anharmP {R : Type*} [CommRing R] (z : R) : R :=
  (z ^ 2 - z + 1) ^ 3

/-- Legendre `j`-denominator polynomial `Q(λ) = λ^2(λ - 1)^2`. -/
def anharmQ {R : Type*} [CommRing R] (z : R) : R :=
  z ^ 2 * (z - 1) ^ 2

/-- Invariance of `P` under `λ -> 1 - λ`. -/
theorem anharmP_one_sub {R : Type*} [CommRing R] (z : R) :
    anharmP (1 - z) = anharmP z := by
  dsimp only [anharmP]
  ring

/-- Invariance of `Q` under `λ -> 1 - λ`. -/
theorem anharmQ_one_sub {R : Type*} [CommRing R] (z : R) :
    anharmQ (1 - z) = anharmQ z := by
  dsimp only [anharmQ]
  ring

/-- Cross-ratio invariance under `μ = 1 / λ` (cleared form `λ * μ = 1`). -/
theorem anharm_cross_inv {R : Type*} [CommRing R] (lam mu : R)
    (h : lam * mu = 1) :
    anharmP mu * anharmQ lam = anharmP lam * anharmQ mu := by
  dsimp only [anharmP, anharmQ]
  linear_combination
    (-(lam ^ 4) + 2 * lam ^ 3 - lam ^ 2 +
      mu ^ 5 * (lam ^ 3 - 2 * lam ^ 2 + lam) +
      mu ^ 4 * (-3 * lam ^ 3 + 7 * lam ^ 2 - 5 * lam + 1) +
      mu ^ 3 * (-(lam ^ 5) + 3 * lam ^ 4 - 8 * lam ^ 2 + 7 * lam - 2) +
      mu ^ 2 * (2 * lam ^ 5 - 7 * lam ^ 4 + 8 * lam ^ 3 - 3 * lam + 1) +
      mu * (-(lam ^ 5) + 5 * lam ^ 4 - 7 * lam ^ 3 + 3 * lam ^ 2)) * h

/-- Cross-ratio invariance under `μ = (λ - 1) / λ` (cleared form
`λ * μ = λ - 1`). -/
theorem anharm_cross_shift {R : Type*} [CommRing R] (lam mu : R)
    (h : lam * mu = lam - 1) :
    anharmP mu * anharmQ lam = anharmP lam * anharmQ mu := by
  dsimp only [anharmP, anharmQ]
  linear_combination
    (-(lam ^ 3) + lam ^ 2 +
      mu ^ 5 * (lam ^ 3 - 2 * lam ^ 2 + lam) +
      mu ^ 4 * (-2 * lam ^ 3 + 3 * lam ^ 2 - 1) +
      mu ^ 3 * (-(lam ^ 5) + 3 * lam ^ 4 - 2 * lam ^ 3 - 3 * lam + 2) +
      mu ^ 2 * (lam ^ 5 - 2 * lam ^ 4 + 2 * lam ^ 2 + 2 * lam - 1) +
      mu * (2 * lam ^ 3 - 3 * lam ^ 2)) * h

/-- **T-8589 target theorem `ECDLP.R376.H2`**: packaged `S_3` invariance
identities over any commutative ring. -/
theorem H2 {R : Type*} [CommRing R] :
    (∀ z : R, anharmP (1 - z) = anharmP z ∧
      anharmQ (1 - z) = anharmQ z) ∧
    (∀ lam mu : R, lam * mu = 1 →
      anharmP mu * anharmQ lam = anharmP lam * anharmQ mu) ∧
    (∀ lam mu : R, lam * mu = lam - 1 →
      anharmP mu * anharmQ lam = anharmP lam * anharmQ mu) :=
  ⟨fun z => ⟨anharmP_one_sub z, anharmQ_one_sub z⟩,
    fun _ _ h => anharm_cross_inv _ _ h,
    fun _ _ h => anharm_cross_shift _ _ h⟩

end ECDLP.R376
