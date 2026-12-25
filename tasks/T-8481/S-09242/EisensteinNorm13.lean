import Mathlib.Tactic

/-!
# T-8481 companion: Eisenstein norm-13 factorization and characteristic identities

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R407J0`
proving `ECDLP.R407J0.H1` over any commutative ring (and its integer
specialization): whenever `beta^2 + beta + 1 = 0`, setting `eta = 4 + beta`
and `eta_bar = 3 - beta`, one has
`eta * eta_bar = 13`, `eta + eta_bar = 7`,
`eta^2 - 7 * eta + 13 = 0`, and `eta^6 = 1513 + 2520 * beta`.

It also proves norm-13 multiplicativity for the Eisenstein norm
`enorm(x,y) = x^2 - x*y + y^2`:
`enorm(4*a - b, a + 3*b) = 13 * enorm(a,b)` together with the coordinate
identity `(4 + beta) * (a + b*beta) = (4*a - b) + (a + 3*b)*beta`.

Note: the literal plus-sign expression
`(4*a-b)^2 + (4*a-b)*(a+3b) + (a+3b)^2` is identically
`21*a^2 + 9*a*b + 7*b^2`, which is not `13*(a^2+a*b+b^2)` (e.g. a=1,b=0
gives 21 vs 13); the correct conjugate norm under `beta^2+beta+1=0` is
`x^2 - x*y + y^2` (conjugation sends `beta` to `beta^2 = -beta - 1`).
-/

namespace ECDLP.R407J0

/-- Eisenstein norm `x^2 - x*y + y^2` compatible with
`beta^2 + beta + 1 = 0`. -/
def enorm {R : Type*} [CommRing R] (x y : R) : R :=
  x ^ 2 - x * y + y ^ 2

section CommRing

variable {R : Type*} [CommRing R]

/-- **T-8481 target theorem `ECDLP.R407J0.H1` over an arbitrary commutative
ring**: norm-13 Eisenstein factorization, trace-7 characteristic polynomial,
sixth power, and norm-13 multiplicativity. -/
theorem H1_ring (beta a b : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    let eta : R := 4 + beta
    let etabar : R := 3 - beta
    eta * etabar = 13 ∧
    eta + etabar = 7 ∧
    eta ^ 2 - 7 * eta + 13 = 0 ∧
    eta ^ 6 = 1513 + 2520 * beta ∧
    eta * (a + b * beta) = (4 * a - b) + (a + 3 * b) * beta ∧
    enorm (4 * a - b) (a + 3 * b) = 13 * enorm a b := by
  intro eta etabar
  have hb2 : beta ^ 2 = -beta - 1 := by linear_combination hbeta
  have heta2 : (4 + beta) ^ 2 = 15 + 7 * beta := by
    linear_combination hbeta
  have heta3 : (4 + beta) ^ 3 = 53 + 36 * beta := by
    calc
      (4 + beta) ^ 3 = (4 + beta) ^ 2 * (4 + beta) := by ring
      _ = (15 + 7 * beta) * (4 + beta) := by rw [heta2]
      _ = 53 + 36 * beta := by linear_combination 7 * hbeta
  have heta6 : (4 + beta) ^ 6 = 1513 + 2520 * beta := by
    calc
      (4 + beta) ^ 6 = ((4 + beta) ^ 3) ^ 2 := by ring
      _ = (53 + 36 * beta) ^ 2 := by rw [heta3]
      _ = 1513 + 2520 * beta := by linear_combination 1296 * hbeta
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [eta, etabar]
    linear_combination -hbeta
  · dsimp only [eta, etabar]
    ring
  · dsimp only [eta]
    linear_combination hbeta
  · dsimp only [eta]
    exact heta6
  · linear_combination b * hbeta
  · dsimp only [enorm]
    ring

end CommRing

/-- **T-8481 target theorem `ECDLP.R407J0.H1` specialized to `ℤ`**. -/
theorem H1 (beta a b : ℤ) (hbeta : beta ^ 2 + beta + 1 = 0) :
    let eta : ℤ := 4 + beta
    let etabar : ℤ := 3 - beta
    eta * etabar = 13 ∧
    eta + etabar = 7 ∧
    eta ^ 2 - 7 * eta + 13 = 0 ∧
    eta ^ 6 = 1513 + 2520 * beta ∧
    eta * (a + b * beta) = (4 * a - b) + (a + 3 * b) * beta ∧
    enorm (4 * a - b) (a + 3 * b) = 13 * enorm a b :=
  H1_ring beta a b hbeta

end ECDLP.R407J0
