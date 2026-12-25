import Mathlib.Tactic

/-!
# T-8588 (`ECDLP.R376.H1`): Legendre-to-Weierstrass reduction and `j(λ)`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R376`.  For the Legendre cubic `y^2 = x(x-1)(x-λ)`, with
`U = 9x - 3(λ+1)`, `V = 27y`,
`A = -27(λ^2 - λ + 1)`, `B = -27(2λ^3 - 3λ^2 - 3λ + 2)`, proves over any
commutative ring:
- `V^2 = U^3 + A*U + B`;
- `4*A^3 + 27*B^2 = -531441*λ^2*(λ-1)^2`;
- `1728*(4*A^3)*λ^2*(λ-1)^2 = 256*(λ^2-λ+1)^3*(4*A^3 + 27*B^2)`;
and over a field proves the exact invariant formula
`1728*(4A^3)/(4A^3+27B^2) = 256*(λ^2-λ+1)^3/(λ^2(λ-1)^2)`.
-/

namespace ECDLP.R376

/-- Reduced coordinate `U = 9x - 3(λ+1)`. -/
def legendreU {R : Type*} [CommRing R] (lam x : R) : R :=
  9 * x - 3 * (lam + 1)

/-- Reduced coordinate `V = 27y`. -/
def legendreV {R : Type*} [CommRing R] (y : R) : R := 27 * y

/-- Short-Weierstrass coefficient `A = -27(λ^2 - λ + 1)`. -/
def legendreA {R : Type*} [CommRing R] (lam : R) : R :=
  -27 * (lam ^ 2 - lam + 1)

/-- Short-Weierstrass coefficient
`B = -27(2λ^3 - 3λ^2 - 3λ + 2)`. -/
def legendreB {R : Type*} [CommRing R] (lam : R) : R :=
  -27 * (2 * lam ^ 3 - 3 * lam ^ 2 - 3 * lam + 2)

/-- Curve-preservation identity: points on `y^2 = x(x-1)(x-λ)` map under
`(x,y) -> (U,V)` to the short Weierstrass curve `V^2 = U^3 + A U + B`. -/
theorem curve_reduction {R : Type*} [CommRing R] (lam x y : R)
    (hy : y ^ 2 = x * (x - 1) * (x - lam)) :
    (legendreV y) ^ 2 =
      (legendreU lam x) ^ 3 +
        legendreA lam * legendreU lam x + legendreB lam := by
  dsimp only [legendreV, legendreU, legendreA, legendreB]
  linear_combination 729 * hy

/-- Discriminant identity:
`4*A^3 + 27*B^2 = -531441*λ^2*(λ-1)^2`. -/
theorem discriminant_factor {R : Type*} [CommRing R] (lam : R) :
    4 * (legendreA lam) ^ 3 + 27 * (legendreB lam) ^ 2 =
      -531441 * lam ^ 2 * (lam - 1) ^ 2 := by
  dsimp only [legendreA, legendreB]
  ring

/-- Cleared `j`-invariant identity:
`1728*(4A^3)*λ^2*(λ-1)^2 = 256*(λ^2-λ+1)^3*(4A^3+27B^2)`. -/
theorem j_cleared {R : Type*} [CommRing R] (lam : R) :
    1728 * (4 * (legendreA lam) ^ 3) * (lam ^ 2 * (lam - 1) ^ 2) =
      256 * (lam ^ 2 - lam + 1) ^ 3 *
        (4 * (legendreA lam) ^ 3 + 27 * (legendreB lam) ^ 2) := by
  dsimp only [legendreA, legendreB]
  ring

/-- Exact `j(λ)` formula over a field: the short-Weierstrass `j`-invariant
equals `256*(λ^2-λ+1)^3/(λ^2(λ-1)^2)` for `λ != 0, 1` and nonzero
discriminant. -/
theorem j_formula {K : Type*} [Field K] (lam : K)
    (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hden : 4 * (legendreA lam) ^ 3 + 27 * (legendreB lam) ^ 2 ≠ 0) :
    1728 * (4 * (legendreA lam) ^ 3) /
        (4 * (legendreA lam) ^ 3 + 27 * (legendreB lam) ^ 2) =
      256 * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (lam - 1) ^ 2) := by
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam0
  have hl12 : (lam - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hlam1)
  have hprod : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 := mul_ne_zero hl2 hl12
  apply (div_eq_div_iff hden hprod).mpr
  exact j_cleared lam

/-- **T-8588 target theorem `ECDLP.R376.H1`**: packaged Legendre-to-Weierstrass
reduction, discriminant identity, and cleared `j`-invariant identity. -/
theorem H1 {R : Type*} [CommRing R] (lam x y : R)
    (hy : y ^ 2 = x * (x - 1) * (x - lam)) :
    ((legendreV y) ^ 2 =
      (legendreU lam x) ^ 3 +
        legendreA lam * legendreU lam x + legendreB lam) ∧
    (4 * (legendreA lam) ^ 3 + 27 * (legendreB lam) ^ 2 =
      -531441 * lam ^ 2 * (lam - 1) ^ 2) ∧
    (1728 * (4 * (legendreA lam) ^ 3) * (lam ^ 2 * (lam - 1) ^ 2) =
      256 * (lam ^ 2 - lam + 1) ^ 3 *
        (4 * (legendreA lam) ^ 3 + 27 * (legendreB lam) ^ 2)) :=
  ⟨curve_reduction lam x y hy, discriminant_factor lam, j_cleared lam⟩

end ECDLP.R376
