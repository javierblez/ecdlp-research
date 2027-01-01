import Mathlib

/-!
# R1023 Step 1: `a = 0` division-polynomial `φ`-scaling homogeneity
(`ECDLP.R1023.H1`)

## Scope

Let `p > 3` be a prime, let `b ∈ F_p^*`, and let
`E_b / F_p : y^2 = x^3 + b` be the `j = 0` CM curve (so `a = 0`).
Let `β ∈ F_p` satisfy `β^2 + β + 1 = 0`, hence `β^3 = 1`, and let
`φ(x, y) = (β x, y)` be the order-3 endomorphism.  The full order-6
automorphism group is `G_6 = ⟨-1, φ⟩`.

The first four division polynomials of `E_b` are

* `ψ₁(x, y) = 1`,
* `ψ₂(x, y) = 2y`,
* `ψ₃(x, b) = 3x⁴ + 12bx`,
* `ψ₄(x, y, b) = 4y(x⁶ + 20bx³ - 8b²)`.

This file proves the exact `φ`-scaling homogeneity

* `ψ₁(βx, y) = ψ₁(x, y)`,
* `ψ₂(βx, y) = ψ₂(x, y)`,
* `ψ₃(βx, b) = β · ψ₃(x, b)`,
* `ψ₄(βx, y, b) = ψ₄(x, y, b)`,

together with the exact `G_6`-invariance identities

* `ψ₃(βx, b)³ = ψ₃(x, b)³`,
* `ψ₄(βx, -y, b)² = ψ₄(x, y, b)²`.

The proof is purely ring-theoretic: it holds over an arbitrary commutative
ring and therefore specializes to `F_p` (and to `ZMod r` for the scalar
grading).  It does not use the primality of `p`, the pseudo-Mersenne form of
`p`, the prime order `r`, the cofactor condition, or any ECDLP-specific
arithmetic.  These are algebraic homogeneity identities; they are proved
results, not heuristics.  The file has no `sorry`, no custom axioms, and no
non-standard imports.

## Why this is only a coordinate collapse

The `β`-grading is periodic of period `3`: under `x ↦ βx`, monomials of
degree `d` in `x` acquire the factor `β^d`, and `ψ₃` has degree `4 ≡ 1 (mod 3)`
while `ψ₄` has degree `6 ≡ 0 (mod 3)`.  The fourth power identities
`ψ₃³` and `ψ₄²` are therefore invariant.  This makes the `G_6`-quotient
coordinate `u = x³` a natural invariant for the displayed division
polynomials.  It is a symmetry/coordinate collapse, not an algebraic
shortcut for the discrete logarithm: it does not produce a relation that
recovers `n ∈ Z/rZ` in less than the generic `Ω(√r)` work.
-/

namespace ECDLP
namespace R1023

variable {R : Type*} [CommRing R]

/-- The first division polynomial `ψ₁ = 1`. -/
def psi1 (x y : R) : R := 1

/-- The second division polynomial `ψ₂ = 2y`. -/
def psi2 (x y : R) : R := 2 * y

/-- The third division polynomial `ψ₃ = 3x⁴ + 12bx`. -/
def psi3 (x b : R) : R := 3 * x ^ 4 + 12 * b * x

/-- The fourth division polynomial
`ψ₄ = 4y(x⁶ + 20bx³ - 8b²)`. -/
def psi4 (x y b : R) : R := 4 * y * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2)

/-- From `β² + β + 1 = 0` in a commutative ring, one obtains `β³ = 1`. -/
theorem beta_cubed {β : R} (hβ : β ^ 2 + β + 1 = 0) : β ^ 3 = 1 := by
  have hfac : (β - 1) * (β ^ 2 + β + 1) = β ^ 3 - 1 := by ring
  have h0 : (β - 1) * (β ^ 2 + β + 1) = 0 := by
    rw [hβ]
    ring
  have h : β ^ 3 - 1 = 0 := hfac.symm.trans h0
  exact sub_eq_zero.mp h

/-- `β⁶ = 1` follows from `β³ = 1`. -/
theorem beta_sixth {β : R} (hβ3 : β ^ 3 = 1) : β ^ 6 = 1 := by
  calc
    β ^ 6 = (β ^ 3) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [hβ3]
    _ = 1 := by ring

/-- `ψ₁ = 1` is `φ`-invariant. -/
theorem psi1_phi (x y β : R) : psi1 (β * x) y = psi1 x y := by
  rfl

/-- `ψ₂ = 2y` is `φ`-invariant. -/
theorem psi2_phi (x y β : R) : psi2 (β * x) y = psi2 x y := by
  rfl

/-- `ψ₃ = 3x⁴ + 12bx` scales by `β` under `φ(x, y) = (βx, y)`. -/
theorem psi3_phi (x b β : R) (hβ3 : β ^ 3 = 1) :
    psi3 (β * x) b = β * psi3 x b := by
  have hβ4 : β ^ 4 = β := by
    calc
      β ^ 4 = β ^ 3 * β := by ring
      _ = 1 * β := by rw [hβ3]
      _ = β := by ring
  simp only [psi3]
  calc
    3 * (β * x) ^ 4 + 12 * b * (β * x)
        = 3 * (β ^ 4 * x ^ 4) + 12 * b * (β * x) := by ring
    _ = 3 * (β * x ^ 4) + 12 * b * (β * x) := by rw [hβ4]
    _ = β * (3 * x ^ 4 + 12 * b * x) := by ring

/-- `ψ₄ = 4y(x⁶ + 20bx³ - 8b²)` is `φ`-invariant. -/
theorem psi4_phi (x y b β : R) (hβ3 : β ^ 3 = 1) :
    psi4 (β * x) y b = psi4 x y b := by
  have hβ6 : β ^ 6 = 1 := beta_sixth hβ3
  simp only [psi4]
  calc
    4 * y * ((β * x) ^ 6 + 20 * b * (β * x) ^ 3 - 8 * b ^ 2)
        = 4 * y * (β ^ 6 * x ^ 6 + 20 * b * (β ^ 3 * x ^ 3) - 8 * b ^ 2) := by ring
    _ = 4 * y * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) := by
      rw [hβ6, hβ3]
      ring

/-- `ψ₄` is odd in `y`: `ψ₄(x, -y, b) = -ψ₄(x, y, b)`. -/
theorem psi4_neg (x y b : R) : psi4 x (-y) b = -psi4 x y b := by
  simp only [psi4]
  ring

/-- The third-power identity `ψ₃(βx, b)³ = ψ₃(x, b)³`. -/
theorem psi3_cube_phi (x b β : R) (hβ3 : β ^ 3 = 1) :
    psi3 (β * x) b ^ 3 = psi3 x b ^ 3 := by
  have h := psi3_phi x b β hβ3
  rw [h]
  have hpow : (β * psi3 x b) ^ 3 = β ^ 3 * (psi3 x b) ^ 3 := by ring
  rw [hpow, hβ3]
  ring

/-- The fourth-power identity under `-φ(x, y) = (βx, -y)`:
`ψ₄(βx, -y, b)² = ψ₄(x, y, b)²`. -/
theorem psi4_sq_neg_phi (x y b β : R) (hβ3 : β ^ 3 = 1) :
    psi4 (β * x) (-y) b ^ 2 = psi4 x y b ^ 2 := by
  have h := psi4_phi x (-y) b β hβ3
  rw [h, psi4_neg]
  ring

/-- The full six-identity `φ`-homogeneity package.  The last identity is the
`G_6`-invariance under the order-2 negation combined with `φ`. -/
theorem divpoly_phi_homogeneity (x y b β : R)
    (hβ : β ^ 2 + β + 1 = 0) :
    psi1 (β * x) y = psi1 x y ∧
    psi2 (β * x) y = psi2 x y ∧
    psi3 (β * x) b = β * psi3 x b ∧
    psi4 (β * x) y b = psi4 x y b ∧
    psi3 (β * x) b ^ 3 = psi3 x b ^ 3 ∧
    psi4 (β * x) (-y) b ^ 2 = psi4 x y b ^ 2 := by
  have hβ3 : β ^ 3 = 1 := beta_cubed hβ
  have h1 := psi1_phi x y β
  have h2 := psi2_phi x y β
  have h3 := psi3_phi x b β hβ3
  have h4 := psi4_phi x y b β hβ3
  have h5 := psi3_cube_phi x b β hβ3
  have h6 := psi4_sq_neg_phi x y b β hβ3
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Bundled main theorem `ECDLP.R1023.H1_proof`, restating
`ECDLP.R1023.divpoly_phi_homogeneity`. -/
theorem H1_proof (x y b β : R) (hβ : β ^ 2 + β + 1 = 0) :
    psi1 (β * x) y = psi1 x y ∧
    psi2 (β * x) y = psi2 x y ∧
    psi3 (β * x) b = β * psi3 x b ∧
    psi4 (β * x) y b = psi4 x y b ∧
    psi3 (β * x) b ^ 3 = psi3 x b ^ 3 ∧
    psi4 (β * x) (-y) b ^ 2 = psi4 x y b ^ 2 :=
  divpoly_phi_homogeneity x y b β hβ

end R1023
end ECDLP

/-- Root-level compatibility alias for `ECDLP.R1023.divpoly_phi_homogeneity`. -/
theorem ECDLP_R1023_divpoly_phi_homogeneity {R : Type*} [CommRing R]
    (x y b β : R) (hβ : β ^ 2 + β + 1 = 0) :
    ECDLP.R1023.psi1 (β * x) y = ECDLP.R1023.psi1 x y ∧
    ECDLP.R1023.psi2 (β * x) y = ECDLP.R1023.psi2 x y ∧
    ECDLP.R1023.psi3 (β * x) b = β * ECDLP.R1023.psi3 x b ∧
    ECDLP.R1023.psi4 (β * x) y b = ECDLP.R1023.psi4 x y b ∧
    ECDLP.R1023.psi3 (β * x) b ^ 3 = ECDLP.R1023.psi3 x b ^ 3 ∧
    ECDLP.R1023.psi4 (β * x) (-y) b ^ 2 = ECDLP.R1023.psi4 x y b ^ 2 :=
  ECDLP.R1023.divpoly_phi_homogeneity x y b β hβ

/-- Root-level compatibility alias for `ECDLP.R1023.H1_proof`. -/
theorem ECDLP_R1023_H1_proof {R : Type*} [CommRing R]
    (x y b β : R) (hβ : β ^ 2 + β + 1 = 0) :
    ECDLP.R1023.psi1 (β * x) y = ECDLP.R1023.psi1 x y ∧
    ECDLP.R1023.psi2 (β * x) y = ECDLP.R1023.psi2 x y ∧
    ECDLP.R1023.psi3 (β * x) b = β * ECDLP.R1023.psi3 x b ∧
    ECDLP.R1023.psi4 (β * x) y b = ECDLP.R1023.psi4 x y b ∧
    ECDLP.R1023.psi3 (β * x) b ^ 3 = ECDLP.R1023.psi3 x b ^ 3 ∧
    ECDLP.R1023.psi4 (β * x) (-y) b ^ 2 = ECDLP.R1023.psi4 x y b ^ 2 :=
  ECDLP.R1023.H1_proof x y b β hβ
