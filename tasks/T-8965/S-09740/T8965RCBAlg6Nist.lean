import Mathlib.Tactic

/-!
# T-8965 (`ECDLP.R384.H2`): RCB Algorithm 3 specialization to a = -3 (Algorithm 6)

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R384`.

Proves over any commutative ring `R` that specializing Renes-Costello-Batina
Algorithm 3 to `a = -3` yields the factored NIST P-256/P-384/P-521
`a = -3` doubling formulas (Algorithm 6), with the factorization
`3*(X - Z)*(X + Z) = 3*(X^2 - Z^2)`.
-/

namespace ECDLP.R384

/-- Renes-Costello-Batina (2016) Algorithm 3 general complete projective
doubling. -/
def rcbDbl {R : Type*} [CommRing R] (a b X Y Z : R) : R × R × R :=
  let b3 := 3 * b
  let t0 := X * X
  let t1 := Y * Y
  let t2 := Z * Z
  let t3 := 2 * X * Y
  let Z3a := 2 * X * Z
  let X3a := a * Z3a
  let Y3a := b3 * t2 + X3a
  let X3b := t1 - Y3a
  let Y3b := t1 + Y3a
  let Y3c := X3b * Y3b
  let X3c := t3 * X3b
  let Z3b := b3 * Z3a
  let t2a := a * t2
  let t3a := a * (t0 - t2a) + Z3b
  let Y3 := Y3c + (3 * t0 + t2a) * t3a
  let t0a := 2 * Y * Z
  let X3 := X3c - t0a * t3a
  let Z3 := 4 * t0a * t1
  (X3, Y3, Z3)

/-- Factored `a = -3` RCB Algorithm 6 NIST doubling formulas using
`3*(X - Z)*(X + Z)`. -/
def rcbAlg6 {R : Type*} [CommRing R] (b X Y Z : R) : R × R × R :=
  let t0 := X ^ 2
  let t1 := Y ^ 2
  let t2 := Z ^ 2
  let t3 := 2 * X * Y
  let t4 := 2 * X * Z
  let t5 := 2 * Y * Z
  let U := 3 * (b * t2 - t4)
  let V := 3 * (b * t4 - t0 - 3 * t2)
  let W := 3 * (X - Z) * (X + Z)
  (t3 * (t1 - U) - t5 * V,
   W * V + (t1 + U) * (t1 - U),
   4 * t5 * t1)

/-- Expressing `(X - Z)(X + Z)` equals `X^2 - Z^2` in any commutative ring. -/
theorem x_sub_z_mul_x_add_z {R : Type*} [CommRing R] (X Z : R) :
    (X - Z) * (X + Z) = X ^ 2 - Z ^ 2 := by
  ring

/-- Specializing RCB Algorithm 3 to `a = -3` gives exactly the factored
RCB Algorithm 6 NIST formulas. -/
theorem alg3_specializes_alg6 {R : Type*} [CommRing R] (b X Y Z : R) :
    rcbDbl (-3) b X Y Z = rcbAlg6 b X Y Z := by
  unfold rcbDbl rcbAlg6
  dsimp only
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

/-- **T-8965 target theorem `ECDLP.R384.H2`**: packaged Algorithm 3
specialization to `a = -3`, Algorithm 6 formula equality, and
`3(X-Z)(X+Z)` factorization over any commutative ring. -/
theorem H2 {R : Type*} [CommRing R] :
    (∀ b X Y Z : R, rcbDbl (-3) b X Y Z = rcbAlg6 b X Y Z) ∧
      (∀ X Z : R, (X - Z) * (X + Z) = X ^ 2 - Z ^ 2) :=
  ⟨alg3_specializes_alg6, x_sub_z_mul_x_add_z⟩

end ECDLP.R384
