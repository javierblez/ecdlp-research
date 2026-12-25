import Mathlib.Tactic

/-!
# T-8966 (`ECDLP.R384.H3`): RCB Algorithm 3 negation equivariance and infinity stability

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R384`.

Over any commutative ring `R`, proves for Renes-Costello-Batina Algorithm 3
complete projective doubling:
- `rcbDbl a b X (-Y) Z = (-X3, Y3, -Z3)` where
  `(X3,Y3,Z3) = rcbDbl a b X Y Z`;
- `rcbDbl a b 0 1 0 = (0, 1, 0)`.
-/

namespace ECDLP.R384

/-- Renes-Costello-Batina (2016) Algorithm 3 complete projective doubling. -/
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

/-- Negation equivariance under `(X, Y, Z) -> (X, -Y, Z)`. -/
theorem neg_equivariance {R : Type*} [CommRing R] (a b X Y Z : R) :
    let P3 := rcbDbl a b X Y Z
    rcbDbl a b X (-Y) Z = (-P3.1, P3.2.1, -P3.2.2) := by
  unfold rcbDbl
  dsimp only
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

/-- The projective point at infinity `(0 : 1 : 0)` is fixed. -/
theorem infinity_fixed {R : Type*} [CommRing R] (a b : R) :
    rcbDbl a b 0 1 0 = (0, 1, 0) := by
  unfold rcbDbl
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

/-- **T-8966 target theorem `ECDLP.R384.H3`**: packaged negation
equivariance and `(0 : 1 : 0)` stability over any commutative ring. -/
theorem H3 {R : Type*} [CommRing R] :
    (∀ a b X Y Z : R,
      let P3 := rcbDbl a b X Y Z
      rcbDbl a b X (-Y) Z = (-P3.1, P3.2.1, -P3.2.2)) ∧
      (∀ a b : R, rcbDbl a b 0 1 0 = (0, 1, 0)) :=
  ⟨neg_equivariance, infinity_fixed⟩

end ECDLP.R384
