import Mathlib.Tactic

/-!
# T-8251 companion: Renes-Costello-Batina Algorithm 1 identity-element exactness

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R361`
defining the straight-line RCB Algorithm 1 complete projective addition law on
`E_{a,b}: Y^2 Z = X^3 + a X Z^2 + b Z^3` and proving
`ECDLP.R361.H1`: `(X:Y:Z) + (0:1:0) = (Y*X : Y^2 : Y*Z)`,
`(0:1:0) + (X:Y:Z) = (Y*X : Y^2 : Y*Z)`, and
`(0:1:0) + (0:1:0) = (0:1:0)`.
-/

namespace ECDLP.R361

/-- RCB Algorithm 1: complete projective point addition on arbitrary prime-order
short Weierstrass curves `E_{a,b}: Y^2*Z = X^3 + a*X*Z^2 + b*Z^3`. -/
def rcbAlg1 {R : Type*} [CommRing R] (a b : R)
    (X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let b3 := 3 * b
  let t0 := X1 * X2
  let t1 := Y1 * Y2
  let t2 := Z1 * Z2
  let t3 := (X1 + Y1) * (X2 + Y2) - (t0 + t1)
  let t4 := (X1 + Z1) * (X2 + Z2) - (t0 + t2)
  let t5 := (Y1 + Z1) * (Y2 + Z2) - (t1 + t2)
  let Z3a := a * t4 + b3 * t2
  let X3a := t1 - Z3a
  let Z3b := t1 + Z3a
  let Y3a := X3a * Z3b
  let t1a := 3 * t0 + a * t2
  let t2a := a * (t0 - a * t2)
  let t4a := b3 * t4 + t2a
  let t0a := t1a * t4a
  let Y3 := Y3a + t0a
  let t0b := t5 * t4a
  let X3 := t3 * X3a - t0b
  let t0c := t3 * t1a
  let Z3 := t5 * Z3b + t0c
  (X3, Y3, Z3)

/-- **T-8251 target theorem `ECDLP.R361.H1`**: exact identity-element behavior
of RCB Algorithm 1. -/
theorem H1 {R : Type*} [CommRing R] (a b X Y Z : R) :
    rcbAlg1 a b X Y Z 0 1 0 = (Y * X, Y * Y, Y * Z) ∧
    rcbAlg1 a b 0 1 0 X Y Z = (Y * X, Y * Y, Y * Z) ∧
    rcbAlg1 a b 0 1 0 0 1 0 = (0, 1, 0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold rcbAlg1
    dsimp only
    ring_nf
  · unfold rcbAlg1
    dsimp only
    ring_nf
  · unfold rcbAlg1
    dsimp only
    ring_nf

/-- Right identity law `(X:Y:Z) + O = (Y*X : Y^2 : Y*Z)`. -/
theorem rcb_alg1_add_infty_right {R : Type*} [CommRing R] (a b X Y Z : R) :
    rcbAlg1 a b X Y Z 0 1 0 = (Y * X, Y * Y, Y * Z) :=
  (H1 a b X Y Z).1

/-- Left identity law `O + (X:Y:Z) = (Y*X : Y^2 : Y*Z)`. -/
theorem rcb_alg1_add_infty_left {R : Type*} [CommRing R] (a b X Y Z : R) :
    rcbAlg1 a b 0 1 0 X Y Z = (Y * X, Y * Y, Y * Z) :=
  (H1 a b X Y Z).2.1

/-- Identity plus identity `O + O = O = (0:1:0)`. -/
theorem rcb_alg1_add_infty_infty {R : Type*} [CommRing R] (a b : R) :
    rcbAlg1 a b 0 1 0 0 1 0 = (0, 1, 0) :=
  (H1 a b 0 1 0).2.2

end ECDLP.R361
