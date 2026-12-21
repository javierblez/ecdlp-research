import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

namespace B19F_2

abbrev Tower6 (R : Type*) := R × R × R × R × R × R

def t6Add {R : Type*} [CommRing R] (a b : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  let (b0, b1, b2, b3, b4, b5) := b
  (a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4, a5 + b5)

def t6Mul {R : Type*} [CommRing R] (xi : R) (a b : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  let (b0, b1, b2, b3, b4, b5) := b
  (a0 * b0 + xi * (a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1),
   a0 * b1 + a1 * b0 + xi * (a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2),
   a0 * b2 + a1 * b1 + a2 * b0 + xi * (a3 * b5 + a4 * b4 + a5 * b3),
   a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + xi * (a4 * b5 + a5 * b4),
   a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 + xi * (a5 * b5),
   a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0)

def frob12 {R : Type*} [CommRing R] (σ : R →+* R) (g : R) (a : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  (σ a0, g * σ a1, g ^ 2 * σ a2, g ^ 3 * σ a3, g ^ 4 * σ a4, g ^ 5 * σ a5)

/-- Sextic D-type untwist map `Ψ(X, Y) = (X * w^2, Y * w^3)` from `E'(F_{p^2})` into `E(F_{p^{12}})`. -/
def untwistD {R : Type*} [CommRing R] (X Y : R) : Tower6 R × Tower6 R :=
  ((0, 0, X, 0, 0, 0), (0, 0, 0, Y, 0, 0))

/-- Exact `j = 0` Sextic-Twist Untwist Embedding & Frobenius Intertwining Theorem over ANY `CommRing R`:
    1. If `xi * Y^2 = xi * X^3 + b` (i.e. `(X, Y) ∈ E' : Y^2 = X^3 + b / xi`), then
       `Ψ(X, Y) = (X*w^2, Y*w^3)` lies EXACTLY on `E : y^2 = x^3 + b` inside `F_{p^{12}} = R[w]/(w^6 - xi)`!
    2. Exact Frobenius Intertwining: `frob12 σ g` applied to `Ψ(X, Y)` equals `Ψ(g^2 * σ X, g^3 * σ Y)`,
       proving `ψ_Frob(X, Y) = (g^2*σ X, g^3*σ Y) = Ψ⁻¹ ∘ π_{12} ∘ Ψ`!
    3. Exact CM `φ`-equivariance: `Ψ(β * X, Y) = ((β, 0, 0, 0, 0, 0) * Ψ(X, Y).1, Ψ(X, Y).2)`. -/
theorem j0_sextic_untwist_embedding_and_frob_intertwine {R : Type*} [CommRing R]
    (σ : R →+* R) (xi b g β X Y : R) (hpt : xi * Y ^ 2 = xi * X ^ 3 + b) :
    let P := untwistD X Y
    (t6Mul xi P.2 P.2 = t6Add (t6Mul xi P.1 (t6Mul xi P.1 P.1)) (b, 0, 0, 0, 0, 0)) ∧
    ((frob12 σ g P.1, frob12 σ g P.2) = untwistD (g ^ 2 * σ X) (g ^ 3 * σ Y)) ∧
    (untwistD (β * X) Y = (t6Mul xi (β, 0, 0, 0, 0, 0) P.1, P.2)) := by
  unfold untwistD frob12 t6Add t6Mul
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [zero_mul, mul_zero, add_zero, zero_add]
    exact Prod.ext (by calc xi * (Y * Y) = xi * Y ^ 2 := by ring
      _ = xi * X ^ 3 + b := hpt
      _ = xi * (X * (X * X)) + b := by ring) rfl
  · apply Prod.ext
    · simp only [map_zero, mul_zero]
    · simp only [map_zero, mul_zero]
  · apply Prod.ext
    · apply Prod.ext; · ring
      apply Prod.ext; · ring
      apply Prod.ext; · ring
      apply Prod.ext; · ring
      apply Prod.ext <;> ring
    · rfl

end B19F_2
