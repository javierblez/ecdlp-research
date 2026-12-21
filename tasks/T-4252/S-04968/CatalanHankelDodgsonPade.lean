import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Catalan Hankel Determinants, Dodgson Condensation, and Pade Approximants

Formalizes the universal 3x3 Desnanot-Jacobi (Dodgson) condensation identity over
any commutative ring, unit Catalan Hankel determinants det(C_{i+j}) = det(C_{i+j+1}) = 1
for n = 1..4, and exact Pade [2/2] and [3/3] approximants of exp(x).
-/

namespace CatalanHankelDodgsonPade

open Matrix

/-- Universal 3x3 Desnanot-Jacobi (Dodgson condensation) identity over any commutative ring. -/
theorem dodgson_desnanot_jacobi_3x3 {R : Type} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.det * M 1 1 =
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      (M 0 1 * M 1 2 - M 0 2 * M 1 1) * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
  rw [Matrix.det_fin_three]
  ring

def cat : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | 4 => 14
  | 5 => 42
  | 6 => 132
  | _ => 429

def det3_ring {R : Type} [CommRing R] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) : ℤ :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

def det4 (M : Fin 4 → Fin 4 → ℤ) : ℤ :=
  M 0 0 * det3 (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) -
  M 0 1 * det3 (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3) +
  M 0 2 * det3 (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3) -
  M 0 3 * det3 (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)

/-- Catalan Hankel determinants det(C_{i+j}) = 1 and det(C_{i+j+1}) = 1 for n = 2, 3, 4. -/
theorem catalan_hankel_unit_determinants :
    (cat 0 * cat 2 - cat 1 * cat 1 = 1) ∧
    (cat 1 * cat 3 - cat 2 * cat 2 = 1) ∧
    (det3 (cat 0) (cat 1) (cat 2) (cat 1) (cat 2) (cat 3) (cat 2) (cat 3) (cat 4) = 1) ∧
    (det3 (cat 1) (cat 2) (cat 3) (cat 2) (cat 3) (cat 4) (cat 3) (cat 4) (cat 5) = 1) ∧
    (det4 (fun i j => cat (i.val + j.val)) = 1) ∧
    (det4 (fun i j => cat (i.val + j.val + 1)) = 1) := by
  decide

/-- Pade [2/2] approximant (12 + 6x + x^2) / (12 - 6x + x^2) matches exp(x) through x^4. -/
theorem pade_22_exp_order_5 {F : Type} [Field F] [CharZero F] (x : F) :
    (12 - 6 * x + x ^ 2) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720) -
      (12 + 6 * x + x ^ 2) =
      x ^ 5 / 60 + x ^ 6 / 120 + x ^ 8 / 720 := by
  ring

/-- Pade [3/3] approximant (120 + 60x + 12x^2 + x^3) / (120 - 60x + 12x^2 - x^3) matches exp(x) through x^6. -/
theorem pade_33_exp_order_7 {F : Type} [Field F] [CharZero F] (x : F) :
    (120 - 60 * x + 12 * x ^ 2 - x ^ 3) *
        (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040) -
      (120 + 60 * x + 12 * x ^ 2 + x ^ 3) =
      -x ^ 7 / 840 - x ^ 8 / 280 + x ^ 9 / 1008 - x ^ 10 / 5040 := by
  ring

/-- Dodgson identity specialized to a 3x3 Hankel matrix yields the Sylvester-Hankel law. -/
theorem hankel_3x3_dodgson_law {R : Type} [CommRing R] (a b c d e : R) :
    det3_ring a b c b c d c d e * c =
      (a * c - b ^ 2) * (c * e - d ^ 2) - (b * d - c ^ 2) ^ 2 := by
  unfold det3_ring
  ring

end CatalanHankelDodgsonPade
