import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B28C_2

def fp4Add {R : Type*} [CommRing R] (a b : R × R) : R × R := (a.1 + b.1, a.2 + b.2)
def fp4Sub {R : Type*} [CommRing R] (a b : R × R) : R × R := (a.1 - b.1, a.2 - b.2)
def fp4Neg {R : Type*} [CommRing R] (a : R × R) : R × R := (-a.1, -a.2)
def fp4MulV {R : Type*} [CommRing R] (xi : R) (a : R × R) : R × R := (xi * a.2, a.1)
def fp4Mul {R : Type*} [CommRing R] (xi : R) (a b : R × R) : R × R :=
  (a.1 * b.1 + xi * a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def fp4Norm {R : Type*} [CommRing R] (xi : R) (a : R × R) : R := a.1 ^ 2 - xi * a.2 ^ 2
def fp4Inv {F : Type*} [Field F] (xi : F) (a : F × F) : F × F :=
  let n := fp4Norm xi a
  (a.1 / n, (-a.2) / n)

def fp8Mul {R : Type*} [CommRing R] (xi : R) (X Y : (R × R) × (R × R)) : (R × R) × (R × R) :=
  (fp4Add (fp4Mul xi X.1 Y.1) (fp4MulV xi (fp4Mul xi X.2 Y.2)),
   fp4Add (fp4Mul xi X.1 Y.2) (fp4Mul xi X.2 Y.1))

def relNorm84 {R : Type*} [CommRing R] (xi : R) (X : (R × R) × (R × R)) : R × R :=
  fp4Sub (fp4Mul xi X.1 X.1) (fp4MulV xi (fp4Mul xi X.2 X.2))

def norm82 {R : Type*} [CommRing R] (xi : R) (X : (R × R) × (R × R)) : R :=
  fp4Norm xi (relNorm84 xi X)

def fp8Inv {F : Type*} [Field F] (xi : F) (X : (F × F) × (F × F)) : (F × F) × (F × F) :=
  let n4Inv := fp4Inv xi (relNorm84 xi X)
  (fp4Mul xi X.1 n4Inv, fp4Mul xi (fp4Neg X.2) n4Inv)

private lemma fp4_mul_inv {F : Type*} [Field F] (xi : F) (a : F × F) (hn : fp4Norm xi a ≠ 0) :
    fp4Mul xi a (fp4Inv xi a) = (1, 0) := by
  rcases a with ⟨a0, a1⟩; unfold fp4Mul fp4Inv; set n := fp4Norm xi (a0, a1)
  apply Prod.ext
  · field_simp [hn]; dsimp only [n, fp4Norm]; ring
  · field_simp [hn]; ring

/-- Complete `BLS48` `F_{p^8} = F_{p^4}[z]/(z^2 - v)` Octic Tower Relative Norm Chain & Two-Sided
    Field Inversion Theorem over ANY `Field F`. -/
theorem fp8_bls48_octic_tower_norm_and_inv {F : Type*} [Field F] (xi : F)
    (X Y : (F × F) × (F × F)) (hn : norm82 xi X ≠ 0) :
    (relNorm84 xi (fp8Mul xi X Y) = fp4Mul xi (relNorm84 xi X) (relNorm84 xi Y)) ∧
    (norm82 xi (fp8Mul xi X Y) = norm82 xi X * norm82 xi Y) ∧
    (fp8Mul xi X (fp8Inv xi X) = ((1, 0), (0, 0))) ∧
    (fp8Mul xi (fp8Inv xi X) X = ((1, 0), (0, 0))) := by
  have hrel : relNorm84 xi (fp8Mul xi X Y) = fp4Mul xi (relNorm84 xi X) (relNorm84 xi Y) := by
    rcases X with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩; rcases Y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
    unfold relNorm84 fp8Mul fp4Add fp4Sub fp4MulV fp4Mul; apply Prod.ext <;> ring
  have hcomm : fp8Mul xi X (fp8Inv xi X) = fp8Mul xi (fp8Inv xi X) X := by
    rcases X with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
    unfold fp8Mul fp8Inv fp4Add fp4MulV fp4Mul fp4Neg; dsimp only
    apply Prod.ext <;> (apply Prod.ext <;> ring)
  have hinv_r : fp8Mul xi X (fp8Inv xi X) = ((1, 0), (0, 0)) := by
    unfold fp8Inv fp8Mul; dsimp only
    set n4 := relNorm84 xi X
    set inv4 := fp4Inv xi n4
    have h4 : fp4Mul xi n4 inv4 = (1, 0) := fp4_mul_inv xi n4 hn
    have hfst : fp4Add (fp4Mul xi X.1 (fp4Mul xi X.1 inv4))
        (fp4MulV xi (fp4Mul xi X.2 (fp4Mul xi (fp4Neg X.2) inv4))) = fp4Mul xi n4 inv4 := by
      rcases X with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩; rcases inv4 with ⟨i0, i1⟩
      unfold n4 relNorm84 fp4Add fp4Sub fp4MulV fp4Mul fp4Neg; dsimp only
      apply Prod.ext <;> ring
    have hsnd : fp4Add (fp4Mul xi X.1 (fp4Mul xi (fp4Neg X.2) inv4))
        (fp4Mul xi X.2 (fp4Mul xi X.1 inv4)) = (0, 0) := by
      rcases X with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩; rcases inv4 with ⟨i0, i1⟩
      unfold fp4Add fp4Mul fp4Neg; dsimp only
      apply Prod.ext <;> ring
    exact Prod.ext (hfst.trans h4) hsnd
  refine ⟨hrel, ?_, hinv_r, hcomm.symm.trans hinv_r⟩
  unfold norm82; rw [hrel]
  rcases relNorm84 xi X with ⟨a0, a1⟩; rcases relNorm84 xi Y with ⟨b0, b1⟩
  unfold fp4Norm fp4Mul; ring

end B28C_2
