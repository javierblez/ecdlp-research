import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B28C_1

def fp4Mul {R : Type*} [CommRing R] (xi : R) (a b : R × R) : R × R :=
  (a.1 * b.1 + xi * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def fp4MulKar {R : Type*} [CommRing R] (xi : R) (a b : R × R) : R × R :=
  let v0 := a.1 * b.1
  let v1 := a.2 * b.2
  (v0 + xi * v1, (a.1 + a.2) * (b.1 + b.2) - v0 - v1)

def fp4SqComplex {R : Type*} [CommRing R] (xi : R) (a : R × R) : R × R :=
  let ab := a.1 * a.2
  ((a.1 + a.2) * (a.1 + xi * a.2) - ab - xi * ab, 2 * ab)

def fp4Conj {R : Type*} [CommRing R] (a : R × R) : R × R := (a.1, -a.2)

def fp4Norm {R : Type*} [CommRing R] (xi : R) (a : R × R) : R := a.1 ^ 2 - xi * a.2 ^ 2

def fp4Inv {F : Type*} [Field F] (xi : F) (a : F × F) : F × F :=
  let n := fp4Norm xi a
  (a.1 / n, (-a.2) / n)

/-- Complete `BLS24` `F_{p^4} = F[v]/(v^2 - ξ)` `3M` Karatsuba, `2M` Complex Squaring, Norm
    Multiplicativity, Conjugation Automorphism, and Two-Sided Field Inversion Theorem over ANY `Field F`. -/
theorem fp4_bls24_tower_arith_and_inv {F : Type*} [Field F] (xi : F) (a b : F × F)
    (hn : fp4Norm xi a ≠ 0) :
    (fp4MulKar xi a b = fp4Mul xi a b) ∧
    (fp4SqComplex xi a = fp4Mul xi a a) ∧
    (fp4Norm xi (fp4Mul xi a b) = fp4Norm xi a * fp4Norm xi b) ∧
    (fp4Conj (fp4Mul xi a b) = fp4Mul xi (fp4Conj a) (fp4Conj b) ∧ fp4Conj (fp4Conj a) = a) ∧
    (fp4Mul xi a (fp4Inv xi a) = (1, 0) ∧ fp4Mul xi (fp4Inv xi a) a = (1, 0)) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold fp4MulKar fp4Mul; apply Prod.ext <;> ring
  · unfold fp4SqComplex fp4Mul; apply Prod.ext <;> ring
  · unfold fp4Norm fp4Mul; ring
  · unfold fp4Conj fp4Mul; apply Prod.ext <;> ring
  · unfold fp4Conj; apply Prod.ext <;> ring
  · unfold fp4Mul fp4Inv; set n := fp4Norm xi (a0, a1)
    apply Prod.ext
    · field_simp [hn]; dsimp only [n, fp4Norm]; ring
    · field_simp [hn]; ring
  · unfold fp4Mul fp4Inv; set n := fp4Norm xi (a0, a1)
    apply Prod.ext
    · field_simp [hn]; dsimp only [n, fp4Norm]; ring
    · field_simp [hn]; ring

end B28C_1
