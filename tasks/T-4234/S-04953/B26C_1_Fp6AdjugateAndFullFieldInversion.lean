import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B26C_1

def fp6Mul {R : Type*} [CommRing R] (xi : R) (a b : R × R × R) : R × R × R :=
  let (a0, a1, a2) := a
  let (b0, b1, b2) := b
  (a0 * b0 + xi * (a1 * b2 + a2 * b1),
   a0 * b1 + a1 * b0 + xi * (a2 * b2),
   a0 * b2 + a1 * b1 + a2 * b0)

def fp6Adj {R : Type*} [CommRing R] (xi : R) (a : R × R × R) : R × R × R :=
  let (a0, a1, a2) := a
  (a0 ^ 2 - xi * a1 * a2, xi * a2 ^ 2 - a0 * a1, a1 ^ 2 - a0 * a2)

def fp6Norm {R : Type*} [CommRing R] (xi : R) (a : R × R × R) : R :=
  let (a0, a1, a2) := a
  a0 ^ 3 + xi * a1 ^ 3 + xi ^ 2 * a2 ^ 3 - 3 * xi * a0 * a1 * a2

def fp6Inv {F : Type*} [Field F] (xi : F) (a : F × F × F) : F × F × F :=
  let (t0, t1, t2) := fp6Adj xi a
  let n := fp6Norm xi a
  (t0 / n, t1 / n, t2 / n)

/-- Complete `F_{p^6} = F[v]/(v^3 - ξ)` Adjugate, Cubic Norm Multiplicativity, and Exact Field Inversion
    Theorem over ANY `Field F`. -/
theorem fp6_adjugate_norm_mul_and_inv {F : Type*} [Field F] (xi : F)
    (a b : F × F × F) (hn : fp6Norm xi a ≠ 0) :
    (fp6Mul xi a (fp6Adj xi a) = (fp6Norm xi a, 0, 0)) ∧
    (fp6Norm xi (fp6Mul xi a b) = fp6Norm xi a * fp6Norm xi b) ∧
    (fp6Mul xi a (fp6Inv xi a) = (1, 0, 0)) ∧
    (fp6Mul xi (fp6Inv xi a) a = (1, 0, 0)) := by
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  unfold fp6Norm at hn; dsimp only at hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fp6Mul fp6Adj fp6Norm; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold fp6Norm fp6Mul; ring
  · unfold fp6Mul fp6Inv fp6Adj; set n := fp6Norm xi (a0, a1, a2)
    have hn' : n ≠ 0 := hn
    apply Prod.ext
    · field_simp [hn']; dsimp only [n, fp6Norm]; ring
    · apply Prod.ext <;> (field_simp [hn']; dsimp only [n, fp6Norm]; ring)
  · unfold fp6Mul fp6Inv fp6Adj; set n := fp6Norm xi (a0, a1, a2)
    have hn' : n ≠ 0 := hn
    apply Prod.ext
    · field_simp [hn']; dsimp only [n, fp6Norm]; ring
    · apply Prod.ext <;> (field_simp [hn']; dsimp only [n, fp6Norm]; ring)

end B26C_1
