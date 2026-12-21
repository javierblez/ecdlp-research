import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B26C_2

def fp6Add {R : Type*} [CommRing R] (a b : R × R × R) : R × R × R :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def fp6Sub {R : Type*} [CommRing R] (a b : R × R × R) : R × R × R :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

def fp6Neg {R : Type*} [CommRing R] (a : R × R × R) : R × R × R :=
  (-a.1, -a.2.1, -a.2.2)

def fp6MulV {R : Type*} [CommRing R] (xi : R) (a : R × R × R) : R × R × R :=
  (xi * a.2.2, a.1, a.2.1)

def fp6Mul {R : Type*} [CommRing R] (xi : R) (a b : R × R × R) : R × R × R :=
  (a.1 * b.1 + xi * (a.2.1 * b.2.2 + a.2.2 * b.2.1),
   a.1 * b.2.1 + a.2.1 * b.1 + xi * (a.2.2 * b.2.2),
   a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1)

def fp6Norm {R : Type*} [CommRing R] (xi : R) (a : R × R × R) : R :=
  a.1 ^ 3 + xi * a.2.1 ^ 3 + xi ^ 2 * a.2.2 ^ 3 - 3 * xi * a.1 * a.2.1 * a.2.2

def fp6Inv {F : Type*} [Field F] (xi : F) (a : F × F × F) : F × F × F :=
  let n := fp6Norm xi a
  ((a.1 ^ 2 - xi * a.2.1 * a.2.2) / n, (xi * a.2.2 ^ 2 - a.1 * a.2.1) / n, (a.2.1 ^ 2 - a.1 * a.2.2) / n)

def fp12Mul {R : Type*} [CommRing R] (xi : R)
    (a b : (R × R × R) × (R × R × R)) : (R × R × R) × (R × R × R) :=
  (fp6Add (fp6Mul xi a.1 b.1) (fp6MulV xi (fp6Mul xi a.2 b.2)),
   fp6Add (fp6Mul xi a.1 b.2) (fp6Mul xi a.2 b.1))

def fp12Inv {F : Type*} [Field F] (xi : F)
    (a : (F × F × F) × (F × F × F)) : (F × F × F) × (F × F × F) :=
  let n6 := fp6Sub (fp6Mul xi a.1 a.1) (fp6MulV xi (fp6Mul xi a.2 a.2))
  let n6Inv := fp6Inv xi n6
  (fp6Mul xi a.1 n6Inv, fp6Mul xi (fp6Neg a.2) n6Inv)

private lemma fp6_mul_comm {R : Type*} [CommRing R] (xi : R) (a b : R × R × R) :
    fp6Mul xi a b = fp6Mul xi b a := by
  unfold fp6Mul; apply Prod.ext; · ring
  apply Prod.ext <;> ring

private lemma fp6_mul_assoc {R : Type*} [CommRing R] (xi : R) (a b c : R × R × R) :
    fp6Mul xi (fp6Mul xi a b) c = fp6Mul xi a (fp6Mul xi b c) := by
  unfold fp6Mul; apply Prod.ext; · ring
  apply Prod.ext <;> ring

private lemma fp6_mul_add {R : Type*} [CommRing R] (xi : R) (a b c : R × R × R) :
    fp6Mul xi (fp6Add a b) c = fp6Add (fp6Mul xi a c) (fp6Mul xi b c) := by
  unfold fp6Mul fp6Add; apply Prod.ext; · ring
  apply Prod.ext <;> ring

private lemma fp6_mul_sub {R : Type*} [CommRing R] (xi : R) (a b c : R × R × R) :
    fp6Mul xi (fp6Sub a b) c = fp6Sub (fp6Mul xi a c) (fp6Mul xi b c) := by
  unfold fp6Mul fp6Sub; apply Prod.ext; · ring
  apply Prod.ext <;> ring

private lemma fp6_mulV_mul {R : Type*} [CommRing R] (xi : R) (a b : R × R × R) :
    fp6MulV xi (fp6Mul xi a b) = fp6Mul xi (fp6MulV xi a) b := by
  unfold fp6MulV fp6Mul; apply Prod.ext; · ring
  apply Prod.ext <;> ring

private lemma fp6_mul_inv {F : Type*} [Field F] (xi : F) (a : F × F × F) (hn : fp6Norm xi a ≠ 0) :
    fp6Mul xi a (fp6Inv xi a) = (1, 0, 0) := by
  rcases a with ⟨a0, a1, a2⟩
  unfold fp6Mul fp6Inv; set n := fp6Norm xi (a0, a1, a2)
  apply Prod.ext
  · field_simp [hn]; dsimp only [n, fp6Norm]; ring
  · apply Prod.ext <;> (field_simp [hn]; dsimp only [n, fp6Norm]; ring)

/-- Complete `F_{p^12}` Full Field Inversion & Karabina (2013) Case 2 (`g1 = 0`) Cyclotomic
    Decompression Theorem over ANY `Field F`. -/
theorem fp12_full_inv_and_karabina_case2 {F : Type*} [Field F] (xi : F)
    (c0 c1 : F × F × F)
    (hn12 : fp6Norm xi (fp6Sub (fp6Mul xi c0 c0) (fp6MulV xi (fp6Mul xi c1 c1))) ≠ 0)
    (g0 g2 g3 g4 g5 : F)
    (hc2 : 2 * g0 * g2 + xi * (g4 ^ 2 - 2 * g3 * g5) = 0)
    (hc4 : 2 * g0 * g4 + g2 ^ 2 - xi * g5 ^ 2 = 0)
    (h2 : (2 : F) ≠ 0) (hxi : xi ≠ 0) (hg4 : g4 ≠ 0) (hg5 : g5 ≠ 0) :
    (fp12Mul xi (c0, c1) (fp12Inv xi (c0, c1)) = ((1, 0, 0), (0, 0, 0))) ∧
    (g0 = (xi * g5 ^ 2 - g2 ^ 2) / (2 * g4) ∧
     g3 = (g2 * (xi * g5 ^ 2 - g2 ^ 2) + xi * g4 ^ 3) / (2 * xi * g4 * g5)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold fp12Inv fp12Mul; dsimp only
    set n6 := fp6Sub (fp6Mul xi c0 c0) (fp6MulV xi (fp6Mul xi c1 c1))
    set inv6 := fp6Inv xi n6
    apply Prod.ext
    · have h1 : fp6Mul xi c0 (fp6Mul xi c0 inv6) = fp6Mul xi (fp6Mul xi c0 c0) inv6 :=
        (fp6_mul_assoc xi c0 c0 inv6).symm
      have h2m : fp6MulV xi (fp6Mul xi c1 (fp6Mul xi (fp6Neg c1) inv6)) =
          fp6Neg (fp6Mul xi (fp6MulV xi (fp6Mul xi c1 c1)) inv6) := by
        have hneg : fp6Mul xi c1 (fp6Mul xi (fp6Neg c1) inv6) =
            fp6Neg (fp6Mul xi (fp6Mul xi c1 c1) inv6) := by
          unfold fp6Mul fp6Neg; apply Prod.ext; · ring
          apply Prod.ext <;> ring
        rw [hneg]
        have hvn : ∀ x : F × F × F, fp6MulV xi (fp6Neg x) = fp6Neg (fp6MulV xi x) := fun x => by
          unfold fp6MulV fp6Neg; apply Prod.ext; · ring
          apply Prod.ext <;> ring
        rw [hvn, fp6_mulV_mul]
      rw [h1, h2m]
      have haddneg : ∀ x y : F × F × F, fp6Add x (fp6Neg y) = fp6Sub x y := fun x y => by
        unfold fp6Add fp6Neg fp6Sub; apply Prod.ext; · ring
        apply Prod.ext <;> ring
      rw [haddneg, ← fp6_mul_sub]
      exact fp6_mul_inv xi n6 hn12
    · have h1 : fp6Mul xi c0 (fp6Mul xi (fp6Neg c1) inv6) =
          fp6Neg (fp6Mul xi (fp6Mul xi c0 c1) inv6) := by
        unfold fp6Mul fp6Neg; apply Prod.ext; · ring
        apply Prod.ext <;> ring
      have h2m : fp6Mul xi c1 (fp6Mul xi c0 inv6) = fp6Mul xi (fp6Mul xi c0 c1) inv6 := by
        rw [← fp6_mul_assoc, fp6_mul_comm xi c1 c0]
      rw [h1, h2m]
      unfold fp6Add fp6Neg; apply Prod.ext; · ring
      apply Prod.ext <;> ring
  · have h2g4 : 2 * g4 ≠ 0 := mul_ne_zero h2 hg4
    have hEq : 2 * g4 * g0 = xi * g5 ^ 2 - g2 ^ 2 := by
      calc 2 * g4 * g0 = (2 * g0 * g4 + g2 ^ 2 - xi * g5 ^ 2) + (xi * g5 ^ 2 - g2 ^ 2) := by ring
        _ = 0 + (xi * g5 ^ 2 - g2 ^ 2) := by rw [hc4]
        _ = xi * g5 ^ 2 - g2 ^ 2 := by ring
    field_simp [h2g4]; rw [← hEq]; ring
  · have hden : 2 * xi * g4 * g5 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hxi) hg4) hg5
    have hEq : 2 * xi * g4 * g5 * g3 = g2 * (xi * g5 ^ 2 - g2 ^ 2) + xi * g4 ^ 3 := by
      calc 2 * xi * g4 * g5 * g3
          = g2 * (2 * g0 * g4 + g2 ^ 2 - xi * g5 ^ 2) - g4 * (2 * g0 * g2 + xi * (g4 ^ 2 - 2 * g3 * g5)) +
            (g2 * (xi * g5 ^ 2 - g2 ^ 2) + xi * g4 ^ 3) := by ring
        _ = g2 * 0 - g4 * 0 + (g2 * (xi * g5 ^ 2 - g2 ^ 2) + xi * g4 ^ 3) := by rw [hc4, hc2]
        _ = g2 * (xi * g5 ^ 2 - g2 ^ 2) + xi * g4 ^ 3 := by ring
    field_simp [hden]; rw [← hEq]; ring

end B26C_2
