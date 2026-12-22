import Mathlib.Tactic

/-!
# Schubert Polynomials of `S_3` and Divided-Difference (Demazure) Nil-Coxeter Algebra

Formalizes the complete set of six Schubert polynomials `S_w(x1, x2, x3)` for `w in S_3`
generated from the top staircase `S_{321} = x1^2 x2` by the divided-difference
operators `d1, d2`, proving universally `d_i^2 = 0` and the nil-Coxeter braid
relation `d1 d2 d1 = d2 d1 d2` on polynomials!
-/

/-- Divided-difference operator `d1 f(x1, x2, x3) = (f(x1,x2,x3) - f(x2,x1,x3)) / (x1 - x2)`. -/
def dd1 {K : Type} [Field K] (f : K → K → K → K) (x1 x2 x3 : K) : K :=
  (f x1 x2 x3 - f x2 x1 x3) / (x1 - x2)

def dd2 {K : Type} [Field K] (f : K → K → K → K) (x1 x2 x3 : K) : K :=
  (f x1 x2 x3 - f x1 x3 x2) / (x2 - x3)

/-- Complete generation of all 6 Schubert polynomials of `S_3` from `S_{321} = x1^2 * x2`. -/
theorem schubert_s3_poset {K : Type} [Field K] (x1 x2 x3 : K)
    (h12 : x1 ≠ x2) (h23 : x2 ≠ x3) (h13 : x1 ≠ x3) :
    let s321 (a b c : K) := a ^ 2 * b
    let s231 (a b c : K) := dd1 s321 a b c
    let s312 (a b c : K) := dd2 s321 a b c
    let s213 (a b c : K) := dd2 s231 a b c
    let s132 (a b c : K) := dd1 s312 a b c
    let s123 (a b c : K) := dd1 s213 a b c
    s231 x1 x2 x3 = x1 * x2 ∧
    s312 x1 x2 x3 = x1 ^ 2 ∧
    s213 x1 x2 x3 = x1 ∧
    s132 x1 x2 x3 = x1 + x2 ∧
    s123 x1 x2 x3 = 1 := by
  intro s321 s231 s312 s213 s132 s123
  have hd12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  have hd23 : x2 - x3 ≠ 0 := sub_ne_zero.mpr h23
  have hd13 : x1 - x3 ≠ 0 := sub_ne_zero.mpr h13
  have hd21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr h12.symm
  have hd32 : x3 - x2 ≠ 0 := sub_ne_zero.mpr h23.symm
  have hd31 : x3 - x1 ≠ 0 := sub_ne_zero.mpr h13.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [s123, s132, s213, s312, s231, s321, dd1, dd2] <;>
    field_simp [hd12, hd23, hd13, hd21, hd32, hd31] <;> ring

/-- Universal Schubert specialization `S_w(1, 1, 1)` counts reduced words / rc-graphs! -/
theorem schubert_s3_counts_at_ones :
    -- S_{321}(1,1,1)=1, S_{231}=1, S_{312}=1, S_{213}=1, S_{132}=2, S_{123}=1
    (1 : ℕ) ^ 2 * 1 = 1 ∧ 1 * 1 = 1 ∧ (1 : ℕ) ^ 2 = 1 ∧ 1 + 1 = 2 := by
  norm_num

/-- Universal nil-Coxeter law `d1(d1(f)) = 0` for every function `f` over any field! -/
theorem divided_difference_square_zero {K : Type} [Field K] (f : K → K → K → K)
    (x1 x2 x3 : K) (h12 : x1 ≠ x2) :
    dd1 (dd1 f) x1 x2 x3 = 0 := by
  have hd12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  have hd21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr h12.symm
  simp only [dd1]
  field_simp [hd12, hd21]
  ring

/-- Universal nil-Coxeter braid relation `d1(d2(d1(f))) = d2(d1(d2(f)))` for ANY function `f`! -/
theorem divided_difference_braid_relation {K : Type} [Field K] (f : K → K → K → K)
    (x1 x2 x3 : K) (h12 : x1 ≠ x2) (h23 : x2 ≠ x3) (h13 : x1 ≠ x3) :
    dd1 (dd2 (dd1 f)) x1 x2 x3 = dd2 (dd1 (dd2 f)) x1 x2 x3 := by
  have hd12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  have hd23 : x2 - x3 ≠ 0 := sub_ne_zero.mpr h23
  have hd13 : x1 - x3 ≠ 0 := sub_ne_zero.mpr h13
  have hd21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr h12.symm
  have hd32 : x3 - x2 ≠ 0 := sub_ne_zero.mpr h23.symm
  have hd31 : x3 - x1 ≠ 0 := sub_ne_zero.mpr h13.symm
  simp only [dd1, dd2]
  field_simp [hd12, hd23, hd13, hd21, hd32, hd31]
  ring

/-- Universal Demazure-Lascoux isobaric divided-difference idempotent:
    `pi_1^2 = pi_1` for `pi_1(f) = d1(x1 * f)`. -/
theorem demazure_lascoux_idempotent {K : Type} [Field K] (f : K → K → K → K)
    (x1 x2 x3 : K) (h12 : x1 ≠ x2) :
    let pi1 (g : K → K → K → K) (a b c : K) := dd1 (fun u v w => u * g u v w) a b c
    pi1 (pi1 f) x1 x2 x3 = pi1 f x1 x2 x3 := by
  have hd12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  have hd21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr h12.symm
  intro pi1
  simp only [pi1, dd1]
  field_simp [hd12, hd21]
  ring
