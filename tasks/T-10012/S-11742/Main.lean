import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The explicit Semaev `S_3` polynomial and its degree profile

The summation polynomial `S_3` for a short Weierstrass curve
`y² = x³ + a x + b` is the polynomial

```text
S_3(u, v, w) =
  (u - v)² w²
  - 2 ((u + v)(u v + a) + 2 b) w
  + ((u v - a)² - 4 b (u + v)).
```

This file defines it in `MvPolynomial (Fin 3) R` and proves the degree bound
`degreeOf i S_3 ≤ 2` for each variable, grounding the degree-profile
recurrence in `SemaevDegree.lean`.
-/

open MvPolynomial

namespace SemaevS3

/-- Explicit Semaev `S_3` over a commutative ring. -/
noncomputable def S3 {R : Type*} [CommRing R] (a b : R) : MvPolynomial (Fin 3) R :=
  let u : MvPolynomial (Fin 3) R := X 0
  let v : MvPolynomial (Fin 3) R := X 1
  let w : MvPolynomial (Fin 3) R := X 2
  (u - v) ^ 2 * w ^ 2
    - C (2 : R) * ((u + v) * (u * v + C a) + C (2 * b)) * w
    + ((u * v - C a) ^ 2 - C (4 * b) * (u + v))

private lemma degreeOf_neg {R : Type*} [CommRing R] {i : Fin 3}
    (p : MvPolynomial (Fin 3) R) : degreeOf i (-p) = degreeOf i p := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup, support_neg]

private lemma degreeOf_sub_le {R : Type*} [CommRing R] {i : Fin 3}
    (p q : MvPolynomial (Fin 3) R) :
    degreeOf i (p - q) ≤ max (degreeOf i p) (degreeOf i q) := by
  rw [sub_eq_add_neg]
  exact (degreeOf_add_le i p (-q)).trans
    (max_le_max le_rfl (le_of_eq (degreeOf_neg q)))

private lemma degreeOf_X_sub_X_le {R : Type*} [CommRing R] [Nontrivial R]
    (i j k : Fin 3) :
    degreeOf i (X j - X k : MvPolynomial (Fin 3) R) ≤ 1 := by
  refine (degreeOf_sub_le (R := R) (i := i) _ _).trans ?_
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [degreeOf_X]

private lemma degreeOf_X_sub_X_eq_zero_of_ne {R : Type*} [CommRing R] [Nontrivial R]
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) :
    degreeOf i (X j - X k : MvPolynomial (Fin 3) R) = 0 := by
  apply le_antisymm ?_ (Nat.zero_le _)
  refine (degreeOf_sub_le (R := R) (i := i) _ _).trans ?_
  rw [degreeOf_X_of_ne hij, degreeOf_X_of_ne hik]
  simp

private lemma degreeOf_X_add_X_le {R : Type*} [CommRing R] [Nontrivial R]
    (i j k : Fin 3) :
    degreeOf i (X j + X k : MvPolynomial (Fin 3) R) ≤ 1 := by
  refine (degreeOf_add_le i (X j) (X k)).trans ?_
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [degreeOf_X]

private lemma degreeOf_X_mul_X_of_ne {R : Type*} [CommRing R] [Nontrivial R]
    (i j k : Fin 3) (hjk : j ≠ k) :
    degreeOf i (X j * X k : MvPolynomial (Fin 3) R) ≤ 1 := by
  refine (degreeOf_mul_le i (X j) (X k)).trans ?_
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [degreeOf_X]

private lemma degreeOf_X_mul_X_eq_zero_of_ne {R : Type*} [CommRing R] [Nontrivial R]
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) :
    degreeOf i (X j * X k : MvPolynomial (Fin 3) R) = 0 := by
  apply le_antisymm ?_ (Nat.zero_le _)
  refine (degreeOf_mul_le i (X j) (X k)).trans ?_
  rw [degreeOf_X_of_ne hij, degreeOf_X_of_ne hik]

private lemma degreeOf_C_mul_le' {R : Type*} [CommRing R] {i : Fin 3}
    (c : R) (p : MvPolynomial (Fin 3) R) :
    degreeOf i (C c * p) ≤ degreeOf i p := by
  refine (degreeOf_mul_le i (C c) p).trans ?_
  simp [degreeOf_C]

private lemma degreeOf_X_mul_X_add_C_le {R : Type*} [CommRing R] [Nontrivial R]
    (a : R) (i : Fin 3) :
    degreeOf i (X 0 * X 1 + C a : MvPolynomial (Fin 3) R) ≤ 1 := by
  refine (degreeOf_add_le i (X 0 * X 1) (C a)).trans ?_
  refine max_le (degreeOf_X_mul_X_of_ne (R := R) i 0 1 (by decide)) ?_
  rw [degreeOf_C]
  omega

private lemma degreeOf_X_mul_X_sub_C_le {R : Type*} [CommRing R] [Nontrivial R]
    (a : R) (i : Fin 3) :
    degreeOf i (X 0 * X 1 - C a : MvPolynomial (Fin 3) R) ≤ 1 := by
  refine (degreeOf_sub_le (R := R) (i := i) _ _).trans ?_
  refine max_le (degreeOf_X_mul_X_of_ne (R := R) i 0 1 (by decide)) ?_
  rw [degreeOf_C]
  omega

private lemma degreeOf_term1_le {R : Type*} [CommRing R] [Nontrivial R]
    (i : Fin 3) :
    degreeOf i (((X 0 : MvPolynomial (Fin 3) R) - X 1) ^ 2 * X 2 ^ 2) ≤ 2 := by
  fin_cases i
  · refine (degreeOf_mul_le 0 _ _).trans ?_
    have hA : degreeOf (0 : Fin 3) ((X 0 - X 1 : MvPolynomial (Fin 3) R) ^ 2) ≤ 2 := by
      have h := degreeOf_pow_le (0 : Fin 3) ((X 0 - X 1 : MvPolynomial (Fin 3) R)) 2
      have hb := degreeOf_X_sub_X_le (R := R) (0 : Fin 3) 0 1
      nlinarith
    have hB : degreeOf (0 : Fin 3) ((X 2 : MvPolynomial (Fin 3) R) ^ 2) = 0 :=
      degreeOf_X_pow_of_ne 2 (by decide : (0 : Fin 3) ≠ 2)
    rw [hB]; omega
  · refine (degreeOf_mul_le 1 _ _).trans ?_
    have hA : degreeOf (1 : Fin 3) ((X 0 - X 1 : MvPolynomial (Fin 3) R) ^ 2) ≤ 2 := by
      have h := degreeOf_pow_le (1 : Fin 3) ((X 0 - X 1 : MvPolynomial (Fin 3) R)) 2
      have hb := degreeOf_X_sub_X_le (R := R) (1 : Fin 3) 0 1
      nlinarith
    have hB : degreeOf (1 : Fin 3) ((X 2 : MvPolynomial (Fin 3) R) ^ 2) = 0 :=
      degreeOf_X_pow_of_ne 2 (by decide : (1 : Fin 3) ≠ 2)
    rw [hB]; omega
  · refine (degreeOf_mul_le 2 _ _).trans ?_
    have hA : degreeOf (2 : Fin 3) ((X 0 - X 1 : MvPolynomial (Fin 3) R) ^ 2) = 0 := by
      have h := degreeOf_pow_le (2 : Fin 3) ((X 0 - X 1 : MvPolynomial (Fin 3) R)) 2
      rw [degreeOf_X_sub_X_eq_zero_of_ne (R := R) (i := 2) (j := 0) (k := 1)
        (by decide) (by decide)] at h
      simpa using h
    have hB : degreeOf (2 : Fin 3) ((X 2 : MvPolynomial (Fin 3) R) ^ 2) = 2 := by
      rw [degreeOf_X_self_pow]
    rw [hA, hB]

private lemma degreeOf_inner_le {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) (i : Fin 3) :
    degreeOf i (((X 0 + X 1 : MvPolynomial (Fin 3) R) *
      (X 0 * X 1 + C a) + C (2 * b))) ≤ 2 := by
  refine (degreeOf_add_le i _ _).trans ?_
  have hmul : degreeOf i ((X 0 + X 1 : MvPolynomial (Fin 3) R) *
      (X 0 * X 1 + C a)) ≤ 2 := by
    refine (degreeOf_mul_le i _ _).trans ?_
    have h1 := degreeOf_X_add_X_le (R := R) i 0 1
    have h2 := degreeOf_X_mul_X_add_C_le (R := R) a i
    omega
  have hC : degreeOf i (C (2 * b) : MvPolynomial (Fin 3) R) = 0 := degreeOf_C _ _
  rw [hC]
  exact max_le hmul (by omega)

private lemma degreeOf_inner_eq_zero_of_two {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) :
    degreeOf (2 : Fin 3) (((X 0 + X 1 : MvPolynomial (Fin 3) R) *
      (X 0 * X 1 + C a) + C (2 * b))) = 0 := by
  apply le_antisymm ?_ (Nat.zero_le _)
  refine (degreeOf_add_le 2 _ _).trans ?_
  have hsum0 : degreeOf (2 : Fin 3) (X 0 + X 1 : MvPolynomial (Fin 3) R) = 0 := by
    apply le_antisymm ?_ (Nat.zero_le _)
    refine (degreeOf_add_le 2 (X 0) (X 1)).trans ?_
    rw [degreeOf_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      degreeOf_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    simp
  have hprod0 : degreeOf (2 : Fin 3) (X 0 * X 1 : MvPolynomial (Fin 3) R) = 0 :=
    degreeOf_X_mul_X_eq_zero_of_ne (R := R) (i := 2) (j := 0) (k := 1)
      (by decide) (by decide)
  have hpart1 : degreeOf (2 : Fin 3) (X 0 * X 1 + C a : MvPolynomial (Fin 3) R) = 0 := by
    apply le_antisymm ?_ (Nat.zero_le _)
    refine (degreeOf_add_le 2 (X 0 * X 1) (C a)).trans ?_
    rw [hprod0, degreeOf_C]
    simp
  have hmul0 : degreeOf (2 : Fin 3) ((X 0 + X 1 : MvPolynomial (Fin 3) R) *
      (X 0 * X 1 + C a)) = 0 := by
    apply le_antisymm ?_ (Nat.zero_le _)
    refine (degreeOf_mul_le 2 _ _).trans ?_
    rw [hsum0, hpart1]
  rw [hmul0, degreeOf_C]
  simp

private lemma degreeOf_term2_le {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) (i : Fin 3) :
    degreeOf i (C (2 : R) * ((X 0 + X 1) * (X 0 * X 1 + C a) + C (2 * b)) * X 2) ≤ 2 := by
  refine (degreeOf_mul_le i (C (2 : R) * ((X 0 + X 1) * (X 0 * X 1 + C a) + C (2 * b))) (X 2)).trans ?_
  have hC : degreeOf i (C (2 : R) * ((X 0 + X 1) * (X 0 * X 1 + C a) + C (2 * b))) ≤
      degreeOf i (((X 0 + X 1 : MvPolynomial (Fin 3) R) *
        (X 0 * X 1 + C a) + C (2 * b))) :=
    degreeOf_C_mul_le' _ _
  by_cases hi2 : i = 2
  · subst i
    have hinner := degreeOf_inner_eq_zero_of_two (R := R) a b
    have hC0 : degreeOf (2 : Fin 3)
        (C (2 : R) * ((X 0 + X 1) * (X 0 * X 1 + C a) + C (2 * b))) = 0 := by
      apply le_antisymm ?_ (Nat.zero_le _)
      exact hC.trans (le_of_eq hinner)
    have hX : degreeOf (2 : Fin 3) (X 2 : MvPolynomial (Fin 3) R) = 1 := by simp
    rw [hC0, hX]
    norm_num
  · have hX : degreeOf i (X 2 : MvPolynomial (Fin 3) R) = 0 := by
      rw [degreeOf_X_of_ne hi2]
    have hinner := degreeOf_inner_le (R := R) a b i
    have hC2 : degreeOf i (C (2 : R) * ((X 0 + X 1) * (X 0 * X 1 + C a) + C (2 * b))) ≤ 2 :=
      hC.trans hinner
    rw [hX]
    omega

private lemma degreeOf_term3_le {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) (i : Fin 3) :
    degreeOf i (((X 0 * X 1 - C a) ^ 2 - C (4 * b) * (X 0 + X 1) :
      MvPolynomial (Fin 3) R)) ≤ 2 := by
  refine (degreeOf_sub_le (R := R) (i := i) _ _).trans ?_
  have hsq : degreeOf i ((X 0 * X 1 - C a : MvPolynomial (Fin 3) R) ^ 2) ≤ 2 := by
    have h := degreeOf_pow_le i (X 0 * X 1 - C a : MvPolynomial (Fin 3) R) 2
    have hb := degreeOf_X_mul_X_sub_C_le (R := R) a i
    nlinarith
  have hlin : degreeOf i (C (4 * b : R) * (X 0 + X 1) : MvPolynomial (Fin 3) R) ≤ 1 := by
    refine (degreeOf_C_mul_le' (R := R) (4 * b) _).trans ?_
    exact degreeOf_X_add_X_le (R := R) i 0 1
  exact max_le hsq (le_trans hlin (by norm_num))

/-- Each variable has degree at most `2` in the explicit Semaev polynomial `S3`. -/
theorem degreeOf_S3_le_two {R : Type*} [CommRing R] [Nontrivial R] (a b : R)
    (i : Fin 3) : degreeOf i (S3 a b) ≤ 2 := by
  classical
  unfold S3
  dsimp only
  set T1 : MvPolynomial (Fin 3) R :=
    ((X 0 : MvPolynomial (Fin 3) R) - X 1) ^ 2 * X 2 ^ 2
  set T2 : MvPolynomial (Fin 3) R :=
    C (2 : R) * ((X 0 + X 1) * (X 0 * X 1 + C a) + C (2 * b)) * X 2
  set T3 : MvPolynomial (Fin 3) R :=
    ((X 0 * X 1 - C a) ^ 2 - C (4 * b) * (X 0 + X 1) : MvPolynomial (Fin 3) R)
  have hT1 : degreeOf i T1 ≤ 2 := degreeOf_term1_le (R := R) i
  have hT2 : degreeOf i T2 ≤ 2 := degreeOf_term2_le (R := R) a b i
  have hT3 : degreeOf i T3 ≤ 2 := degreeOf_term3_le (R := R) a b i
  refine (degreeOf_add_le i (T1 - T2) T3).trans ?_
  have h12 : degreeOf i (T1 - T2) ≤ 2 := by
    refine (degreeOf_sub_le (R := R) (i := i) T1 T2).trans ?_
    exact max_le hT1 hT2
  exact max_le h12 hT3

private lemma totalDegree_neg' {R : Type*} [CommRing R] (p : MvPolynomial (Fin 3) R) :
    (-p).totalDegree = p.totalDegree := by
  simp [MvPolynomial.totalDegree, support_neg]

private lemma totalDegree_sub_le {R : Type*} [CommRing R]
    (p q : MvPolynomial (Fin 3) R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (totalDegree_add p (-q)).trans (max_le_max le_rfl (le_of_eq (totalDegree_neg' q)))

private lemma totalDegree_C_mul_le' {R : Type*} [CommRing R] (c : R)
    (p : MvPolynomial (Fin 3) R) :
    (C c * p).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul (C c) p).trans ?_
  rw [totalDegree_C]
  omega

private lemma totalDegree_term1_le {R : Type*} [CommRing R] [Nontrivial R] :
    (((X 0 : MvPolynomial (Fin 3) R) - X 1) ^ 2 * X 2 ^ 2).totalDegree ≤ 4 := by
  refine (totalDegree_mul _ _).trans ?_
  have hA : ((X 0 - X 1 : MvPolynomial (Fin 3) R) ^ 2).totalDegree ≤ 2 := by
    have h := totalDegree_pow (X 0 - X 1 : MvPolynomial (Fin 3) R) 2
    have hbase : (X 0 - X 1 : MvPolynomial (Fin 3) R).totalDegree ≤ 1 := by
      refine (totalDegree_sub_le _ _).trans ?_
      simp [totalDegree_X]
    nlinarith
  have hB : ((X 2 : MvPolynomial (Fin 3) R) ^ 2).totalDegree = 2 := by simp
  omega

private lemma totalDegree_term2_le {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) :
    (C (2 : R) * ((X 0 + X 1) * (X 0 * X 1 + C a) + C (2 * b)) * X 2 :
      MvPolynomial (Fin 3) R).totalDegree ≤ 4 := by
  refine (totalDegree_mul _ _).trans ?_
  have hC : (C (2 : R) * ((X 0 + X 1) * (X 0 * X 1 + C a) + C (2 * b)) :
      MvPolynomial (Fin 3) R).totalDegree ≤
      (((X 0 + X 1) * (X 0 * X 1 + C a) + C (2 * b)) : MvPolynomial (Fin 3) R).totalDegree :=
    totalDegree_C_mul_le' _ _
  have hinner : (((X 0 + X 1) * (X 0 * X 1 + C a) + C (2 * b)) :
      MvPolynomial (Fin 3) R).totalDegree ≤ 3 := by
    refine (totalDegree_add _ _).trans ?_
    have hmul : ((X 0 + X 1 : MvPolynomial (Fin 3) R) * (X 0 * X 1 + C a)).totalDegree ≤ 3 := by
      refine (totalDegree_mul _ _).trans ?_
      have h1 : (X 0 + X 1 : MvPolynomial (Fin 3) R).totalDegree ≤ 1 := by
        refine (totalDegree_add _ _).trans ?_
        simp [totalDegree_X]
      have h2 : (X 0 * X 1 + C a : MvPolynomial (Fin 3) R).totalDegree ≤ 2 := by
        refine (totalDegree_add _ _).trans ?_
        have hm : (X 0 * X 1 : MvPolynomial (Fin 3) R).totalDegree ≤ 2 := by
          refine (totalDegree_mul _ _).trans ?_
          simp [totalDegree_X]
        rw [totalDegree_C]
        exact max_le hm (by omega)
      omega
    rw [totalDegree_C]
    exact max_le hmul (by omega)
  have hX : (X 2 : MvPolynomial (Fin 3) R).totalDegree = 1 := by simp
  omega

private lemma totalDegree_term3_le {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) :
    (((X 0 * X 1 - C a) ^ 2 - C (4 * b) * (X 0 + X 1) :
      MvPolynomial (Fin 3) R)).totalDegree ≤ 4 := by
  refine (totalDegree_sub_le _ _).trans ?_
  have hsq : ((X 0 * X 1 - C a : MvPolynomial (Fin 3) R) ^ 2).totalDegree ≤ 4 := by
    have h := totalDegree_pow (X 0 * X 1 - C a : MvPolynomial (Fin 3) R) 2
    have hbase : (X 0 * X 1 - C a : MvPolynomial (Fin 3) R).totalDegree ≤ 2 := by
      refine (totalDegree_sub_le _ _).trans ?_
      have hm : (X 0 * X 1 : MvPolynomial (Fin 3) R).totalDegree ≤ 2 := by
        refine (totalDegree_mul _ _).trans ?_
        simp [totalDegree_X]
      rw [totalDegree_C]
      exact max_le hm (by omega)
    nlinarith
  have hlin : (C (4 * b : R) * (X 0 + X 1) : MvPolynomial (Fin 3) R).totalDegree ≤ 1 := by
    refine (totalDegree_C_mul_le' _ _).trans ?_
    refine (totalDegree_add _ _).trans ?_
    simp [totalDegree_X]
  exact max_le hsq (le_trans hlin (by norm_num))

/-- The total degree of the explicit Semaev `S3` is at most `4`. -/
theorem totalDegree_S3_le_four {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (S3 a b).totalDegree ≤ 4 := by
  classical
  unfold S3
  dsimp only
  set T1 : MvPolynomial (Fin 3) R :=
    ((X 0 : MvPolynomial (Fin 3) R) - X 1) ^ 2 * X 2 ^ 2
  set T2 : MvPolynomial (Fin 3) R :=
    C (2 : R) * ((X 0 + X 1) * (X 0 * X 1 + C a) + C (2 * b)) * X 2
  set T3 : MvPolynomial (Fin 3) R :=
    ((X 0 * X 1 - C a) ^ 2 - C (4 * b) * (X 0 + X 1) : MvPolynomial (Fin 3) R)
  have h1 : T1.totalDegree ≤ 4 := totalDegree_term1_le (R := R)
  have h2 : T2.totalDegree ≤ 4 := totalDegree_term2_le (R := R) a b
  have h3 : T3.totalDegree ≤ 4 := totalDegree_term3_le (R := R) a b
  refine (totalDegree_add (T1 - T2) T3).trans ?_
  have h12 : (T1 - T2).totalDegree ≤ 4 := by
    refine (totalDegree_sub_le T1 T2).trans ?_
    exact max_le h1 h2
  exact max_le h12 h3


/-- `S_3` is invariant under swapping the first two variables. -/
theorem rename_swap01 {R : Type*} [CommRing R] (a b : R) :
    (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1) (S3 a b)) = S3 a b := by
  unfold S3
  have h0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have h1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
  have h2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, rename_X, rename_C, h0, h1, h2]
  ring

/-- `S_3` is invariant under swapping the last two variables. -/
theorem rename_swap12 {R : Type*} [CommRing R] (a b : R) :
    (MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2) (S3 a b)) = S3 a b := by
  unfold S3
  have h0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have h1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have h2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, rename_X, rename_C, h0, h1, h2]
  ring

/-- `S_3` is invariant under swapping the first and third variables. -/
theorem rename_swap02 {R : Type*} [CommRing R] (a b : R) :
    (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) (S3 a b)) = S3 a b := by
  unfold S3
  have h0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have h1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have h2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, rename_X, rename_C, h0, h1, h2]
  ring


/-! ## Evaluation and the point-sum vanishing criterion -/

/-- Direct scalar evaluation of the explicit Semaev `S_3` polynomial. -/
def S3eval {R : Type*} [CommRing R] (a b u v w : R) : R :=
  (u - v) ^ 2 * w ^ 2
    - 2 * ((u + v) * (u * v + a) + 2 * b) * w
    + ((u * v - a) ^ 2 - 4 * b * (u + v))

theorem eval_S3 {R : Type*} [CommRing R] (a b u v w : R) :
    MvPolynomial.eval ![u, v, w] (S3 a b) = S3eval a b u v w := by
  unfold S3 S3eval
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

/-- For points `(u, y₁)` and `(v, y₂)` on `y² = x³ + a x + b` with `u ≠ v`,
the evaluated `S_3(u,v,w)` factors as `(u - v)²` times the product of
`w` minus the two addition-law `x`-coordinates (for `P + Q` and `P - Q`). -/
theorem S3eval_factor {F : Type*} [Field F] (a b u v y1 y2 w : F)
    (hP : y1 ^ 2 = u ^ 3 + a * u + b)
    (hQ : y2 ^ 2 = v ^ 3 + a * v + b)
    (hx : u ≠ v) :
    S3eval a b u v w =
      (u - v) ^ 2 *
        (w - (((y2 - y1) / (v - u)) ^ 2 - u - v)) *
        (w - (((-y2 - y1) / (v - u)) ^ 2 - u - v)) := by
  -- The algebraic core: both candidate `x`-coordinates are roots of the
  -- quadratic in `w`.
  have hcore : ∀ (y2' : F), y2' ^ 2 = v ^ 3 + a * v + b →
      S3eval a b u v w =
        (u - v) ^ 2 *
          (w - (((y2' - y1) / (v - u)) ^ 2 - u - v)) *
          (w - (((-y2' - y1) / (v - u)) ^ 2 - u - v)) := by
    intro y2' hQ'
    set mp := (y2' - y1) / (v - u)
    set mm := (-y2' - y1) / (v - u)
    set xp := mp ^ 2 - u - v
    set xm := mm ^ 2 - u - v
    have hvu : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hvupow : (v - u) ^ 2 ≠ 0 := pow_ne_zero 2 hvu
    have hy1y2 : y1 ^ 2 - y2' ^ 2 = (u - v) * (u ^ 2 + u * v + v ^ 2 + a) := by
      rw [hP, hQ']
      ring
    have hmp_sum : (u - v) ^ 2 * (mp ^ 2 + mm ^ 2) = 2 * (y1 ^ 2 + y2' ^ 2) := by
      dsimp [mp, mm]
      field_simp [hvupow]
      ring
    have hmp_prod : (u - v) * (mp * mm) = u ^ 2 + u * v + v ^ 2 + a := by
      dsimp [mp, mm]
      field_simp [hvu]
      linear_combination (u - v) * hy1y2
    have h1 : (u - v) ^ 2 * (xp + xm) =
        2 * ((u + v) * (u * v + a) + 2 * b) := by
      dsimp [xp, xm]
      have hsum_y : y1 ^ 2 + y2' ^ 2 =
          u ^ 3 + v ^ 3 + a * (u + v) + 2 * b := by
        rw [hP, hQ']; ring
      calc (u - v) ^ 2 * (mp ^ 2 - u - v + (mm ^ 2 - u - v))
          = (u - v) ^ 2 * (mp ^ 2 + mm ^ 2) - 2 * (u - v) ^ 2 * (u + v) := by ring
        _ = 2 * (y1 ^ 2 + y2' ^ 2) - 2 * (u - v) ^ 2 * (u + v) := by rw [hmp_sum]
        _ = 2 * ((u + v) * (u * v + a) + 2 * b) := by rw [hsum_y]; ring
    have h2 : (u - v) ^ 2 * (xp * xm) =
        (u * v - a) ^ 2 - 4 * b * (u + v) := by
      dsimp [xp, xm]
      have hsum_y : y1 ^ 2 + y2' ^ 2 =
          u ^ 3 + v ^ 3 + a * (u + v) + 2 * b := by
        rw [hP, hQ']; ring
      have hsquareprod : (u - v) ^ 2 * (mp ^ 2 * mm ^ 2) =
          (u ^ 2 + u * v + v ^ 2 + a) ^ 2 := by
        have := congrArg (fun z => z ^ 2) hmp_prod
        ring_nf at this ⊢
        exact this
      calc (u - v) ^ 2 * ((mp ^ 2 - u - v) * (mm ^ 2 - u - v))
          = (u - v) ^ 2 * (mp ^ 2 * mm ^ 2) -
              (u + v) * ((u - v) ^ 2 * (mp ^ 2 + mm ^ 2)) +
              (u - v) ^ 2 * (u + v) ^ 2 := by ring
        _ = (u ^ 2 + u * v + v ^ 2 + a) ^ 2 -
              2 * (u + v) * (y1 ^ 2 + y2' ^ 2) +
              (u - v) ^ 2 * (u + v) ^ 2 := by
            rw [hsquareprod, hmp_sum]
            ring
        _ = (u * v - a) ^ 2 - 4 * b * (u + v) := by rw [hsum_y]; ring
    unfold S3eval
    rw [show (u - v) ^ 2 * w ^ 2 -
        2 * ((u + v) * (u * v + a) + 2 * b) * w +
        ((u * v - a) ^ 2 - 4 * b * (u + v)) =
        (u - v) ^ 2 * w ^ 2 - ((u - v) ^ 2 * (xp + xm)) * w +
        ((u - v) ^ 2 * (xp * xm)) by rw [h1, h2]]
    ring
  simpa using hcore y2 hQ

/-- The `P + Q` addition-law `x`-coordinate always makes `S_3` vanish. -/
theorem S3eval_add_zero {F : Type*} [Field F] (a b u v y1 y2 : F)
    (hP : y1 ^ 2 = u ^ 3 + a * u + b)
    (hQ : y2 ^ 2 = v ^ 3 + a * v + b)
    (hx : u ≠ v) :
    S3eval a b u v (((y2 - y1) / (v - u)) ^ 2 - u - v) = 0 := by
  rw [S3eval_factor a b u v y1 y2 _ hP hQ hx]
  ring

/-- The tangent (doubling) `x`-coordinate makes `S_3(u,u,w)` vanish in odd
characteristic. -/
theorem S3eval_double_zero {F : Type*} [Field F] (a b x y : F)
    (h2 : (2 : F) ≠ 0) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + a * x + b) :
    S3eval a b x x (((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x) = 0 := by
  have h4 : (4 : F) ≠ 0 := by
    have h42 : (4 : F) = 2 * 2 := by norm_num
    rw [h42]
    exact mul_ne_zero h2 h2
  have hden : (4 : F) * y ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hy)
  have hw : ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x =
      ((3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2) / (4 * y ^ 2) := by
    field_simp [h2, h4, hy]
    ring
  rw [hw]
  have hS3 : S3eval a b x x (((3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2) / (4 * y ^ 2))
      = (-4 * (x * (x ^ 2 + a) + b) *
          ((3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2) +
          ((x ^ 2 - a) ^ 2 - 8 * b * x) * (4 * y ^ 2)) / (4 * y ^ 2) := by
    unfold S3eval
    field_simp [hden]
    ring
  rw [hS3]
  have hnum : -4 * (x * (x ^ 2 + a) + b) *
        ((3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2) +
        ((x ^ 2 - a) ^ 2 - 8 * b * x) * (4 * y ^ 2) = 0 := by
    linear_combination (norm := ring_nf) (4 * (3 * x ^ 2 + a) ^ 2) * hcurve
  rw [hnum, zero_div]

/-- The `P - Q` addition-law `x`-coordinate also makes `S_3` vanish. -/
theorem S3eval_sub_zero {F : Type*} [Field F] (a b u v y1 y2 : F)
    (hP : y1 ^ 2 = u ^ 3 + a * u + b)
    (hQ : y2 ^ 2 = v ^ 3 + a * v + b)
    (hx : u ≠ v) :
    S3eval a b u v (((-y2 - y1) / (v - u)) ^ 2 - u - v) = 0 := by
  rw [S3eval_factor a b u v y1 y2 _ hP hQ hx]
  ring

/-- **Point-sum vanishing criterion for `S_3`.**  If `P=(u,y₁)` and
`Q=(v,y₂)` are affine points on a short Weierstrass curve with `u ≠ v`, then
`S_3(u,v,w)=0` exactly when `w` is the addition-law `x`-coordinate of `P + Q`
or of `P - Q`. -/
theorem S3eval_eq_zero_iff {F : Type*} [Field F] (a b u v y1 y2 w : F)
    (hP : y1 ^ 2 = u ^ 3 + a * u + b)
    (hQ : y2 ^ 2 = v ^ 3 + a * v + b)
    (hx : u ≠ v) :
    S3eval a b u v w = 0 ↔
      w = ((y2 - y1) / (v - u)) ^ 2 - u - v ∨
      w = ((-y2 - y1) / (v - u)) ^ 2 - u - v := by
  rw [S3eval_factor a b u v y1 y2 w hP hQ hx, mul_assoc]
  have hfac : (u - v) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  constructor
  · intro hzero
    have hprod : (w - (((y2 - y1) / (v - u)) ^ 2 - u - v)) *
        (w - (((-y2 - y1) / (v - u)) ^ 2 - u - v)) = 0 := by
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h hfac
      · exact h
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  · rintro (rfl | rfl) <;> ring

/-- Scalar evaluation of `S_3` is symmetric in the first two coordinates. -/
theorem S3eval_swap01 {R : Type*} [CommRing R] (a b u v w : R) :
    S3eval a b u v w = S3eval a b v u w := by
  unfold S3eval; ring

/-- Scalar evaluation of `S_3` is symmetric in the last two coordinates. -/
theorem S3eval_swap12 {R : Type*} [CommRing R] (a b u v w : R) :
    S3eval a b u v w = S3eval a b u w v := by
  unfold S3eval; ring

/-- Scalar evaluation of `S_3` is symmetric in the first and last coordinates. -/
theorem S3eval_swap02 {R : Type*} [CommRing R] (a b u v w : R) :
    S3eval a b u v w = S3eval a b w v u := by
  unfold S3eval; ring

/-- The third variable of the explicit `S_3` polynomial has exact degree `2`
over any nontrivial commutative ring. -/
theorem degreeOf_S3_three_eq_two {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    degreeOf (2 : Fin 3) (S3 a b) = 2 := by
  classical
  unfold S3
  dsimp only
  set T1 : MvPolynomial (Fin 3) R :=
    ((X 0 : MvPolynomial (Fin 3) R) - X 1) ^ 2 * X 2 ^ 2
  set T2 : MvPolynomial (Fin 3) R :=
    C (2 : R) * ((X 0 + X 1) * (X 0 * X 1 + C a) + C (2 * b)) * X 2
  set T3 : MvPolynomial (Fin 3) R :=
    ((X 0 * X 1 - C a) ^ 2 - C (4 * b) * (X 0 + X 1) : MvPolynomial (Fin 3) R)
  have hbase_ne : ((X 0 - X 1 : MvPolynomial (Fin 3) R) ^ 2) ≠ 0 := by
    intro hzero
    let e : Fin 3 → R := fun i => if i = 0 then 1 else 0
    have heval := congrArg (MvPolynomial.eval e) hzero
    simp [e, MvPolynomial.eval_X] at heval
  have hbase_deg : degreeOf (2 : Fin 3) ((X 0 - X 1 : MvPolynomial (Fin 3) R) ^ 2) = 0 := by
    apply le_antisymm ?_ (Nat.zero_le _)
    have h0 : degreeOf (2 : Fin 3) (X 0 - X 1 : MvPolynomial (Fin 3) R) = 0 :=
      degreeOf_X_sub_X_eq_zero_of_ne (R := R) (i := 2) (j := 0) (k := 1)
        (by decide) (by decide)
    have h := degreeOf_pow_le (2 : Fin 3) (X 0 - X 1 : MvPolynomial (Fin 3) R) 2
    rw [h0] at h
    simpa using h
  have hT1 : degreeOf (2 : Fin 3) T1 = 2 := by
    rw [show T1 = ((X 0 - X 1 : MvPolynomial (Fin 3) R) ^ 2) * X 2 ^ 2 from rfl]
    rw [degreeOf_mul_X_self_pow_eq_add_of_ne_zero (2 : Fin 3) 2 hbase_ne, hbase_deg]
  have hinner0 : degreeOf (2 : Fin 3)
      (((X 0 + X 1 : MvPolynomial (Fin 3) R) * (X 0 * X 1 + C a) + C (2 * b))) = 0 :=
    degreeOf_inner_eq_zero_of_two a b
  have hC0 : degreeOf (2 : Fin 3)
      (C (2 : R) * ((X 0 + X 1 : MvPolynomial (Fin 3) R) *
        (X 0 * X 1 + C a) + C (2 * b))) = 0 := by
    apply le_antisymm ?_ (Nat.zero_le _)
    exact (degreeOf_C_mul_le' (R := R) (2 : R) _).trans (le_of_eq hinner0)
  have hT2 : degreeOf (2 : Fin 3) T2 ≤ 1 := by
    have h := degreeOf_mul_X_self (2 : Fin 3)
      (C (2 : R) * ((X 0 + X 1 : MvPolynomial (Fin 3) R) *
        (X 0 * X 1 + C a) + C (2 * b)))
    rw [hC0] at h
    simpa [T2] using h
  have hT3 : degreeOf (2 : Fin 3) T3 = 0 := by
    apply le_antisymm ?_ (Nat.zero_le _)
    refine (degreeOf_sub_le (R := R) (i := (2 : Fin 3)) _ _).trans ?_
    apply max_le
    · have hXprod0 : degreeOf (2 : Fin 3) (X 0 * X 1 : MvPolynomial (Fin 3) R) = 0 :=
        degreeOf_X_mul_X_eq_zero_of_ne (R := R) (i := 2) (j := 0) (k := 1)
          (by decide) (by decide)
      have hbase : degreeOf (2 : Fin 3) (X 0 * X 1 - C a : MvPolynomial (Fin 3) R) = 0 := by
        apply le_antisymm ?_ (Nat.zero_le _)
        refine (degreeOf_sub_le (R := R) (i := (2 : Fin 3)) _ _).trans ?_
        rw [hXprod0, degreeOf_C]
        simp
      have h := degreeOf_pow_le (2 : Fin 3) (X 0 * X 1 - C a : MvPolynomial (Fin 3) R) 2
      rw [hbase] at h
      simpa using h
    · have hsum0 : degreeOf (2 : Fin 3) (X 0 + X 1 : MvPolynomial (Fin 3) R) = 0 := by
        apply le_antisymm ?_ (Nat.zero_le _)
        refine (degreeOf_add_le (2 : Fin 3) (X 0) (X 1)).trans ?_
        rw [degreeOf_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
          degreeOf_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
        simp
      exact (degreeOf_C_mul_le' (R := R) (4 * b) _).trans (le_of_eq hsum0)
  have h12 : degreeOf (2 : Fin 3) (T1 - T2) = 2 := by
    have hneg : degreeOf (2 : Fin 3) (-T2) = degreeOf (2 : Fin 3) T2 := by
      rw [degreeOf_eq_sup, degreeOf_eq_sup, support_neg]
    rw [sub_eq_add_neg]
    rw [degreeOf_add_eq_of_degreeOf_lt]
    · exact hT1
    · rw [hneg, hT1]
      exact lt_of_le_of_lt hT2 (by norm_num : (1 : ℕ) < 2)
  have h123 : degreeOf (2 : Fin 3) ((T1 - T2) + T3) = 2 := by
    rw [degreeOf_add_eq_of_degreeOf_lt]
    · exact h12
    · rw [h12, hT3]
      norm_num
  simpa [h12, hT3] using h123

end SemaevS3

open MvPolynomial Polynomial

namespace SemaevRec

def embP (n : ℕ) : Fin (n + 3) → Option (Fin (n + 4)) :=
  fun i => if i.val = 0 then none else some ⟨i.val, by omega⟩

def embN (n : ℕ) : Fin 3 → Option (Fin (n + 4))
  | 0 => some ⟨n + 3, by omega⟩
  | 1 => some 0
  | _ => none

lemma embP_injective (n : ℕ) : Function.Injective (embP n) := by
  intro a b h
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
  · exact Fin.ext (by omega)
  · simp [embP, ha, hb] at h
  · simp [embP, ha, hb] at h
  · simp only [embP, ha, hb, ite_false, Option.some.injEq] at h
    exact Fin.ext (by simpa using congrArg Fin.val h)

lemma embN_injective (n : ℕ) : Function.Injective (embN n) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [embN] at h ⊢

lemma some_zero_notMem_range_embP (n : ℕ) :
    (some (0 : Fin (n + 4)) : Option (Fin (n + 4))) ∉ Set.range (embP n) := by
  rintro ⟨a, ha⟩
  by_cases h : a.val = 0
  · simp [embP, h] at ha
  · simp [embP, h] at ha

lemma some_last_notMem_range_embP (n : ℕ) :
    (some (⟨n + 3, by omega⟩ : Fin (n + 4)) : Option (Fin (n + 4))) ∉ Set.range (embP n) := by
  rintro ⟨a, ha⟩
  by_cases h : a.val = 0
  · simp [embP, h] at ha
  · simp [embP, h] at ha
    have := a.isLt
    omega

lemma some_notMem_range_embN (n : ℕ) {i : Fin (n + 4)} (hi : i.val ≠ 0) (hlast : i.val ≠ n + 3) :
    (some i : Option (Fin (n + 4))) ∉ Set.range (embN n) := by
  rintro ⟨a, ha⟩
  fin_cases a <;> simp [embN] at ha
  · have := congrArg Fin.val ha
    simp at this
    exact hlast this.symm
  · have := congrArg Fin.val ha
    simp at this
    exact hi this.symm

noncomputable def S (n : ℕ) {R : Type*} [CommRing R] (a b : R) :
    MvPolynomial (Fin (n + 3)) R :=
  match n with
  | 0 => SemaevS3.S3 a b
  | k + 1 =>
      let f : (MvPolynomial (Fin (k + 4)) R)[X] :=
        optionEquivLeft R (Fin (k + 4)) (rename (embP k) (S k a b))
      let g : (MvPolynomial (Fin (k + 4)) R)[X] :=
        optionEquivLeft R (Fin (k + 4)) (rename (embN k) (SemaevS3.S3 a b))
      resultant f g

lemma degreeOf_coeff_optionEquivLeft_le {R : Type*} [CommRing R] {S1 : Type*}
    (p : MvPolynomial (Option S1) R) (k : ℕ) (a : S1) :
    degreeOf a ((optionEquivLeft R S1 p).coeff k) ≤ degreeOf (some a) p := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup, Finset.sup_le_iff]
  intro m hm
  have hmem : m.optionElim k ∈ p.support :=
    (mem_support_coeff_optionEquivLeft (R := R) (f := p) (i := k) (m := m)).mp hm
  have hval : m a = (m.optionElim k) (some a) := (Finsupp.optionElim_apply_some k m a).symm
  rw [hval]
  exact Finset.le_sup (f := fun g : Option S1 →₀ ℕ => g (some a)) hmem

lemma degreeOf_rename_eq_zero_of_notMem_range {R : Type*} [CommRing R]
    {σ τ : Type*} [DecidableEq τ] {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ R) {j : τ} (hj : j ∉ Set.range f) :
    degreeOf j (rename f p) = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  rw [degreeOf_eq_sup, Finset.sup_le_iff]
  intro m hm
  rw [support_rename_of_injective hf] at hm
  obtain ⟨m0, _, rfl⟩ := Finset.mem_image.mp hm
  rw [Finsupp.mapDomain_of_notMem_range _ _ hj]

lemma degreeOf_resultant_le {R : Type*} [CommRing R] {τ : Type*} (i : τ)
    (f g : (MvPolynomial τ R)[X]) (m n df dg : ℕ)
    (hf : ∀ k, degreeOf i (f.coeff k) ≤ df)
    (hg : ∀ k, degreeOf i (g.coeff k) ≤ dg) :
    degreeOf i (resultant f g m n) ≤ m * dg + n * df := by
  rw [resultant, Matrix.det_apply']
  refine (degreeOf_sum_le i Finset.univ _).trans ?_
  rw [Finset.sup_le_iff]
  intro π _
  have hprod : degreeOf i (∏ j : Fin (m + n), sylvester f g m n (π j) j) ≤ m * dg + n * df := by
    rw [Fin.prod_univ_add]
    have hl : degreeOf i (∏ j : Fin m, sylvester f g m n (π (Fin.castAdd n j)) (Fin.castAdd n j)) ≤ m * dg := by
      refine (degreeOf_prod_le i Finset.univ _).trans ?_
      calc ∑ j : Fin m, degreeOf i (sylvester f g m n (π (Fin.castAdd n j)) (Fin.castAdd n j))
          ≤ ∑ _j : Fin m, dg := by
            refine Finset.sum_le_sum ?_
            intro j _
            unfold sylvester; simp only [Matrix.of_apply, Fin.addCases_left]; split_ifs
            · exact hg _
            · simp
        _ = m * dg := by simp
    have hr : degreeOf i (∏ j : Fin n, sylvester f g m n (π (Fin.natAdd m j)) (Fin.natAdd m j)) ≤ n * df := by
      refine (degreeOf_prod_le i Finset.univ _).trans ?_
      calc ∑ j : Fin n, degreeOf i (sylvester f g m n (π (Fin.natAdd m j)) (Fin.natAdd m j))
          ≤ ∑ _j : Fin n, df := by
            refine Finset.sum_le_sum ?_
            intro j _
            unfold sylvester; simp only [Matrix.of_apply, Fin.addCases_right]; split_ifs
            · exact hf _
            · simp
        _ = n * df := by simp
    exact (degreeOf_mul_le i _ _).trans (by omega)
  have hs : degreeOf i ((↑↑(Equiv.Perm.sign π) : MvPolynomial τ R) *
      ∏ j : Fin (m + n), sylvester f g m n (π j) j) ≤ degreeOf i
      (∏ j : Fin (m + n), sylvester f g m n (π j) j) := by
    refine (degreeOf_mul_le i _ _).trans ?_
    have hc : degreeOf i ((↑↑(Equiv.Perm.sign π) : MvPolynomial τ R)) ≤ 0 := by
      have : ((↑↑(Equiv.Perm.sign π) : MvPolynomial τ R)) =
          MvPolynomial.C (↑↑(Equiv.Perm.sign π) : R) := by simp
      rw [this, degreeOf_C]
    omega
  exact hs.trans hprod

private lemma totalDegree_scalar_le_zero {R : Type*} [CommRing R] {τ : Type*} (k : ℤ) :
    totalDegree ((k : ℤ) : MvPolynomial τ R) ≤ 0 := by
  have : ((k : ℤ) : MvPolynomial τ R) = MvPolynomial.C (k : R) := by simp
  rw [this, totalDegree_C]
private lemma sum_sylvester_indices (m n : ℕ) (π : Equiv.Perm (Fin (m + n)))
    (hleft : ∀ j : Fin m, j.val ≤ (π (Fin.castAdd n j)).val)
    (hright : ∀ j : Fin n, j.val ≤ (π (Fin.natAdd m j)).val) :
    (∑ j : Fin m, ((π (Fin.castAdd n j)).val - j.val)) +
      (∑ j : Fin n, ((π (Fin.natAdd m j)).val - j.val)) = m * n := by
  have hleft_sum : (∑ j : Fin m, ((π (Fin.castAdd n j)).val - j.val)) +
      ∑ j : Fin m, j.val = ∑ j : Fin m, (π (Fin.castAdd n j)).val := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hleft j)
  have hright_sum : (∑ j : Fin n, ((π (Fin.natAdd m j)).val - j.val)) +
      ∑ j : Fin n, j.val = ∑ j : Fin n, (π (Fin.natAdd m j)).val := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hright j)
  have hrows : (∑ j : Fin m, (π (Fin.castAdd n j)).val) +
      (∑ j : Fin n, (π (Fin.natAdd m j)).val) = ∑ i : Fin (m+n), i.val := by
    calc (∑ j : Fin m, (π (Fin.castAdd n j)).val) +
        (∑ j : Fin n, (π (Fin.natAdd m j)).val)
        = ∑ i : Fin (m+n), (π i).val := by
          rw [← Fin.sum_univ_add (f := fun i : Fin (m+n) => (π i).val)]
      _ = ∑ i : Fin (m+n), i.val :=
        Equiv.sum_comp π (fun i : Fin (m+n) => i.val)
  have hcols : (∑ j : Fin m, (Fin.castAdd n j : Fin (m+n)).val) +
      (∑ j : Fin n, (Fin.natAdd m j : Fin (m+n)).val) = ∑ i : Fin (m+n), i.val := by
    rw [← Fin.sum_univ_add (f := fun i : Fin (m+n) => i.val)]
  simp_rw [show ∀ j : Fin m, (Fin.castAdd n j : Fin (m+n)).val = j.val from fun j => rfl,
    show ∀ j : Fin n, (Fin.natAdd m j : Fin (m+n)).val = m + j.val from fun j => rfl] at hcols
  have hrightsplit : (∑ j : Fin n, (m + j.val)) =
      n * m + ∑ j : Fin n, j.val := by
    rw [Finset.sum_add_distrib]
    simp [mul_comm]
  rw [hrightsplit] at hcols
  have hcols' : (∑ i : Fin (m+n), i.val) =
      (∑ j : Fin m, j.val) + (∑ j : Fin n, j.val) + n * m := by
    rw [← hcols]
    grind
  have hsumk : (∑ j : Fin m, ((π (Fin.castAdd n j)).val - j.val)) +
      (∑ j : Fin n, ((π (Fin.natAdd m j)).val - j.val)) +
      ((∑ j : Fin m, j.val) + ∑ j : Fin n, j.val) =
      (∑ j : Fin m, (π (Fin.castAdd n j)).val) +
        (∑ j : Fin n, (π (Fin.natAdd m j)).val) := by
    calc _ = ((∑ j : Fin m, ((π (Fin.castAdd n j)).val - j.val)) +
          ∑ j : Fin m, j.val) +
        ((∑ j : Fin n, ((π (Fin.natAdd m j)).val - j.val)) +
          ∑ j : Fin n, j.val) := by ring
      _ = _ := by rw [hleft_sum, hright_sum]
  have hcancel : (∑ j : Fin m, ((π (Fin.castAdd n j)).val - j.val)) +
      (∑ j : Fin n, ((π (Fin.natAdd m j)).val - j.val)) +
      ((∑ j : Fin m, j.val) + ∑ j : Fin n, j.val) =
      ((∑ j : Fin m, j.val) + ∑ j : Fin n, j.val) + n * m := by
    rw [hsumk, hrows, hcols']
  rw [mul_comm m n]
  omega

-- try weighted resultant lemma
theorem totalDegree_resultant_le_weighted {R : Type*} [CommRing R] {τ : Type*}
    (f g : (MvPolynomial τ R)[X]) (m n Df Dg : ℕ)
    (hf : ∀ k ≤ m, MvPolynomial.totalDegree (f.coeff k) + k ≤ Df)
    (hg : ∀ k ≤ n, MvPolynomial.totalDegree (g.coeff k) + k ≤ Dg) :
    MvPolynomial.totalDegree (Polynomial.resultant f g m n) ≤
      m * Dg + n * Df - m * n := by
  -- extract nonneg dg>=n from hg n le_rfl
  have hDg : n ≤ Dg := by
    have := hg n le_rfl
    omega
  have hmn : m * n ≤ m * Dg := Nat.mul_le_mul_left m hDg
  rw [Polynomial.resultant, Matrix.det_apply']
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro π _hπ
  have hprod_bound : MvPolynomial.totalDegree
      (∏ j : Fin (m + n), Polynomial.sylvester f g m n (π j) j) ≤
      m * Dg + n * Df - m * n := by
    by_cases hlc : ∀ j : Fin m,
        (π (Fin.castAdd n j)).val ∈ Set.Icc j.val (j.val + n)
    · by_cases hrc : ∀ j : Fin n,
          (π (Fin.natAdd m j)).val ∈ Set.Icc j.val (j.val + m)
      · have hleft_ineq : ∀ j : Fin m, j.val ≤ (π (Fin.castAdd n j)).val :=
          fun j => (hlc j).1
        have hright_ineq : ∀ j : Fin n, j.val ≤ (π (Fin.natAdd m j)).val :=
          fun j => (hrc j).1
        have hentry_left : ∀ j : Fin m,
            Polynomial.sylvester f g m n (π (Fin.castAdd n j)) (Fin.castAdd n j) =
              g.coeff ((π (Fin.castAdd n j)).val - j.val) := by
          intro j
          unfold Polynomial.sylvester
          simp only [Matrix.of_apply, Fin.addCases_left]
          rw [ite_eq_left (hlc j)]
        have hentry_right : ∀ j : Fin n,
            Polynomial.sylvester f g m n (π (Fin.natAdd m j)) (Fin.natAdd m j) =
              f.coeff ((π (Fin.natAdd m j)).val - j.val) := by
          intro j
          unfold Polynomial.sylvester
          simp only [Matrix.of_apply, Fin.addCases_right]
          rw [ite_eq_left (hrc j)]
        have hkleft_le : ∀ j : Fin m,
            (π (Fin.castAdd n j)).val - j.val ≤ n := by
          intro j
          have := (hlc j).2
          omega
        have hkright_le : ∀ j : Fin n,
            (π (Fin.natAdd m j)).val - j.val ≤ m := by
          intro j
          have := (hrc j).2
          omega
        have hleft_total :
            MvPolynomial.totalDegree
              (∏ j : Fin m, Polynomial.sylvester f g m n
                (π (Fin.castAdd n j)) (Fin.castAdd n j)) +
              (∑ j : Fin m, ((π (Fin.castAdd n j)).val - j.val)) ≤ m * Dg := by
          have hprod := MvPolynomial.totalDegree_finsetProd Finset.univ
            (fun j : Fin m => Polynomial.sylvester f g m n
              (π (Fin.castAdd n j)) (Fin.castAdd n j))
          have hsum : (∑ j : Fin m, MvPolynomial.totalDegree
              (Polynomial.sylvester f g m n (π (Fin.castAdd n j)) (Fin.castAdd n j))) +
              (∑ j : Fin m, ((π (Fin.castAdd n j)).val - j.val)) ≤ m * Dg := by
            rw [← Finset.sum_add_distrib]
            calc ∑ j : Fin m, (MvPolynomial.totalDegree
                  (Polynomial.sylvester f g m n (π (Fin.castAdd n j)) (Fin.castAdd n j)) +
                  ((π (Fin.castAdd n j)).val - j.val))
                ≤ ∑ _j : Fin m, Dg := by
                  refine Finset.sum_le_sum ?_
                  intro j _
                  rw [hentry_left j]
                  exact hg _ (hkleft_le j)
              _ = m * Dg := by simp
          omega
        have hright_total :
            MvPolynomial.totalDegree
              (∏ j : Fin n, Polynomial.sylvester f g m n
                (π (Fin.natAdd m j)) (Fin.natAdd m j)) +
              (∑ j : Fin n, ((π (Fin.natAdd m j)).val - j.val)) ≤ n * Df := by
          have hsum : (∑ j : Fin n, MvPolynomial.totalDegree
              (Polynomial.sylvester f g m n (π (Fin.natAdd m j)) (Fin.natAdd m j))) +
              (∑ j : Fin n, ((π (Fin.natAdd m j)).val - j.val)) ≤ n * Df := by
            rw [← Finset.sum_add_distrib]
            calc ∑ j : Fin n, (MvPolynomial.totalDegree
                  (Polynomial.sylvester f g m n (π (Fin.natAdd m j)) (Fin.natAdd m j)) +
                  ((π (Fin.natAdd m j)).val - j.val))
                ≤ ∑ _j : Fin n, Df := by
                  refine Finset.sum_le_sum ?_
                  intro j _
                  rw [hentry_right j]
                  exact hf _ (hkright_le j)
              _ = n * Df := by simp
          have hprod := MvPolynomial.totalDegree_finsetProd Finset.univ
            (fun j : Fin n => Polynomial.sylvester f g m n
              (π (Fin.natAdd m j)) (Fin.natAdd m j))
          omega
        have hsumk := sum_sylvester_indices m n π hleft_ineq hright_ineq
        rw [Fin.prod_univ_add]
        have hmul := MvPolynomial.totalDegree_mul
          (∏ j : Fin m, Polynomial.sylvester f g m n
            (π (Fin.castAdd n j)) (Fin.castAdd n j))
          (∏ j : Fin n, Polynomial.sylvester f g m n
            (π (Fin.natAdd m j)) (Fin.natAdd m j))
        omega
      · push Not at hrc
        obtain ⟨j, hj⟩ := hrc
        have hzero : Polynomial.sylvester f g m n (π (Fin.natAdd m j)) (Fin.natAdd m j) = 0 := by
          unfold Polynomial.sylvester
          simp only [Matrix.of_apply, Fin.addCases_right]
          rw [ite_eq_right hj]
        have hprodzero : (∏ i : Fin (m + n),
            Polynomial.sylvester f g m n (π i) i) = 0 := by
          exact Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd m j)) hzero
        rw [hprodzero]
        simp
    · push Not at hlc
      obtain ⟨j, hj⟩ := hlc
      have hzero : Polynomial.sylvester f g m n (π (Fin.castAdd n j)) (Fin.castAdd n j) = 0 := by
        unfold Polynomial.sylvester
        simp only [Matrix.of_apply, Fin.addCases_left]
        rw [ite_eq_right hj]
      have hprodzero : (∏ i : Fin (m + n),
          Polynomial.sylvester f g m n (π i) i) = 0 := by
        exact Finset.prod_eq_zero (Finset.mem_univ (Fin.castAdd n j)) hzero
      rw [hprodzero]
      simp
  have hscalar : MvPolynomial.totalDegree
      ((↑↑(Equiv.Perm.sign π) : MvPolynomial τ R) *
        ∏ j : Fin (m + n), Polynomial.sylvester f g m n (π j) j) ≤
      MvPolynomial.totalDegree
        (∏ j : Fin (m + n), Polynomial.sylvester f g m n (π j) j) := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hc := totalDegree_scalar_le_zero (R := R) (τ := τ) (Equiv.Perm.sign π)
    omega
  exact hscalar.trans hprod_bound
private lemma optionEquivLeft_coeff_totalDegree_add_le {R : Type*} [CommSemiring R]
    {S : Type*} (p : MvPolynomial (Option S) R) (D : ℕ) (hp : totalDegree p ≤ D) :
    ∀ k ≤ (optionEquivLeft R S p).natDegree, totalDegree ((optionEquivLeft R S p).coeff k) + k ≤ D := by
  intro k hk
  have hkp : k ≤ totalDegree p := by
    have hle : (optionEquivLeft R S p).natDegree ≤ totalDegree p := by
      rw [natDegree_optionEquivLeft]; exact degreeOf_le_totalDegree p none
    omega
  have h := totalDegree_coeff_optionEquivLeft_add_le R S p k hkp
  omega

lemma degreeOf_S_le {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (a b : R) (i : Fin (n + 3)) :
    degreeOf i (S n a b) ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => simpa [S] using SemaevS3.degreeOf_S3_le_two a b i
  | succ k ih =>
      let f : (MvPolynomial (Fin (k + 4)) R)[X] :=
        optionEquivLeft R (Fin (k + 4)) (rename (embP k) (S k a b))
      let g : (MvPolynomial (Fin (k + 4)) R)[X] :=
        optionEquivLeft R (Fin (k + 4)) (rename (embN k) (SemaevS3.S3 a b))
      change degreeOf i (resultant f g) ≤ 2 ^ (k + 1 + 1)
      have hfdeg : f.natDegree ≤ 2 ^ (k + 1) := by
        dsimp [f]; rw [natDegree_optionEquivLeft]
        have hmap : embP k (0 : Fin (k + 3)) = none := by simp [embP]
        rw [← hmap, degreeOf_rename_of_injective (embP_injective k) (0 : Fin (k + 3))]
        exact ih (0 : Fin (k + 3))
      have hgdeg : g.natDegree ≤ 2 := by
        dsimp [g]; rw [natDegree_optionEquivLeft]
        have hmap : embN k (2 : Fin 3) = none := rfl
        rw [← hmap, degreeOf_rename_of_injective (embN_injective k) (2 : Fin 3)]
        exact SemaevS3.degreeOf_S3_le_two a b 2
      by_cases hroot : i.val = 0
      · have hi0 : i = (0 : Fin (k + 4)) := Fin.ext hroot
        subst i
        have hfcoeff : ∀ m, degreeOf (0 : Fin (k + 4)) (f.coeff m) ≤ 0 := by
          intro m
          have hz := degreeOf_rename_eq_zero_of_notMem_range (embP_injective k) (S k a b)
            (some_zero_notMem_range_embP k)
          dsimp [f]
          exact le_trans (degreeOf_coeff_optionEquivLeft_le _ m 0) (le_of_eq hz)
        have hgcoeff : ∀ m, degreeOf (0 : Fin (k + 4)) (g.coeff m) ≤ 2 := by
          intro m; dsimp [g]
          have hmap : embN k (1 : Fin 3) = some (0 : Fin (k + 4)) := rfl
          have h := degreeOf_coeff_optionEquivLeft_le (R := R) (S1 := Fin (k + 4))
            (rename (embN k) (SemaevS3.S3 a b)) m (0 : Fin (k + 4))
          rw [← hmap, degreeOf_rename_of_injective (embN_injective k) (1 : Fin 3)] at h
          exact h.trans (SemaevS3.degreeOf_S3_le_two a b 1)
        have h := degreeOf_resultant_le (R := R) (0 : Fin (k + 4)) f g f.natDegree g.natDegree 0 2 hfcoeff hgcoeff
        refine h.trans ?_
        have hmul : f.natDegree * 2 ≤ 2 * 2 ^ (k + 1) := by
          simpa [mul_comm] using Nat.mul_le_mul_right 2 hfdeg
        have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
          rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ]; ring
        rw [hpow]; simpa using hmul
      · by_cases hlast : i.val = k + 3
        · have hil : i = (⟨k + 3, by omega⟩ : Fin (k + 4)) := Fin.ext hlast
          rw [hil]
          have hfcoeff : ∀ m, degreeOf (⟨k + 3, by omega⟩ : Fin (k + 4)) (f.coeff m) ≤ 0 := by
            intro m
            have hz := degreeOf_rename_eq_zero_of_notMem_range (embP_injective k) (S k a b)
              (some_last_notMem_range_embP k)
            dsimp [f]
            exact le_trans (degreeOf_coeff_optionEquivLeft_le _ m _) (le_of_eq hz)
          have hgcoeff : ∀ m, degreeOf (⟨k + 3, by omega⟩ : Fin (k + 4)) (g.coeff m) ≤ 2 := by
            intro m; dsimp [g]
            have hmap : embN k (0 : Fin 3) = some (⟨k + 3, by omega⟩ : Fin (k + 4)) := rfl
            have h := degreeOf_coeff_optionEquivLeft_le (R := R) (S1 := Fin (k + 4))
              (rename (embN k) (SemaevS3.S3 a b)) m (⟨k + 3, by omega⟩ : Fin (k + 4))
            rw [← hmap, degreeOf_rename_of_injective (embN_injective k) (0 : Fin 3)] at h
            exact h.trans (SemaevS3.degreeOf_S3_le_two a b 0)
          have h := degreeOf_resultant_le (R := R) (⟨k + 3, by omega⟩ : Fin (k + 4))
            f g f.natDegree g.natDegree 0 2 hfcoeff hgcoeff
          refine h.trans ?_
          have hmul : f.natDegree * 2 ≤ 2 * 2 ^ (k + 1) := by
            simpa [mul_comm] using Nat.mul_le_mul_right 2 hfdeg
          have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
            rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ]; ring
          rw [hpow]; simpa using hmul
        · have hi1 : 0 < i.val := by omega
          have hi2 : i.val < k + 3 := by have := i.isLt; omega
          let j : Fin (k + 3) := ⟨i.val, hi2⟩
          have hfcoeff : ∀ m, degreeOf i (f.coeff m) ≤ 2 ^ (k + 1) := by
            intro m; dsimp [f]
            have hmap : embP k j = some i := by
              simp [embP, j, hi1.ne']
            have h := degreeOf_coeff_optionEquivLeft_le (R := R) (S1 := Fin (k + 4))
              (rename (embP k) (S k a b)) m i
            rw [← hmap, degreeOf_rename_of_injective (embP_injective k) j] at h
            exact h.trans (ih j)
          have hgcoeff : ∀ m, degreeOf i (g.coeff m) ≤ 0 := by
            intro m
            have hj : (some i : Option (Fin (k + 4))) ∉ Set.range (embN k) :=
              some_notMem_range_embN k (by omega) (by omega)
            have hz := degreeOf_rename_eq_zero_of_notMem_range (embN_injective k)
              (SemaevS3.S3 a b) hj
            dsimp [g]
            exact le_trans (degreeOf_coeff_optionEquivLeft_le _ m i) (le_of_eq hz)
          have h := degreeOf_resultant_le (R := R) i f g f.natDegree g.natDegree (2 ^ (k + 1)) 0 hfcoeff hgcoeff
          refine h.trans ?_
          have hmul : g.natDegree * 2 ^ (k + 1) ≤ 2 * 2 ^ (k + 1) :=
            Nat.mul_le_mul_right (2 ^ (k + 1)) hgdeg
          have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
            rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ]; ring
          rw [hpow]; simpa using hmul

lemma totalDegree_S_le {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (a b : R) : totalDegree (S n a b) ≤ (n + 2) * 2 ^ (n + 1) := by
  induction n with
  | zero => simpa [S] using SemaevS3.totalDegree_S3_le_four a b
  | succ k ih =>
      let f : (MvPolynomial (Fin (k + 4)) R)[X] :=
        optionEquivLeft R (Fin (k + 4)) (rename (embP k) (S k a b))
      let g : (MvPolynomial (Fin (k + 4)) R)[X] :=
        optionEquivLeft R (Fin (k + 4)) (rename (embN k) (SemaevS3.S3 a b))
      change totalDegree (resultant f g) ≤ (k + 1 + 2) * 2 ^ (k + 1 + 1)
      have hfdeg : f.natDegree ≤ 2 ^ (k + 1) := by
        dsimp [f]; rw [natDegree_optionEquivLeft]
        have hmap : embP k (0 : Fin (k + 3)) = none := by simp [embP]
        rw [← hmap, degreeOf_rename_of_injective (embP_injective k) (0 : Fin (k + 3))]
        exact degreeOf_S_le k a b 0
      have hgdeg : g.natDegree ≤ 2 := by
        dsimp [g]; rw [natDegree_optionEquivLeft]
        have hmap : embN k (2 : Fin 3) = none := rfl
        rw [← hmap, degreeOf_rename_of_injective (embN_injective k) (2 : Fin 3)]
        exact SemaevS3.degreeOf_S3_le_two a b 2
      have hf_tot : totalDegree (rename (embP k) (S k a b)) ≤ (k + 2) * 2 ^ (k + 1) :=
        (totalDegree_rename_le _ _).trans ih
      have hg_tot : totalDegree (rename (embN k) (SemaevS3.S3 a b)) ≤ 4 :=
        (totalDegree_rename_le _ _).trans (SemaevS3.totalDegree_S3_le_four a b)
      have hfc := optionEquivLeft_coeff_totalDegree_add_le
        (p := rename (embP k) (S k a b)) _ hf_tot
      have hgc := optionEquivLeft_coeff_totalDegree_add_le
        (p := rename (embN k) (SemaevS3.S3 a b)) 4 hg_tot
      have hres := totalDegree_resultant_le_weighted (R := R) (τ := Fin (k + 4))
        f g f.natDegree g.natDegree ((k + 2) * 2 ^ (k + 1)) 4
        (fun m hm => hfc m (by simpa [f] using hm))
        (fun m hm => hgc m (by simpa [g] using hm))
      refine hres.trans ?_
      set M := 2 ^ (k + 1)
      set T := (k + 2) * M
      have hm : f.natDegree ≤ M := hfdeg
      have hn : g.natDegree ≤ 2 := hgdeg
      have hTM : M ≤ T := by
        simp only [T]; have : 1 * M ≤ (k + 2) * M := Nat.mul_le_mul_right M (by omega)
        simpa using this
      have hpow : 2 ^ (k + 1 + 1) = 2 * M := by
        rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ]; simp only [M]; ring
      have htarget : (k + 1 + 2) * 2 ^ (k + 1 + 1) = 2 * T + 2 * M := by
        rw [show k + 1 + 2 = k + 3 by omega, hpow]; simp only [T]; ring
      rw [htarget]
      interval_cases hn : g.natDegree <;> omega

end SemaevRec
namespace SemaevHelper
open Polynomial MvPolynomial

/-- Coefficient of `z^d` of `f(T,z)` as a polynomial in `T`, when `f` is viewed
as a polynomial in `T` whose coefficients are polynomials in `z`. -/
noncomputable def leadCoeffPoly {A : Type*} [CommRing A]
    (f : (Polynomial A)[X]) (d : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (f.natDegree + 1),
    Polynomial.monomial k ((f.coeff k).coeff d)

lemma coeff_leadCoeffPoly {A : Type*} [CommRing A]
    (f : (Polynomial A)[X]) (d k : ℕ) :
    (leadCoeffPoly f d).coeff k = (f.coeff k).coeff d := by
  classical
  have hcoeff : (leadCoeffPoly f d).coeff k =
      ∑ b ∈ Finset.range (f.natDegree + 1),
        (Polynomial.monomial b ((f.coeff b).coeff d)).coeff k := by
    unfold leadCoeffPoly
    rw [show (∑ b ∈ Finset.range (f.natDegree + 1), Polynomial.monomial b ((f.coeff b).coeff d)).coeff k = Polynomial.lcoeff A k (∑ b ∈ Finset.range (f.natDegree + 1), Polynomial.monomial b ((f.coeff b).coeff d)) from (Polynomial.lcoeff_apply (R := A) k _).symm]
    rw [map_sum]
    simp [Polynomial.lcoeff_apply]
  rw [hcoeff]
  by_cases hk : k ≤ f.natDegree
  · have hmem : k ∈ Finset.range (f.natDegree + 1) := by
      simp; omega
    rw [Finset.sum_eq_single k]
    · simp [Polynomial.coeff_monomial]
    · intro b hb hbk
      simp [Polynomial.coeff_monomial, hbk]
    · intro h; exact absurd hmem h
  · have hklt : f.natDegree < k := by omega
    have hfcoeff : f.coeff k = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hklt
    rw [hfcoeff, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hbne : b ≠ k := by
      have : b ≤ f.natDegree := by
        have := Finset.mem_range.mp hb; omega
      omega
    simp [Polynomial.coeff_monomial, hbne]


private lemma coeff_mul_of_natDegree_zero {A : Type*} [CommRing A]
    {p q : Polynomial A} (hp : p.natDegree = 0) (n : ℕ) :
    (p * q).coeff n = p.coeff 0 * q.coeff n := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hp, Polynomial.coeff_C_mul]
  simp

private lemma coeff_prod_fin_of_natDegree_le {A : Type*} [CommRing A]
    {n d : ℕ} (p : Fin n → Polynomial A)
    (hp : ∀ i, (p i).natDegree ≤ d) :
    (∏ i, p i).coeff (n * d) = ∏ i, (p i).coeff d := by
  classical
  have h := Polynomial.coeff_prod_of_natDegree_le (s := Finset.univ) (f := p) (n := d)
    (by intro i _; exact hp i)
  simpa using h

private lemma natDegree_prod_fin_zero {A : Type*} [CommRing A]
    {m : ℕ} (p : Fin m → Polynomial A) (hp : ∀ i, (p i).natDegree = 0) :
    (∏ i, p i).natDegree = 0 := by
  classical
  have h := Polynomial.natDegree_prod_le (Finset.univ) p
  have hsum : (∑ i ∈ Finset.univ, (p i).natDegree) = 0 := by
    simp [hp]
  omega

/-- Leading coefficient of a resultant in a variable `z` that occurs only in
the first polynomial, when the second polynomial is constant in `z`. -/
lemma resultant_coeff_lead {A : Type*} [CommRing A]
    (f g : (Polynomial A)[X]) (m n d : ℕ)
    (hf : ∀ k, (f.coeff k).natDegree ≤ d)
    (hg : ∀ k, (g.coeff k).natDegree = 0) :
    (Polynomial.resultant f g m n).coeff (n * d) =
      Polynomial.resultant (leadCoeffPoly f d)
        (Polynomial.map Polynomial.constantCoeff g) m n := by
  classical
  let M : Matrix (Fin (m + n)) (Fin (m + n)) (Polynomial A) :=
    Polynomial.sylvester f g m n
  let Mtop : Matrix (Fin (m + n)) (Fin (m + n)) A :=
    Matrix.of fun i j => j.addCases
      (fun j₁ => if (i : ℕ) ∈ Set.Icc (j₁ : ℕ) ((j₁ : ℕ) + n)
        then Polynomial.constantCoeff (g.coeff ((i : ℕ) - j₁)) else 0)
      (fun j₁ => if (i : ℕ) ∈ Set.Icc (j₁ : ℕ) ((j₁ : ℕ) + m)
        then (f.coeff ((i : ℕ) - j₁)).coeff d else 0)
  have hMtop_eq : Mtop = Polynomial.sylvester (leadCoeffPoly f d)
      (Polynomial.map Polynomial.constantCoeff g) m n := by
    ext i j
    induction j using Fin.addCases with
    | left j₁ =>
        simp only [Mtop, Matrix.of_apply, Fin.addCases_left]
        unfold Polynomial.sylvester
        simp only [Matrix.of_apply, Fin.addCases_left]
        by_cases hmem : (i : ℕ) ∈ Set.Icc (j₁ : ℕ) ((j₁ : ℕ) + n)
        · simp [hmem, Polynomial.coeff_map, Polynomial.constantCoeff]
        · simp [hmem]
    | right j₁ =>
        simp only [Mtop, Matrix.of_apply, Fin.addCases_right]
        unfold Polynomial.sylvester
        simp only [Matrix.of_apply, Fin.addCases_right]
        by_cases hmem : (i : ℕ) ∈ Set.Icc (j₁ : ℕ) ((j₁ : ℕ) + m)
        · simp [hmem, coeff_leadCoeffPoly]
        · simp [hmem]
  have hMdet : Polynomial.resultant f g m n = M.det := rfl
  rw [hMdet, Matrix.det_apply']
  change Polynomial.lcoeff A (n * d)
      (∑ π : Equiv.Perm (Fin (m + n)),
        ((Equiv.Perm.sign π : ℤ) : Polynomial A) *
          ∏ j : Fin (m + n), M (π j) j) =
    Polynomial.resultant (leadCoeffPoly f d)
      (Polynomial.map Polynomial.constantCoeff g) m n
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  unfold Polynomial.resultant
  rw [← hMtop_eq]
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro π _hπ
  have hsign : ((Equiv.Perm.sign π : ℤ) : Polynomial A) =
      Polynomial.C ((Equiv.Perm.sign π : ℤ) : A) := by simp
  rw [hsign, Polynomial.coeff_C_mul]
  congr 1
  rw [Fin.prod_univ_add]
  have hleft_nat : (∏ j : Fin m,
      M (π (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree = 0 := by
    apply natDegree_prod_fin_zero
    intro j
    unfold M Polynomial.sylvester
    simp only [Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  rw [coeff_mul_of_natDegree_zero hleft_nat (n * d)]
  have hleft_zero : (∏ j : Fin m,
      M (π (Fin.castAdd n j)) (Fin.castAdd n j)).coeff 0 =
      ∏ j : Fin m,
        (M (π (Fin.castAdd n j)) (Fin.castAdd n j)).coeff 0 := by
    have h := Polynomial.coeff_prod_of_natDegree_le (s := Finset.univ)
      (f := fun j : Fin m => M (π (Fin.castAdd n j)) (Fin.castAdd n j)) (n := 0)
      (by
        intro j _
        unfold M Polynomial.sylvester
        simp only [Matrix.of_apply, Fin.addCases_left]
        split_ifs
        · exact le_of_eq (hg _)
        · simp)
    simpa using h
  rw [hleft_zero]
  have hright_deg : ∀ j : Fin n,
      (M (π (Fin.natAdd m j)) (Fin.natAdd m j)).natDegree ≤ d := by
    intro j
    unfold M Polynomial.sylvester
    simp only [Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp
  have hright_top : (∏ j : Fin n,
      M (π (Fin.natAdd m j)) (Fin.natAdd m j)).coeff (n * d) =
      ∏ j : Fin n,
        (M (π (Fin.natAdd m j)) (Fin.natAdd m j)).coeff d :=
    coeff_prod_fin_of_natDegree_le _ hright_deg
  rw [hright_top]
  have hleft_entry : ∀ j : Fin m,
      (M (π (Fin.castAdd n j)) (Fin.castAdd n j)).coeff 0 =
        Mtop (π (Fin.castAdd n j)) (Fin.castAdd n j) := by
    intro j
    unfold M Mtop Polynomial.sylvester
    simp only [Matrix.of_apply, Fin.addCases_left]
    split_ifs <;> simp [Polynomial.constantCoeff]
  have hright_entry : ∀ j : Fin n,
      (M (π (Fin.natAdd m j)) (Fin.natAdd m j)).coeff d =
        Mtop (π (Fin.natAdd m j)) (Fin.natAdd m j) := by
    intro j
    unfold M Mtop Polynomial.sylvester
    simp only [Matrix.of_apply, Fin.addCases_right]
    split_ifs <;> simp
  simp_rw [hleft_entry, hright_entry]
  exact (Fin.prod_univ_add (fun i : Fin (m + n) => Mtop (π i) i)).symm


end SemaevHelper
open MvPolynomial Polynomial
namespace SemaevRec

private lemma finSucc_toRingEquiv_apply {F : Type*} [CommRing F] (n : ℕ)
    (p : MvPolynomial (Fin (n + 4)) F) :
    (MvPolynomial.finSuccEquiv F (n + 3)).toRingEquiv p =
      MvPolynomial.finSuccEquiv F (n + 3) p := rfl

private lemma finCases_last (n : ℕ) {F : Type*} [CommRing F] :
    (Fin.cases (Polynomial.X : Polynomial (MvPolynomial (Fin (n + 3)) F))
      (fun k : Fin (n + 3) => Polynomial.C (MvPolynomial.X k))
      (⟨n + 3, by omega⟩ : Fin (n + 4))) =
      Polynomial.C (MvPolynomial.X (⟨n + 2, by omega⟩ : Fin (n + 3))) := by
  have h : (⟨n + 3, by omega⟩ : Fin (n + 4)) =
      Fin.succ (⟨n + 2, by omega⟩ : Fin (n + 3)) := Fin.ext rfl
  rw [h]
  simp

lemma test_g (n : ℕ) {F : Type*} [CommRing F] (a b : F) :
    let A := MvPolynomial (Fin (n + 3)) F
    let η : MvPolynomial (Fin (n + 4)) F →+* Polynomial A :=
      (MvPolynomial.finSuccEquiv F (n + 3)).toRingHom
    let g : (MvPolynomial (Fin (n + 4)) F)[X] :=
      optionEquivLeft F (Fin (n + 4)) (rename (embN n) (SemaevS3.S3 a b))
    let B := (Polynomial A)[X]
    let WX : B := Polynomial.X
    let VX : B := Polynomial.C (Polynomial.X : Polynomial A)
    let UX : B := Polynomial.C (Polynomial.C (MvPolynomial.X (⟨n + 2, by omega⟩ : Fin (n + 3))))
    let aB : B := Polynomial.C (Polynomial.C (MvPolynomial.C a))
    let bB : B := Polynomial.C (Polynomial.C (MvPolynomial.C b))
    g.map η = (UX - VX) ^ 2 * WX ^ 2 -
      2 * ((UX + VX) * (UX * VX + aB) + 2 * bB) * WX +
      ((UX * VX - aB) ^ 2 - 4 * bB * (UX + VX)) := by
  dsimp only
  simp only [SemaevS3.S3, map_add, map_sub, map_mul, map_pow, map_ofNat,
    embN, MvPolynomial.rename_X, MvPolynomial.rename_C,
    optionEquivLeft_X_some, optionEquivLeft_X_none, optionEquivLeft_C,
    Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_C,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    finSucc_toRingEquiv_apply,
    MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
    Fin.cases_zero, finCases_last, RingHom.comp_apply]
lemma test_lead_g (n : ℕ) {F : Type*} [CommRing F] (a b : F) :
    let A := MvPolynomial (Fin (n + 3)) F
    let η : MvPolynomial (Fin (n + 4)) F →+* Polynomial A :=
      (MvPolynomial.finSuccEquiv F (n + 3)).toRingHom
    let g : (MvPolynomial (Fin (n + 4)) F)[X] :=
      optionEquivLeft F (Fin (n + 4)) (rename (embN n) (SemaevS3.S3 a b))
    SemaevHelper.leadCoeffPoly (g.map η) 2 =
      (Polynomial.X - Polynomial.C (MvPolynomial.X (⟨n + 2, by omega⟩ : Fin (n + 3)))) ^ 2 := by
  dsimp only
  rw [test_g n a b]
  let A := MvPolynomial (Fin (n + 3)) F
  let U : A := MvPolynomial.X (⟨n + 2, by omega⟩ : Fin (n + 3))
  let aa0 : A := MvPolynomial.C a
  let bb0 : A := MvPolynomial.C b
  let u : Polynomial A := Polynomial.C U
  let v : Polynomial A := Polynomial.X
  let aa : Polynomial A := Polynomial.C aa0
  let bb : Polynomial A := Polynomial.C bb0
  let A2 : Polynomial A := (u - v)^2
  let A1 : Polynomial A := -2 * ((u + v) * (u * v + aa) + 2 * bb)
  let A0 : Polynomial A := (u * v - aa)^2 - 4 * bb * (u + v)
  have hstd : (Polynomial.C (Polynomial.C (MvPolynomial.X (⟨n + 2, by omega⟩ : Fin (n + 3)))) - Polynomial.C Polynomial.X) ^ 2 * Polynomial.X ^ 2 -
      2 * ((Polynomial.C (Polynomial.C (MvPolynomial.X (⟨n + 2, by omega⟩ : Fin (n + 3)))) + Polynomial.C Polynomial.X) *
        (Polynomial.C (Polynomial.C (MvPolynomial.X (⟨n + 2, by omega⟩ : Fin (n + 3)))) * Polynomial.C Polynomial.X +
          Polynomial.C (Polynomial.C (MvPolynomial.C a))) +
        2 * Polynomial.C (Polynomial.C (MvPolynomial.C b))) * Polynomial.X +
      ((Polynomial.C (Polynomial.C (MvPolynomial.X (⟨n + 2, by omega⟩ : Fin (n + 3)))) * Polynomial.C Polynomial.X -
          Polynomial.C (Polynomial.C (MvPolynomial.C a))) ^ 2 -
        4 * Polynomial.C (Polynomial.C (MvPolynomial.C b)) *
          (Polynomial.C (Polynomial.C (MvPolynomial.X (⟨n + 2, by omega⟩ : Fin (n + 3)))) + Polynomial.C Polynomial.X))
      = Polynomial.C A2 * Polynomial.X ^ 2 + Polynomial.C A1 * Polynomial.X + Polynomial.C A0 := by
    dsimp only [A2, A1, A0, u, v, aa, bb, U, aa0, bb0]
    simp only [map_pow, map_sub, map_add, map_mul, map_neg, map_ofNat]
    ring
  have hA2eq : A2 = Polynomial.C (1 : A) * Polynomial.X ^ 2 + Polynomial.C (-2 * U) * Polynomial.X + Polynomial.C (U ^ 2) := by
    dsimp only [A2, u, v]
    have h1 : (Polynomial.C U - Polynomial.X : Polynomial A)^2 =
        Polynomial.C U ^ 2 - 2 * Polynomial.C U * Polynomial.X + Polynomial.X ^ 2 := by ring
    rw [h1]
    have h2 : (Polynomial.C U : Polynomial A)^2 = Polynomial.C (U ^ 2) := by
      rw [sq, ← map_mul]; congr 1; ring
    have h3 : Polynomial.C (2 * U) = 2 * Polynomial.C U := by
      rw [show Polynomial.C (2 * U) = Polynomial.C (2 : A) * Polynomial.C U by rw [← map_mul]]
      congr 1
    have h4 : Polynomial.C (1 : A) * Polynomial.X ^ 2 = Polynomial.X ^ 2 := by simp
    have h5 : Polynomial.C (-2 * U) = -(Polynomial.C (2 * U)) := by
      rw [show -2 * U = -(2 * U) by ring, map_neg]
    rw [h4, h2, h5, h3]
    ring
  have hA1eq : A1 = Polynomial.C (-2 * U) * Polynomial.X ^ 2 +
      Polynomial.C (-2 * (U ^ 2 + aa0)) * Polynomial.X +
      Polynomial.C (-2 * (U * aa0 + 2 * bb0)) := by
    dsimp only [A1, u, v, aa, bb]
    ring_nf
    simp only [map_mul, map_neg, map_sub, map_ofNat, ← map_pow]
    ring
  have hA0eq : A0 = Polynomial.C (U ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (-2 * U * aa0 - 4 * bb0) * Polynomial.X +
      Polynomial.C (aa0 ^ 2 - 4 * bb0 * U) := by
    dsimp only [A0, u, v, aa, bb]
    ring_nf
    simp only [map_mul, map_neg, map_sub, map_ofNat, ← map_pow, map_add]
    ring
  have hA2c : A2.coeff 2 = 1 := by
    rw [hA2eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have hA1c : A1.coeff 2 = -2 * U := by
    rw [hA1eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have hA0c : A0.coeff 2 = U ^ 2 := by
    rw [hA0eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have hlc : SemaevHelper.leadCoeffPoly
      (Polynomial.C A2 * Polynomial.X ^ 2 + Polynomial.C A1 * Polynomial.X + Polynomial.C A0) 2 =
      Polynomial.C (A2.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (A1.coeff 2) * Polynomial.X + Polynomial.C (A0.coeff 2) := by
    apply AddMonoidAlgebra.coeff_injective
    refine Finsupp.ext fun k => ?_
    rw [SemaevHelper.coeff_leadCoeffPoly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    by_cases h2 : k = 2
    · subst k; simp
    · by_cases h1 : k = 1
      · subst k; simp
      · by_cases h0 : k = 0
        · subst k; simp
        · simp [h2, h1, h0]
  have htarget : (Polynomial.X - Polynomial.C U : Polynomial A)^2 =
      Polynomial.X ^ 2 + Polynomial.C (-2 * U) * Polynomial.X + Polynomial.C (U ^ 2) := by
    have h1 : (Polynomial.X - Polynomial.C U : Polynomial A)^2 =
        Polynomial.X ^ 2 - 2 * Polynomial.C U * Polynomial.X + Polynomial.C U ^ 2 := by ring
    rw [h1]
    have h2 : (Polynomial.C U : Polynomial A)^2 = Polynomial.C (U ^ 2) := by
      rw [sq, ← map_mul]; congr 1; ring
    have h3 : Polynomial.C (2 * U) = 2 * Polynomial.C U := by
      rw [show Polynomial.C (2 * U) = Polynomial.C (2 : A) * Polynomial.C U by rw [← map_mul]]
      congr 1
    have h4 : Polynomial.C (-2 * U) = -(Polynomial.C (2 * U)) := by
      rw [show -2 * U = -(2 * U) by ring, map_neg]
    rw [h4, h3, h2]
    ring
  rw [hstd]
  change SemaevHelper.leadCoeffPoly
      (Polynomial.C A2 * Polynomial.X ^ 2 + Polynomial.C A1 * Polynomial.X + Polynomial.C A0) 2 =
    (Polynomial.X - Polynomial.C U)^2
  rw [hlc, hA2c, hA1c, hA0c, htarget]
  simp
end SemaevRec
open MvPolynomial Polynomial
namespace SemaevRec

def rot (n : ℕ) : Equiv.Perm (Fin (n + 3)) where
  toFun i := if h : i.val = 0 then ⟨n + 2, by omega⟩ else ⟨i.val - 1, by omega⟩
  invFun j := if h : j.val = n + 2 then 0 else ⟨j.val + 1, by omega⟩
  left_inv i := by
    by_cases h : i.val = 0
    · exact Fin.ext (by simp [h])
    · have hi : 0 < i.val := Nat.pos_of_ne_zero h
      have h1 : i.val - 1 ≠ n + 2 := by have := i.isLt; omega
      simp [h, h1]
      exact Fin.ext (by simp; omega)
  right_inv j := by
    by_cases h : j.val = n + 2
    · exact Fin.ext (by simp [h])
    · have h1 : j.val + 1 ≠ 0 := by omega
      simp only [h, dite_false]
      rw [dite_eq_right h1]
      apply Fin.ext
      simp

lemma optionEquivLeft_eval₂ {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {S₁ : Type*} (s : S₁ → S) (y : S)
    (q : MvPolynomial (Option S₁) R) :
    MvPolynomial.eval₂Hom φ (fun o => Option.elim o y s) q =
      Polynomial.eval y (Polynomial.map (MvPolynomial.eval₂Hom φ s)
        (optionEquivLeft R S₁ q)) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul]
      rw [hp]
      cases i with
      | none => simp [MvPolynomial.optionEquivLeft_X_none]
      | some j => simp [MvPolynomial.optionEquivLeft_X_some]

lemma f0_coeff_eval (n : ℕ) {F : Type*} [Field F] :
    let A := MvPolynomial (Fin (n + 3)) F
    let e : Fin (n + 4) → A := fun j => if _h : j.val = 0 then 0 else MvPolynomial.X ⟨j.val - 1, by omega⟩
    ∀ p : MvPolynomial (Fin (n + 4)) F,
      Polynomial.constantCoeff ((MvPolynomial.finSuccEquiv F (n + 3)) p) =
        MvPolynomial.eval₂Hom (MvPolynomial.C) e p := by
  dsimp only
  intro p
  let A := MvPolynomial (Fin (n + 3)) F
  let e : Fin (n + 4) → A := fun j => if h : j.val = 0 then 0 else MvPolynomial.X ⟨j.val - 1, by omega⟩
  induction p using MvPolynomial.induction_on with
  | C r =>
      simp [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul]
      rw [hp]
      congr 1
      by_cases hi : i.val = 0
      · have hi0 : i = 0 := Fin.ext hi
        subst i
        simp [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_X']
      · let j : Fin (n + 3) := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hij : i = Fin.succ j := Fin.ext (by simp [j]; have := i.isLt; omega)
        rw [hij]
        simp [j, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_X']

lemma f0_eval (n : ℕ) {F : Type*} [Field F] (a b : F) :
    let A := MvPolynomial (Fin (n + 3)) F
    let η : MvPolynomial (Fin (n + 4)) F →+* Polynomial A :=
      (MvPolynomial.finSuccEquiv F (n + 3)).toRingHom
    let f : (MvPolynomial (Fin (n + 4)) F)[X] :=
      optionEquivLeft F (Fin (n + 4)) (rename (embP n) (S n a b))
    Polynomial.eval (MvPolynomial.X (⟨n + 2, by omega⟩ : Fin (n + 3)))
      (Polynomial.map Polynomial.constantCoeff (f.map η)) =
      rename (rot n) (S n a b) := by
  dsimp only
  let A := MvPolynomial (Fin (n + 3)) F
  let U : A := MvPolynomial.X (⟨n + 2, by omega⟩ : Fin (n + 3))
  let e : Fin (n + 4) → A := fun j => if h : j.val = 0 then 0 else MvPolynomial.X ⟨j.val - 1, by omega⟩
  let f : (MvPolynomial (Fin (n + 4)) F)[X] :=
    optionEquivLeft F (Fin (n + 4)) (rename (embP n) (S n a b))
  have hmap : Polynomial.map Polynomial.constantCoeff
      (f.map (MvPolynomial.finSuccEquiv F (n + 3)).toRingHom) =
      Polynomial.map (MvPolynomial.eval₂Hom (MvPolynomial.C) e) f := by
    apply AddMonoidAlgebra.coeff_injective
    refine Finsupp.ext fun k => ?_
    simp only [Polynomial.coeff_map]
    exact f0_coeff_eval n (f.coeff k)
  rw [hmap]
  rw [← optionEquivLeft_eval₂ (MvPolynomial.C) e U (rename (embP n) (S n a b))]
  have hcomp : (fun o : Option (Fin (n + 4)) => Option.elim o U e) ∘ embP n =
      fun i => MvPolynomial.X (rot n i) := by
    funext i
    by_cases h : i.val = 0
    · have hi : i = (0 : Fin (n + 3)) := Fin.ext h
      subst hi
      simp [Function.comp_apply, embP, U, rot]
    · have hrot : rot n i = (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n + 3)) := by
        dsimp [rot]
        simp [h]
      rw [hrot]
      simp [Function.comp_apply, embP, e, h]
  rw [MvPolynomial.eval₂Hom_rename, hcomp]
  rw [MvPolynomial.rename_eq_aeval]
  rfl
end SemaevRec
open MvPolynomial Polynomial
namespace SemaevRec

lemma degreeOf_none_rename_embP (n : ℕ) {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin (n + 3)) R) :
    degreeOf (none : Option (Fin (n + 4))) (rename (embP n) p) = degreeOf (0 : Fin (n + 3)) p := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup, support_rename_of_injective (embP_injective n)]
  rw [Finset.sup_image]
  congr 1
  funext m
  change (Finsupp.mapDomain (embP n) m) none = m 0
  have hsum := Finsupp.mapDomain_apply (embP n) m none
  rw [hsum]
  rw [Finsupp.sum_eq_single (0 : Fin (n + 3))]
  · simp [embP]
  · intro a ha hne
    have hval : a.val ≠ 0 := fun h => hne (Fin.ext h)
    simp [embP, hval]
  · intro h
    simp [embP]

lemma degreeOf_none_rename_embN (n : ℕ) {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin 3) R) :
    degreeOf (none : Option (Fin (n + 4))) (rename (embN n) p) = degreeOf (2 : Fin 3) p := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup, support_rename_of_injective (embN_injective n)]
  rw [Finset.sup_image]
  congr 1
  funext m
  change (Finsupp.mapDomain (embN n) m) none = m 2
  have hsum := Finsupp.mapDomain_apply (embN n) m none
  rw [hsum]
  rw [Finsupp.sum_eq_single (2 : Fin 3)]
  · simp [embN]
  · intro a ha hne
    fin_cases a <;> simp [embN] at hne ⊢
  · intro h
    simp [embN]

lemma f_natDegree_eq (n : ℕ) {F : Type*} [Field F] (a b : F) :
    let f : (MvPolynomial (Fin (n + 4)) F)[X] :=
      optionEquivLeft F (Fin (n + 4)) (rename (embP n) (S n a b))
    f.natDegree = degreeOf (0 : Fin (n + 3)) (S n a b) := by
  dsimp only
  rw [natDegree_optionEquivLeft]
  exact degreeOf_none_rename_embP n (S n a b)

lemma g_natDegree_eq (n : ℕ) {F : Type*} [Field F] (a b : F) :
    let g : (MvPolynomial (Fin (n + 4)) F)[X] :=
      optionEquivLeft F (Fin (n + 4)) (rename (embN n) (SemaevS3.S3 a b))
    g.natDegree = 2 := by
  dsimp only
  rw [natDegree_optionEquivLeft]
  rw [degreeOf_none_rename_embN n (SemaevS3.S3 a b)]
  exact SemaevS3.degreeOf_S3_three_eq_two a b

lemma resultant_sq_eval {A : Type*} [CommRing A] [NoZeroDivisors A] [Nontrivial A]
    (F0 : A[X]) (U : A) (m : ℕ) (hdeg : F0.natDegree ≤ m) :
    Polynomial.resultant ((Polynomial.X - Polynomial.C U)^2) F0 2 m = (F0.eval U)^2 := by
  let f : A[X] := Polynomial.X - Polynomial.C U
  have hfdeg : (f^2).natDegree = 2 := by
    dsimp [f]
    rw [natDegree_pow, Polynomial.natDegree_X_sub_C]
  have hflead : f.leadingCoeff ^ 2 ≠ 0 := by
    dsimp [f]; rw [Polynomial.leadingCoeff_X_sub_C]; norm_num
  calc Polynomial.resultant ((Polynomial.X - Polynomial.C U)^2) F0 2 m
      = (f^2).resultant F0 (f^2).natDegree m := by rw [hfdeg]
    _ = (f.resultant F0 f.natDegree m)^2 :=
        Polynomial.resultant_pow_left f F0 2 m hflead hdeg
    _ = (F0.eval U)^2 := by
        rw [show f.natDegree = 1 by dsimp [f]; exact Polynomial.natDegree_X_sub_C U]
        rw [Polynomial.resultant_X_sub_C_left F0 m U hdeg]

lemma f_coeff_natDegree_zero (n : ℕ) {F : Type*} [Field F] (a b : F) :
    let A := MvPolynomial (Fin (n + 3)) F
    let η : MvPolynomial (Fin (n + 4)) F →+* Polynomial A :=
      (MvPolynomial.finSuccEquiv F (n + 3)).toRingHom
    let f : (MvPolynomial (Fin (n + 4)) F)[X] :=
      optionEquivLeft F (Fin (n + 4)) (rename (embP n) (S n a b))
    ∀ k, ((Polynomial.map η f).coeff k).natDegree = 0 := by
  dsimp only
  intro k
  let A := MvPolynomial (Fin (n + 3)) F
  let η : MvPolynomial (Fin (n + 4)) F →+* Polynomial A :=
    (MvPolynomial.finSuccEquiv F (n + 3)).toRingHom
  let f : (MvPolynomial (Fin (n + 4)) F)[X] :=
    optionEquivLeft F (Fin (n + 4)) (rename (embP n) (S n a b))
  rw [Polynomial.coeff_map]
  rw [show η (f.coeff k) = MvPolynomial.finSuccEquiv F (n + 3) (f.coeff k) from rfl,
    MvPolynomial.natDegree_finSuccEquiv]
  have hz : degreeOf (0 : Fin (n + 4)) (f.coeff k) = 0 := by
    dsimp only [f]
    have hle := degreeOf_coeff_optionEquivLeft_le (R := F) (S1 := Fin (n + 4))
      (rename (embP n) (S n a b)) k (0 : Fin (n + 4))
    have hz2 := degreeOf_rename_eq_zero_of_notMem_range (embP_injective n) (S n a b)
      (some_zero_notMem_range_embP n)
    have hle0 : degreeOf (0 : Fin (n + 4)) ((optionEquivLeft F (Fin (n + 4))
        (rename (embP n) (S n a b))).coeff k) ≤ 0 := hle.trans (le_of_eq hz2)
    exact le_antisymm hle0 (Nat.zero_le _)
  simpa using hz

lemma g_coeff_natDegree_le (n : ℕ) {F : Type*} [Field F] (a b : F) :
    let A := MvPolynomial (Fin (n + 3)) F
    let η : MvPolynomial (Fin (n + 4)) F →+* Polynomial A :=
      (MvPolynomial.finSuccEquiv F (n + 3)).toRingHom
    let g : (MvPolynomial (Fin (n + 4)) F)[X] :=
      optionEquivLeft F (Fin (n + 4)) (rename (embN n) (SemaevS3.S3 a b))
    ∀ k, ((Polynomial.map η g).coeff k).natDegree ≤ 2 := by
  dsimp only
  intro k
  let A := MvPolynomial (Fin (n + 3)) F
  let η : MvPolynomial (Fin (n + 4)) F →+* Polynomial A :=
    (MvPolynomial.finSuccEquiv F (n + 3)).toRingHom
  let g : (MvPolynomial (Fin (n + 4)) F)[X] :=
    optionEquivLeft F (Fin (n + 4)) (rename (embN n) (SemaevS3.S3 a b))
  rw [Polynomial.coeff_map]
  rw [show η (g.coeff k) = MvPolynomial.finSuccEquiv F (n + 3) (g.coeff k) from rfl,
    MvPolynomial.natDegree_finSuccEquiv]
  have hle := degreeOf_coeff_optionEquivLeft_le (R := F) (S1 := Fin (n + 4))
    (rename (embN n) (SemaevS3.S3 a b)) k (0 : Fin (n + 4))
  have hmap : embN n (1 : Fin 3) = some (0 : Fin (n + 4)) := rfl
  rw [← hmap, degreeOf_rename_of_injective (embN_injective n) (1 : Fin 3)] at hle
  exact hle.trans (SemaevS3.degreeOf_S3_le_two a b 1)

lemma S_succ_coeff (n : ℕ) {F : Type*} [Field F] (a b : F)
    (hroot : degreeOf (0 : Fin (n + 3)) (S n a b) = 2 ^ (n + 1)) :
    (MvPolynomial.finSuccEquiv F (n + 3) (S (n + 1) a b)).coeff (2 * 2 ^ (n + 1)) =
      (rename (rot n) (S n a b)) ^ 2 := by
  let A := MvPolynomial (Fin (n + 3)) F
  let D := 2 ^ (n + 1)
  let η : MvPolynomial (Fin (n + 4)) F →+* Polynomial A :=
    (MvPolynomial.finSuccEquiv F (n + 3)).toRingHom
  let f : (MvPolynomial (Fin (n + 4)) F)[X] :=
    optionEquivLeft F (Fin (n + 4)) (rename (embP n) (S n a b))
  let g : (MvPolynomial (Fin (n + 4)) F)[X] :=
    optionEquivLeft F (Fin (n + 4)) (rename (embN n) (SemaevS3.S3 a b))
  let U : A := MvPolynomial.X (⟨n + 2, by omega⟩ : Fin (n + 3))
  let e : Fin (n + 4) → A := fun j => if h : j.val = 0 then 0 else MvPolynomial.X ⟨j.val - 1, by omega⟩
  have hfdeg : f.natDegree = D := by
    dsimp [f, D]
    rw [f_natDegree_eq n a b, hroot]
  have hgdeg : g.natDegree = 2 := g_natDegree_eq n a b
  have hFdeg : ∀ k, ((Polynomial.map η g).coeff k).natDegree ≤ 2 := by
    simpa [Polynomial.coeff_map, η, g] using g_coeff_natDegree_le n a b
  have hGdeg : ∀ k, ((Polynomial.map η f).coeff k).natDegree = 0 := by
    simpa [Polynomial.coeff_map, η, f] using f_coeff_natDegree_zero n a b
  have hlead := SemaevHelper.resultant_coeff_lead
    (Polynomial.map η g) (Polynomial.map η f) 2 D 2 hFdeg hGdeg
  have hG0 : Polynomial.map Polynomial.constantCoeff (Polynomial.map η f) =
      Polynomial.map (MvPolynomial.eval₂Hom (MvPolynomial.C) e) f := by
    apply AddMonoidAlgebra.coeff_injective
    refine Finsupp.ext fun k => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map]
    exact f0_coeff_eval n (f.coeff k)
  have hL : SemaevHelper.leadCoeffPoly (Polynomial.map η g) 2 =
      (Polynomial.X - Polynomial.C U)^2 := by
    change SemaevHelper.leadCoeffPoly (g.map η) 2 =
      (Polynomial.X - Polynomial.C (MvPolynomial.X (⟨n + 2, by omega⟩ : Fin (n + 3))))^2
    exact test_lead_g n a b
  have hf0eval : (Polynomial.map (MvPolynomial.eval₂Hom (MvPolynomial.C) e) f).eval U =
      rename (rot n) (S n a b) := by
    rw [← hG0]
    exact f0_eval n a b
  have hf0deg : (Polynomial.map (MvPolynomial.eval₂Hom (MvPolynomial.C) e) f).natDegree ≤ D := by
    have := Polynomial.natDegree_map_le (f := MvPolynomial.eval₂Hom (MvPolynomial.C) e) (p := f)
    exact this.trans (le_of_eq hfdeg)
  -- Relate left side
  have hmapres : η (S (n + 1) a b) =
      Polynomial.resultant (Polynomial.map η f) (Polynomial.map η g) f.natDegree g.natDegree := by
    change η (resultant f g) = _
    exact (Polynomial.resultant_map_map (f := f) (g := g)
      (m := f.natDegree) (n := g.natDegree) η).symm
  have hcomm : Polynomial.resultant (Polynomial.map η f) (Polynomial.map η g) D 2 =
      Polynomial.resultant (Polynomial.map η g) (Polynomial.map η f) 2 D := by
    rw [Polynomial.resultant_comm]
    have hsign : ((-1 : Polynomial A) ^ (D * 2)) = 1 := by
      rw [mul_comm, pow_mul]
      have h2 : (-1 : Polynomial A)^2 = 1 := by ring
      rw [h2, one_pow]
    rw [hsign, one_mul]
  have htarget : (2 * 2 ^ (n + 1)) = D * 2 := by
    dsimp [D]; ring
  have hcoeffeq : (MvPolynomial.finSuccEquiv F (n + 3) (S (n + 1) a b)).coeff (D * 2) =
      (Polynomial.resultant (Polynomial.map η g) (Polynomial.map η f) 2 D).coeff (D * 2) := by
    have hη : MvPolynomial.finSuccEquiv F (n + 3) (S (n + 1) a b) = η (S (n + 1) a b) := rfl
    rw [hη, hmapres, hfdeg, hgdeg]
    rw [hcomm]
  rw [htarget, hcoeffeq]
  rw [hlead, hG0, hL]
  rw [resultant_sq_eval (U := U) (m := D) (hdeg := hf0deg)]
  rw [hf0eval]
end SemaevRec
open MvPolynomial Polynomial
namespace SemaevRec

lemma natDegree_eval₂Hom_le_of_natDegree_le_one {F : Type*} [Field F] {σ : Type*}
    (g : σ → F[X]) (hg : ∀ i, (g i).natDegree ≤ 1) (p : MvPolynomial σ F) :
    ((MvPolynomial.eval₂Hom (Polynomial.C) g) p).natDegree ≤ p.totalDegree := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  constructor
  · exact Nat.zero_le _
  · intro m hm
    rw [← MvPolynomial.as_sum p]
    change ((MvPolynomial.eval₂Hom (Polynomial.C) g)
      (MvPolynomial.monomial m (p.coeff m))).natDegree ≤ p.totalDegree
    rw [MvPolynomial.eval₂Hom_monomial]
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_prod_le m.support (fun i => g i ^ m i)).trans ?_
    calc ∑ i ∈ m.support, (g i ^ m i).natDegree
        ≤ ∑ i ∈ m.support, m i * (g i).natDegree :=
          Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le
      _ ≤ ∑ i ∈ m.support, m i :=
          Finset.sum_le_sum fun i _ => by simpa using Nat.mul_le_mul_left (m i) (hg i)
      _ = (Finsupp.toMultiset m).card := by
          rw [Finsupp.card_toMultiset]; rfl
      _ ≤ p.totalDegree := by
          rw [MvPolynomial.totalDegree_eq]
          exact Finset.le_sup (f := fun m : σ →₀ ℕ => (Finsupp.toMultiset m).card) hm

lemma S3_totalDegree_eq {F : Type*} [Field F] (a b : F) :
    totalDegree (SemaevS3.S3 a b) = 4 := by
  apply le_antisymm (SemaevS3.totalDegree_S3_le_four a b)
  let g : Fin 3 → F[X] := fun i => if i.val = 2 then 0 else Polynomial.X
  have hg : ∀ i, (g i).natDegree ≤ 1 := by
    intro i; dsimp [g]; split_ifs <;> simp
  have hp := natDegree_eval₂Hom_le_of_natDegree_le_one g hg (SemaevS3.S3 a b)
  have heval : (MvPolynomial.eval₂Hom (Polynomial.C) g) (SemaevS3.S3 a b) =
      Polynomial.X ^ 4 - 2 * Polynomial.C a * Polynomial.X ^ 2 - 8 * Polynomial.C b * Polynomial.X +
        Polynomial.C (a ^ 2) := by
    simp [SemaevS3.S3, g, map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [heval] at hp
  have hdeg4 : (Polynomial.X ^ 4 - 2 * Polynomial.C a * Polynomial.X ^ 2 -
      8 * Polynomial.C b * Polynomial.X + Polynomial.C (a ^ 2) : F[X]).natDegree = 4 := by
    compute_degree!
  rw [hdeg4] at hp
  exact hp

lemma S3_degreeOf_eq {F : Type*} [Field F] (a b : F) (i : Fin 3) :
    degreeOf i (SemaevS3.S3 a b) = 2 := by
  fin_cases i
  · change degreeOf (0 : Fin 3) (SemaevS3.S3 a b) = 2
    have h := MvPolynomial.degreeOf_rename_of_injective (p := SemaevS3.S3 a b)
      (f := Equiv.swap (0 : Fin 3) 2) (Equiv.injective _) (2 : Fin 3)
    rw [show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide,
      SemaevS3.rename_swap02 a b] at h
    rw [h, SemaevS3.degreeOf_S3_three_eq_two a b]
  · change degreeOf (1 : Fin 3) (SemaevS3.S3 a b) = 2
    have h := MvPolynomial.degreeOf_rename_of_injective (p := SemaevS3.S3 a b)
      (f := Equiv.swap (1 : Fin 3) 2) (Equiv.injective _) (2 : Fin 3)
    rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide,
      SemaevS3.rename_swap12 a b] at h
    rw [h, SemaevS3.degreeOf_S3_three_eq_two a b]
  · change degreeOf (2 : Fin 3) (SemaevS3.S3 a b) = 2
    exact SemaevS3.degreeOf_S3_three_eq_two a b

lemma degreeOf_rename_perm {R : Type*} [CommRing R] {σ τ : Type*}
    (e : σ ≃ τ) (p : MvPolynomial σ R) (j : τ) :
    degreeOf j (rename e p) = degreeOf (e.symm j) p := by
  have h := MvPolynomial.degreeOf_rename_of_injective (p := p) e.injective (e.symm j)
  simpa using h

lemma totalDegree_rename_perm {R : Type*} [CommRing R] {σ τ : Type*}
    (e : σ ≃ τ) (p : MvPolynomial σ R) :
    totalDegree (rename e p) = totalDegree p := by
  apply le_antisymm (MvPolynomial.totalDegree_rename_le e p)
  have h := MvPolynomial.totalDegree_rename_le (f := e.symm) (p := rename e p)
  have hcomp : rename e.symm (rename e p) = p := by
    rw [MvPolynomial.rename_rename]; simp
  rw [hcomp] at h
  exact h

lemma square_nonzero {R : Type*} [CommRing R] [NoZeroDivisors R] {σ : Type*}
    {p : MvPolynomial σ R} (hp : p ≠ 0) : p ^ 2 ≠ 0 := pow_ne_zero 2 hp

lemma S_exact_all (n : ℕ) {F : Type*} [Field F] (a b : F) :
    (∀ i : Fin (n + 3), degreeOf i (S n a b) = 2 ^ (n + 1)) ∧
    totalDegree (S n a b) = (n + 2) * 2 ^ (n + 1) ∧
    S n a b ≠ 0 := by
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro i; simpa [S] using S3_degreeOf_eq a b i
      · simpa [S] using S3_totalDegree_eq a b
      · intro h0
        have := (show degreeOf (0 : Fin 3) (S 0 a b) = 2 by simpa [S] using S3_degreeOf_eq a b 0)
        rw [h0, MvPolynomial.degreeOf_zero] at this
        norm_num at this
  | succ n ih =>
      obtain ⟨ihdeg, ihtot, ihne⟩ := ih
      let p := S n a b
      let q := S (n + 1) a b
      let D := 2 ^ (n + 1)
      have hpdeg0 : degreeOf (0 : Fin (n + 3)) p = D := by simpa [D, p] using ihdeg 0
      have hlead := S_succ_coeff n a b hpdeg0
      let A := MvPolynomial (Fin (n + 3)) F
      have hrename_ne : rename (rot n) p ≠ 0 := by
        intro hz
        exact ihne ((MvPolynomial.rename_eq_zero_iff_of_injective p (rot n).injective).mp hz)
      have hcoeff_ne : (rename (rot n) p) ^ 2 ≠ 0 := square_nonzero hrename_ne
      have hcoeff_ne' : (MvPolynomial.finSuccEquiv F (n + 3) q).coeff (2 * D) ≠ 0 := by
        dsimp [q, p, D] at hlead ⊢
        rw [show 2 * 2 ^ (n + 1) = 2 * D by rfl]
        rw [hlead]
        exact hcoeff_ne
      have hupper0 : degreeOf (0 : Fin (n + 4)) q ≤ 2 * D := by
        have h := degreeOf_S_le (n + 1) a b (0 : Fin (n + 4))
        have hpow : 2 ^ (n + 1 + 1) = 2 * D := by dsimp [D]; ring
        simpa [q, hpow] using h
      have hnat_le : (MvPolynomial.finSuccEquiv F (n + 3) q).natDegree ≤ 2 * D := by
        rw [MvPolynomial.natDegree_finSuccEquiv]; exact hupper0
      have hnat_eq : (MvPolynomial.finSuccEquiv F (n + 3) q).natDegree = 2 * D :=
        Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hnat_le hcoeff_ne'
      have hdeg0q : degreeOf (0 : Fin (n + 4)) q = 2 * D := by
        rw [← MvPolynomial.natDegree_finSuccEquiv]; exact hnat_eq
      have hdegall : ∀ i : Fin (n + 4), degreeOf i q = 2 * D := by
        intro i
        refine le_antisymm ?_ ?_
        · have h := degreeOf_S_le (n + 1) a b i
          have hpow : 2 ^ (n + 1 + 1) = 2 * D := by dsimp [D]; ring
          simpa [q, hpow] using h
        · by_cases hi : i = 0
          · subst i; omega
          · let j : Fin (n + 3) := ⟨i.val - 1, by
              have := i.isLt; have hi0 : i.val ≠ 0 := fun h0 => hi (Fin.ext h0); omega⟩
            have hij : i = j.succ := Fin.ext (by
              dsimp [j]; have := i.isLt; have hi0 : i.val ≠ 0 := fun h0 => hi (Fin.ext h0); omega)
            rw [hij]
            have hfin := MvPolynomial.degreeOf_coeff_finSuccEquiv q j (2 * D)
            have hleadq : (MvPolynomial.finSuccEquiv F (n + 3) q).coeff (2 * D) =
                (rename (rot n) p) ^ 2 := by
              dsimp [q, p, D] at hlead ⊢
              rw [show 2 * 2 ^ (n + 1) = 2 * D by rfl]
              exact hlead
            rw [hleadq] at hfin
            have hsq_deg : degreeOf j ((rename (rot n) p) ^ 2) = 2 * D := by
              rw [MvPolynomial.degreeOf_pow_eq j (rename (rot n) p) 2 hrename_ne]
              have hren := degreeOf_rename_perm (rot n) p j
              have hsym : degreeOf ((rot n).symm j) p = D := by
                simpa [p, D] using ihdeg ((rot n).symm j)
              rw [hren, hsym]
            exact hsq_deg.symm ▸ hfin
      have hqne : q ≠ 0 := by
        intro hz
        have h := hdeg0q
        rw [hz, MvPolynomial.degreeOf_zero] at h
        have hpos : 0 < 2 * D := by dsimp [D]; positivity
        omega
      -- total degree
      have htot_upper : totalDegree q ≤ (n + 1 + 2) * 2 ^ (n + 1 + 1) := by
        simpa [q] using totalDegree_S_le (n + 1) a b
      have htot_lower : (n + 1 + 2) * 2 ^ (n + 1 + 1) ≤ totalDegree q := by
        let L := (MvPolynomial.finSuccEquiv F (n + 3) q).coeff (2 * D)
        have hLdef : L = (rename (rot n) p) ^ 2 := by
          dsimp [L, q, p, D]
          rw [show 2 * 2 ^ (n + 1) = 2 * D by rfl]
          exact hlead
        have hLne : L ≠ 0 := by rw [hLdef]; exact hcoeff_ne
        have hLdeg : totalDegree L = 2 * ((n + 2) * D) := by
          rw [hLdef, pow_two]
          have hren_tot : totalDegree (rename (rot n) p) = (n + 2) * D := by
            rw [totalDegree_rename_perm]
            simpa [p, D] using ihtot
          have h2 := MvPolynomial.totalDegree_mul_of_isDomain (f := rename (rot n) p)
            (g := rename (rot n) p) hrename_ne hrename_ne
          rw [h2, hren_tot]; ring
        have hle := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le q (2 * D) (by
          dsimp [L] at hLne ⊢; exact hLne)
        -- hle : totalDegree coeff + 2*D ≤ totalDegree q
        have hcalc : 2 * ((n + 2) * D) + 2 * D = (n + 3) * (2 * D) := by ring
        rw [show L = (MvPolynomial.finSuccEquiv F (n + 3) q).coeff (2 * D) from rfl] at hLdeg
        rw [hLdeg] at hle
        have htarget : (n + 1 + 2) * 2 ^ (n + 1 + 1) = (n + 3) * (2 * D) := by
          dsimp [D]; ring
        rw [htarget, ← hcalc]
        exact hle
      refine ⟨?_, ?_, hqne⟩
      · intro i
        have hpow : 2 * D = 2 ^ (n + 1 + 1) := by
          dsimp [D]; rw [pow_succ, mul_comm]
          rfl
        rw [← hpow]
        exact hdegall i
      · apply le_antisymm
        · have : totalDegree q ≤ (n + 3) * 2 ^ (n + 2) := by
            simpa using htot_upper
          simpa using this
        · have := htot_lower
          simpa using this
end SemaevRec
open MvPolynomial Polynomial
namespace SemaevRec

def shiftVal (k : ℕ) {F : Type*} (x : Fin (k + 4) → F) (t : F) : Fin (k + 3) → F :=
  fun j => if h : j.val = 0 then t else x ⟨j.val, by have := j.isLt; omega⟩

def Chain {F : Type*} [CommRing F] (a b : F) : (n : ℕ) → (Fin (n + 3) → F) → Prop
  | 0, x => SemaevS3.S3eval a b (x 0) (x 1) (x 2) = 0
  | k + 1, x =>
      ∃ t : F, Chain a b k (shiftVal k x t) ∧
        SemaevS3.S3eval a b (x ⟨k + 3, by omega⟩) (x 0) t = 0

private lemma ev_shift_embP (k : ℕ) {F : Type*} (x : Fin (k + 4) → F) (t : F) :
    ((fun o : Option (Fin (k + 4)) => Option.elim o t x) ∘ embP k) = shiftVal k x t := by
  funext j
  by_cases h : j.val = 0
  · simp [Function.comp_apply, embP, shiftVal, h]
  · simp [Function.comp_apply, embP, shiftVal, h]

private lemma ev_shift_embN (k : ℕ) {F : Type*} (x : Fin (k + 4) → F) (t : F) :
    ((fun o : Option (Fin (k + 4)) => Option.elim o t x) ∘ embN k) =
      ![x ⟨k + 3, by omega⟩, x 0, t] := by
  funext j
  fin_cases j <;> simp [Function.comp_apply, embN]

private lemma resultant_zero_of_common_root {F : Type*} [Field F]
    (f g : F[X]) (m n : ℕ)
    (hfdeg : f.natDegree ≤ m) (hgdeg : g.natDegree ≤ n)
    (hn : 0 < n) (t : F) (hf : f.eval t = 0) (hg : g.eval t = 0) :
    Polynomial.resultant f g m n = 0 := by
  by_cases hf0 : f = 0
  · subst f
    rw [Polynomial.resultant_zero_left, zero_pow hn.ne', zero_mul]
  · by_cases hg0 : g = 0
    · subst g
      by_cases hm : m = 0
      · have hconst : f.natDegree = 0 := le_antisymm (hm ▸ hfdeg) (Nat.zero_le _)
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hconst
        rw [← hc] at hf hf0
        simp only [Polynomial.eval_C] at hf
        exact (hf0 (by rw [hf]; simp)).elim
      · have hmp : 0 < m := Nat.pos_of_ne_zero hm
        rw [Polynomial.resultant_zero_right, zero_pow hmp.ne', zero_mul]
    · have hnotcop : ¬ IsCoprime f g := by
        intro hcop
        rcases hcop with ⟨u, v, huv⟩
        have heval := congrArg (Polynomial.eval t) huv
        simp [hf, hg] at heval
      have hdef : Polynomial.resultant f g = 0 :=
        Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hf0, hnotcop⟩
      obtain ⟨km, hkm⟩ : ∃ km, m = f.natDegree + km := ⟨m - f.natDegree, by omega⟩
      obtain ⟨kn, hkn⟩ : ∃ kn, n = g.natDegree + kn := ⟨n - g.natDegree, by omega⟩
      rw [hkm, hkn]
      rw [Polynomial.resultant_add_left_deg (f := f) (g := g)
        (m := f.natDegree) (n := g.natDegree + kn) (k := km) (le_refl _)]
      rw [Polynomial.resultant_add_right_deg (f := f) (g := g)
        (m := f.natDegree) (n := g.natDegree) (k := kn) (le_refl _)]
      simp [hdef]

theorem eval_S_zero_of_chain (n : ℕ) {F : Type*} [Field F] (a b : F)
    (x : Fin (n + 3) → F) (h : Chain a b n x) :
    MvPolynomial.eval x (S n a b) = 0 := by
  induction n with
  | zero =>
      have hx : x = ![x 0, x 1, x 2] := by
        funext i; fin_cases i <;> rfl
      change SemaevS3.S3eval a b (x 0) (x 1) (x 2) = 0 at h
      change MvPolynomial.eval x (SemaevS3.S3 a b) = 0
      rw [hx, SemaevS3.eval_S3]
      simpa using h
  | succ k ih =>
      obtain ⟨t, hchain, hS3⟩ := h
      let f : (MvPolynomial (Fin (k + 4)) F)[X] :=
        optionEquivLeft F (Fin (k + 4)) (rename (embP k) (S k a b))
      let g : (MvPolynomial (Fin (k + 4)) F)[X] :=
        optionEquivLeft F (Fin (k + 4)) (rename (embN k) (SemaevS3.S3 a b))
      change MvPolynomial.eval x (Polynomial.resultant f g) = 0
      rw [← Polynomial.resultant_map_map (f := f) (g := g)
        (m := f.natDegree) (n := g.natDegree) (MvPolynomial.eval x)]
      have hf_map : (f.map (MvPolynomial.eval x)).eval t = 0 := by
        have heq := MvPolynomial.optionEquivLeft_elim_eval (R := F) (S₁ := Fin (k + 4)) x t
          (rename (embP k) (S k a b))
        dsimp only [f]
        rw [← heq, MvPolynomial.eval_rename, ev_shift_embP]
        exact ih (shiftVal k x t) hchain
      have hg_map : (g.map (MvPolynomial.eval x)).eval t = 0 := by
        have heq := MvPolynomial.optionEquivLeft_elim_eval (R := F) (S₁ := Fin (k + 4)) x t
          (rename (embN k) (SemaevS3.S3 a b))
        dsimp only [g]
        rw [← heq, MvPolynomial.eval_rename, ev_shift_embN, SemaevS3.eval_S3]
        simpa using hS3
      have hfdeg : (f.map (MvPolynomial.eval x)).natDegree ≤ f.natDegree :=
        Polynomial.natDegree_map_le
      have hgdeg : (g.map (MvPolynomial.eval x)).natDegree ≤ g.natDegree :=
        Polynomial.natDegree_map_le
      have hn : 0 < g.natDegree := by
        dsimp only [g]
        rw [g_natDegree_eq k a b]
        norm_num
      exact resultant_zero_of_common_root _ _ _ _ hfdeg hgdeg hn t hf_map hg_map

end SemaevRec
open MvPolynomial Polynomial
namespace SemaevRec

def OnCurve {F : Type*} [CommRing F] (a b : F) (P : F × F) : Prop :=
  P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b

def negPt {F : Type*} [CommRing F] (P : F × F) : F × F := (P.1, -P.2)

def addPt {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let lam := (Q.2 - P.2) / (Q.1 - P.1)
  let x := lam ^ 2 - P.1 - Q.1
  (x, lam * (P.1 - x) - P.2)

lemma negPt_onCurve {F : Type*} [CommRing F] (a b : F) {P : F × F}
    (h : OnCurve a b P) : OnCurve a b (negPt P) := by
  dsimp only [OnCurve, negPt] at h ⊢
  simpa [neg_sq] using h

lemma addPt_onCurve {F : Type*} [Field F] (a b : F) {P Q : F × F}
    (hP : OnCurve a b P) (hQ : OnCurve a b Q) (hx : P.1 ≠ Q.1) :
    OnCurve a b (addPt P Q) := by
  obtain ⟨u, y1⟩ := P
  obtain ⟨v, y2⟩ := Q
  dsimp only [OnCurve, addPt] at hP hQ ⊢
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  set lam := (y2 - y1) / (v - u)
  set mu := y1 - lam * u
  set x3 := lam ^ 2 - u - v
  have hlam : lam * (v - u) = y2 - y1 := by
    dsimp only [lam]
    field_simp [hvu]
  have hline : ∀ x : F,
      x ^ 3 + a * x + b - (lam * x + mu) ^ 2 =
        (x - u) * (x - v) * (x - x3) := by
    intro x
    have h1 : lam * u + mu = y1 := by dsimp only [mu]; ring
    have h2 : lam * v + mu = y2 := by
      have : lam * v + mu = (lam * u + mu) + lam * (v - u) := by ring
      rw [h1, hlam] at this
      linear_combination this
    have hu : u ^ 3 + a * u + b - (lam * u + mu) ^ 2 = 0 := by
      rw [h1]; linear_combination -hP
    have hv : v ^ 3 + a * v + b - (lam * v + mu) ^ 2 = 0 := by
      rw [h2]; linear_combination -hQ
    have hdiff : x ^ 3 + a * x + b - (lam * x + mu) ^ 2 -
          (x - u) * (x - v) * (x - x3) =
        ((v - x) / (v - u)) * (u ^ 3 + a * u + b - (lam * u + mu) ^ 2) +
        ((x - u) / (v - u)) * (v ^ 3 + a * v + b - (lam * v + mu) ^ 2) := by
      dsimp only [x3]
      field_simp [hvu]
      ring
    have hA : x ^ 3 + a * x + b - (lam * x + mu) ^ 2 -
        (x - u) * (x - v) * (x - x3) = 0 := by rw [hdiff, hu, hv]; ring
    exact sub_eq_zero.mp hA
  have hval := hline x3
  have hzero : (x3 - u) * (x3 - v) * (x3 - x3) = 0 := by ring
  rw [hzero] at hval
  have hy : lam * (u - x3) - y1 = -(lam * x3 + mu) := by
    dsimp only [mu]; ring
  rw [show (x3 ^ 3 + a * x3 + b) = (lam * x3 + mu) ^ 2 from sub_eq_zero.mp hval, hy]
  ring

end SemaevRec
open MvPolynomial Polynomial
namespace SemaevRec

def candPt {F : Type*} [Field F] : (n : ℕ) →
    (Fin (n + 2) → F × F) → (Fin (n + 1) → Bool) → F × F
  | 0, pts, mask =>
      addPt (pts 0) (if mask 0 then pts 1 else negPt (pts 1))
  | n + 1, pts, mask =>
      let prevPts : Fin (n + 2) → F × F := fun i => pts i.castSucc
      let R := candPt n prevPts (Fin.init mask)
      let Q := pts (Fin.last (n + 2))
      if mask (Fin.last (n + 1)) then addPt Q R else addPt Q (negPt R)

def Good {F : Type*} [Field F] (a b : F) : (n : ℕ) →
    (Fin (n + 2) → F × F) → Prop
  | 0, pts =>
      OnCurve a b (pts 0) ∧ OnCurve a b (pts 1) ∧ (pts 0).1 ≠ (pts 1).1
  | n + 1, pts =>
      Good a b n (fun i => pts i.castSucc) ∧
      OnCurve a b (pts (Fin.last (n + 2))) ∧
      ∀ mask : Fin (n + 1) → Bool,
        (pts (Fin.last (n + 2))).1 ≠
          (candPt n (fun i => pts i.castSucc) mask).1

lemma candPt_onCurve {F : Type*} [Field F] (a b : F) :
    ∀ (n : ℕ) (pts : Fin (n + 2) → F × F), Good a b n pts →
      ∀ mask : Fin (n + 1) → Bool, OnCurve a b (candPt n pts mask)
  | 0, pts, h, mask => by
      obtain ⟨h0, h1, hne⟩ := h
      dsimp only [candPt]
      split_ifs with hm
      · exact addPt_onCurve a b h0 h1 hne
      · exact addPt_onCurve a b h0 (negPt_onCurve a b h1) hne
  | n + 1, pts, h, mask => by
      obtain ⟨hp, hQ, hne⟩ := h
      dsimp only [candPt]
      set prevPts : Fin (n + 2) → F × F := fun i => pts i.castSucc
      have hR := candPt_onCurve a b n prevPts hp (Fin.init mask)
      split_ifs with hm
      · exact addPt_onCurve a b hQ hR (hne (Fin.init mask))
      · exact addPt_onCurve a b hQ (negPt_onCurve a b hR) (hne (Fin.init mask))

def tupleOfCand {F : Type*} [Field F] (n : ℕ)
    (pts : Fin (n + 2) → F × F) (mask : Fin (n + 1) → Bool) :
    Fin (n + 3) → F :=
  fun i => if h : i.val = 0 then (candPt n pts mask).1
    else (pts ⟨i.val - 1, by have := i.isLt; omega⟩).1

lemma S3eval_addPt_zero {F : Type*} [Field F] (a b : F) {P Q : F × F}
    (hP : OnCurve a b P) (hQ : OnCurve a b Q) (hx : P.1 ≠ Q.1) :
    SemaevS3.S3eval a b P.1 Q.1 (addPt P Q).1 = 0 := by
  have hp : P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b := hP
  have hq : Q.2 ^ 2 = Q.1 ^ 3 + a * Q.1 + b := hQ
  refine (SemaevS3.S3eval_eq_zero_iff a b P.1 Q.1 P.2 Q.2 (addPt P Q).1
    hp hq hx).mpr ?_
  left
  dsimp only [addPt]

lemma candPt_chain {F : Type*} [Field F] (a b : F) :
    ∀ (n : ℕ) (pts : Fin (n + 2) → F × F), Good a b n pts →
      ∀ mask : Fin (n + 1) → Bool,
        Chain a b n (tupleOfCand n pts mask)
  | 0, pts, h, mask => by
      obtain ⟨h0, h1, hne⟩ := h
      change SemaevS3.S3eval a b (tupleOfCand 0 pts mask 0)
        (tupleOfCand 0 pts mask 1) (tupleOfCand 0 pts mask 2) = 0
      have ht0 : tupleOfCand 0 pts mask 0 = (candPt 0 pts mask).1 := by
        simp [tupleOfCand]
      have ht1 : tupleOfCand 0 pts mask 1 = (pts 0).1 := by simp [tupleOfCand]
      have ht2 : tupleOfCand 0 pts mask 2 = (pts 1).1 := by simp [tupleOfCand]
      rw [ht0, ht1, ht2]
      by_cases hm : mask 0
      · have hroot : (candPt 0 pts mask).1 = (addPt (pts 0) (pts 1)).1 := by
          simp [candPt, hm]
        rw [hroot, SemaevS3.S3eval_swap01, SemaevS3.S3eval_swap12]
        exact S3eval_addPt_zero a b h0 h1 hne
      · have hroot : (candPt 0 pts mask).1 =
            (addPt (pts 0) (negPt (pts 1))).1 := by
          simp [candPt, hm]
        have h1n := negPt_onCurve a b h1
        have hne' : (pts 0).1 ≠ (negPt (pts 1)).1 := by simpa [negPt] using hne
        rw [hroot, SemaevS3.S3eval_swap01, SemaevS3.S3eval_swap12]
        simpa [negPt] using S3eval_addPt_zero a b h0 h1n hne'
  | n + 1, pts, h, mask => by
      obtain ⟨hp, hQ, hne⟩ := h
      set prevPts : Fin (n + 2) → F × F := fun i => pts i.castSucc
      let R := candPt n prevPts (Fin.init mask)
      let Q := pts (Fin.last (n + 2))
      let x := tupleOfCand (n + 1) pts mask
      have hRcurve : OnCurve a b R := candPt_onCurve a b n prevPts hp (Fin.init mask)
      refine ⟨R.1, ?_, ?_⟩
      · have hEqFun : shiftVal n x R.1 = tupleOfCand n prevPts (Fin.init mask) := by
          funext j
          by_cases hj : j.val = 0
          · simp [shiftVal, tupleOfCand, hj, R]
          · simp only [shiftVal, x, tupleOfCand, hj, dite_false]
            have hidx : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (n + 3)) =
                (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (n + 2)).castSucc := by
              apply Fin.ext; rfl
            rw [hidx]
        rw [hEqFun]
        exact candPt_chain a b n prevPts hp (Fin.init mask)
      · have hxQ : tupleOfCand (n + 1) pts mask ⟨n + 3, by omega⟩ = Q.1 := by
          simp only [tupleOfCand]
          have hne0 : (⟨n + 3, by omega⟩ : Fin (n + 4)).val ≠ 0 := by simp
          rw [dite_eq_right hne0]
          congr 1
        have hx0 : tupleOfCand (n + 1) pts mask 0 = (candPt (n + 1) pts mask).1 := by
          simp [tupleOfCand]
        rw [hxQ, hx0]
        dsimp only [candPt]
        split_ifs with hm
        · have hS3 := S3eval_addPt_zero a b hQ hRcurve (hne (Fin.init mask))
          rw [SemaevS3.S3eval_swap12]
          simpa [R] using hS3
        · have hRn := negPt_onCurve a b hRcurve
          have hne' : Q.1 ≠ (negPt R).1 := by
            simpa [negPt] using hne (Fin.init mask)
          have hS3 := S3eval_addPt_zero a b hQ hRn hne'
          rw [SemaevS3.S3eval_swap12]
          simpa [R, negPt] using hS3

end SemaevRec
open MvPolynomial Polynomial
namespace SemaevRec

def RootsDistinct {F : Type*} [Field F] (n : ℕ)
    (pts : Fin (n + 2) → F × F) : Prop :=
  Function.Injective (fun mask : Fin (n + 1) → Bool =>
    (candPt n pts mask).1)

noncomputable def evalPoly {F : Type*} [Field F] (n : ℕ) (a b : F)
    (pts : Fin (n + 2) → F × F) : F[X] :=
  Polynomial.map (MvPolynomial.eval (fun j : Fin (n + 2) => (pts j).1))
    (MvPolynomial.finSuccEquiv F (n + 2) (S n a b))

lemma cons_root_eq_tupleOfCand {F : Type*} [Field F] (n : ℕ)
    (pts : Fin (n + 2) → F × F) (mask : Fin (n + 1) → Bool) :
    Fin.cons (candPt n pts mask).1 (fun j : Fin (n + 2) => (pts j).1) =
      tupleOfCand n pts mask := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [tupleOfCand]
  · simp [tupleOfCand]

lemma evalPoly_eval {F : Type*} [Field F] (n : ℕ) (a b : F)
    (pts : Fin (n + 2) → F × F) (x0 : F) :
    (evalPoly n a b pts).eval x0 =
      MvPolynomial.eval (Fin.cons x0 (fun j : Fin (n + 2) => (pts j).1))
        (S n a b) := by
  dsimp only [evalPoly]
  exact (MvPolynomial.eval_eq_eval_mv_eval' (fun j : Fin (n + 2) => (pts j).1) x0
    (S n a b)).symm

lemma mask_card (n : ℕ) : Fintype.card (Fin (n + 1) → Bool) = 2 ^ (n + 1) := by
  simp

theorem root_splitting_card {F : Type*} [Field F] [DecidableEq F] (n : ℕ)
    (pts : Fin (n + 2) → F × F) (hdist : RootsDistinct n pts) :
    (Finset.univ.image (fun mask : Fin (n + 1) → Bool =>
      (candPt n pts mask).1)).card = 2 ^ (n + 1) := by
  rw [Finset.card_image_of_injective]
  · change Fintype.card (Fin (n + 1) → Bool) = 2 ^ (n + 1)
    exact mask_card n
  · intro x y hxy
    exact hdist hxy

theorem eval_S_zero_of_root_mask {F : Type*} [Field F] (a b : F) :
    ∀ (n : ℕ) (pts : Fin (n + 2) → F × F), Good a b n pts →
      ∀ mask : Fin (n + 1) → Bool,
        MvPolynomial.eval
          (Fin.cons (candPt n pts mask).1 (fun j : Fin (n + 2) => (pts j).1))
          (S n a b) = 0 := by
  intro n pts hgood mask
  rw [cons_root_eq_tupleOfCand n pts mask]
  exact eval_S_zero_of_chain n a b (tupleOfCand n pts mask)
    (candPt_chain a b n pts hgood mask)

theorem root_splitting_factor {F : Type*} [Field F] [DecidableEq F]
    (n : ℕ) (a b : F) (pts : Fin (n + 2) → F × F)
    (hgood : Good a b n pts) (hdist : RootsDistinct n pts)
    (hdeg : (evalPoly n a b pts).natDegree = 2 ^ (n + 1)) :
    let Sset : Finset F := Finset.univ.image (fun mask : Fin (n + 1) → Bool =>
      (candPt n pts mask).1)
    evalPoly n a b pts = Polynomial.C (evalPoly n a b pts).leadingCoeff *
      (Sset.val.map fun r => Polynomial.X - Polynomial.C r).prod := by
  dsimp only
  let P := evalPoly n a b pts
  let Sset : Finset F := Finset.univ.image (fun mask : Fin (n + 1) → Bool =>
    (candPt n pts mask).1)
  have hcard : Sset.card = 2 ^ (n + 1) := by
    dsimp only [Sset]
    rw [Finset.card_image_of_injective]
    · exact mask_card n
    · intro x y hxy
      exact hdist hxy
  have hP0 : P ≠ 0 := by
    intro h0
    have hdeg' : P.natDegree = 2 ^ (n + 1) := hdeg
    rw [h0, Polynomial.natDegree_zero] at hdeg'
    have hpos : 0 < 2 ^ (n + 1) := by positivity
    omega
  have hS : ∀ x ∈ Sset, P.eval x = 0 := by
    intro x hx
    dsimp only [Sset] at hx
    rcases Finset.mem_image.mp hx with ⟨mask, _, rfl⟩
    dsimp only [P]
    rw [evalPoly_eval]
    exact eval_S_zero_of_root_mask a b n pts hgood mask
  have hle : P.natDegree ≤ Sset.card := by
    dsimp only [P]
    rw [hdeg, hcard]
  have hroots : P.roots = Sset.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hS hle hP0
  have hrootscard : P.roots.card = P.natDegree := by
    rw [hroots]
    dsimp only [Sset]
    rw [Finset.card_val, Finset.card_image_of_injective _ (fun x y hxy => hdist hxy)]
    change Fintype.card (Fin (n + 1) → Bool) = P.natDegree
    rw [mask_card]
    dsimp only [P]
    exact hdeg.symm
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hrootscard
  rw [hroots] at hfac
  exact hfac.symm

theorem root_splitting_iff {F : Type*} [Field F] (n : ℕ) (a b : F)
    (pts : Fin (n + 2) → F × F)
    (hgood : Good a b n pts) (hdist : RootsDistinct n pts)
    (hdeg : (evalPoly n a b pts).natDegree = 2 ^ (n + 1)) (x0 : F) :
    MvPolynomial.eval
        (Fin.cons x0 (fun j : Fin (n + 2) => (pts j).1)) (S n a b) = 0 ↔
      ∃ mask : Fin (n + 1) → Bool, x0 = (candPt n pts mask).1 := by
  classical
  let P := evalPoly n a b pts
  let Sset : Finset F := Finset.univ.image (fun mask : Fin (n + 1) → Bool =>
    (candPt n pts mask).1)
  have hcard : Sset.card = 2 ^ (n + 1) := by
    dsimp only [Sset]
    rw [Finset.card_image_of_injective]
    · exact mask_card n
    · intro x y hxy
      exact hdist hxy
  have hP0 : P ≠ 0 := by
    intro h0
    have hdeg' : P.natDegree = 2 ^ (n + 1) := hdeg
    rw [h0, Polynomial.natDegree_zero] at hdeg'
    have hpos : 0 < 2 ^ (n + 1) := by positivity
    omega
  have hS : ∀ x ∈ Sset, P.eval x = 0 := by
    intro x hx
    dsimp only [Sset] at hx
    rcases Finset.mem_image.mp hx with ⟨mask, _, rfl⟩
    dsimp only [P]
    rw [evalPoly_eval]
    exact eval_S_zero_of_root_mask a b n pts hgood mask
  have hle : P.natDegree ≤ Sset.card := by
    dsimp only [P]
    rw [hdeg, hcard]
  have hroots : P.roots = Sset.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hS hle hP0
  rw [← evalPoly_eval n a b pts x0]
  change P.eval x0 = 0 ↔ _
  rw [show P.eval x0 = 0 ↔ x0 ∈ P.roots by
    rw [Polynomial.mem_roots hP0]; rfl]
  rw [hroots]
  simp only [Finset.mem_val, Sset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨mask, hmask⟩; exact ⟨mask, hmask.symm⟩
  · rintro ⟨mask, hmask⟩; exact ⟨mask, hmask.symm⟩

end SemaevRec
namespace SemaevFinal
open MvPolynomial Polynomial

noncomputable def S2 (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R := X 0 - X 1

private lemma deg_sub_le' {R : Type*} [CommRing R] [Nontrivial R] {σ : Type*}
    (i : σ) (p q : MvPolynomial σ R) :
    degreeOf i (p - q) ≤ max (degreeOf i p) (degreeOf i q) := by
  rw [sub_eq_add_neg]
  refine (degreeOf_add_le i p (-q)).trans ?_
  have hneg : degreeOf i (-q) = degreeOf i q := by
    rw [degreeOf_eq_sup, degreeOf_eq_sup, support_neg]
  rw [hneg]

private lemma single_one_ne_single_zero :
    (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
  intro h; have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at h0

private lemma single_zero_ne_single_one :
    (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
  intro h; have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at h0

lemma S2_degreeOf (R : Type*) [CommRing R] [Nontrivial R] (i : Fin 2) :
    degreeOf i (S2 R) = 1 := by
  have hull : degreeOf i (S2 R) ≤ 1 := by
    unfold S2
    refine (deg_sub_le' i (X 0) (X 1)).trans ?_
    fin_cases i <;> simp [degreeOf_X]
  apply le_antisymm hull
  fin_cases i
  · let m : Fin 2 →₀ ℕ := Finsupp.single 0 1
    have hmem : m ∈ (S2 R).support := by
      rw [MvPolynomial.mem_support_iff]; simp [S2, m, MvPolynomial.coeff_X, single_one_ne_single_zero]
    have hle := monomial_le_degreeOf (0 : Fin 2) hmem
    simpa [m] using hle
  · let m : Fin 2 →₀ ℕ := Finsupp.single 1 1
    have hmem : m ∈ (S2 R).support := by
      rw [MvPolynomial.mem_support_iff]; simp [S2, m, MvPolynomial.coeff_X, single_zero_ne_single_one]
    have hle := monomial_le_degreeOf (1 : Fin 2) hmem
    simpa [m] using hle

lemma S2_totalDegree (R : Type*) [CommRing R] [Nontrivial R] :
    totalDegree (S2 R) = 1 := by
  have hle : totalDegree (S2 R) ≤ 1 := by
    unfold S2
    rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans ?_
    have h1 : totalDegree (X 0 : MvPolynomial (Fin 2) R) = 1 := by simp
    have h2 : totalDegree (-(X 1 : MvPolynomial (Fin 2) R)) = 1 := by simp
    rw [h1, h2]; simp
  apply le_antisymm hle
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 1
  have hmem : m ∈ (S2 R).support := by
    rw [MvPolynomial.mem_support_iff]; simp [S2, m, MvPolynomial.coeff_X, single_one_ne_single_zero]
  have hle' := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => (Finsupp.toMultiset s).card) hmem
  rw [MvPolynomial.totalDegree_eq]
  have hcard : (Finsupp.toMultiset m).card = 1 := by simp [m]
  simpa [hcard] using hle'

def D (k : ℕ) : ℕ := 2 ^ (k - 2)
def T (k : ℕ) : ℕ := (k - 1) * 2 ^ (k - 2)

lemma semaev_degree_n (n : ℕ) {F : Type*} [Field F] (a b : F) (i : Fin (n + 3)) :
    degreeOf i (SemaevRec.S n a b) = 2 ^ (n + 1) :=
  (SemaevRec.S_exact_all n a b).1 i

lemma semaev_total_n (n : ℕ) {F : Type*} [Field F] (a b : F) :
    totalDegree (SemaevRec.S n a b) = (n + 2) * 2 ^ (n + 1) :=
  (SemaevRec.S_exact_all n a b).2.1

lemma semaev_degree_D (n : ℕ) {F : Type*} [Field F] (a b : F)
    (i : Fin (n + 3)) :
    degreeOf i (SemaevRec.S n a b) = D (n + 3) := by
  rw [semaev_degree_n n a b i]
  dsimp only [D]
  have h : n + 3 - 2 = n + 1 := by omega
  rw [h]

lemma semaev_total_T (n : ℕ) {F : Type*} [Field F] (a b : F) :
    totalDegree (SemaevRec.S n a b) = T (n + 3) := by
  rw [semaev_total_n n a b]
  dsimp only [T]
  have h1 : n + 3 - 2 = n + 1 := by omega
  have h2 : n + 3 - 1 = n + 2 := by omega
  rw [h1, h2]

lemma S2_root_splitting {R : Type*} [CommRing R] (x0 x1 : R) :
    MvPolynomial.eval ![x0, x1] (S2 R) = 0 ↔ x0 = x1 := by
  unfold S2
  simp only [map_sub, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact sub_eq_zero

lemma semaev_degree_profile :
    D 2 = 1 ∧ T 2 = 1 ∧ D 3 = 2 ∧ T 3 = 4 ∧ D 4 = 4 ∧ T 4 = 12 ∧
    D 5 = 8 ∧ T 5 = 32 ∧ D 6 = 16 ∧ T 6 = 80 := by
  norm_num [D, T]

theorem S3_two_root_splitting {F : Type*} [Field F]
    (a b u v y1 y2 w : F)
    (hP : y1 ^ 2 = u ^ 3 + a * u + b)
    (hQ : y2 ^ 2 = v ^ 3 + a * v + b) (hx : u ≠ v) :
    MvPolynomial.eval ![u, v, w] (SemaevS3.S3 a b) = 0 ↔
      w = ((y2 - y1) / (v - u)) ^ 2 - u - v ∨
      w = ((-y2 - y1) / (v - u)) ^ 2 - u - v := by
  rw [SemaevS3.eval_S3]
  exact SemaevS3.S3eval_eq_zero_iff a b u v y1 y2 w hP hQ hx

end SemaevFinal
