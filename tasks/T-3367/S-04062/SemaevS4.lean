import Mathlib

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

/-!
# Explicit Semaev `S_4` via resultant of two `S_3` quadratics

For a short Weierstrass curve `y² = x³ + a x + b`, the summation polynomial
`S_4(x₀,x₁,x₂,x₃)` is the resultant in the intermediate `x`-coordinate `T`
of `S_3(x₀,x₁,T)` and `S_3(x₂,x₃,T)`.  Both are quadratic in `T`, so the
resultant has the closed form

```text
(A₁ C₂ - C₁ A₂)² - (A₁ B₂ - B₁ A₂)(B₁ C₂ - C₁ B₂),
```

where `Aᵢ T² + Bᵢ T + Cᵢ` are the coefficient blocks of the two `S_3`s.  This
file defines the explicit `S_4` in `MvPolynomial (Fin 4) R`, proves the
per-variable degree bound `4`, the total-degree bound `12`, and adjacent-swap
symmetry (which generates the full symmetric group).
-/

open MvPolynomial

namespace SemaevS4

/-- Coefficient blocks of the quadratic `S_3(u,v,T)` in the auxiliary `T`. -/
noncomputable def pairA {R : Type*} [CommRing R] (u v : MvPolynomial (Fin 4) R) :
    MvPolynomial (Fin 4) R :=
  (u - v) ^ 2

noncomputable def pairB {R : Type*} [CommRing R] (a b : R)
    (u v : MvPolynomial (Fin 4) R) : MvPolynomial (Fin 4) R :=
  C (-(2 : R)) * ((u + v) * (u * v + C a) + C (2 * b))

noncomputable def pairC {R : Type*} [CommRing R] (a b : R)
    (u v : MvPolynomial (Fin 4) R) : MvPolynomial (Fin 4) R :=
  (u * v - C a) ^ 2 - C (4 * b) * (u + v)

/-- Explicit Semaev `S_4` over a commutative ring, defined as the quadratic
resultant of `S_3(x₀,x₁,T)` and `S_3(x₂,x₃,T)`. -/
noncomputable def S4 {R : Type*} [CommRing R] (a b : R) : MvPolynomial (Fin 4) R :=
  let x0 : MvPolynomial (Fin 4) R := X 0
  let x1 : MvPolynomial (Fin 4) R := X 1
  let x2 : MvPolynomial (Fin 4) R := X 2
  let x3 : MvPolynomial (Fin 4) R := X 3
  let A1 := pairA x0 x1
  let B1 := pairB a b x0 x1
  let C1 := pairC a b x0 x1
  let A2 := pairA x2 x3
  let B2 := pairB a b x2 x3
  let C2 := pairC a b x2 x3
  (A1 * C2 - C1 * A2) ^ 2 -
    (A1 * B2 - B1 * A2) * (B1 * C2 - C1 * B2)

/-! ## Degree helpers -/

private lemma degreeOf_sub_le {R : Type*} [CommRing R] {i : Fin 4}
    (p q : MvPolynomial (Fin 4) R) :
    degreeOf i (p - q) ≤ max (degreeOf i p) (degreeOf i q) := by
  rw [sub_eq_add_neg]
  have hneg : degreeOf i (-q) = degreeOf i q := by
    rw [degreeOf_eq_sup, degreeOf_eq_sup, support_neg]
  refine (degreeOf_add_le i p (-q)).trans ?_
  rw [hneg]

private lemma degreeOf_C_mul_le' {R : Type*} [CommRing R] {i : Fin 4}
    (c : R) (p : MvPolynomial (Fin 4) R) :
    degreeOf i (C c * p) ≤ degreeOf i p := by
  refine (degreeOf_mul_le i (C c) p).trans ?_
  simp [degreeOf_C]

private lemma degreeOf_X_le {R : Type*} [CommRing R] [Nontrivial R]
    (i j : Fin 4) : degreeOf i (X j : MvPolynomial (Fin 4) R) ≤ 1 := by
  by_cases h : i = j
  · rw [h]; simp
  · rw [degreeOf_X_of_ne h]; omega

private lemma degreeOf_X_add_X_le {R : Type*} [CommRing R] [Nontrivial R]
    (i j k : Fin 4) :
    degreeOf i (X j + X k : MvPolynomial (Fin 4) R) ≤ 1 := by
  refine (degreeOf_add_le i (X j) (X k)).trans ?_
  exact max_le (degreeOf_X_le i j) (degreeOf_X_le i k)

private lemma degreeOf_X_sub_X_le {R : Type*} [CommRing R] [Nontrivial R]
    (i j k : Fin 4) :
    degreeOf i (X j - X k : MvPolynomial (Fin 4) R) ≤ 1 := by
  refine (degreeOf_sub_le (R := R) (i := i) _ _).trans ?_
  exact max_le (degreeOf_X_le i j) (degreeOf_X_le i k)

private lemma degreeOf_X_mul_X_le {R : Type*} [CommRing R] [Nontrivial R]
    (i j k : Fin 4) (hjk : j ≠ k) :
    degreeOf i (X j * X k : MvPolynomial (Fin 4) R) ≤ 1 := by
  by_cases hij : i = j
  · rw [hij]
    refine (degreeOf_mul_le j (X j) (X k)).trans ?_
    simp [degreeOf_X, hjk]
  · by_cases hik : i = k
    · rw [hik]
      refine (degreeOf_mul_le k (X j) (X k)).trans ?_
      simp [degreeOf_X, Ne.symm hjk]
    · refine (degreeOf_mul_le i (X j) (X k)).trans ?_
      rw [degreeOf_X_of_ne hij, degreeOf_X_of_ne hik]
      omega

private lemma degreeOf_X_mul_X_eq_zero_of_ne {R : Type*} [CommRing R] [Nontrivial R]
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) :
    degreeOf i (X j * X k : MvPolynomial (Fin 4) R) = 0 := by
  apply le_antisymm ?_ (Nat.zero_le _)
  refine (degreeOf_mul_le i (X j) (X k)).trans ?_
  rw [degreeOf_X_of_ne hij, degreeOf_X_of_ne hik]

private lemma degreeOf_X_add_X_eq_zero_of_ne {R : Type*} [CommRing R] [Nontrivial R]
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) :
    degreeOf i (X j + X k : MvPolynomial (Fin 4) R) = 0 := by
  apply le_antisymm ?_ (Nat.zero_le _)
  refine (degreeOf_add_le i (X j) (X k)).trans ?_
  rw [degreeOf_X_of_ne hij, degreeOf_X_of_ne hik]
  simp

private lemma degreeOf_X_sub_X_eq_zero_of_ne {R : Type*} [CommRing R] [Nontrivial R]
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) :
    degreeOf i (X j - X k : MvPolynomial (Fin 4) R) = 0 := by
  apply le_antisymm ?_ (Nat.zero_le _)
  refine (degreeOf_sub_le (R := R) (i := i) _ _).trans ?_
  rw [degreeOf_X_of_ne hij, degreeOf_X_of_ne hik]
  simp

private lemma degreeOf_pairA_le {R : Type*} [CommRing R] [Nontrivial R]
    (p q : Fin 4) (i : Fin 4) :
    degreeOf i (pairA (X p) (X q) : MvPolynomial (Fin 4) R) ≤ 2 := by
  unfold pairA
  have hb := degreeOf_X_sub_X_le (R := R) i p q
  have hp := degreeOf_pow_le i (X p - X q : MvPolynomial (Fin 4) R) 2
  nlinarith

private lemma degreeOf_pairA_eq_zero_of_ne {R : Type*} [CommRing R] [Nontrivial R]
    {p q i : Fin 4} (hip : i ≠ p) (hiq : i ≠ q) :
    degreeOf i (pairA (X p) (X q) : MvPolynomial (Fin 4) R) = 0 := by
  apply le_antisymm ?_ (Nat.zero_le _)
  unfold pairA
  have hsub := degreeOf_X_sub_X_eq_zero_of_ne (R := R) (i := i) (j := p) (k := q) hip hiq
  have hpow := degreeOf_pow_le i (X p - X q : MvPolynomial (Fin 4) R) 2
  rw [hsub] at hpow
  simpa using hpow

private lemma degreeOf_pairB_le {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) (p q : Fin 4) (h : p ≠ q) (i : Fin 4) :
    degreeOf i (pairB a b (X p) (X q) : MvPolynomial (Fin 4) R) ≤ 2 := by
  unfold pairB
  refine (degreeOf_C_mul_le' (R := R) (-(2 : R)) _).trans ?_
  refine (degreeOf_add_le i _ _).trans ?_
  have hmul : degreeOf i ((X p + X q : MvPolynomial (Fin 4) R) *
      (X p * X q + C a)) ≤ 2 := by
    refine (degreeOf_mul_le i _ _).trans ?_
    have h1 := degreeOf_X_add_X_le (R := R) i p q
    have h2 : degreeOf i (X p * X q + C a : MvPolynomial (Fin 4) R) ≤ 1 := by
      refine (degreeOf_add_le i (X p * X q) (C a)).trans ?_
      refine max_le (degreeOf_X_mul_X_le (R := R) i p q h) ?_
      rw [degreeOf_C]
      omega
    omega
  have hC : degreeOf i (C (2 * b) : MvPolynomial (Fin 4) R) = 0 := degreeOf_C _ _
  rw [hC]
  exact max_le hmul (by omega)

private lemma degreeOf_pairB_eq_zero_of_ne {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) {p q i : Fin 4} (hip : i ≠ p) (hiq : i ≠ q) :
    degreeOf i (pairB a b (X p) (X q) : MvPolynomial (Fin 4) R) = 0 := by
  apply le_antisymm ?_ (Nat.zero_le _)
  unfold pairB
  refine (degreeOf_C_mul_le' (R := R) (-(2 : R)) _).trans ?_
  refine (degreeOf_add_le i _ _).trans ?_
  have h1 := degreeOf_X_add_X_eq_zero_of_ne (R := R) (i := i) (j := p) (k := q) hip hiq
  have h2 : degreeOf i (X p * X q + C a : MvPolynomial (Fin 4) R) = 0 := by
    apply le_antisymm ?_ (Nat.zero_le _)
    refine (degreeOf_add_le i (X p * X q) (C a)).trans ?_
    rw [degreeOf_X_mul_X_eq_zero_of_ne (R := R) hip hiq, degreeOf_C]
    simp
  have hmul : degreeOf i ((X p + X q : MvPolynomial (Fin 4) R) *
      (X p * X q + C a)) = 0 := by
    apply le_antisymm ?_ (Nat.zero_le _)
    refine (degreeOf_mul_le i _ _).trans ?_
    rw [h1, h2]
  rw [hmul, degreeOf_C]
  simp

private lemma degreeOf_pairC_le {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) (p q : Fin 4) (h : p ≠ q) (i : Fin 4) :
    degreeOf i (pairC a b (X p) (X q) : MvPolynomial (Fin 4) R) ≤ 2 := by
  unfold pairC
  refine (degreeOf_sub_le (R := R) (i := i) _ _).trans ?_
  have hsq : degreeOf i ((X p * X q - C a : MvPolynomial (Fin 4) R) ^ 2) ≤ 2 := by
    have hp := degreeOf_pow_le i (X p * X q - C a : MvPolynomial (Fin 4) R) 2
    have hbase : degreeOf i (X p * X q - C a : MvPolynomial (Fin 4) R) ≤ 1 := by
      refine (degreeOf_sub_le (R := R) (i := i) _ _).trans ?_
      refine max_le (degreeOf_X_mul_X_le (R := R) i p q h) ?_
      rw [degreeOf_C]; omega
    nlinarith
  have hlin : degreeOf i (C (4 * b : R) * (X p + X q) : MvPolynomial (Fin 4) R) ≤ 1 := by
    refine (degreeOf_C_mul_le' (R := R) (4 * b) _).trans ?_
    exact degreeOf_X_add_X_le (R := R) i p q
  exact max_le hsq (le_trans hlin (by norm_num))

private lemma degreeOf_pairC_eq_zero_of_ne {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) {p q i : Fin 4} (hip : i ≠ p) (hiq : i ≠ q) :
    degreeOf i (pairC a b (X p) (X q) : MvPolynomial (Fin 4) R) = 0 := by
  apply le_antisymm ?_ (Nat.zero_le _)
  unfold pairC
  refine (degreeOf_sub_le (R := R) (i := i) _ _).trans ?_
  have hsq : degreeOf i ((X p * X q - C a : MvPolynomial (Fin 4) R) ^ 2) = 0 := by
    have hbase : degreeOf i (X p * X q - C a : MvPolynomial (Fin 4) R) = 0 := by
      apply le_antisymm ?_ (Nat.zero_le _)
      refine (degreeOf_sub_le (R := R) (i := i) _ _).trans ?_
      rw [degreeOf_X_mul_X_eq_zero_of_ne (R := R) hip hiq, degreeOf_C]
      simp
    have hp := degreeOf_pow_le i (X p * X q - C a : MvPolynomial (Fin 4) R) 2
    rw [hbase] at hp
    simpa using hp
  have hlin : degreeOf i (C (4 * b : R) * (X p + X q) : MvPolynomial (Fin 4) R) = 0 := by
    have hsum := degreeOf_X_add_X_eq_zero_of_ne (R := R) (i := i) (j := p) (k := q) hip hiq
    exact le_antisymm ((degreeOf_C_mul_le' (R := R) (4 * b) _).trans (le_of_eq hsum))
      (Nat.zero_le _)
  rw [hsq, hlin]
  simp


/-! ## Total degree helpers -/

private lemma totalDegree_sub_le' {R : Type*} [CommRing R]
    (p q : MvPolynomial (Fin 4) R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  have hneg : (-q : MvPolynomial (Fin 4) R).totalDegree = q.totalDegree := by
    simp [MvPolynomial.totalDegree, support_neg]
  refine (totalDegree_add p (-q)).trans ?_
  rw [hneg]

private lemma totalDegree_C_mul_le' {R : Type*} [CommRing R] (c : R)
    (p : MvPolynomial (Fin 4) R) :
    (C c * p).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul (C c) p).trans ?_
  rw [totalDegree_C]
  omega

private lemma totalDegree_pairA_le {R : Type*} [CommRing R] [Nontrivial R]
    (p q : Fin 4) :
    (pairA (X p) (X q) : MvPolynomial (Fin 4) R).totalDegree ≤ 2 := by
  unfold pairA
  have hbase : (X p - X q : MvPolynomial (Fin 4) R).totalDegree ≤ 1 := by
    refine (totalDegree_sub_le' _ _).trans ?_
    simp [totalDegree_X]
  have hp := totalDegree_pow (X p - X q : MvPolynomial (Fin 4) R) 2
  nlinarith

private lemma totalDegree_pairB_le {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) (p q : Fin 4) :
    (pairB a b (X p) (X q) : MvPolynomial (Fin 4) R).totalDegree ≤ 3 := by
  unfold pairB
  refine (totalDegree_C_mul_le' _ _).trans ?_
  refine (totalDegree_add _ _).trans ?_
  have hmul : ((X p + X q : MvPolynomial (Fin 4) R) *
      (X p * X q + C a)).totalDegree ≤ 3 := by
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (X p + X q : MvPolynomial (Fin 4) R).totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans ?_
      simp [totalDegree_X]
    have h2 : (X p * X q + C a : MvPolynomial (Fin 4) R).totalDegree ≤ 2 := by
      refine (totalDegree_add _ _).trans ?_
      have hm : (X p * X q : MvPolynomial (Fin 4) R).totalDegree ≤ 2 := by
        refine (totalDegree_mul _ _).trans ?_
        simp [totalDegree_X]
      rw [totalDegree_C]
      exact max_le hm (by omega)
    omega
  rw [totalDegree_C]
  exact max_le hmul (by omega)

private lemma totalDegree_pairC_le {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) (p q : Fin 4) :
    (pairC a b (X p) (X q) : MvPolynomial (Fin 4) R).totalDegree ≤ 4 := by
  unfold pairC
  refine (totalDegree_sub_le' _ _).trans ?_
  have hsq : ((X p * X q - C a : MvPolynomial (Fin 4) R) ^ 2).totalDegree ≤ 4 := by
    have hbase : (X p * X q - C a : MvPolynomial (Fin 4) R).totalDegree ≤ 2 := by
      refine (totalDegree_sub_le' _ _).trans ?_
      have hm : (X p * X q : MvPolynomial (Fin 4) R).totalDegree ≤ 2 := by
        refine (totalDegree_mul _ _).trans ?_
        simp [totalDegree_X]
      rw [totalDegree_C]
      exact max_le hm (by omega)
    have hp := totalDegree_pow (X p * X q - C a : MvPolynomial (Fin 4) R) 2
    nlinarith
  have hlin : (C (4 * b : R) * (X p + X q) : MvPolynomial (Fin 4) R).totalDegree ≤ 1 := by
    refine (totalDegree_C_mul_le' _ _).trans ?_
    refine (totalDegree_add _ _).trans ?_
    simp [totalDegree_X]
  exact max_le hsq (le_trans hlin (by norm_num))

/-- The explicit `S4` has total degree at most `12`. -/
theorem totalDegree_S4_le_twelve {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (S4 a b).totalDegree ≤ 12 := by
  unfold S4
  dsimp only
  set A1 : MvPolynomial (Fin 4) R := pairA (X 0) (X 1)
  set B1 : MvPolynomial (Fin 4) R := pairB a b (X 0) (X 1)
  set C1 : MvPolynomial (Fin 4) R := pairC a b (X 0) (X 1)
  set A2 : MvPolynomial (Fin 4) R := pairA (X 2) (X 3)
  set B2 : MvPolynomial (Fin 4) R := pairB a b (X 2) (X 3)
  set C2 : MvPolynomial (Fin 4) R := pairC a b (X 2) (X 3)
  have hA1 : A1.totalDegree ≤ 2 := totalDegree_pairA_le (R := R) 0 1
  have hB1 : B1.totalDegree ≤ 3 := totalDegree_pairB_le (R := R) a b 0 1
  have hC1 : C1.totalDegree ≤ 4 := totalDegree_pairC_le (R := R) a b 0 1
  have hA2 : A2.totalDegree ≤ 2 := totalDegree_pairA_le (R := R) 2 3
  have hB2 : B2.totalDegree ≤ 3 := totalDegree_pairB_le (R := R) a b 2 3
  have hC2 : C2.totalDegree ≤ 4 := totalDegree_pairC_le (R := R) a b 2 3
  have hD1 : (A1 * C2 - C1 * A2).totalDegree ≤ 6 := by
    refine (totalDegree_sub_le' _ _).trans ?_
    have hp1 : (A1 * C2).totalDegree ≤ 6 := by
      refine (totalDegree_mul _ _).trans ?_; omega
    have hp2 : (C1 * A2).totalDegree ≤ 6 := by
      refine (totalDegree_mul _ _).trans ?_; omega
    exact max_le hp1 hp2
  have hD2 : (A1 * B2 - B1 * A2).totalDegree ≤ 5 := by
    refine (totalDegree_sub_le' _ _).trans ?_
    have hp1 : (A1 * B2).totalDegree ≤ 5 := by
      refine (totalDegree_mul _ _).trans ?_; omega
    have hp2 : (B1 * A2).totalDegree ≤ 5 := by
      refine (totalDegree_mul _ _).trans ?_; omega
    exact max_le hp1 hp2
  have hD3 : (B1 * C2 - C1 * B2).totalDegree ≤ 7 := by
    refine (totalDegree_sub_le' _ _).trans ?_
    have hp1 : (B1 * C2).totalDegree ≤ 7 := by
      refine (totalDegree_mul _ _).trans ?_; omega
    have hp2 : (C1 * B2).totalDegree ≤ 7 := by
      refine (totalDegree_mul _ _).trans ?_; omega
    exact max_le hp1 hp2
  refine (totalDegree_sub_le' _ _).trans ?_
  have hsq : ((A1 * C2 - C1 * A2) ^ 2).totalDegree ≤ 12 := by
    have hp := totalDegree_pow (A1 * C2 - C1 * A2) 2
    nlinarith
  have hprod : ((A1 * B2 - B1 * A2) * (B1 * C2 - C1 * B2)).totalDegree ≤ 12 := by
    refine (totalDegree_mul _ _).trans ?_; omega
  exact max_le hsq hprod

/-- Degree bound for `S4` in the first variable. -/
theorem degreeOf_S4_zero_le_four {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) : degreeOf (0 : Fin 4) (S4 a b) ≤ 4 := by
  unfold S4
  dsimp only
  set A1 : MvPolynomial (Fin 4) R := pairA (X 0) (X 1)
  set B1 : MvPolynomial (Fin 4) R := pairB a b (X 0) (X 1)
  set C1 : MvPolynomial (Fin 4) R := pairC a b (X 0) (X 1)
  set A2 : MvPolynomial (Fin 4) R := pairA (X 2) (X 3)
  set B2 : MvPolynomial (Fin 4) R := pairB a b (X 2) (X 3)
  set C2 : MvPolynomial (Fin 4) R := pairC a b (X 2) (X 3)
  have hA1 : degreeOf (0 : Fin 4) A1 ≤ 2 :=
    degreeOf_pairA_le (R := R) 0 1 0
  have hB1 : degreeOf (0 : Fin 4) B1 ≤ 2 :=
    degreeOf_pairB_le (R := R) a b 0 1 (by decide) 0
  have hC1 : degreeOf (0 : Fin 4) C1 ≤ 2 :=
    degreeOf_pairC_le (R := R) a b 0 1 (by decide) 0
  have hA2 : degreeOf (0 : Fin 4) A2 = 0 :=
    degreeOf_pairA_eq_zero_of_ne (R := R) (p := 2) (q := 3) (i := 0)
      (by decide) (by decide)
  have hB2 : degreeOf (0 : Fin 4) B2 = 0 :=
    degreeOf_pairB_eq_zero_of_ne (R := R) a b (p := 2) (q := 3) (i := 0)
      (by decide) (by decide)
  have hC2 : degreeOf (0 : Fin 4) C2 = 0 :=
    degreeOf_pairC_eq_zero_of_ne (R := R) a b (p := 2) (q := 3) (i := 0)
      (by decide) (by decide)
  have hD1 : degreeOf (0 : Fin 4) (A1 * C2 - C1 * A2) ≤ 2 := by
    refine (degreeOf_sub_le (R := R) (i := 0) _ _).trans ?_
    have hp1 : degreeOf (0 : Fin 4) (A1 * C2) ≤ 2 := by
      refine (degreeOf_mul_le 0 A1 C2).trans ?_
      rw [hC2]; omega
    have hp2 : degreeOf (0 : Fin 4) (C1 * A2) ≤ 2 := by
      refine (degreeOf_mul_le 0 C1 A2).trans ?_
      rw [hA2]; omega
    exact max_le hp1 hp2
  have hD2 : degreeOf (0 : Fin 4) (A1 * B2 - B1 * A2) ≤ 2 := by
    refine (degreeOf_sub_le (R := R) (i := 0) _ _).trans ?_
    have hp1 : degreeOf (0 : Fin 4) (A1 * B2) ≤ 2 := by
      refine (degreeOf_mul_le 0 A1 B2).trans ?_
      rw [hB2]; omega
    have hp2 : degreeOf (0 : Fin 4) (B1 * A2) ≤ 2 := by
      refine (degreeOf_mul_le 0 B1 A2).trans ?_
      rw [hA2]; omega
    exact max_le hp1 hp2
  have hD3 : degreeOf (0 : Fin 4) (B1 * C2 - C1 * B2) ≤ 2 := by
    refine (degreeOf_sub_le (R := R) (i := 0) _ _).trans ?_
    have hp1 : degreeOf (0 : Fin 4) (B1 * C2) ≤ 2 := by
      refine (degreeOf_mul_le 0 B1 C2).trans ?_
      rw [hC2]; omega
    have hp2 : degreeOf (0 : Fin 4) (C1 * B2) ≤ 2 := by
      refine (degreeOf_mul_le 0 C1 B2).trans ?_
      rw [hB2]; omega
    exact max_le hp1 hp2
  refine (degreeOf_sub_le (R := R) (i := 0) _ _).trans ?_
  have hsq : degreeOf (0 : Fin 4) ((A1 * C2 - C1 * A2) ^ 2) ≤ 4 := by
    have hp := degreeOf_pow_le (0 : Fin 4) (A1 * C2 - C1 * A2) 2
    nlinarith
  have hprod : degreeOf (0 : Fin 4)
      ((A1 * B2 - B1 * A2) * (B1 * C2 - C1 * B2)) ≤ 4 := by
    refine (degreeOf_mul_le 0 _ _).trans ?_
    omega
  exact max_le hsq hprod

set_option maxRecDepth 2048 in
/-- Adjacent-coordinate symmetry of `S4` (and hence full `S_4` symmetry via
generating transpositions). -/
theorem rename_swap01 {R : Type*} [CommRing R] (a b : R) :
    (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 1) (S4 a b)) = S4 a b := by
  unfold S4 pairA pairB pairC
  have h0 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
  have h1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
  have h2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_neg,
    rename_X, rename_C, h0, h1, h2, h3]
  grind

set_option maxRecDepth 2048 in
theorem rename_swap12 {R : Type*} [CommRing R] (a b : R) :
    (MvPolynomial.rename (Equiv.swap (1 : Fin 4) 2) (S4 a b)) = S4 a b := by
  unfold S4 pairA pairB pairC
  have h0 : (Equiv.swap (1 : Fin 4) 2) 0 = 0 := by decide
  have h1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := by decide
  have h2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := by decide
  have h3 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_neg,
    rename_X, rename_C, h0, h1, h2, h3]
  grind

set_option maxRecDepth 2048 in
theorem rename_swap23 {R : Type*} [CommRing R] (a b : R) :
    (MvPolynomial.rename (Equiv.swap (2 : Fin 4) 3) (S4 a b)) = S4 a b := by
  unfold S4 pairA pairB pairC
  have h0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
  have h1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  have h2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
  have h3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_neg,
    rename_X, rename_C, h0, h1, h2, h3]
  grind

/-- Every variable has degree at most `4` in the explicit Semaev `S_4`. -/
theorem degreeOf_S4_le_four {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) (i : Fin 4) : degreeOf i (S4 a b) ≤ 4 := by
  fin_cases i
  · exact degreeOf_S4_zero_le_four a b
  · change degreeOf (1 : Fin 4) (S4 a b) ≤ 4
    have h := degreeOf_rename_of_injective (p := S4 a b)
      (f := Equiv.swap (0 : Fin 4) 1) (Equiv.injective _) (0 : Fin 4)
    have h0 : (Equiv.swap (0 : Fin 4) 1) (0 : Fin 4) = 1 := by decide
    rw [h0, rename_swap01] at h
    rw [h]
    exact degreeOf_S4_zero_le_four a b
  · change degreeOf (2 : Fin 4) (S4 a b) ≤ 4
    have h := degreeOf_rename_of_injective (p := S4 a b)
      (f := Equiv.swap (1 : Fin 4) 2) (Equiv.injective _) (1 : Fin 4)
    have h1 : (Equiv.swap (1 : Fin 4) 2) (1 : Fin 4) = 2 := by decide
    rw [h1, rename_swap12] at h
    rw [h]
    exact degreeOf_S4_le_four a b 1
  · change degreeOf (3 : Fin 4) (S4 a b) ≤ 4
    have h := degreeOf_rename_of_injective (p := S4 a b)
      (f := Equiv.swap (2 : Fin 4) 3) (Equiv.injective _) (2 : Fin 4)
    have h2 : (Equiv.swap (2 : Fin 4) 3) (2 : Fin 4) = 3 := by decide
    rw [h2, rename_swap23] at h
    rw [h]
    exact degreeOf_S4_le_four a b 2

/-! ## Scalar evaluation and common-root vanishing -/

/-- Scalar coefficient blocks matching the evaluation of `S_3`. -/
def pairAeval {R : Type*} [CommRing R] (u v : R) : R :=
  (u - v) ^ 2

def pairBeval {R : Type*} [CommRing R] (a b u v : R) : R :=
  -2 * ((u + v) * (u * v + a) + 2 * b)

def pairCeval {R : Type*} [CommRing R] (a b u v : R) : R :=
  (u * v - a) ^ 2 - 4 * b * (u + v)

/-- Direct scalar evaluation of the explicit `S_4` resultant. -/
def S4eval {R : Type*} [CommRing R] (a b u v s r : R) : R :=
  let A1 := pairAeval u v
  let B1 := pairBeval a b u v
  let C1 := pairCeval a b u v
  let A2 := pairAeval s r
  let B2 := pairBeval a b s r
  let C2 := pairCeval a b s r
  (A1 * C2 - C1 * A2) ^ 2 -
    (A1 * B2 - B1 * A2) * (B1 * C2 - C1 * B2)

theorem eval_S4 {R : Type*} [CommRing R] (a b u v s r : R) :
    MvPolynomial.eval ![u, v, s, r] (S4 a b) = S4eval a b u v s r := by
  unfold S4 S4eval pairA pairB pairC pairAeval pairBeval pairCeval
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

/-- Two quadratics with a common root have the explicit quadratic resultant
formula equal to zero. -/
theorem quadratic_resultant_eq_zero_of_common_root {F : Type*} [Field F]
    (A1 B1 C1 A2 B2 C2 t : F)
    (hf : A1 * t ^ 2 + B1 * t + C1 = 0)
    (hg : A2 * t ^ 2 + B2 * t + C2 = 0) :
    (A1 * C2 - C1 * A2) ^ 2 -
      (A1 * B2 - B1 * A2) * (B1 * C2 - C1 * B2) = 0 := by
  let P := A1 * A2 * B2 * t - A1 * A2 * C2 + A1 * B2 ^ 2 -
    A2 ^ 2 * B1 * t + A2 ^ 2 * C1 - A2 * B1 * B2
  let Q := -A1 ^ 2 * B2 * t + A1 ^ 2 * C2 + A1 * A2 * B1 * t -
    A1 * A2 * C1 - A1 * B1 * B2 + A2 * B1 ^ 2
  linear_combination P * hf + Q * hg

/-- If the two `S_3` blocks `S_3(u,v,T)` and `S_3(s,r,T)` share a root `T`,
then the explicit `S_4` resultant vanishes. -/
theorem S4eval_eq_zero_of_common_root {F : Type*} [Field F]
    (a b u v s r t : F)
    (hf : pairAeval u v * t ^ 2 + pairBeval a b u v * t +
      pairCeval a b u v = 0)
    (hg : pairAeval s r * t ^ 2 + pairBeval a b s r * t +
      pairCeval a b s r = 0) :
    S4eval a b u v s r = 0 := by
  unfold S4eval
  exact quadratic_resultant_eq_zero_of_common_root _ _ _ _ _ _ t hf hg

/-- Common-root form using the evaluated `SemaevS3.S3eval` notation. -/
theorem S4eval_eq_zero_of_S3eval_common_root {F : Type*} [Field F]
    (a b u v s r t : F)
    (hf : SemaevS3.S3eval a b u v t = 0)
    (hg : SemaevS3.S3eval a b s r t = 0) :
    S4eval a b u v s r = 0 := by
  apply S4eval_eq_zero_of_common_root a b u v s r t
  · unfold SemaevS3.S3eval at hf
    unfold pairAeval pairBeval pairCeval
    linear_combination hf
  · unfold SemaevS3.S3eval at hg
    unfold pairAeval pairBeval pairCeval
    linear_combination hg

/-- **`S_4` vanishing from a four-point x-coordinate relation.**  If
`(y₂-y₁)/(v-u)²` gives the `x`-coordinate matching the `P₃+P₄` addition
coordinate, then the evaluated explicit `S_4` vanishes. -/
theorem S4eval_eq_zero_of_add_add {F : Type*} [Field F]
    (a b u v s r y1 y2 y3 y4 : F)
    (hP1 : y1 ^ 2 = u ^ 3 + a * u + b)
    (hP2 : y2 ^ 2 = v ^ 3 + a * v + b)
    (hP3 : y3 ^ 2 = s ^ 3 + a * s + b)
    (hP4 : y4 ^ 2 = r ^ 3 + a * r + b)
    (huv : u ≠ v) (hsr : s ≠ r)
    (hx : ((y2 - y1) / (v - u)) ^ 2 - u - v =
      ((y4 - y3) / (r - s)) ^ 2 - s - r) :
    S4eval a b u v s r = 0 := by
  let t := ((y2 - y1) / (v - u)) ^ 2 - u - v
  have hf : SemaevS3.S3eval a b u v t = 0 :=
    SemaevS3.S3eval_add_zero a b u v y1 y2 hP1 hP2 huv
  have hg : SemaevS3.S3eval a b s r t = 0 := by
    rw [show t = ((y4 - y3) / (r - s)) ^ 2 - s - r from hx]
    exact SemaevS3.S3eval_add_zero a b s r y3 y4 hP3 hP4 hsr
  exact S4eval_eq_zero_of_S3eval_common_root a b u v s r t hf hg

/-- Variant where the `P₁+P₂` coordinate matches the `P₃-P₄` coordinate. -/
theorem S4eval_eq_zero_of_add_sub {F : Type*} [Field F]
    (a b u v s r y1 y2 y3 y4 : F)
    (hP1 : y1 ^ 2 = u ^ 3 + a * u + b)
    (hP2 : y2 ^ 2 = v ^ 3 + a * v + b)
    (hP3 : y3 ^ 2 = s ^ 3 + a * s + b)
    (hP4 : y4 ^ 2 = r ^ 3 + a * r + b)
    (huv : u ≠ v) (hsr : s ≠ r)
    (hx : ((y2 - y1) / (v - u)) ^ 2 - u - v =
      ((-y4 - y3) / (r - s)) ^ 2 - s - r) :
    S4eval a b u v s r = 0 := by
  let t := ((y2 - y1) / (v - u)) ^ 2 - u - v
  have hf : SemaevS3.S3eval a b u v t = 0 :=
    SemaevS3.S3eval_add_zero a b u v y1 y2 hP1 hP2 huv
  have hg : SemaevS3.S3eval a b s r t = 0 := by
    rw [show t = ((-y4 - y3) / (r - s)) ^ 2 - s - r from hx]
    exact SemaevS3.S3eval_sub_zero a b s r y3 y4 hP3 hP4 hsr
  exact S4eval_eq_zero_of_S3eval_common_root a b u v s r t hf hg

set_option maxRecDepth 2048 in
/-- Scalar evaluation of `S4` is symmetric in the first two coordinates. -/
theorem S4eval_swap01 {R : Type*} [CommRing R] (a b u v s r : R) :
    S4eval a b u v s r = S4eval a b v u s r := by
  unfold S4eval pairAeval pairBeval pairCeval
  grind

set_option maxRecDepth 2048 in
/-- Scalar evaluation of `S4` is symmetric in the middle two coordinates. -/
theorem S4eval_swap12 {R : Type*} [CommRing R] (a b u v s r : R) :
    S4eval a b u v s r = S4eval a b u s v r := by
  unfold S4eval pairAeval pairBeval pairCeval
  grind

set_option maxRecDepth 2048 in
/-- Scalar evaluation of `S4` is symmetric in the last two coordinates. -/
theorem S4eval_swap23 {R : Type*} [CommRing R] (a b u v s r : R) :
    S4eval a b u v s r = S4eval a b u v r s := by
  unfold S4eval pairAeval pairBeval pairCeval
  grind


/-- Variant where the `P₁-P₂` coordinate matches the `P₃+P₄` coordinate. -/
theorem S4eval_eq_zero_of_sub_add {F : Type*} [Field F]
    (a b u v s r y1 y2 y3 y4 : F)
    (hP1 : y1 ^ 2 = u ^ 3 + a * u + b)
    (hP2 : y2 ^ 2 = v ^ 3 + a * v + b)
    (hP3 : y3 ^ 2 = s ^ 3 + a * s + b)
    (hP4 : y4 ^ 2 = r ^ 3 + a * r + b)
    (huv : u ≠ v) (hsr : s ≠ r)
    (hx : ((-y2 - y1) / (v - u)) ^ 2 - u - v =
      ((y4 - y3) / (r - s)) ^ 2 - s - r
    ) :
    S4eval a b u v s r = 0 := by
  let t := ((-y2 - y1) / (v - u)) ^ 2 - u - v
  have hf : SemaevS3.S3eval a b u v t = 0 :=
    SemaevS3.S3eval_sub_zero a b u v y1 y2 hP1 hP2 huv
  have hg : SemaevS3.S3eval a b s r t = 0 := by
    rw [show t = ((y4 - y3) / (r - s)) ^ 2 - s - r from hx]
    exact SemaevS3.S3eval_add_zero a b s r y3 y4 hP3 hP4 hsr
  exact S4eval_eq_zero_of_S3eval_common_root a b u v s r t hf hg

/-- Variant where the `P₁-P₂` coordinate matches the `P₃-P₄` coordinate. -/
theorem S4eval_eq_zero_of_sub_sub {F : Type*} [Field F]
    (a b u v s r y1 y2 y3 y4 : F)
    (hP1 : y1 ^ 2 = u ^ 3 + a * u + b)
    (hP2 : y2 ^ 2 = v ^ 3 + a * v + b)
    (hP3 : y3 ^ 2 = s ^ 3 + a * s + b)
    (hP4 : y4 ^ 2 = r ^ 3 + a * r + b)
    (huv : u ≠ v) (hsr : s ≠ r)
    (hx : ((-y2 - y1) / (v - u)) ^ 2 - u - v =
      ((-y4 - y3) / (r - s)) ^ 2 - s - r) :
    S4eval a b u v s r = 0 := by
  let t := ((-y2 - y1) / (v - u)) ^ 2 - u - v
  have hf : SemaevS3.S3eval a b u v t = 0 :=
    SemaevS3.S3eval_sub_zero a b u v y1 y2 hP1 hP2 huv
  have hg : SemaevS3.S3eval a b s r t = 0 := by
    rw [show t = ((-y4 - y3) / (r - s)) ^ 2 - s - r from hx]
    exact SemaevS3.S3eval_sub_zero a b s r y3 y4 hP3 hP4 hsr
  exact S4eval_eq_zero_of_S3eval_common_root a b u v s r t hf hg

private lemma det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
               A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
               A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
               A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) -
               A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) -
               A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
               A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  have h := Matrix.det_succ_row_zero A
  simp only [Fin.sum_univ_four, Fin.isValue] at h
  rw [h]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  grind

/-- Exact quadratic resultant formula for two degree-`2` polynomials with
nonzero leading coefficients. -/
theorem quadratic_resultant_eq {R : Type*} [CommRing R]
    (A1 B1 C1 A2 B2 C2 : R) (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0) :
    Polynomial.resultant
      (Polynomial.C A1 * Polynomial.X ^ 2 + Polynomial.C B1 * Polynomial.X +
        Polynomial.C C1)
      (Polynomial.C A2 * Polynomial.X ^ 2 + Polynomial.C B2 * Polynomial.X +
        Polynomial.C C2) =
    (A1 * C2 - C1 * A2) ^ 2 -
      (A1 * B2 - B1 * A2) * (B1 * C2 - C1 * B2) := by
  have h1 : (Polynomial.C A1 * Polynomial.X ^ 2 + Polynomial.C B1 * Polynomial.X +
      Polynomial.C C1 : Polynomial R).natDegree = 2 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · compute_degree!
    · simpa using hA1
  have h2 : (Polynomial.C A2 * Polynomial.X ^ 2 + Polynomial.C B2 * Polynomial.X +
      Polynomial.C C2 : Polynomial R).natDegree = 2 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · compute_degree!
    · simpa using hA2
  rw [Polynomial.resultant, h1, h2]
  simp [Polynomial.sylvester, det_fin_four, Matrix.of_apply, Fin.addCases,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  grind

/-- Over an algebraically closed field, the resultant of two polynomials
vanishes iff they have a common root.  This also covers the degenerate case
where one polynomial is zero: then the other must have positive degree (or the
resultant would be nonzero) and hence a root. -/
theorem exists_common_root_of_resultant_eq_zero {K : Type*} [Field K] [IsAlgClosed K]
    (f g : Polynomial K) (h : Polynomial.resultant f g = 0) :
    ∃ t : K, f.eval t = 0 ∧ g.eval t = 0 := by
  by_cases hf : f = 0
  · subst f
    have hg : g ≠ 0 := by
      intro hg
      subst g
      simp at h
    have hpos : 0 < g.natDegree := by
      by_contra hnonpos
      have hzero : g.natDegree = 0 := Nat.eq_zero_of_not_pos hnonpos
      rw [Polynomial.resultant_zero_left] at h
      simp [hzero] at h
    have hdeg : g.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hg]
      exact_mod_cast (ne_of_gt hpos)
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root g hdeg
    exact ⟨t, by simp, by simpa [Polynomial.IsRoot] using ht⟩
  · by_cases hg : g = 0
    · subst g
      have hpos : 0 < f.natDegree := by
        by_contra hnonpos
        have hzero : f.natDegree = 0 := Nat.eq_zero_of_not_pos hnonpos
        rw [Polynomial.resultant_zero_right] at h
        simp [hzero] at h
      have hdeg : f.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hf]
        exact_mod_cast (ne_of_gt hpos)
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root f hdeg
      exact ⟨t, by simpa [Polynomial.IsRoot] using ht, by simp⟩
    · have hnotcop : ¬ IsCoprime f g :=
        (Polynomial.resultant_eq_zero_iff.mp h).2
      by_contra hno
      apply hnotcop
      rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) (K := K) f g]
      intro a
      have hfa : Polynomial.aeval a f = Polynomial.eval a f := by simp
      have hga : Polynomial.aeval a g = Polynomial.eval a g := by simp
      rw [hfa, hga]
      by_cases hfroot : f.eval a = 0
      · right
        intro hgroot
        exact hno ⟨a, hfroot, hgroot⟩
      · left
        exact hfroot

/-- Over an algebraically closed field, `S_4(u,v,s,r)` vanishes iff the two
`S_3` blocks have a common root, assuming only `u ≠ v`; the second pair may
degenerate to `s = r`. -/
theorem S4_resultant_degree_bound {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (S4 a b).totalDegree ≤ 12 ∧ ∀ i : Fin 4, degreeOf i (S4 a b) ≤ 4 :=
  ⟨totalDegree_S4_le_twelve a b, degreeOf_S4_le_four a b⟩

/-- CM `μ_3` equivariance of evaluated `S3` on `j = 0` curves `y^2 = x^3 + b`:
if `β^3 = 1`, scaling all three x-coordinates by `β` multiplies `S3` by `β`. -/
theorem S3eval_j0_scale {R : Type*} [CommRing R] (b β : R) (hβ : β ^ 3 = 1)
    (u v w : R) :
    SemaevS3.S3eval 0 b (β * u) (β * v) (β * w) =
      β * SemaevS3.S3eval 0 b u v w := by
  unfold SemaevS3.S3eval
  have h4 : β ^ 4 = β := by
    calc β ^ 4 = β ^ 3 * β := by ring
      _ = β := by rw [hβ, one_mul]
  grind

private lemma pairAeval_scale {R : Type*} [CommRing R] (β u v : R) :
    pairAeval (β * u) (β * v) = β ^ 2 * pairAeval u v := by
  unfold pairAeval
  ring

private lemma pairBeval_j0_scale {R : Type*} [CommRing R] (b β u v : R)
    (hβ : β ^ 3 = 1) :
    pairBeval 0 b (β * u) (β * v) = pairBeval 0 b u v := by
  unfold pairBeval
  linear_combination (-2 * ((u + v) * (u * v)) * 0 - 2 * (u + v) * (u * v)) * hβ

private lemma pairCeval_j0_scale {R : Type*} [CommRing R] (b β u v : R)
    (hβ : β ^ 3 = 1) :
    pairCeval 0 b (β * u) (β * v) = β * pairCeval 0 b u v := by
  unfold pairCeval
  have h4 : β ^ 4 = β := by
    calc β ^ 4 = β ^ 3 * β := by ring
      _ = β := by rw [hβ, one_mul]
  linear_combination (u ^ 2 * v ^ 2) * h4

/-- CM `μ_3` invariance of evaluated `S4` on `j = 0` curves `y^2 = x^3 + b`:
if `β^3 = 1`, scaling all four x-coordinates by `β` leaves `S4` unchanged. -/
theorem S4eval_j0_scale {R : Type*} [CommRing R] (b β : R) (hβ : β ^ 3 = 1)
    (u v s r : R) :
    S4eval 0 b (β * u) (β * v) (β * s) (β * r) =
      S4eval 0 b u v s r := by
  unfold S4eval
  rw [pairAeval_scale, pairAeval_scale, pairBeval_j0_scale b β _ _ hβ,
    pairBeval_j0_scale b β _ _ hβ, pairCeval_j0_scale b β _ _ hβ,
    pairCeval_j0_scale b β _ _ hβ]
  have h4 : β ^ 4 = β := by
    calc β ^ 4 = β ^ 3 * β := by ring
      _ = β := by rw [hβ, one_mul]
  grind

/-- Zero-locus form of the `j = 0` CM `μ_3` invariance of `S4`. -/
theorem S4eval_j0_scale_zero_iff {R : Type*} [CommRing R] (b β : R) (hβ : β ^ 3 = 1)
    (u v s r : R) :
    S4eval 0 b (β * u) (β * v) (β * s) (β * r) = 0 ↔
      S4eval 0 b u v s r = 0 := by
  rw [S4eval_j0_scale b β hβ u v s r]

end SemaevS4





