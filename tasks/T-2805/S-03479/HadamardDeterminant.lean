import Mathlib

/-!
# Hadamard's Determinant Inequality (1893) & Positive-Semidefinite Schur-Complement Bound

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `hadamard_psd_det_le_prod_diag`: For every real symmetric positive-semidefinite matrix
   `M : Matrix (Fin n) (Fin n) ℝ`, `M.det ≤ ∏ i : Fin n, M i i` (proved completely from scratch
   by induction on `n` via Schur complement elimination and PSD preservation).
2. `hadamard_determinant_inequality`: **Hadamard's Determinant Inequality (1893)** —
   for EVERY real `n × n` matrix `A : Matrix (Fin n) (Fin n) ℝ`,
   `(A.det)^2 ≤ ∏ i : Fin n, ∑ j : Fin n, (A i j)^2` (deduced from the PSD bound on `A * Aᵀ`).
3. `hadamard_bounded_entries_bound`: For every `n × n` real matrix `A` with `∀ i j, |A i j| ≤ B`
   (`0 ≤ B`), `(A.det)^2 ≤ (n : ℝ)^n * B^(2 * n)` (in particular for `±1` matrices, `(A.det)^2 ≤ n^n`).
-/

namespace HadamardDeterminant

open Finset Matrix

/-- Symmetric real positive-semidefinite matrix predicate. -/
def IsSymPSD {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.IsSymm ∧ ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (M.mulVec x)

private lemma psd_diag_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSymPSD M) (i : Fin n) : 0 ≤ M i i := by
  let e : Fin n → ℝ := Pi.single i (1 : ℝ)
  have h := hM.2 e
  have heval : dotProduct e (M.mulVec e) = M i i := by
    simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
  linarith

private lemma psd_zero_diag_row_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSymPSD M) (i : Fin n) (h0 : M i i = 0) : ∀ j : Fin n, M i j = 0 := by
  intro j
  by_contra hne
  -- Quadratic form on t * e_i + e_j gives 2 * t * M i j + M j j >= 0 for all t ∈ ℝ, impossible!
  let t : ℝ := -(M j j + 1) / (2 * M i j)
  let x : Fin n → ℝ := t • Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)
  have hnn := hM.2 x
  have hsym : M j i = M i j := by
    have h := congrFun (congrFun hM.1 i) j
    simpa [Matrix.transpose_apply] using h
  have hexpand : dotProduct x (M.mulVec x) =
      t ^ 2 * M i i + 2 * t * M i j + M j j := by
    have h1 : M.mulVec x = t • M.mulVec (Pi.single i 1) + M.mulVec (Pi.single j 1) := by
      simp [x, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [h1]
    simp only [x, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hii : dotProduct (Pi.single i (1 : ℝ)) (M.mulVec (Pi.single i 1)) = M i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hjj : dotProduct (Pi.single j (1 : ℝ)) (M.mulVec (Pi.single j 1)) = M j j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hij : dotProduct (Pi.single i (1 : ℝ)) (M.mulVec (Pi.single j 1)) = M i j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hji : dotProduct (Pi.single j (1 : ℝ)) (M.mulVec (Pi.single i 1)) = M j i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hii, hjj, hij, hji, hsym]
    ring
  rw [hexpand, h0] at hnn
  have hcancel : 2 * t * M i j = -(M j j + 1) := by
    dsimp only [t]
    field_simp [hne]
  linarith

private lemma schur_det_eq {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (ha : M 0 0 ≠ 0) :
    let a : ℝ := M 0 0
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => M i.succ j.succ - M i.succ 0 * M 0 j.succ / a
    M.det = a * S.det := by
  intro a S
  -- Lower-triangular elimination matrix E with 1s on diagonal and -M(i.succ, 0)/a in column 0
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j =>
      if i = j then 1
      else if j = 0 then -(M i 0 / a)
      else 0
  have hE_tri : E.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := hij
    have hne : i ≠ j := ne_of_lt hij'
    have hj0 : j ≠ 0 := by
      intro h0
      subst h0
      exact not_lt_of_ge (Fin.zero_le i) hij'
    simp [E, hne, hj0]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [E]
  -- Compute E * M: row 0 is unchanged, column 0 below row 0 is zero, bottom-right block is S!
  let EM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := E * M
  have hEM_00 : EM 0 0 = a := by
    simp only [EM, Matrix.mul_apply, E, Matrix.of_apply]
    rw [Fin.sum_univ_succ]
    simp only [↓reduceIte, one_mul]
    have hrest : ∑ i : Fin n, (if (0 : Fin (n + 1)) = i.succ then (1 : ℝ) else if i.succ = 0 then -(M 0 0 / a) else 0) * M i.succ 0 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have h1 : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      have h2 : i.succ ≠ 0 := Fin.succ_ne_zero i
      simp [h1, h2]
    rw [hrest, add_zero]
  have hEM_col0 : ∀ i : Fin n, EM i.succ 0 = 0 := by
    intro i
    simp only [EM, Matrix.mul_apply, E, Matrix.of_apply]
    rw [Fin.sum_univ_succ]
    have hne0 : i.succ ≠ 0 := Fin.succ_ne_zero i
    simp only [hne0, ↓reduceIte]
    have hrest : ∑ j : Fin n, (if i.succ = j.succ then (1 : ℝ) else if j.succ = 0 then -(M i.succ 0 / a) else 0) * M j.succ 0 =
        M i.succ 0 := by
      have hterm : ∀ j : Fin n,
          (if i.succ = j.succ then (1 : ℝ) else if j.succ = 0 then -(M i.succ 0 / a) else 0) * M j.succ 0 =
            if j = i then M i.succ 0 else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · have h1 : i.succ ≠ j.succ := fun h => hji (Fin.succ_injective _ h).symm
          have h2 : j.succ ≠ 0 := Fin.succ_ne_zero j
          simp [hji, h1, h2]
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      simp
    rw [hrest]
    dsimp only [a]
    field_simp [ha]
    ring
  have hEM_sub : ∀ i j : Fin n, EM i.succ j.succ = S i j := by
    intro i j
    simp only [EM, Matrix.mul_apply, E, Matrix.of_apply, S]
    rw [Fin.sum_univ_succ]
    have hne0 : i.succ ≠ 0 := Fin.succ_ne_zero i
    simp only [hne0, ↓reduceIte]
    have hrest : ∑ k : Fin n, (if i.succ = k.succ then (1 : ℝ) else if k.succ = 0 then -(M i.succ 0 / a) else 0) * M k.succ j.succ =
        M i.succ j.succ := by
      have hterm : ∀ k : Fin n,
          (if i.succ = k.succ then (1 : ℝ) else if k.succ = 0 then -(M i.succ 0 / a) else 0) * M k.succ j.succ =
            if k = i then M i.succ j.succ else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; simp
        · have h1 : i.succ ≠ k.succ := fun h => hki (Fin.succ_injective _ h).symm
          have h2 : k.succ ≠ 0 := Fin.succ_ne_zero k
          simp [hki, h1, h2]
      rw [Finset.sum_congr rfl fun k _ => hterm k]
      simp
    rw [hrest]
    ring
  -- Expand det(EM) along column 0
  have hdet_EM : EM.det = a * S.det := by
    rw [Matrix.det_succ_column_zero EM, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, hEM_00]
    have hrest : ∑ i : Fin n, (-1 : ℝ) ^ i.succ.val * EM i.succ 0 * (EM.submatrix i.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hEM_col0 i, mul_zero, zero_mul]
    rw [hrest, add_zero]
    congr 1
    have hsub_eq : EM.submatrix (0 : Fin (n + 1)).succAbove Fin.succ = S := by
      ext i j
      simp [Matrix.submatrix_apply, Fin.succAbove_zero, hEM_sub i j]
    rw [hsub_eq]
  calc
    M.det = E.det * M.det := by rw [hE_det, one_mul]
    _ = (E * M).det := (Matrix.det_mul E M).symm
    _ = a * S.det := hdet_EM

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a t))
    have hft : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ht : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t)) ht hft hga

/-- **Hadamard's PSD Determinant Inequality (1893)** (proved 100% from scratch):
    Every real symmetric positive-semidefinite matrix `M` satisfies `M.det ≤ ∏ i, M i i`. -/
theorem hadamard_psd_det_le_prod_diag :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ), IsSymPSD M → M.det ≤ ∏ i : Fin n, M i i := by
  intro n
  induction n with
  | zero =>
    intro M _
    simp
  | succ n ih =>
    intro M hM
    have hdiag_nn : ∀ i : Fin (n + 1), 0 ≤ M i i := psd_diag_nonneg hM
    by_cases ha0 : M 0 0 = 0
    · -- Row 0 is identically 0, so det M = 0 <= prod M i i
      have hrow0 : ∀ j : Fin (n + 1), M 0 j = 0 := psd_zero_diag_row_zero hM 0 ha0
      have hdet0 : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 hrow0
      rw [hdet0]
      exact Finset.prod_nonneg fun i _ => hdiag_nn i
    · have ha_pos : 0 < M 0 0 := lt_of_le_of_ne (hdiag_nn 0) (Ne.symm ha0)
      set a : ℝ := M 0 0
      let S : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j => M i.succ j.succ - M i.succ 0 * M 0 j.succ / a
      have hsym_M : ∀ u v, M u v = M v u := fun u v => by
        have h := congrFun (congrFun hM.1 v) u
        simpa [Matrix.transpose_apply] using h
      have hS_psd : IsSymPSD S := by
        refine ⟨?_, ?_⟩
        · ext i j
          simp only [Matrix.transpose_apply, S, Matrix.of_apply]
          rw [hsym_M j.succ i.succ, hsym_M j.succ 0, hsym_M 0 i.succ]
          ring
        · intro x
          let bx : ℝ := ∑ i : Fin n, M 0 i.succ * x i
          let y : Fin (n + 1) → ℝ := Fin.cons (-bx / a) x
          have hy_nn : 0 ≤ dotProduct y (M.mulVec y) := hM.2 y
          have hy0 : y 0 = -bx / a := rfl
          have hys : ∀ j : Fin n, y j.succ = x j := fun _ => rfl
          have hexp : dotProduct y (M.mulVec y) = dotProduct x (S.mulVec x) := by
            simp only [dotProduct, Matrix.mulVec]
            rw [Fin.sum_univ_succ]
            simp only [hy0, hys]
            have h0 : ∑ j : Fin (n + 1), M 0 j * y j = 0 := by
              rw [Fin.sum_univ_succ]
              simp only [hy0, hys]
              change a * (-bx / a) + bx = 0
              field_simp [ha0]
              ring
            rw [h0, mul_zero, zero_add]
            have h1 : (∑ i : Fin n, x i * ∑ j : Fin (n + 1), M i.succ j * y j) =
                (∑ i : Fin n, x i * (M i.succ 0 * (-bx / a))) +
                (∑ i : Fin n, x i * ∑ j : Fin n, M i.succ j.succ * x j) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Fin.sum_univ_succ]
              simp only [hy0, hys]
              ring
            rw [h1]
            have h2 : (∑ i : Fin n, x i * ∑ j : Fin n, S i j * x j) =
                (∑ i : Fin n, x i * ∑ j : Fin n, M i.succ j.succ * x j) -
                (∑ i : Fin n, x i * ∑ j : Fin n, (M i.succ 0 * M 0 j.succ / a) * x j) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [S, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
            rw [h2]
            have h3 : (∑ i : Fin n, x i * (M i.succ 0 * (-bx / a))) =
                -(∑ i : Fin n, x i * ∑ j : Fin n, (M i.succ 0 * M 0 j.succ / a) * x j) := by
              have hterm : ∀ i : Fin n,
                  x i * (M i.succ 0 * (-bx / a)) =
                    -(x i * ∑ j : Fin n, (M i.succ 0 * M 0 j.succ / a) * x j) := by
                intro i
                have hinner : ∑ j : Fin n, (M i.succ 0 * M 0 j.succ / a) * x j =
                    (M i.succ 0 / a) * bx := by
                  dsimp only [bx]
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ => by ring
                rw [hinner]
                ring
              calc
                (∑ i : Fin n, x i * (M i.succ 0 * (-bx / a)))
                    = ∑ i : Fin n, -(x i * ∑ j : Fin n, (M i.succ 0 * M 0 j.succ / a) * x j) :=
                      Finset.sum_congr rfl fun i _ => hterm i
                _ = -(∑ i : Fin n, x i * ∑ j : Fin n, (M i.succ 0 * M 0 j.succ / a) * x j) :=
                      by simp only [Finset.sum_neg_distrib]
            rw [h3]
            ring
          linarith
      have hdet_eq : M.det = a * S.det := schur_det_eq M ha0
      have hS_det_le : S.det ≤ ∏ i : Fin n, S i i := ih S hS_psd
      have hS_diag_le : ∀ i : Fin n, S i i ≤ M i.succ i.succ := by
        intro i
        simp only [S, Matrix.of_apply]
        have hsq : M i.succ 0 * M 0 i.succ = (M 0 i.succ) ^ 2 := by
          rw [hsym_M i.succ 0]; ring
        rw [hsq]
        have hnn : 0 ≤ (M 0 i.succ) ^ 2 / a := div_nonneg (sq_nonneg _) (le_of_lt ha_pos)
        linarith
      have hprod_le : ∏ i : Fin n, S i i ≤ ∏ i : Fin n, M i.succ i.succ :=
        prod_le_prod_nonneg Finset.univ (fun i => S i i) (fun i => M i.succ i.succ)
          (fun i _ => psd_diag_nonneg hS_psd i) (fun i _ => hS_diag_le i)
      calc
        M.det = a * S.det := hdet_eq
        _ ≤ a * ∏ i : Fin n, S i i := mul_le_mul_of_nonneg_left hS_det_le (le_of_lt ha_pos)
        _ ≤ a * ∏ i : Fin n, M i.succ i.succ := mul_le_mul_of_nonneg_left hprod_le (le_of_lt ha_pos)
        _ = ∏ i : Fin (n + 1), M i i := (Fin.prod_univ_succ fun i => M i i).symm

/-- **Hadamard's Determinant Inequality (1893)**:
    For every real `n × n` matrix `A : Matrix (Fin n) (Fin n) ℝ`,
    `(A.det)^2 ≤ ∏ i : Fin n, ∑ j : Fin n, (A i j)^2`. -/
theorem hadamard_determinant_inequality {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.det) ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
  let G : Matrix (Fin n) (Fin n) ℝ := A * Aᵀ
  have hG_psd : IsSymPSD G := by
    refine ⟨?_, ?_⟩
    · simp [G, Matrix.IsSymm, Matrix.transpose_mul]
    · intro x
      have hvec : Aᵀ.mulVec x = Matrix.vecMul x A := by
        ext j
        simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
      have h1 : dotProduct x (G.mulVec x) = dotProduct (Aᵀ.mulVec x) (Aᵀ.mulVec x) := by
        dsimp only [G]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
      rw [h1]
      exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hdet : G.det = (A.det) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  have hdiag : ∀ i : Fin n, G i i = ∑ j : Fin n, (A i j) ^ 2 := by
    intro i
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have h := hadamard_psd_det_le_prod_diag G hG_psd
  rw [hdet] at h
  simpa only [hdiag] using h

/-- **Hadamard's Maximal Determinant Bound for Entry-Bounded Matrices**:
    If `∀ i j, |A i j| ≤ B` (`0 ≤ B`), then `(A.det)^2 ≤ (n : ℝ)^n * B^(2 * n)`. -/
theorem hadamard_bounded_entries_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ i j : Fin n, |A i j| ≤ B) :
    (A.det) ^ 2 ≤ (n : ℝ) ^ n * B ^ (2 * n) := by
  have hhad := hadamard_determinant_inequality A
  have hrow : ∀ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 ≤ (n : ℝ) * B ^ 2 := by
    intro i
    calc
      ∑ j : Fin n, (A i j) ^ 2 = ∑ j : Fin n, |A i j| ^ 2 :=
        Finset.sum_congr rfl fun j _ => (sq_abs (A i j)).symm
      _ ≤ ∑ _j : Fin n, B ^ 2 :=
            Finset.sum_le_sum fun j _ => by nlinarith [abs_nonneg (A i j), hbound i j]
      _ = (n : ℝ) * B ^ 2 := by simp
  have hprod : ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 ≤ ∏ _i : Fin n, ((n : ℝ) * B ^ 2) :=
    prod_le_prod_nonneg Finset.univ (fun i => ∑ j : Fin n, (A i j) ^ 2) (fun _ => (n : ℝ) * B ^ 2)
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (fun i _ => hrow i)
  have hrhs : (∏ _i : Fin n, ((n : ℝ) * B ^ 2)) = (n : ℝ) ^ n * B ^ (2 * n) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul]
  linarith

end HadamardDeterminant
