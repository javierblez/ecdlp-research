import Mathlib

/-!
# Gershgorin Circle Theorem (1931), Schur Complement Block-Determinant Identity,
# & LYM Inequality / Sperner's Antichain Theorem (1928) in Standalone Lean 4 + Mathlib

Machine-checked formalization of three foundational theorems in matrix analysis and extremal
combinatorics:

1. **Gershgorin Circle Theorem (Gershgorin 1931)** (`gershgorin_circle_theorem`):
   for ANY matrix `M : Matrix (Fin n) (Fin n) ℂ` and ANY eigenvalue `lam : ℂ` with nonzero
   eigenvector `v : Fin n → ℂ` (`M.mulVec v = lam • v`), there exists a row `i : Fin n` such that:
   **`‖lam - M i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖M i j‖`**!

2. **Schur Complement Block-Matrix Determinant Identity** (`schur_complement_det_identities`):
   over ANY `[Field F]`, for ANY block matrix `Matrix.fromBlocks A B C D`:
   - if `A.det ≠ 0`: `(Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det`;
   - if `D.det ≠ 0`: `(Matrix.fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det`!

3. **LYM Inequality (Lubell 1966 / Yamamoto 1954 / Meshalkin 1963) & Sperner's Theorem (1928)**:
   - `lym_inequality_nat` & `lym_inequality_rat`: for ANY antichain `F : Finset (Finset (Fin n))`:
     **`∑ A ∈ F, A.card.factorial * (n - A.card).factorial ≤ n.factorial`** AND
     **`∑ A ∈ F, (1 : ℚ) / (n.choose A.card : ℚ) ≤ 1`**!
   - `sperner_antichain_theorem`: **`F.card ≤ n.choose (n / 2)`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace GershgorinSchurSperner

/-! ### Section 1: Gershgorin Circle Eigenvalue Localization Theorem (1931) -/

/-- **Gershgorin Circle Theorem (1931)**:
    if `M : Matrix (Fin n) (Fin n) ℂ` has eigenvalue `lam : ℂ` with nonzero eigenvector
    `v : Fin n → ℂ` (`M.mulVec v = lam • v`), then `lam` lies in at least one Gershgorin disk:
    **`∃ i : Fin n, ‖lam - M i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖M i j‖`**! -/
theorem gershgorin_circle_theorem {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (lam : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0) (heig : M.mulVec v = lam • v) :
    ∃ i : Fin n, ‖lam - M i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖M i j‖ := by
  have hne_i : ∃ i0 : Fin n, v i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i0, hi0⟩ := hne_i
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ (fun k : Fin n => ‖v k‖) huniv_ne
  have hvi_pos : 0 < ‖v i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hi0) (himax i0 (Finset.mem_univ i0))
  have hrow : (∑ j : Fin n, M i j * v j) = lam * v i := by
    have h := congrFun heig i
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h
  have hsplit : (∑ j : Fin n, M i j * v j) = M i i * v i + ∑ j ∈ Finset.univ.erase i, M i j * v j :=
    (Finset.add_sum_erase Finset.univ (fun j => M i j * v j) (Finset.mem_univ i)).symm
  have hdiff : (lam - M i i) * v i = ∑ j ∈ Finset.univ.erase i, M i j * v j := by
    linear_combination -(hsplit.symm.trans hrow)
  have hnorm_eq : ‖lam - M i i‖ * ‖v i‖ = ‖∑ j ∈ Finset.univ.erase i, M i j * v j‖ := by
    rw [← norm_mul, hdiff]
  have hbound : ‖lam - M i i‖ * ‖v i‖ ≤ (∑ j ∈ Finset.univ.erase i, ‖M i j‖) * ‖v i‖ := by
    rw [hnorm_eq, Finset.sum_mul]
    calc ‖∑ j ∈ Finset.univ.erase i, M i j * v j‖
        ≤ ∑ j ∈ Finset.univ.erase i, ‖M i j * v j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, ‖M i j‖ * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ => norm_mul _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖M i j‖ * ‖v i‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ j)) (norm_nonneg _)
  exact ⟨i, le_of_mul_le_mul_right hbound hvi_pos⟩

/-! ### Section 2: Schur Complement Block-Matrix Determinant Identities -/

/-- **Schur Complement Block-Matrix Determinant Identities**:
    over ANY `[Field F]`, for ANY block matrix `Matrix.fromBlocks A B C D`:
    1. if `A.det ≠ 0`, then `(Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det`;
    2. if `D.det ≠ 0`, then `(Matrix.fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det`! -/
theorem schur_complement_det_identities {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m) (Fin n) F)
    (C : Matrix (Fin n) (Fin m) F) (D : Matrix (Fin n) (Fin n) F) :
    (A.det ≠ 0 → (Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det) ∧
    (D.det ≠ 0 → (Matrix.fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det) := by
  constructor
  · intro hA
    have : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA)
    have h := Matrix.det_fromBlocks₁₁ A B C D
    rwa [Matrix.invOf_eq_nonsing_inv] at h
  · intro hD
    have : Invertible D := Matrix.invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hD)
    have h := Matrix.det_fromBlocks₂₂ A B C D
    rwa [Matrix.invOf_eq_nonsing_inv] at h

/-! ### Section 3: LYM Inequality (1954/1966) & Sperner's Antichain Theorem (1928) -/

/-- The set of permutations `π : Equiv.Perm (Fin n)` whose first `A.card` values form `A`. -/
private def permForSet {n : ℕ} (A : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
    (Finset.univ.filter (fun i : Fin n => i.val < A.card)).image π = A)

private lemma permForSet_card {n : ℕ} (A : Finset (Fin n)) :
    (permForSet A).card = A.card.factorial * (n - A.card).factorial := by
  classical
  set k := A.card
  have hk_le : k ≤ n := by
    have := Finset.card_le_univ A
    simpa [Fintype.card_fin] using this
  let Ik : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k)
  have hIk_card : Ik.card = k := by
    have hbij : Ik.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ heq
        ext; exact congrArg (Fin.val : Fin k → ℕ) heq
      · intro j _
        refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hk_le⟩, ?_, by ext; rfl⟩
        simp [Ik, j.isLt]
    simpa [Fintype.card_fin] using hbij
  have hAc_card : Aᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin]
  have heqA : Nonempty (Fin k ≃ {x : Fin n // x ∈ A}) := by
    apply Fintype.card_eq.mp
    rw [Fintype.card_fin, Fintype.card_coe]
  have heqAc : Nonempty (Fin (n - k) ≃ {x : Fin n // x ∈ Aᶜ}) := by
    apply Fintype.card_eq.mp
    rw [Fintype.card_fin, Fintype.card_coe, hAc_card]
  obtain ⟨eA⟩ := heqA
  obtain ⟨eAc⟩ := heqAc
  let build : Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)) → Equiv.Perm (Fin n) :=
    fun ⟨p1, p2⟩ =>
      { toFun := fun i =>
          if h : i.val < k then (eA (p1 ⟨i.val, h⟩)).val
          else (eAc (p2 ⟨i.val - k, by omega⟩)).val
        invFun := fun x =>
          if h : x ∈ A then
            ⟨(p1.symm (eA.symm ⟨x, h⟩)).val, lt_of_lt_of_le (p1.symm _).isLt hk_le⟩
          else
            ⟨k + (p2.symm (eAc.symm ⟨x, Finset.mem_compl.mpr h⟩)).val,
              by have := (p2.symm (eAc.symm ⟨x, Finset.mem_compl.mpr h⟩)).isLt; omega⟩
        left_inv := fun i => by
          by_cases hi : i.val < k
          · simp only [hi, ↓reduceDIte]
            have hmem : (eA (p1 ⟨i.val, hi⟩)).val ∈ A := (eA (p1 ⟨i.val, hi⟩)).property
            simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          · simp only [hi, ↓reduceDIte]
            have hmem : (eAc (p2 ⟨i.val - k, by omega⟩)).val ∉ A :=
              Finset.mem_compl.mp (eAc (p2 ⟨i.val - k, by omega⟩)).property
            simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
            ext; dsimp only; omega
        right_inv := fun x => by
          by_cases hx : x ∈ A
          · simp only [hx, ↓reduceDIte]
            have hlt : (p1.symm (eA.symm ⟨x, hx⟩)).val < k := (p1.symm _).isLt
            simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
          · simp only [hx, ↓reduceDIte]
            have hge : ¬ (k + (p2.symm (eAc.symm ⟨x, Finset.mem_compl.mpr hx⟩)).val < k) := by omega
            simp only [hge, ↓reduceDIte]
            have hsub : k + (p2.symm (eAc.symm ⟨x, Finset.mem_compl.mpr hx⟩)).val - k =
                (p2.symm (eAc.symm ⟨x, Finset.mem_compl.mpr hx⟩)).val := Nat.add_sub_cancel_left _ _
            have hfin : (⟨k + (p2.symm (eAc.symm ⟨x, Finset.mem_compl.mpr hx⟩)).val - k, by omega⟩ :
                Fin (n - k)) = p2.symm (eAc.symm ⟨x, Finset.mem_compl.mpr hx⟩) := by
              ext; exact hsub
            rw [hfin, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  have hcard_eq : (Finset.univ : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)))).card =
      (permForSet A).card := by
    refine Finset.card_bij (fun pair _ => build pair) ?_ ?_ ?_
    · rintro ⟨p1, p2⟩ _
      simp only [permForSet, Finset.mem_filter, Finset.mem_univ, true_and]
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hlt : i.val < k := (Finset.mem_filter.mp hi).2
        simp only [build, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
        exact (eA (p1 ⟨i.val, hlt⟩)).property
      · rw [Finset.card_image_of_injective _ (build (p1, p2)).injective]
        exact le_of_eq hIk_card.symm
    · rintro ⟨p1, p2⟩ _ ⟨q1, q2⟩ _ heq
      have h1 : p1 = q1 := by
        ext j
        have hval := congrFun (congrArg DFunLike.coe heq) ⟨j.val, lt_of_lt_of_le j.isLt hk_le⟩
        simp only [build, Equiv.coe_fn_mk, j.isLt, ↓reduceDIte] at hval
        have hsub : eA (p1 j) = eA (q1 j) := Subtype.ext hval
        exact congrArg Fin.val (eA.injective hsub)
      have h2 : p2 = q2 := by
        ext j
        have hval := congrFun (congrArg DFunLike.coe heq) ⟨k + j.val, by omega⟩
        have hge : ¬ (k + j.val < k) := by omega
        simp only [build, Equiv.coe_fn_mk, hge, ↓reduceDIte] at hval
        have hsub_fin : (⟨k + j.val - k, by omega⟩ : Fin (n - k)) = j := by
          ext; exact Nat.add_sub_cancel_left k j.val
        rw [hsub_fin] at hval
        have hsub : eAc (p2 j) = eAc (q2 j) := Subtype.ext hval
        exact congrArg Fin.val (eAc.injective hsub)
      exact Prod.ext h1 h2
    · intro π hπ
      simp only [permForSet, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      have hmem_in : ∀ i : Fin n, i.val < k → π i ∈ A := by
        intro i hi
        rw [← hπ]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
      have hmem_out : ∀ i : Fin n, ¬ (i.val < k) → π i ∈ Aᶜ := by
        intro i hi
        rw [Finset.mem_compl]
        intro hA
        rw [← hπ] at hA
        rcases Finset.mem_image.mp hA with ⟨j, hj, hπeq⟩
        have hij : j = i := π.injective hπeq
        subst hij
        exact hi (Finset.mem_filter.mp hj).2
      have hinv_in : ∀ x : Fin n, x ∈ A → (π.symm x).val < k := by
        intro x hx
        rw [← hπ] at hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        rw [Equiv.symm_apply_apply]
        exact (Finset.mem_filter.mp hj).2
      have hinv_out : ∀ x : Fin n, x ∈ Aᶜ → ¬ ((π.symm x).val < k) := by
        intro x hx hlt
        have hmem := hmem_in (π.symm x) hlt
        rw [Equiv.apply_symm_apply] at hmem
        exact (Finset.mem_compl.mp hx) hmem
      let p1 : Equiv.Perm (Fin k) :=
        { toFun := fun j => eA.symm ⟨π ⟨j.val, lt_of_lt_of_le j.isLt hk_le⟩,
              hmem_in _ j.isLt⟩
          invFun := fun j => ⟨(π.symm (eA j).val).val, hinv_in _ (eA j).property⟩
          left_inv := fun j => by
            ext; simp [Equiv.apply_symm_apply]
          right_inv := fun j => by
            apply eA.injective
            ext; simp [Equiv.apply_symm_apply] }
      let p2 : Equiv.Perm (Fin (n - k)) :=
        { toFun := fun j => eAc.symm ⟨π ⟨k + j.val, by omega⟩,
              hmem_out ⟨k + j.val, by omega⟩ (by dsimp only; omega)⟩
          invFun := fun j => ⟨(π.symm (eAc j).val).val - k, by
              have hge := hinv_out _ (eAc j).property
              have hlt := (π.symm (eAc j).val).isLt
              omega⟩
          left_inv := fun j => by
            ext; simp [Equiv.apply_symm_apply]
          right_inv := fun j => by
            apply eAc.injective
            ext
            have hge := hinv_out _ (eAc j).property
            have hfin : (⟨k + ((π.symm (eAc j).val).val - k), by omega⟩ : Fin n) = π.symm (eAc j).val := by
              ext; dsimp only; omega
            simp only [Equiv.apply_symm_apply, hfin] }
      refine ⟨(p1, p2), Finset.mem_univ _, ?_⟩
      ext i
      by_cases hi : i.val < k
      · simp only [build, p1, Equiv.coe_fn_mk, hi, ↓reduceDIte, Equiv.apply_symm_apply]
      · simp only [build, p2, Equiv.coe_fn_mk, hi, ↓reduceDIte, Equiv.apply_symm_apply]
        have hfin : (⟨k + (i.val - k), by omega⟩ : Fin n) = i := by
          ext; dsimp only; omega
        rw [hfin]
  rw [← hcard_eq, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin]

/-- **LYM Inequality (Lubell 1966 / Yamamoto 1954 / Meshalkin 1963) & Sperner's Theorem (1928)**:
    for ANY antichain `F : Finset (Finset (Fin n))` (`∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B`):
    1. **Integer LYM Inequality**: `∑ A ∈ F, A.card.factorial * (n - A.card).factorial ≤ n.factorial`,
    2. **Rational LYM Inequality**: `∑ A ∈ F, (1 : ℚ) / (n.choose A.card : ℚ) ≤ 1`, AND
    3. **Sperner's Antichain Theorem**: **`F.card ≤ n.choose (n / 2)`**! -/
theorem lym_inequality_and_sperner {n : ℕ} (F : Finset (Finset (Fin n)))
    (hantichain : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B) :
    (∑ A ∈ F, A.card.factorial * (n - A.card).factorial) ≤ n.factorial ∧
    (∑ A ∈ F, (1 : ℚ) / (n.choose A.card : ℚ)) ≤ 1 ∧
    F.card ≤ n.choose (n / 2) := by
  classical
  have hdisj : (F : Set (Finset (Fin n))).PairwiseDisjoint permForSet := by
    intro A hA B hB hne
    change Disjoint (permForSet A) (permForSet B)
    rw [Finset.disjoint_left]
    intro π hπA hπB
    simp only [permForSet, Finset.mem_filter, Finset.mem_univ, true_and] at hπA hπB
    rcases le_total A.card B.card with hle | hle
    · have hsub : A ⊆ B := by
        rw [← hπA, ← hπB]
        refine Finset.image_subset_image ?_
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      exact hne (hantichain A hA B hB hsub)
    · have hsub : B ⊆ A := by
        rw [← hπA, ← hπB]
        refine Finset.image_subset_image ?_
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      exact hne (hantichain B hB A hA hsub).symm
  have hlym_nat : (∑ A ∈ F, A.card.factorial * (n - A.card).factorial) ≤ n.factorial := by
    calc (∑ A ∈ F, A.card.factorial * (n - A.card).factorial)
        = ∑ A ∈ F, (permForSet A).card := Finset.sum_congr rfl fun A _ => (permForSet_card A).symm
      _ = (F.biUnion permForSet).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hfac_pos : (0 : ℚ) < (n.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos n
  have hterm_eq : ∀ A ∈ F,
      (1 : ℚ) / (n.choose A.card : ℚ) =
        ((A.card.factorial * (n - A.card).factorial : ℕ) : ℚ) / (n.factorial : ℚ) := by
    intro A _
    have hle : A.card ≤ n := by
      have := Finset.card_le_univ A
      simpa [Fintype.card_fin] using this
    have hch_pos : (0 : ℚ) < (n.choose A.card : ℚ) := by
      exact_mod_cast Nat.choose_pos hle
    have hmul : n.choose A.card * (A.card.factorial * (n - A.card).factorial) = n.factorial := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hle
    have hmul_q : (n.choose A.card : ℚ) * ((A.card.factorial * (n - A.card).factorial : ℕ) : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast hmul
    rw [div_eq_div_iff (ne_of_gt hch_pos) (ne_of_gt hfac_pos)]
    linarith
  have hlym_rat : (∑ A ∈ F, (1 : ℚ) / (n.choose A.card : ℚ)) ≤ 1 := by
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div, div_le_one hfac_pos]
    exact_mod_cast hlym_nat
  have hsperner : F.card ≤ n.choose (n / 2) := by
    have hmid_pos : (0 : ℚ) < (n.choose (n / 2) : ℚ) := by
      exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
    have hcard_le : (F.card : ℚ) / (n.choose (n / 2) : ℚ) ≤ 1 := by
      calc (F.card : ℚ) / (n.choose (n / 2) : ℚ)
          = ∑ _A ∈ F, (1 : ℚ) / (n.choose (n / 2) : ℚ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ A ∈ F, (1 : ℚ) / (n.choose A.card : ℚ) := by
              refine Finset.sum_le_sum fun A _ => ?_
              have hle : A.card ≤ n := by
                have := Finset.card_le_univ A
                simpa [Fintype.card_fin] using this
              have hch_pos : (0 : ℚ) < (n.choose A.card : ℚ) := by
                exact_mod_cast Nat.choose_pos hle
              have hle_mid : (n.choose A.card : ℚ) ≤ (n.choose (n / 2) : ℚ) := by
                exact_mod_cast Nat.choose_le_middle A.card n
              exact one_div_le_one_div_of_le hch_pos hle_mid
        _ ≤ 1 := hlym_rat
    have hq : (F.card : ℚ) ≤ (n.choose (n / 2) : ℚ) := (div_le_one hmid_pos).mp hcard_le
    exact_mod_cast hq
  exact ⟨hlym_nat, hlym_rat, hsperner⟩

end GershgorinSchurSperner
