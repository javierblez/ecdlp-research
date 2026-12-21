import Mathlib

/-!
# Erdős-Ko-Rado Theorem (1961) via Katona's Cyclic Method (1972)
# in Standalone Lean 4 + Mathlib

Self-contained machine-checked proof from scratch of the landmark **Erdős-Ko-Rado Theorem (1961)**
using **Katona's (1972) cyclic-arc double-counting method**:

1. **Katona's Cyclic-Arc Intersecting Bound (`katona_cyclic_arc_bound`)**:
   for ANY cyclic ordering `π : Equiv.Perm (Fin n)` with `1 ≤ k` and `2 * k ≤ n`, an intersecting
   `k`-uniform family `F : Finset (Finset (Fin n))` contains **at most `k`** cyclic `k`-arcs of `π`!
2. **Exact Cyclic-Arc Permutation Count (`perm_arc_card`)**:
   every `k`-subset `A ⊆ Fin n` appears as the `s`-th cyclic `k`-arc in **exactly `k! * (n - k)!`**
   permutations `π : Equiv.Perm (Fin n)`!
3. **Erdős-Ko-Rado Theorem (`erdos_ko_rado_theorem`)**:
   for EVERY `n, k : ℕ` with `1 ≤ k` and `2 * k ≤ n`, and EVERY `k`-uniform pairwise intersecting
   family `F : Finset (Finset (Fin n))`:
   - **`F.card * n * k.factorial * (n - k).factorial ≤ k * n.factorial`**, AND
   - **`F.card ≤ (n - 1).choose (k - 1)`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace ErdosKoRado

/-- Cyclic `k`-arc starting at `s` under cyclic ordering `π : Equiv.Perm (Fin n)`. -/
def cycArc {n : ℕ} (hn : 0 < n) (k : ℕ) (π : Equiv.Perm (Fin n)) (s : Fin n) : Finset (Fin n) :=
  (Finset.range k).image (fun j => π ⟨(s.val + j) % n, Nat.mod_lt _ hn⟩)

private lemma mod_arc_disjoint {n k : ℕ} (h2k : 2 * k ≤ n) (s0 r : ℕ)
    (_hr1 : 1 ≤ r) (_hrk : r < k) :
    ∀ j1 j2 : ℕ, j1 < k → j2 < k →
      (s0 + (n - k + r) + j1) % n ≠ (s0 + r + j2) % n := by
  intro j1 j2 hj1 hj2 heq
  have h1 : (s0 + r + (n - k + j1)) % n = (s0 + r + j2) % n := by
    have : s0 + (n - k + r) + j1 = s0 + r + (n - k + j1) := by omega
    rwa [← this]
  have hmod : (n - k + j1) % n = j2 % n := by
    have hz : ((s0 + r + (n - k + j1) : ℕ) : ZMod n) = ((s0 + r + j2 : ℕ) : ZMod n) := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]; exact h1
    have hz2 : ((n - k + j1 : ℕ) : ZMod n) = ((j2 : ℕ) : ZMod n) := by
      push_cast at hz ⊢
      exact add_left_cancel hz
    exact (ZMod.natCast_eq_natCast_iff _ _ n).mp hz2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  omega

/-- **Katona's Cyclic-Arc Lemma (1972)**:
    for `1 ≤ k`, `2 * k ≤ n`, any `k`-uniform intersecting family `F`, and any permutation
    `π : Equiv.Perm (Fin n)`, at most `k` cyclic `k`-arcs of `π` lie in `F`! -/
theorem katona_cyclic_arc_bound {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (F : Finset (Finset (Fin n)))
    (hinter : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (π : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun s : Fin n => cycArc (by omega : 0 < n) k π s ∈ F)).card ≤ k := by
  classical
  have hn : 0 < n := by omega
  let G : Finset (Fin n) := Finset.univ.filter (fun s : Fin n => cycArc hn k π s ∈ F)
  change G.card ≤ k
  by_cases hG : G.Nonempty
  · obtain ⟨s0, hs0⟩ := hG
    have hs0_F : cycArc hn k π s0 ∈ F := (Finset.mem_filter.mp hs0).2
    let leftPt : ℕ → Fin n := fun r => ⟨(s0.val + (n - k + r)) % n, Nat.mod_lt _ hn⟩
    let rightPt : ℕ → Fin n := fun r => ⟨(s0.val + r) % n, Nat.mod_lt _ hn⟩
    have hpair_atmost1 : ∀ r : ℕ, 1 ≤ r → r < k →
        ¬ (leftPt r ∈ G ∧ rightPt r ∈ G) := by
      rintro r hr1 hrk ⟨hl, hr⟩
      have hlF : cycArc hn k π (leftPt r) ∈ F := (Finset.mem_filter.mp hl).2
      have hrF : cycArc hn k π (rightPt r) ∈ F := (Finset.mem_filter.mp hr).2
      obtain ⟨x, hx⟩ := hinter _ hlF _ hrF
      have hxl := (Finset.mem_inter.mp hx).1
      have hxr := (Finset.mem_inter.mp hx).2
      rcases Finset.mem_image.mp hxl with ⟨j1, hj1, hx1⟩
      rcases Finset.mem_image.mp hxr with ⟨j2, hj2, hx2⟩
      have hinj : (⟨((leftPt r).val + j1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨((rightPt r).val + j2) % n, Nat.mod_lt _ hn⟩ := π.injective (hx1.trans hx2.symm)
      have hval : ((s0.val + (n - k + r)) % n + j1) % n = ((s0.val + r) % n + j2) % n :=
        congrArg Fin.val hinj
      rw [Nat.mod_add_mod, Nat.mod_add_mod] at hval
      exact mod_arc_disjoint h2k s0.val r hr1 hrk j1 j2
        (Finset.mem_range.mp hj1) (Finset.mem_range.mp hj2) hval
    have hcov : ∀ s ∈ G.erase s0,
        ∃ r ∈ Finset.Ico 1 k, s = leftPt r ∨ s = rightPt r := by
      intro s hs
      have hsG : s ∈ G := Finset.mem_of_mem_erase hs
      have hs_ne : s ≠ s0 := Finset.ne_of_mem_erase hs
      have hsF : cycArc hn k π s ∈ F := (Finset.mem_filter.mp hsG).2
      obtain ⟨x, hx⟩ := hinter _ hs0_F _ hsF
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).1 with ⟨j0, hj0, hx0⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with ⟨j1, hj1, hx1⟩
      have hj0_lt : j0 < k := Finset.mem_range.mp hj0
      have hj1_lt : j1 < k := Finset.mem_range.mp hj1
      have hval : (s0.val + j0) % n = (s.val + j1) % n :=
        congrArg Fin.val (π.injective (hx0.trans hx1.symm))
      have hdiff_ne : j0 ≠ j1 := by
        intro heq; subst heq
        have hz : ((s0.val + j0 : ℕ) : ZMod n) = ((s.val + j0 : ℕ) : ZMod n) := by
          rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]; exact hval
        have hz2 : ((s0.val : ℕ) : ZMod n) = ((s.val : ℕ) : ZMod n) := by
          simp only [Nat.cast_add] at hz; exact add_right_cancel hz
        have hmod : s0.val % n = s.val % n := (ZMod.natCast_eq_natCast_iff _ _ n).mp hz2
        rw [Nat.mod_eq_of_lt s0.isLt, Nat.mod_eq_of_lt s.isLt] at hmod
        exact hs_ne (Fin.ext hmod.symm)
      by_cases hlt : j1 < j0
      · refine ⟨j0 - j1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Or.inr ?_⟩
        ext; dsimp only [rightPt]
        have hz : ((s0.val + j0 : ℕ) : ZMod n) = ((s.val + j1 : ℕ) : ZMod n) := by
          rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]; exact hval
        have hz2 : ((s.val : ℕ) : ZMod n) = ((s0.val + (j0 - j1) : ℕ) : ZMod n) := by
          have hj0_eq : j0 = (j0 - j1) + j1 := by omega
          rw [hj0_eq, ← add_assoc] at hz
          simp only [Nat.cast_add] at hz ⊢
          exact (add_right_cancel hz).symm
        have hmod : s.val % n = (s0.val + (j0 - j1)) % n := (ZMod.natCast_eq_natCast_iff _ _ n).mp hz2
        rwa [Nat.mod_eq_of_lt s.isLt] at hmod
      · have hgt : j0 < j1 := by omega
        refine ⟨k - (j1 - j0), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Or.inl ?_⟩
        ext; dsimp only [leftPt]
        have hz : ((s0.val + j0 : ℕ) : ZMod n) = ((s.val + j1 : ℕ) : ZMod n) := by
          rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]; exact hval
        have hsum_eq : s0.val + (n - k + (k - (j1 - j0))) + j1 = (s0.val + j0) + n := by omega
        have hz2 : ((s.val + j1 : ℕ) : ZMod n) = ((s0.val + (n - k + (k - (j1 - j0))) + j1 : ℕ) : ZMod n) := by
          rw [hsum_eq, Nat.cast_add (s0.val + j0) n, ZMod.natCast_self, add_zero]
          exact hz.symm
        have hz3 : ((s.val : ℕ) : ZMod n) = ((s0.val + (n - k + (k - (j1 - j0))) : ℕ) : ZMod n) := by
          simp only [Nat.cast_add] at hz2 ⊢
          exact add_right_cancel hz2
        have hmod : s.val % n = (s0.val + (n - k + (k - (j1 - j0)))) % n :=
          (ZMod.natCast_eq_natCast_iff _ _ n).mp hz3
        rwa [Nat.mod_eq_of_lt s.isLt] at hmod
    -- Map each s ∈ G.erase s0 to its pair index r ∈ Finset.Ico 1 k; injective because each pair has ≤ 1 in G!
    have hinj_pair : (G.erase s0).card ≤ (Finset.Ico 1 k).card := by
      have hsub : G.erase s0 ⊆ (Finset.Ico 1 k).biUnion (fun r => ({leftPt r, rightPt r} : Finset (Fin n)) ∩ G) := by
        intro s hs
        obtain ⟨r, hr, hor⟩ := hcov s hs
        refine Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_inter.mpr ⟨?_, Finset.mem_of_mem_erase hs⟩⟩
        rcases hor with rfl | rfl <;> simp
      calc (G.erase s0).card
          ≤ ((Finset.Ico 1 k).biUnion (fun r => ({leftPt r, rightPt r} : Finset (Fin n)) ∩ G)).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ r ∈ Finset.Ico 1 k, (({leftPt r, rightPt r} : Finset (Fin n)) ∩ G).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ Finset.Ico 1 k, 1 := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hnotboth := hpair_atmost1 r (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2
              by_cases hl : leftPt r ∈ G
              · have hr_not : rightPt r ∉ G := fun h => hnotboth ⟨hl, h⟩
                have hsub1 : ({leftPt r, rightPt r} : Finset (Fin n)) ∩ G ⊆ {leftPt r} := by
                  intro x hx
                  have h1 := (Finset.mem_inter.mp hx).1
                  have h2 := (Finset.mem_inter.mp hx).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
                  rcases h1 with rfl | rfl
                  · rfl
                  · exact False.elim (hr_not h2)
                exact le_trans (Finset.card_le_card hsub1) (by simp)
              · have hsub1 : ({leftPt r, rightPt r} : Finset (Fin n)) ∩ G ⊆ {rightPt r} := by
                  intro x hx
                  have h1 := (Finset.mem_inter.mp hx).1
                  have h2 := (Finset.mem_inter.mp hx).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
                  rcases h1 with rfl | rfl
                  · exact False.elim (hl h2)
                  · rfl
                exact le_trans (Finset.card_le_card hsub1) (by simp)
        _ = (Finset.Ico 1 k).card := by simp
    rw [Finset.card_erase_of_mem hs0, Nat.card_Ico] at hinj_pair
    have hGpos : 1 ≤ G.card := Finset.card_pos.mpr ⟨s0, hs0⟩
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hG
    simp [hG]

/-- Exact number of permutations `π : Equiv.Perm (Fin n)` with `cycArc hn k π s = A` is `k! * (n - k)!`. -/
private lemma perm_arc_card {n k : ℕ} (hn : 0 < n) (hk_le : k ≤ n)
    (A : Finset (Fin n)) (hA : A.card = k) (s : Fin n) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => cycArc hn k π s = A)).card =
      k.factorial * (n - k).factorial := by
  classical
  -- Rotation permutation sending j ↦ (s + j) % n
  let rot : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(s.val + i.val) % n, Nat.mod_lt _ hn⟩
      invFun := fun i => ⟨(i.val + (n - s.val)) % n, Nat.mod_lt _ hn⟩
      left_inv := fun i => by
        ext; dsimp only
        rw [Nat.mod_add_mod]
        have : s.val + i.val + (n - s.val) = i.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i => by
        ext; dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : s.val + (i.val + (n - s.val)) = i.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
  let Ik : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k)
  have hIk_eq : ∀ π : Equiv.Perm (Fin n), cycArc hn k π s = Ik.image (π ∘ rot) := by
    intro π
    ext x
    simp only [cycArc, Ik, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
               Finset.mem_univ, true_and, Function.comp_apply, rot, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, lt_of_lt_of_le hj hk_le⟩, hj, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.val, hi, rfl⟩
  have hIk_card : Ik.card = k := by
    have hbij : Ik.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ heq; ext; exact congrArg (Fin.val : Fin k → ℕ) heq
      · intro j _
        refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hk_le⟩, ?_, by ext; rfl⟩
        simp [Ik, j.isLt]
    simpa [Fintype.card_fin] using hbij
  have hAc_card : Aᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hA]
  obtain ⟨eA⟩ : Nonempty (Fin k ≃ {x : Fin n // x ∈ A}) :=
    Fintype.card_eq.mp (by rw [Fintype.card_fin, Fintype.card_coe, hA])
  obtain ⟨eAc⟩ : Nonempty (Fin (n - k) ≃ {x : Fin n // x ∈ Aᶜ}) :=
    Fintype.card_eq.mp (by rw [Fintype.card_fin, Fintype.card_coe, hAc_card])
  let build0 : Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)) → Equiv.Perm (Fin n) :=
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
            have hfin : (⟨k + (p2.symm (eAc.symm ⟨x, Finset.mem_compl.mpr hx⟩)).val - k, by omega⟩ :
                Fin (n - k)) = p2.symm (eAc.symm ⟨x, Finset.mem_compl.mpr hx⟩) := by
              ext; exact Nat.add_sub_cancel_left _ _
            rw [hfin, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  let build : Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)) → Equiv.Perm (Fin n) :=
    fun pair => rot.symm.trans (build0 pair)
  have hcard_eq : (Finset.univ : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)))).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => cycArc hn k π s = A)).card := by
    refine Finset.card_bij (fun pair _ => build pair) ?_ ?_ ?_
    · rintro ⟨p1, p2⟩ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hIk_eq]
      have hcomp : (build (p1, p2) : Fin n → Fin n) ∘ (rot : Fin n → Fin n) = build0 (p1, p2) := by
        funext i; simp [build]
      rw [hcomp]
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hlt : i.val < k := (Finset.mem_filter.mp hi).2
        simp only [build0, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
        exact (eA (p1 ⟨i.val, hlt⟩)).property
      · rw [Finset.card_image_of_injective _ (build0 (p1, p2)).injective, hIk_card, hA]
    · rintro ⟨p1, p2⟩ _ ⟨q1, q2⟩ _ heq
      have h0eq : build0 (p1, p2) = build0 (q1, q2) := by
        apply Equiv.ext; intro i
        have := congrFun (congrArg DFunLike.coe heq) (rot i)
        simpa [build] using this
      have h1 : p1 = q1 := by
        ext j
        have hval := congrFun (congrArg DFunLike.coe h0eq) ⟨j.val, lt_of_lt_of_le j.isLt hk_le⟩
        simp only [build0, Equiv.coe_fn_mk, j.isLt, ↓reduceDIte] at hval
        exact congrArg Fin.val (eA.injective (Subtype.ext hval))
      have h2 : p2 = q2 := by
        ext j
        have hval := congrFun (congrArg DFunLike.coe h0eq) ⟨k + j.val, by omega⟩
        have hge : ¬ (k + j.val < k) := by omega
        simp only [build0, Equiv.coe_fn_mk, hge, ↓reduceDIte] at hval
        have hsub_fin : (⟨k + j.val - k, by omega⟩ : Fin (n - k)) = j := by
          ext; exact Nat.add_sub_cancel_left k j.val
        rw [hsub_fin] at hval
        exact congrArg Fin.val (eAc.injective (Subtype.ext hval))
      exact Prod.ext h1 h2
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hIk_eq] at hπ
      let σ : Equiv.Perm (Fin n) := rot.trans π
      have hσ : Ik.image σ = A := by simpa [σ, Equiv.coe_trans] using hπ
      have hmem_in : ∀ i : Fin n, i.val < k → σ i ∈ A := fun i hi =>
        hσ ▸ Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
      have hmem_out : ∀ i : Fin n, ¬ (i.val < k) → σ i ∈ Aᶜ := fun i hi => by
        rw [Finset.mem_compl]; intro hmem
        rw [← hσ] at hmem
        rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
        have := σ.injective hjeq; subst this
        exact hi (Finset.mem_filter.mp hj).2
      have hinv_in : ∀ x : Fin n, x ∈ A → (σ.symm x).val < k := fun x hx => by
        rw [← hσ] at hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        rw [Equiv.symm_apply_apply]; exact (Finset.mem_filter.mp hj).2
      have hinv_out : ∀ x : Fin n, x ∈ Aᶜ → ¬ ((σ.symm x).val < k) := fun x hx hlt => by
        have hm := hmem_in (σ.symm x) hlt
        rw [Equiv.apply_symm_apply] at hm
        exact (Finset.mem_compl.mp hx) hm
      let p1 : Equiv.Perm (Fin k) :=
        { toFun := fun j => eA.symm ⟨σ ⟨j.val, lt_of_lt_of_le j.isLt hk_le⟩, hmem_in _ j.isLt⟩
          invFun := fun j => ⟨(σ.symm (eA j).val).val, hinv_in _ (eA j).property⟩
          left_inv := fun j => by ext; simp [Equiv.apply_symm_apply]
          right_inv := fun j => by apply eA.injective; ext; simp [Equiv.apply_symm_apply] }
      let p2 : Equiv.Perm (Fin (n - k)) :=
        { toFun := fun j => eAc.symm ⟨σ ⟨k + j.val, by omega⟩,
              hmem_out ⟨k + j.val, by omega⟩ (by dsimp only; omega)⟩
          invFun := fun j => ⟨(σ.symm (eAc j).val).val - k, by
              have := hinv_out _ (eAc j).property; have := (σ.symm (eAc j).val).isLt; omega⟩
          left_inv := fun j => by ext; simp [Equiv.apply_symm_apply]
          right_inv := fun j => by
            apply eAc.injective; ext
            have := hinv_out _ (eAc j).property
            have hfin : (⟨k + ((σ.symm (eAc j).val).val - k), by omega⟩ : Fin n) = σ.symm (eAc j).val := by
              ext; dsimp only; omega
            simp only [Equiv.apply_symm_apply, hfin] }
      refine ⟨(p1, p2), Finset.mem_univ _, ?_⟩
      apply Equiv.ext; intro x
      have hbuild0 : ∀ i : Fin n, build0 (p1, p2) i = σ i := fun i => by
        by_cases hi : i.val < k
        · simp only [build0, p1, Equiv.coe_fn_mk, hi, ↓reduceDIte, Equiv.apply_symm_apply]
        · simp only [build0, p2, Equiv.coe_fn_mk, hi, ↓reduceDIte, Equiv.apply_symm_apply]
          have hfin : (⟨k + (i.val - k), by omega⟩ : Fin n) = i := by ext; dsimp only; omega
          rw [hfin]
      change build0 (p1, p2) (rot.symm x) = π x
      rw [hbuild0 (rot.symm x)]
      simp [σ]
  rw [← hcard_eq, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin]

/-- **Erdős-Ko-Rado Theorem (1961)**:
    for EVERY `n, k : ℕ` with `1 ≤ k` and `2 * k ≤ n`, and EVERY `k`-uniform pairwise intersecting
    family `F : Finset (Finset (Fin n))`:
    1. `F.card * n * k.factorial * (n - k).factorial ≤ k * n.factorial`, AND
    2. **`F.card ≤ (n - 1).choose (k - 1)`**! -/
theorem erdos_ko_rado_theorem {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (F : Finset (Finset (Fin n)))
    (hunif : ∀ A ∈ F, A.card = k)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) :
    F.card * n * k.factorial * (n - k).factorial ≤ k * n.factorial ∧
    F.card ≤ (n - 1).choose (k - 1) := by
  classical
  have hn : 0 < n := by omega
  have hcount :
      (∑ π : Equiv.Perm (Fin n),
        (Finset.univ.filter (fun s : Fin n => cycArc hn k π s ∈ F)).card) =
      F.card * n * k.factorial * (n - k).factorial := by
    have h1 : ∀ π : Equiv.Perm (Fin n),
        (Finset.univ.filter (fun s : Fin n => cycArc hn k π s ∈ F)).card =
          ∑ s : Fin n, ∑ A ∈ F, if cycArc hn k π s = A then (1 : ℕ) else 0 := by
      intro π
      calc (Finset.univ.filter (fun s : Fin n => cycArc hn k π s ∈ F)).card
          = ∑ s : Fin n, if cycArc hn k π s ∈ F then (1 : ℕ) else 0 := by
              rw [Finset.sum_boole, Nat.cast_id]
        _ = ∑ s : Fin n, ∑ A ∈ F, if cycArc hn k π s = A then (1 : ℕ) else 0 := by
              refine Finset.sum_congr rfl fun s _ => ?_
              by_cases hm : cycArc hn k π s ∈ F
              · simp [hm]
              · simp only [hm, ↓reduceIte]
                refine (Finset.sum_eq_zero fun A hA => ?_).symm
                have hne : cycArc hn k π s ≠ A := fun heq => hm (heq ▸ hA)
                simp [hne]
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc (∑ s : Fin n, ∑ π : Equiv.Perm (Fin n), ∑ A ∈ F, if cycArc hn k π s = A then (1 : ℕ) else 0)
        = ∑ s : Fin n, ∑ A ∈ F, ∑ π : Equiv.Perm (Fin n), if cycArc hn k π s = A then (1 : ℕ) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s : Fin n, ∑ A ∈ F, (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => cycArc hn k π s = A)).card := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ _s : Fin n, ∑ _A ∈ F, k.factorial * (n - k).factorial := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun A hA => ?_
            exact perm_arc_card hn (by omega) A (hunif A hA) s
      _ = F.card * n * k.factorial * (n - k).factorial := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
  have hub :
      (∑ π : Equiv.Perm (Fin n),
        (Finset.univ.filter (fun s : Fin n => cycArc hn k π s ∈ F)).card) ≤
      k * n.factorial := by
    calc (∑ π : Equiv.Perm (Fin n),
          (Finset.univ.filter (fun s : Fin n => cycArc hn k π s ∈ F)).card)
        ≤ ∑ _π : Equiv.Perm (Fin n), k :=
            Finset.sum_le_sum fun π _ => katona_cyclic_arc_bound hk h2k F hinter π
      _ = k * n.factorial := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                smul_eq_mul, mul_comm]
  have hmain : F.card * n * k.factorial * (n - k).factorial ≤ k * n.factorial := by
    rwa [← hcount]
  refine ⟨hmain, ?_⟩
  have hfac_n : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ m => exact Nat.factorial_succ m
  have hfac_k : k.factorial = k * (k - 1).factorial := by
    cases k with
    | zero => omega
    | succ m => exact Nat.factorial_succ m
  have hch : (n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial = (n - 1).factorial := by
    have hsub : (n - 1) - (k - 1) = n - k := by omega
    rw [← hsub]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hpos : 0 < n * k * (k - 1).factorial * (n - k).factorial := by
    have h1 : 0 < (k - 1).factorial := Nat.factorial_pos _
    have h2 : 0 < (n - k).factorial := Nat.factorial_pos _
    positivity
  have hmul : F.card * (n * k * (k - 1).factorial * (n - k).factorial) ≤
      (n - 1).choose (k - 1) * (n * k * (k - 1).factorial * (n - k).factorial) := by
    calc F.card * (n * k * (k - 1).factorial * (n - k).factorial)
        = F.card * n * (k * (k - 1).factorial) * (n - k).factorial := by ring
      _ = F.card * n * k.factorial * (n - k).factorial := by rw [← hfac_k]
      _ ≤ k * n.factorial := hmain
      _ = k * (n * (n - 1).factorial) := by rw [hfac_n]
      _ = k * (n * ((n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial)) := by rw [← hch]
      _ = (n - 1).choose (k - 1) * (n * k * (k - 1).factorial * (n - k).factorial) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

end ErdosKoRado
