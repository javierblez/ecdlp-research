import Mathlib

open Finset

namespace ECDLP.R985

/-! ## Binary subset value and cyclic windows -/

/-- Binary value `∑_{i ∈ S} 2^i` of a subset of `Fin n`. -/
def bitVal {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ (i : ℕ)

/-- Cyclic window of length `m` in `{0, ..., 2m-1}` starting at offset `j`
(written in non-wrapping interval form for `j ≤ m`). -/
def cyclicWindow (m : ℕ) (hm : 0 < m) (j : ℕ) : Finset (Fin (2 * m)) :=
  let _ := hm
  Finset.univ.filter (fun i : Fin (2 * m) => j ≤ i.val ∧ i.val < j + m)

@[simp] lemma mem_cyclicWindow {m : ℕ} {hm : 0 < m} {j : ℕ} (i : Fin (2 * m)) :
    i ∈ cyclicWindow m hm j ↔ j ≤ i.val ∧ i.val < j + m := by
  simp [cyclicWindow]

lemma bitVal_empty {n : ℕ} : bitVal (∅ : Finset (Fin n)) = 0 := by
  simp [bitVal]

lemma bitVal_union {n : ℕ} {S T : Finset (Fin n)} (hdisj : Disjoint S T) :
    bitVal (S ∪ T) = bitVal S + bitVal T := by
  unfold bitVal
  exact Finset.sum_union hdisj

lemma bitVal_split {n : ℕ} (S W : Finset (Fin n)) :
    bitVal S = bitVal (S ∩ W) + bitVal (S \ W) := by
  have hdisj : Disjoint (S ∩ W) (S \ W) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hunion : (S ∩ W) ∪ (S \ W) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  calc
    bitVal S = bitVal ((S ∩ W) ∪ (S \ W)) := by rw [hunion]
    _ = bitVal (S ∩ W) + bitVal (S \ W) := bitVal_union hdisj

lemma cyclicWindow_zero {m : ℕ} (hm : 0 < m) :
    cyclicWindow m hm 0 = Finset.univ.filter (fun i : Fin (2 * m) => i.val < m) := by
  ext i
  simp [mem_cyclicWindow]

lemma cyclicWindow_m {m : ℕ} (hm : 0 < m) :
    cyclicWindow m hm m = Finset.univ.filter (fun i : Fin (2 * m) => m ≤ i.val) := by
  ext i
  simp only [mem_cyclicWindow, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

lemma windows_zero_m_partition {m : ℕ} (hm : 0 < m) :
    (cyclicWindow m hm 0 : Finset (Fin (2 * m))) ∪ cyclicWindow m hm m = Finset.univ ∧
      Disjoint (cyclicWindow m hm 0) (cyclicWindow m hm m) := by
  constructor
  · ext i
    by_cases h : i.val < m
    · have hnot : ¬ m ≤ i.val := by omega
      simp [mem_cyclicWindow, h, hnot]
    · have hge : m ≤ i.val := by omega
      have hlt : i.val < m + m := by have := i.isLt; omega
      simp [mem_cyclicWindow, h, hge, hlt]
  · rw [Finset.disjoint_left]
    intro i h0 hm'
    simp only [mem_cyclicWindow] at h0 hm'
    omega

lemma cyclicWindow_succ {m : ℕ} (hm : 0 < m) {j : ℕ} (hj : j < m) :
    cyclicWindow m hm (j + 1) =
      insert ⟨j + m, by omega⟩ ((cyclicWindow m hm j).erase ⟨j, by omega⟩) := by
  ext i
  rw [mem_cyclicWindow]
  rw [Finset.mem_insert, Finset.mem_erase, mem_cyclicWindow]
  constructor
  · intro h
    by_cases htop : i.val = j + m
    · left
      exact Fin.ext htop
    · right
      constructor
      · intro he
        have hv : i.val = j := by simpa using congrArg Fin.val he
        omega
      · constructor <;> omega
  · rintro (h | ⟨hne, h0, h1⟩)
    · subst h
      constructor
      · simp; omega
      · simp
    · have hvne : i.val ≠ j := by
        intro hv
        exact hne (Fin.ext hv)
      constructor <;> omega

lemma card_inter_succ_le {m : ℕ} (hm : 0 < m) {j : ℕ} (hj : j < m)
    (S : Finset (Fin (2 * m))) :
    (S ∩ cyclicWindow m hm (j + 1)).card ≤
      (S ∩ cyclicWindow m hm j).card + 1 := by
  rw [cyclicWindow_succ hm hj]
  have hsub : S ∩ insert ⟨j + m, by omega⟩ ((cyclicWindow m hm j).erase ⟨j, by omega⟩) ⊆
      insert ⟨j + m, by omega⟩ (S ∩ cyclicWindow m hm j) := by
    intro x hx
    rw [Finset.mem_inter] at hx
    rcases hx with ⟨hxS, hxW⟩
    rw [Finset.mem_insert] at hxW ⊢
    rcases hxW with htop | hrest
    · left; exact htop
    · right
      rw [Finset.mem_erase] at hrest
      exact Finset.mem_inter.mpr ⟨hxS, hrest.2⟩
  calc
    (S ∩ insert ⟨j + m, by omega⟩ ((cyclicWindow m hm j).erase ⟨j, by omega⟩)).card
        ≤ (insert ⟨j + m, by omega⟩ (S ∩ cyclicWindow m hm j)).card :=
          Finset.card_le_card hsub
    _ ≤ (S ∩ cyclicWindow m hm j).card + 1 := Finset.card_insert_le _ _

lemma card_inter_succ_ge {m : ℕ} (hm : 0 < m) {j : ℕ} (hj : j < m)
    (S : Finset (Fin (2 * m))) :
    (S ∩ cyclicWindow m hm j).card ≤
      (S ∩ cyclicWindow m hm (j + 1)).card + 1 := by
  have hsub : S ∩ cyclicWindow m hm j ⊆
      insert ⟨j, by omega⟩ (S ∩ cyclicWindow m hm (j + 1)) := by
    intro x hx
    rw [Finset.mem_inter, mem_cyclicWindow] at hx
    rw [Finset.mem_insert, Finset.mem_inter]
    rcases hx with ⟨hxS, hx0, hx1⟩
    by_cases hxj : x.val = j
    · left; exact Fin.ext hxj
    · right
      refine ⟨hxS, ?_⟩
      rw [mem_cyclicWindow]
      constructor <;> omega
  calc
    (S ∩ cyclicWindow m hm j).card
        ≤ (insert ⟨j, by omega⟩ (S ∩ cyclicWindow m hm (j + 1))).card :=
          Finset.card_le_card hsub
    _ ≤ (S ∩ cyclicWindow m hm (j + 1)).card + 1 := Finset.card_insert_le _ _

/-! ## Discrete intermediate value and Stinson cyclic split-window theorem -/

lemma discrete_ivt_up {f : ℕ → ℕ} {m t : ℕ}
    (hstep : ∀ j < m, f (j + 1) ≤ f j + 1 ∧ f j ≤ f (j + 1) + 1)
    (h0 : f 0 ≤ t) (hm : t ≤ f m) :
    ∃ j ≤ m, f j = t := by
  classical
  by_cases h00 : f 0 = t
  · exact ⟨0, by omega, h00⟩
  · have h0lt : f 0 < t := by omega
    have hex : ∃ j, j ≤ m ∧ t ≤ f j := ⟨m, le_rfl, hm⟩
    let j0 := Nat.find hex
    have hspec : j0 ≤ m ∧ t ≤ f j0 := Nat.find_spec hex
    have hjpos : 0 < j0 := by
      by_contra hz
      have hz0 : j0 = 0 := by omega
      rw [hz0] at hspec
      omega
    let jp := j0 - 1
    have hjple : jp ≤ m := by omega
    have hjp_lt : jp < m := by omega
    have hnot : ¬ (jp ≤ m ∧ t ≤ f jp) := by
      intro h
      have := Nat.find_min' hex h
      omega
    have hjp_lt_t : f jp < t := by omega
    have hstep' := hstep jp hjp_lt
    have hj0_eq : j0 = jp + 1 := by omega
    have hfj0_le : f j0 ≤ f jp + 1 := by
      rw [hj0_eq]
      exact hstep'.1
    exact ⟨j0, hspec.1, le_antisymm (by omega) hspec.2⟩

lemma discrete_ivt_down {f : ℕ → ℕ} {m t : ℕ}
    (hstep : ∀ j < m, f (j + 1) ≤ f j + 1 ∧ f j ≤ f (j + 1) + 1)
    (h0 : t ≤ f 0) (hm : f m ≤ t) :
    ∃ j ≤ m, f j = t := by
  classical
  by_cases h00 : f 0 = t
  · exact ⟨0, by omega, h00⟩
  · have h0gt : t < f 0 := by omega
    have hex : ∃ j, j ≤ m ∧ f j ≤ t := ⟨m, le_rfl, hm⟩
    let j0 := Nat.find hex
    have hspec : j0 ≤ m ∧ f j0 ≤ t := Nat.find_spec hex
    have hjpos : 0 < j0 := by
      by_contra hz
      have hz0 : j0 = 0 := by omega
      rw [hz0] at hspec
      omega
    let jp := j0 - 1
    have hjple : jp ≤ m := by omega
    have hjp_lt : jp < m := by omega
    have hnot : ¬ (jp ≤ m ∧ f jp ≤ t) := by
      intro h
      have := Nat.find_min' hex h
      omega
    have hjp_gt_t : t < f jp := by omega
    have hstep' := hstep jp hjp_lt
    have hj0_eq : j0 = jp + 1 := by omega
    have hfj0_ge : t ≤ f j0 := by
      have hle : f jp ≤ f j0 + 1 := by
        rw [hj0_eq]
        exact hstep'.2
      omega
    exact ⟨j0, hspec.1, le_antisymm hspec.2 hfj0_ge⟩

lemma discrete_ivt {f : ℕ → ℕ} {m t : ℕ}
    (hstep : ∀ j < m, f (j + 1) ≤ f j + 1 ∧ f j ≤ f (j + 1) + 1)
    (ht : (f 0 ≤ t ∧ t ≤ f m) ∨ (f m ≤ t ∧ t ≤ f 0)) :
    ∃ j ≤ m, f j = t := by
  rcases ht with ⟨h0, hm⟩ | ⟨hm, h0⟩
  · exact discrete_ivt_up hstep h0 hm
  · exact discrete_ivt_down hstep h0 hm

/-- Stinson's cyclic split-window theorem: every `2t`-subset of `Fin (2m)`
admits a window split into exact `t`/`t` halves with additive bit value. -/
theorem stinson_cyclic_split_window {m t : ℕ} (hm : 0 < m)
    (S : Finset (Fin (2 * m))) (hcard : S.card = 2 * t) :
    ∃ j ≤ m,
      (S ∩ cyclicWindow m hm j).card = t ∧
        (S \ cyclicWindow m hm j).card = t ∧
        bitVal S =
          bitVal (S ∩ cyclicWindow m hm j) + bitVal (S \ cyclicWindow m hm j) := by
  classical
  let f : ℕ → ℕ := fun j => (S ∩ cyclicWindow m hm j).card
  have hstep : ∀ j < m, f (j + 1) ≤ f j + 1 ∧ f j ≤ f (j + 1) + 1 := by
    intro j hj
    exact ⟨card_inter_succ_le hm hj S, card_inter_succ_ge hm hj S⟩
  have hpart := windows_zero_m_partition hm
  have hf0fm : f 0 + f m = 2 * t := by
    have hdisjS : Disjoint (S ∩ cyclicWindow m hm 0) (S ∩ cyclicWindow m hm m) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact (Finset.disjoint_left.mp hpart.2)
        (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hS_union : (S ∩ cyclicWindow m hm 0) ∪ (S ∩ cyclicWindow m hm m) = S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hxU : x ∈ cyclicWindow m hm 0 ∪ cyclicWindow m hm m := by
          rw [hpart.1]
          exact Finset.mem_univ x
        rcases Finset.mem_union.mp hxU with h0 | hmw
        · exact Or.inl ⟨hx, h0⟩
        · exact Or.inr ⟨hx, hmw⟩
    have hcard_split : S.card =
        (S ∩ cyclicWindow m hm 0).card + (S ∩ cyclicWindow m hm m).card := by
      rw [← Finset.card_union_of_disjoint hdisjS, hS_union]
    change (S ∩ cyclicWindow m hm 0).card + (S ∩ cyclicWindow m hm m).card = 2 * t
    omega
  have hbetween : (f 0 ≤ t ∧ t ≤ f m) ∨ (f m ≤ t ∧ t ≤ f 0) := by omega
  obtain ⟨j, hjm, hfj⟩ := discrete_ivt hstep hbetween
  have hint : (S ∩ cyclicWindow m hm j).card = t := hfj
  have hsplit : (S ∩ cyclicWindow m hm j) ∪ (S \ cyclicWindow m hm j) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (S ∩ cyclicWindow m hm j) (S \ cyclicWindow m hm j) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hcard_sdiff : (S \ cyclicWindow m hm j).card = t := by
    have hcardj : S.card =
        (S ∩ cyclicWindow m hm j).card + (S \ cyclicWindow m hm j).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hsplit]
    omega
  exact ⟨j, hjm, hint, hcard_sdiff, bitVal_split S (cyclicWindow m hm j)⟩

/-! ## MITM collision identity and prime-order scalar recovery uniqueness -/

theorem mitm_collision_identity {G : Type*} [AddCommGroup G]
    {n : ℕ} (P Q : G) (S W : Finset (Fin n))
    (hQ : Q = (bitVal S) • P) :
    Q - (bitVal (S \ W)) • P = (bitVal (S ∩ W)) • P := by
  rw [hQ, bitVal_split S W, add_nsmul, add_sub_cancel_right]

theorem prime_order_scalar_recovery_unique {G : Type*} [AddCommGroup G]
    {P Q : G} {r s sL sR : ℕ}
    (huniq : ∀ a b : ℕ, a < r → b < r → a • P = b • P → a = b)
    (hQ : Q = s • P) (hcoll : Q - sR • P = sL • P)
    (hs : s < r) (hsum : sL + sR < r) :
    s = sL + sR := by
  have hQsum : Q = (sL + sR) • P := by
    calc
      Q = (Q - sR • P) + sR • P := by abel
      _ = sL • P + sR • P := by rw [hcoll]
      _ = (sL + sR) • P := by rw [add_nsmul]
  have heq : s • P = (sL + sR) • P := by
    rw [← hQ, hQsum]
  exact huniq s (sL + sR) hs hsum heq

/-- Bundled statement `ECDLP.R985.H1`. -/
theorem H1 :
    (∀ (m t : ℕ) (hm : 0 < m) (S : Finset (Fin (2 * m))),
      S.card = 2 * t →
        ∃ j ≤ m,
          (S ∩ cyclicWindow m hm j).card = t ∧
            (S \ cyclicWindow m hm j).card = t ∧
            bitVal S =
              bitVal (S ∩ cyclicWindow m hm j) +
                bitVal (S \ cyclicWindow m hm j)) ∧
      (∀ {G : Type*} [AddCommGroup G] {n : ℕ}
        (P Q : G) (S W : Finset (Fin n)),
          Q = (bitVal S) • P →
            Q - (bitVal (S \ W)) • P = (bitVal (S ∩ W)) • P) ∧
      (∀ {G : Type*} [AddCommGroup G] {P Q : G} {r s sL sR : ℕ},
        (∀ a b : ℕ, a < r → b < r → a • P = b • P → a = b) →
          Q = s • P → Q - sR • P = sL • P →
            s < r → sL + sR < r → s = sL + sR) :=
  ⟨fun m t hm S hS => stinson_cyclic_split_window (m := m) (t := t) hm S hS,
    fun P Q S W hQ => mitm_collision_identity P Q S W hQ,
    fun huniq hQ hcoll hs hsum =>
      prime_order_scalar_recovery_unique huniq hQ hcoll hs hsum⟩

end ECDLP.R985
