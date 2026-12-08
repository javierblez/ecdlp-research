import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

namespace FiberOccupancy

/-- Number of subsets of cardinality j drawn from the two fibers and meeting
at least threshold of them. -/
def pairTail (a b j threshold : ℕ) : ℕ :=
  if j = 0 then
    if threshold = 0 then 1 else 0
  else if threshold ≤ 1 then
    (a + b).choose j
  else if threshold = 2 then
    (a + b).choose j - (a.choose j + b.choose j)
  else
    0

theorem singleFiberCounts_le_total (a b k : ℕ) :
    a.choose (k + 1) + b.choose (k + 1) ≤ (a + b).choose (k + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
      have hsum : a + 1 + b = (a + b) + 1 := by omega
      change (a + 1).choose (k + 1) + b.choose (k + 1) ≤
        (a + 1 + b).choose (k + 1)
      rw [hsum, Nat.choose_succ_succ' a k, Nat.choose_succ_succ' (a + b) k]
      have hmono := Nat.choose_le_choose k (Nat.le_add_right a b)
      omega

private theorem singleFiberCounts_balance_eq {a b : ℕ} (hab : a + 1 ≤ b) (k : ℕ) :
    (a + 1).choose (k + 1) + (b - 1).choose (k + 1) +
      ((b - 1).choose k - a.choose k) =
    a.choose (k + 1) + b.choose (k + 1) := by
  have hb : 0 < b := by omega
  have hdiff : a ≤ b - 1 := by omega
  have hmono := Nat.choose_le_choose k hdiff
  rw [Nat.choose_succ_succ' a k, Nat.choose_succ_right b k hb]
  omega

theorem pairTail_two_balance_delta {a b : ℕ} (hab : a + 1 ≤ b) (k : ℕ) :
    pairTail (a + 1) (b - 1) (k + 1) 2 =
    pairTail a b (k + 1) 2 + ((b - 1).choose k - a.choose k) := by
  have hsum : a + 1 + (b - 1) = a + b := by omega
  have hnew := singleFiberCounts_le_total (a + 1) (b - 1) k
  rw [hsum] at hnew
  have hold := singleFiberCounts_le_total a b k
  have hparts := singleFiberCounts_balance_eq hab k
  simp only [pairTail, Nat.succ_ne_zero, ite_false, show ¬ (2 : ℕ) ≤ 1 by decide,
    ite_true, hsum]
  omega

/-- The change is concentrated at the threshold of two occupied fibers and a
positive number of draws from the pair. -/
theorem pairTail_balance_delta {a b : ℕ} (hab : a + 1 ≤ b) (j threshold : ℕ) :
    pairTail (a + 1) (b - 1) j threshold = pairTail a b j threshold +
      (if j = 0 ∨ threshold ≠ 2 then 0 else (b - 1).choose (j - 1) - a.choose (j - 1)) := by
  cases j with
  | zero => simp [pairTail]
  | succ k =>
      have hsum : a + 1 + (b - 1) = a + b := by omega
      by_cases ht : threshold = 2
      · subst threshold
        simpa using pairTail_two_balance_delta hab k
      · simp [pairTail, ht, hsum]

theorem pairTail_balance_le {a b : ℕ} (hab : a + 1 ≤ b) (j threshold : ℕ) :
    pairTail a b j threshold ≤ pairTail (a + 1) (b - 1) j threshold := by
  rw [pairTail_balance_delta hab]
  omega

end FiberOccupancy


namespace FiberOccupancy

/-- The `j`-subsets of a population consisting of two labeled fibers. -/
def pairSamples (a b j : ℕ) : Finset (Finset (Fin a ⊕ Fin b)) :=
  Finset.univ.powersetCard j

/-- The number of the two fibers represented in the sample. -/
def pairHits {a b : ℕ} (sample : Finset (Fin a ⊕ Fin b)) : ℕ :=
  (if sample.toLeft.card = 0 then 0 else 1) + (if sample.toRight.card = 0 then 0 else 1)

/-- Actual `j`-subsets hitting at least `threshold` of the two fibers. -/
def pairAbove (a b j threshold : ℕ) : Finset (Finset (Fin a ⊕ Fin b)) :=
  (pairSamples a b j).filter fun sample => threshold ≤ pairHits sample

theorem mem_pairSamples {a b j : ℕ} {sample : Finset (Fin a ⊕ Fin b)} :
    sample ∈ pairSamples a b j ↔ sample.card = j := by
  exact Finset.mem_powersetCard_univ

theorem card_pairSamples (a b j : ℕ) : (pairSamples a b j).card = (a + b).choose j := by
  simp [pairSamples, Finset.card_powersetCard, Fintype.card_sum]

private def leftOnly (a b j : ℕ) : Finset (Finset (Fin a ⊕ Fin b)) :=
  (pairSamples a b j).filter fun sample => sample.toRight.card = 0

private def rightOnly (a b j : ℕ) : Finset (Finset (Fin a ⊕ Fin b)) :=
  (pairSamples a b j).filter fun sample => sample.toLeft.card = 0

private theorem leftOnly_card (a b j : ℕ) : (leftOnly a b j).card = a.choose j := by
  have heq : (leftOnly a b j).card = ((Finset.univ : Finset (Fin a)).powersetCard j).card := by
    apply Finset.card_nbij Finset.toLeft
    · intro s hs
      obtain ⟨hm, hz⟩ := Finset.mem_filter.mp hs
      apply Finset.mem_powersetCard_univ.mpr
      simpa only [hz, add_zero, mem_pairSamples.mp hm] using
        (Finset.card_toLeft_add_card_toRight (u := s))
    · intro s hs t ht heq
      have hzs := Finset.card_eq_zero.mp (Finset.mem_filter.mp hs).2
      have hzt := Finset.card_eq_zero.mp (Finset.mem_filter.mp ht).2
      calc
        s = s.toLeft.disjSum s.toRight := (Finset.toLeft_disjSum_toRight).symm
        _ = t.toLeft.disjSum t.toRight := by rw [heq, hzs, hzt]
        _ = t := Finset.toLeft_disjSum_toRight
    · intro s hs
      have hcard := Finset.mem_powersetCard_univ.mp hs
      refine ⟨s.disjSum (∅ : Finset (Fin b)), ?_, Finset.toLeft_disjSum⟩
      apply Finset.mem_filter.mpr
      refine ⟨mem_pairSamples.mpr ?_, ?_⟩
      · rw [Finset.card_disjSum, Finset.card_empty, add_zero, hcard]
      · rw [Finset.toRight_disjSum, Finset.card_empty]
  simpa [Finset.card_powersetCard] using heq

private theorem rightOnly_card (a b j : ℕ) : (rightOnly a b j).card = b.choose j := by
  have heq : (rightOnly a b j).card = ((Finset.univ : Finset (Fin b)).powersetCard j).card := by
    apply Finset.card_nbij Finset.toRight
    · intro s hs
      obtain ⟨hm, hz⟩ := Finset.mem_filter.mp hs
      apply Finset.mem_powersetCard_univ.mpr
      simpa only [hz, zero_add, mem_pairSamples.mp hm] using
        (Finset.card_toLeft_add_card_toRight (u := s))
    · intro s hs t ht heq
      have hzs := Finset.card_eq_zero.mp (Finset.mem_filter.mp hs).2
      have hzt := Finset.card_eq_zero.mp (Finset.mem_filter.mp ht).2
      calc
        s = s.toLeft.disjSum s.toRight := (Finset.toLeft_disjSum_toRight).symm
        _ = t.toLeft.disjSum t.toRight := by rw [heq, hzs, hzt]
        _ = t := Finset.toLeft_disjSum_toRight
    · intro s hs
      have hcard := Finset.mem_powersetCard_univ.mp hs
      refine ⟨(∅ : Finset (Fin a)).disjSum s, ?_, Finset.toRight_disjSum⟩
      apply Finset.mem_filter.mpr
      refine ⟨mem_pairSamples.mpr ?_, ?_⟩
      · rw [Finset.card_disjSum, Finset.card_empty, zero_add, hcard]
      · rw [Finset.toLeft_disjSum, Finset.card_empty]
  simpa [Finset.card_powersetCard] using heq

private theorem pairHits_le_two {a b : ℕ} (s : Finset (Fin a ⊕ Fin b)) : pairHits s ≤ 2 := by
  by_cases hl : s.toLeft.card = 0 <;> by_cases hr : s.toRight.card = 0 <;> simp [pairHits, hl, hr]

private theorem one_le_pairHits {a b j : ℕ} {s : Finset (Fin a ⊕ Fin b)}
    (hj : j ≠ 0) (hs : s ∈ pairSamples a b j) : 1 ≤ pairHits s := by
  by_cases hl : s.toLeft.card = 0 <;> by_cases hr : s.toRight.card = 0
  · have hc := Finset.card_toLeft_add_card_toRight (u := s)
    rw [hl, hr, mem_pairSamples.mp hs] at hc
    exact (hj hc.symm).elim
  · simp [pairHits, hl, hr]
  · simp [pairHits, hl, hr]
  · simp [pairHits, hl, hr]

private theorem card_pairAbove_two (a b j : ℕ) (hj : j ≠ 0) :
    (pairAbove a b j 2).card = (a+b).choose j - (a.choose j + b.choose j) := by
  have hbad : (pairSamples a b j).filter (fun s => ¬ 2 ≤ pairHits s) = leftOnly a b j ∪ rightOnly a b j := by
    ext s
    by_cases hl : s.toLeft = ∅ <;> by_cases hr : s.toRight = ∅ <;>
      simp [leftOnly, rightOnly, pairHits, hl, hr]
  have hd : Disjoint (leftOnly a b j) (rightOnly a b j) := by
    apply Finset.disjoint_left.mpr
    intro s hls hrs
    obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hls
    have hl := (Finset.mem_filter.mp hrs).2
    have hc := Finset.card_toLeft_add_card_toRight (u := s)
    rw [hl, hr, mem_pairSamples.mp hm] at hc
    exact hj hc.symm
  have hc := Finset.card_filter_add_card_filter_not (s := pairSamples a b j)
    (fun s => 2 ≤ pairHits s)
  rw [hbad, Finset.card_union_of_disjoint hd, leftOnly_card, rightOnly_card, card_pairSamples] at hc
  change (pairAbove a b j 2).card + (a.choose j + b.choose j) = (a+b).choose j at hc
  omega

/-- Compute the upper-tail count directly from the actual samples of the two fibers. -/
theorem pairAbove_card_formula (a b j threshold : ℕ) :
    (pairAbove a b j threshold).card =
      if j = 0 then (if threshold = 0 then 1 else 0)
      else if threshold ≤ 1 then (a+b).choose j
      else if threshold = 2 then (a+b).choose j - (a.choose j + b.choose j) else 0 := by
  by_cases hj : j = 0
  · subst j
    have hL : (∅ : Finset (Fin a ⊕ Fin b)).toLeft = ∅ := by ext x; simp
    have hR : (∅ : Finset (Fin a ⊕ Fin b)).toRight = ∅ := by ext x; simp
    have hzero : pairHits (∅ : Finset (Fin a ⊕ Fin b)) = 0 := by simp [pairHits, hL, hR]
    by_cases hk : threshold = 0 <;>
      simp [pairAbove, pairSamples, Finset.powersetCard_zero, Finset.filter_singleton, hzero, hk]
  · rw [ite_eq_right hj]
    by_cases hk : threshold ≤ 1
    · rw [ite_eq_left hk, ← card_pairSamples]
      congr 1
      ext s
      constructor
      · exact fun hs => (Finset.mem_filter.mp hs).1
      · intro hs
        exact Finset.mem_filter.mpr ⟨hs, hk.trans (one_le_pairHits hj hs)⟩
    · rw [ite_eq_right hk]
      by_cases he : threshold = 2
      · subst threshold
        rw [ite_eq_left rfl]
        exact card_pairAbove_two a b j hj
      · rw [ite_eq_right he]
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro s hs
        have hle := (Finset.mem_filter.mp hs).2
        have htop := pairHits_le_two s
        omega

end FiberOccupancy


namespace FiberOccupancy

open scoped BigOperators

/-- Eligible outside samples before filling the sample from the two distinguished fibers. -/
def outsideSubsets (O : Type*) [Fintype O] (m : ℕ) : Finset (Finset O) :=
  Finset.univ.filter fun W => W.card ≤ m

/-- Actual `m`-subsets whose pair and outside scores total at least `k`. -/
def fullAbove (a b : ℕ) (O : Type*) [Fintype O] (outsideHits : Finset O → ℕ) (m k : ℕ) :
    Finset (Finset ((Fin a ⊕ Fin b) ⊕ O)) :=
  (Finset.univ.powersetCard m).filter fun s => k ≤ pairHits s.toLeft + outsideHits s.toRight

theorem mem_pairAbove {a b j k : ℕ} {s : Finset (Fin a ⊕ Fin b)} :
    s ∈ pairAbove a b j k ↔ s.card = j ∧ k ≤ pairHits s := by
  simp only [pairAbove, Finset.mem_filter, mem_pairSamples]

theorem mem_fullAbove {a b m k : ℕ} {O : Type*} [Fintype O]
    {outsideHits : Finset O → ℕ} {s : Finset ((Fin a ⊕ Fin b) ⊕ O)} :
    s ∈ fullAbove a b O outsideHits m k ↔ s.card = m ∧ k ≤ pairHits s.toLeft + outsideHits s.toRight := by
  simp only [fullAbove, Finset.mem_filter, Finset.mem_powersetCard_univ]

theorem mem_outsideSubsets {O : Type*} [Fintype O] {m : ℕ} {W : Finset O} :
    W ∈ outsideSubsets O m ↔ W.card ≤ m := by
  simp [outsideSubsets]

/-- Partition full samples by their exact outside subset, without any division. -/
theorem card_fullAbove_eq_sum (a b : ℕ) (O : Type*) [Fintype O]
    (outsideHits : Finset O → ℕ) (m k : ℕ) :
    (fullAbove a b O outsideHits m k).card =
      ∑ W ∈ outsideSubsets O m, (pairAbove a b (m - W.card) (k - outsideHits W)).card := by
  let choices := (outsideSubsets O m).sigma fun W => pairAbove a b (m - W.card) (k - outsideHits W)
  have hcard : choices.card = (fullAbove a b O outsideHits m k).card := by
    apply Finset.card_nbij (fun w : Σ _ : Finset O, Finset (Fin a ⊕ Fin b) => w.2.disjSum w.1)
    · rintro ⟨W, P⟩ hw
      have h := Finset.mem_sigma.mp hw
      have hm := mem_outsideSubsets.mp h.1
      obtain ⟨hc, ht⟩ := mem_pairAbove.mp h.2
      change W.card ≤ m at hm
      change P.card = m - W.card at hc
      change k - outsideHits W ≤ pairHits P at ht
      apply mem_fullAbove.mpr
      change (P.disjSum W).card = m ∧ k ≤ pairHits (P.disjSum W).toLeft + outsideHits (P.disjSum W).toRight
      rw [Finset.card_disjSum, Finset.toLeft_disjSum, Finset.toRight_disjSum]
      omega
    · rintro ⟨W, P⟩ _ ⟨W', P'⟩ _ heq
      change P.disjSum W = P'.disjSum W' at heq
      obtain ⟨rfl, rfl⟩ := Finset.disjSum_inj.mp heq
      rfl
    · intro s hs
      obtain ⟨hc, ht⟩ := mem_fullAbove.mp hs
      have hsum := Finset.card_toLeft_add_card_toRight (u := s)
      refine ⟨⟨s.toRight, s.toLeft⟩, Finset.mem_sigma.mpr ?_, Finset.toLeft_disjSum_toRight⟩
      change s.toRight ∈ outsideSubsets O m ∧
        s.toLeft ∈ pairAbove a b (m - s.toRight.card) (k - outsideHits s.toRight)
      exact ⟨mem_outsideSubsets.mpr (by omega), mem_pairAbove.mpr ⟨by omega, by omega⟩⟩
  rw [← hcard]
  exact Finset.card_sigma _ _

theorem pairAbove_card_eq_pairTail (a b j k : ℕ) :
    (pairAbove a b j k).card = pairTail a b j k := pairAbove_card_formula a b j k

/-- Balancing the two distinguished fibers increases every full-sample tail count. -/
theorem fullAbove_balance_le {a b : ℕ} (hab : a + 1 ≤ b) (O : Type*) [Fintype O]
    (outsideHits : Finset O → ℕ) (m k : ℕ) :
    (fullAbove a b O outsideHits m k).card ≤ (fullAbove (a+1) (b-1) O outsideHits m k).card := by
  rw [card_fullAbove_eq_sum, card_fullAbove_eq_sum]
  apply Finset.sum_le_sum
  intro W _
  rw [pairAbove_card_eq_pairTail, pairAbove_card_eq_pairTail]
  exact pairTail_balance_le hab _ _

end FiberOccupancy


namespace FiberOccupancy

/-- A disjoint union of the labeled fibers in the given profile. -/
abbrev Population : List ℕ → Type
  | [] => Empty
  | a :: R => Fin a ⊕ Population R

instance populationFintype (xs : List ℕ) : Fintype (Population xs) := by
  induction xs with
  | nil => exact (inferInstance : Fintype Empty)
  | cons a R ih =>
      let _ : Fintype (Population R) := ih
      exact (inferInstance : Fintype (Fin a ⊕ Population R))

theorem population_card (xs : List ℕ) : Fintype.card (Population xs) = xs.sum := by
  induction xs with
  | nil => exact Fintype.card_empty
  | cons a R ih =>
      change Fintype.card (Fin a ⊕ Population R) = a + R.sum
      rw [Fintype.card_sum, Fintype.card_fin, ih]

/-- Count the labels that have at least one selected element. -/
def labelsHit : (xs : List ℕ) → Finset (Population xs) → ℕ
  | [], _ => 0
  | _ :: R, s => (if s.toLeft.card = 0 then 0 else 1) + labelsHit R s.toRight

/-- A finite collection of samples of size m satisfying the indicated tail event. -/
def tailSamples {O : Type*} [Fintype O] (hits : Finset O → ℕ) (m k : ℕ) : Finset (Finset O) :=
  (Finset.univ.powersetCard m).filter fun s => k ≤ hits s

def tailCount (xs : List ℕ) (m k : ℕ) : ℕ := (tailSamples (labelsHit xs) m k).card

theorem population_sample_count (xs : List ℕ) (m : ℕ) :
    ((Finset.univ : Finset (Population xs)).powersetCard m).card = xs.sum.choose m := by
  rw [Finset.card_powersetCard, Finset.card_univ, population_card]

theorem tailSamples_congr {O P : Type*} [Fintype O] [Fintype P]
    (e : O ≃ P) (f : Finset O → ℕ) (g : Finset P → ℕ)
    (he : ∀ s, g (s.map e.toEmbedding) = f s) (m k : ℕ) :
    (tailSamples f m k).card = (tailSamples g m k).card := by
  have hiff (s : Finset O) : s ∈ tailSamples f m k ↔ e.finsetCongr s ∈ tailSamples g m k := by
    simp only [tailSamples, Finset.mem_filter, Finset.mem_powersetCard_univ,
      Equiv.finsetCongr_apply, Finset.card_map, he]
  apply Finset.card_nbij e.finsetCongr
  · intro s hs
    exact (hiff s).mp hs
  · exact e.finsetCongr.injective.injOn
  · intro w hw
    refine ⟨e.finsetCongr.symm w, (hiff _).mpr ?_, e.finsetCongr.apply_symm_apply w⟩
    rwa [e.finsetCongr.apply_symm_apply]

private theorem toLeft_map_sumCongr {A B C : Type*} (e : B ≃ C) (s : Finset (A ⊕ B)) :
    (s.map (Equiv.sumCongr (Equiv.refl A) e).toEmbedding).toLeft = s.toLeft := by
  ext x
  simp only [Finset.mem_toLeft, Finset.mem_map_equiv, Equiv.sumCongr_symm]
  rfl

private theorem toRight_map_sumCongr {A B C : Type*} (e : B ≃ C) (s : Finset (A ⊕ B)) :
    (s.map (Equiv.sumCongr (Equiv.refl A) e).toEmbedding).toRight = s.toRight.map e.toEmbedding := by
  ext x
  simp only [Finset.mem_toRight, Finset.mem_map_equiv, Equiv.sumCongr_symm]
  rfl

private def swapHeads (A B C : Type*) : A ⊕ (B ⊕ C) ≃ B ⊕ (A ⊕ C) where
  toFun
    | .inl a => .inr (.inl a)
    | .inr (.inl b) => .inl b
    | .inr (.inr c) => .inr (.inr c)
  invFun
    | .inl b => .inr (.inl b)
    | .inr (.inl a) => .inl a
    | .inr (.inr c) => .inr (.inr c)
  left_inv := fun x => by rcases x with a | b | c <;> rfl
  right_inv := fun x => by rcases x with a | b | c <;> rfl

private theorem labelsHit_swap (a b : ℕ) (R : List ℕ) (s : Finset (Population (a :: b :: R))) :
    labelsHit (b :: a :: R) (s.map (swapHeads (Fin a) (Fin b) (Population R)).toEmbedding) =
      labelsHit (a :: b :: R) s := by
  let t := s.map (swapHeads (Fin a) (Fin b) (Population R)).toEmbedding
  have hL : t.toLeft = s.toRight.toLeft := by
    ext x; simp only [t, Finset.mem_toLeft, Finset.mem_toRight, Finset.mem_map_equiv]; rfl
  have hR : t.toRight.toLeft = s.toLeft := by
    ext x; simp only [t, Finset.mem_toLeft, Finset.mem_toRight, Finset.mem_map_equiv]; rfl
  have hT : t.toRight.toRight = s.toRight.toRight := by
    ext x; simp only [t, Finset.mem_toRight, Finset.mem_map_equiv]; rfl
  change labelsHit (b :: a :: R) t = _
  simp only [labelsHit, hL, hR, hT]
  omega

theorem perm_preserves_labels {xs ys : List ℕ} (h : xs.Perm ys) :
    ∃ e : Population xs ≃ Population ys,
      ∀ s : Finset (Population xs), labelsHit ys (s.map e.toEmbedding) = labelsHit xs s := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | cons a _ ih =>
      obtain ⟨e, he⟩ := ih
      refine ⟨Equiv.sumCongr (Equiv.refl (Fin a)) e, ?_⟩
      intro s
      rw [labelsHit, labelsHit, toLeft_map_sumCongr, toRight_map_sumCongr, he]
  | swap a b R => exact ⟨swapHeads (Fin b) (Fin a) (Population R), labelsHit_swap b a R⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨e, he⟩ := ih₁
      obtain ⟨f, hf⟩ := ih₂
      refine ⟨e.trans f, ?_⟩
      intro s
      rw [Equiv.trans_toEmbedding, ← Finset.map_map, hf, he]

theorem tailCount_perm {xs ys : List ℕ} (h : xs.Perm ys) (m k : ℕ) :
    tailCount xs m k = tailCount ys m k := by
  obtain ⟨e, he⟩ := perm_preserves_labels h
  exact tailSamples_congr e _ _ he m k

end FiberOccupancy


namespace FiberProfile

def PositiveProfile (xs : List ℕ) : Prop := ∀ a ∈ xs, 0 < a

def BalancedProfile (xs : List ℕ) : Prop := ∀ a ∈ xs, ∀ b ∈ xs, b ≤ a + 1

def concentratedProfile (xs : List ℕ) : List ℕ :=
  (xs.sum - (xs.length - 1)) :: List.replicate (xs.length - 1) 1

def balancedCanonical (xs : List ℕ) : List ℕ :=
  List.replicate (xs.length - xs.sum % xs.length) (xs.sum / xs.length) ++
    List.replicate (xs.sum % xs.length) (xs.sum / xs.length + 1)

private def squareMass (xs : List ℕ) : ℕ := (xs.map (· ^ 2)).sum

private theorem squareMass_perm {xs ys : List ℕ} (h : xs.Perm ys) :
    squareMass xs = squareMass ys := (h.map _).sum_nat

private theorem squareMass_le (xs : List ℕ) : squareMass xs ≤ xs.sum ^ 2 := by
  induction xs with
  | nil => simp [squareMass]
  | cons a xs ih =>
    change a ^ 2 + squareMass xs ≤ (a + xs.sum) ^ 2
    nlinarith only [ih, Nat.zero_le (a * xs.sum)]

private theorem squareMass_balance {a b : ℕ} {R : List ℕ} (hab : a + 2 ≤ b) :
    squareMass ((a + 1) :: (b - 1) :: R) < squareMass (a :: b :: R) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  simp only [squareMass, List.map_cons, List.sum_cons, Nat.succ_sub_one]
  nlinarith only [hab]

private theorem squareMass_concentrate {a b : ℕ} {R : List ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    squareMass (a :: b :: R) < squareMass ((a - 1) :: (b + 1) :: R) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  simp only [squareMass, List.map_cons, List.sum_cons, Nat.succ_sub_one]
  nlinarith only [hab]

private theorem positive_pair {a b : ℕ} {R : List ℕ} (ha : 0 < a) (hb : 0 < b)
    (hR : PositiveProfile R) : PositiveProfile (a :: b :: R) := by
  intro z hz
  simp only [List.mem_cons] at hz
  rcases hz with rfl | rfl | hz
  · exact ha
  · exact hb
  · exact hR _ hz

/-- Repeated balancing gives a balanced profile with the original total and length
and no smaller score. The sum of squares is a strictly decreasing measure. -/
theorem exists_balanced_ge (score : List ℕ → ℕ)
    (hperm : ∀ {xs ys}, xs.Perm ys → score xs = score ys)
    (hstep : ∀ {a b : ℕ} {R : List ℕ}, a + 2 ≤ b → PositiveProfile (a :: b :: R) →
      score (a :: b :: R) ≤ score ((a + 1) :: (b - 1) :: R))
    (xs : List ℕ) (hpos : PositiveProfile xs) :
    ∃ ys : List ℕ, ys.length = xs.length ∧ ys.sum = xs.sum ∧ PositiveProfile ys ∧
      BalancedProfile ys ∧ score xs ≤ score ys := by
  suffices H : ∀ n : ℕ, ∀ xs : List ℕ, squareMass xs = n → PositiveProfile xs →
      ∃ ys : List ℕ, ys.length = xs.length ∧ ys.sum = xs.sum ∧ PositiveProfile ys ∧
        BalancedProfile ys ∧ score xs ≤ score ys from H _ _ rfl hpos
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hn hp
    by_cases hbal : BalancedProfile xs
    · exact ⟨xs, rfl, rfl, hp, hbal, le_rfl⟩
    unfold BalancedProfile at hbal
    push Not at hbal
    obtain ⟨a, ha, b, hb, hab⟩ := hbal
    let tail := xs.erase a
    have hbt : b ∈ tail := (List.mem_erase_of_ne (show b ≠ a by omega)).mpr hb
    let R := tail.erase b
    have hP : xs.Perm (a :: b :: R) :=
      (List.perm_cons_erase ha).trans ((List.perm_cons_erase hbt).cons a)
    have hpos' : PositiveProfile (a :: b :: R) := fun z hz => hp z (hP.mem_iff.mpr hz)
    let zs := (a + 1) :: (b - 1) :: R
    have hzpos : PositiveProfile zs := positive_pair (by omega) (by omega)
      (fun z hz => hpos' z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
    have hzn : squareMass zs < n :=
      (squareMass_balance (show a + 2 ≤ b by omega)).trans_eq ((squareMass_perm hP).symm.trans hn)
    obtain ⟨ys, hlen, hsum, hypos, hybal, hyscore⟩ := ih _ hzn zs rfl hzpos
    have hzlen : zs.length = xs.length := by simpa [zs] using hP.length_eq.symm
    have hzsum : zs.sum = xs.sum := by
      have h := hP.sum_nat
      simp only [zs, List.sum_cons] at h ⊢
      omega
    have hzscore : score xs ≤ score zs := by
      rw [hperm hP]
      exact hstep (by omega) hpos'
    exact ⟨ys, hlen.trans hzlen, hsum.trans hzsum, hypos, hybal, hzscore.trans hyscore⟩

/-- The profile with all but one fiber equal to one has no larger score than the
original nonempty positive profile. The deficit in the sum of squares decreases. -/
theorem concentrated_le (score : List ℕ → ℕ)
    (hperm : ∀ {xs ys}, xs.Perm ys → score xs = score ys)
    (hstep : ∀ {a b : ℕ} {R : List ℕ}, 2 ≤ a → a ≤ b → PositiveProfile (a :: b :: R) →
      score ((a - 1) :: (b + 1) :: R) ≤ score (a :: b :: R))
    (xs : List ℕ) (hne : xs ≠ []) (hpos : PositiveProfile xs) :
    score (concentratedProfile xs) ≤ score xs := by
  let cost := fun xs : List ℕ => xs.sum ^ 2 - squareMass xs
  suffices H : ∀ n : ℕ, ∀ xs : List ℕ, cost xs = n → xs ≠ [] → PositiveProfile xs →
      score (concentratedProfile xs) ≤ score xs from H _ _ rfl hne hpos
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hn hne hp
    let b := xs.max hne
    have hbm : b ∈ xs := List.max_mem hne
    let tail := xs.erase b
    have hP : xs.Perm (b :: tail) := List.perm_cons_erase hbm
    have ht : ∀ a ∈ tail, a ∈ xs := fun a ha => hP.mem_iff.mpr (List.mem_cons_of_mem _ ha)
    by_cases hex : ∃ a ∈ tail, 2 ≤ a
    · obtain ⟨a, ha, ha2⟩ := hex
      have hab : a ≤ b := List.le_max_of_mem (ht a ha)
      let R := tail.erase a
      have hP' : xs.Perm (a :: b :: R) :=
        hP.trans (((List.perm_cons_erase ha).cons b).trans (List.Perm.swap a b R))
      have hp' : PositiveProfile (a :: b :: R) := fun z hz => hp z (hP'.mem_iff.mpr hz)
      let zs := (a - 1) :: (b + 1) :: R
      have hzlen : zs.length = xs.length := by simpa [zs] using hP'.length_eq.symm
      have hzsum : zs.sum = xs.sum := by
        have h := hP'.sum_nat
        simp only [zs, List.sum_cons] at h ⊢
        omega
      have hzpos : PositiveProfile zs := positive_pair (by omega) (by omega)
        (fun z hz => hp' z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
      have hmass : squareMass xs < squareMass zs :=
        (squareMass_perm hP').trans_lt (squareMass_concentrate ha2 hab)
      have hcap : squareMass zs ≤ xs.sum ^ 2 := by rw [← hzsum]; exact squareMass_le zs
      have hzn : cost zs < n := by
        dsimp only [cost] at hn ⊢
        rw [hzsum]
        omega
      have hzscore : score zs ≤ score xs := by
        rw [hperm hP']
        exact hstep ha2 hab hp'
      have hrec := ih _ hzn zs rfl (by simp [zs]) hzpos
      rw [show concentratedProfile zs = concentratedProfile xs by
        simp only [concentratedProfile, hzlen, hzsum]] at hrec
      exact hrec.trans hzscore
    · have htail : tail = List.replicate tail.length 1 :=
        List.eq_replicate_iff.mpr ⟨rfl, fun a ha => by
          have hlow := hp a (ht a ha)
          have hhigh : ¬ 2 ≤ a := fun h => hex ⟨a, ha, h⟩
          omega⟩
      have hlen : xs.length = tail.length + 1 := by simpa using hP.length_eq
      have hsum : xs.sum = b + tail.length := by
        have h := hP.sum_nat
        simp only [List.sum_cons] at h
        simpa [show tail.sum = tail.length by nth_rewrite 1 [htail]; simp] using h
      have hfinal : concentratedProfile xs = b :: tail := by
        rw [concentratedProfile, hlen, hsum]
        simp only [Nat.add_sub_cancel]
        rw [htail]
        simp
      rw [hfinal, ← hperm hP]

private theorem count_two_values {xs : List ℕ} {a : ℕ}
    (h : ∀ x ∈ xs, x = a ∨ x = a + 1) :
    xs.count a + xs.count (a + 1) = xs.length ∧
      xs.sum = xs.length * a + xs.count (a + 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hcnt, hsum⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases h x (List.mem_cons_self ..) with hxa | hxa
    · subst x
      simp only [List.count_cons_self, List.count_cons_of_ne (show a ≠ a + 1 by omega),
        List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
      constructor <;> omega
    · subst x
      simp only [List.count_cons_self, List.count_cons_of_ne (show a + 1 ≠ a by omega),
        List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
      constructor <;> omega

/-- Every balanced nonempty profile has the quotient/remainder multiplicities. -/
theorem balanced_perm_canonical {xs : List ℕ} (hne : xs ≠ []) (hbal : BalancedProfile xs) :
    xs.Perm (balancedCanonical xs) := by
  let a := xs.min hne
  have ha : a ∈ xs := List.min_mem hne
  have htwo : ∀ x ∈ xs, x = a ∨ x = a + 1 := by
    intro x hx
    have hlow : a ≤ x := List.min_le_of_mem hx
    have hhigh := hbal a ha x hx
    omega
  obtain ⟨hcnt, hsum⟩ := count_two_values htwo
  have hcntlt : xs.count (a + 1) < xs.length := by
    have hle : xs.count (a + 1) ≤ xs.length := List.count_le_length
    by_contra hn
    have heq : xs.count (a + 1) = xs.length := by omega
    have hbad : a + 1 = a := List.count_eq_length.mp heq a ha
    omega
  have hlen : 0 < xs.length := List.length_pos_iff.mpr hne
  have hdiv : xs.sum / xs.length = a := by
    rw [hsum, Nat.mul_add_div hlen, Nat.div_eq_of_lt hcntlt, Nat.add_zero]
  have hmod : xs.sum % xs.length = xs.count (a + 1) := by
    rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hcntlt]
  rw [balancedCanonical, hdiv, hmod]
  apply (List.perm_replicate_append_replicate (show a ≠ a + 1 by omega)).mpr
  exact ⟨by omega, rfl, fun x hx => by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using htwo x hx⟩

/-- Balancing maximizes the score at the canonical quotient/remainder profile. -/
theorem balanced_canonical_ge (score : List ℕ → ℕ)
    (hperm : ∀ {xs ys}, xs.Perm ys → score xs = score ys)
    (hstep : ∀ {a b : ℕ} {R : List ℕ}, a + 2 ≤ b → PositiveProfile (a :: b :: R) →
      score (a :: b :: R) ≤ score ((a + 1) :: (b - 1) :: R))
    (xs : List ℕ) (hne : xs ≠ []) (hpos : PositiveProfile xs) :
    score xs ≤ score (balancedCanonical xs) := by
  obtain ⟨ys, hlen, hsum, _, hybal, hscore⟩ := exists_balanced_ge score hperm hstep xs hpos
  have hyne : ys ≠ [] := List.length_pos_iff.mp (by rw [hlen]; exact List.length_pos_iff.mpr hne)
  rw [hperm (balanced_perm_canonical hyne hybal), show balancedCanonical ys = balancedCanonical xs by
    simp only [balancedCanonical, hlen, hsum]] at hscore
  exact hscore

end FiberProfile

namespace FiberProfile

private theorem balanced_canonical_valid {xs : List ℕ} (hne : xs ≠ []) (hp : PositiveProfile xs) :
    (balancedCanonical xs).length = xs.length ∧ (balancedCanonical xs).sum = xs.sum ∧
      PositiveProfile (balancedCanonical xs) := by
  obtain ⟨ys, hlen, hsum, hy, hb, _⟩ :=
    exists_balanced_ge (fun _ => 0) (fun _ => rfl) (fun _ _ => le_rfl) xs hp
  have hyne : ys ≠ [] := List.length_pos_iff.mp (by rw [hlen]; exact List.length_pos_iff.mpr hne)
  have hPerm := balanced_perm_canonical hyne hb
  have hEq : balancedCanonical ys = balancedCanonical xs := by
    simp only [balancedCanonical, hlen, hsum]
  rw [← hEq]
  exact ⟨hPerm.length_eq.symm.trans hlen, hPerm.sum_nat.symm.trans hsum,
    fun a ha => hy a (hPerm.mem_iff.mpr ha)⟩

private theorem concentrated_profile_valid {xs : List ℕ} (hne : xs ≠ []) (hp : PositiveProfile xs) :
    (concentratedProfile xs).length = xs.length ∧ (concentratedProfile xs).sum = xs.sum ∧
      PositiveProfile (concentratedProfile xs) := by
  have hlen : 0 < xs.length := List.length_pos_iff.mpr hne
  have hsize : xs.length ≤ xs.sum := calc
    _ = 1 * xs.length := (Nat.one_mul _).symm
    _ ≤ xs.min hne * xs.length := Nat.mul_le_mul_right _ (hp _ (List.min_mem hne))
    _ ≤ xs.sum := List.min_mul_length_le_sum_nat hne
  refine ⟨?_, ?_, ?_⟩
  · simp only [concentratedProfile, List.length_cons, List.length_replicate]
    omega
  · simp only [concentratedProfile, List.sum_cons, List.sum_replicate_nat, Nat.mul_one]
    omega
  · intro a ha
    simp only [concentratedProfile, List.mem_cons] at ha
    rcases ha with rfl | ha
    · omega
    · rw [List.eq_of_mem_replicate ha]
      decide

end FiberProfile

namespace FiberOccupancy

private theorem labelsHit_assoc (a b : ℕ) (R : List ℕ)
    (s : Finset ((Fin a ⊕ Fin b) ⊕ Population R)) :
    labelsHit (a :: b :: R) (s.map (Equiv.sumAssoc (Fin a) (Fin b) (Population R)).toEmbedding) =
      pairHits s.toLeft + labelsHit R s.toRight := by
  let t := s.map (Equiv.sumAssoc (Fin a) (Fin b) (Population R)).toEmbedding
  have hL : t.toLeft = s.toLeft.toLeft := by
    ext x; simp only [t, Finset.mem_toLeft, Finset.mem_map_equiv]; rfl
  have hR : t.toRight.toLeft = s.toLeft.toRight := by
    ext x; simp only [t, Finset.mem_toLeft, Finset.mem_toRight, Finset.mem_map_equiv]; rfl
  have hT : t.toRight.toRight = s.toRight := by
    ext x; simp only [t, Finset.mem_toRight, Finset.mem_map_equiv]; rfl
  change labelsHit (a :: b :: R) t = _
  simp only [labelsHit, hL, hR, hT, pairHits, add_assoc]

theorem tailCount_two_heads (a b : ℕ) (R : List ℕ) (m k : ℕ) :
    tailCount (a :: b :: R) m k = (fullAbove a b (Population R) (labelsHit R) m k).card := by
  let e := Equiv.sumAssoc (Fin a) (Fin b) (Population R)
  exact (tailSamples_congr e (fun s => pairHits s.toLeft + labelsHit R s.toRight)
    (labelsHit (a :: b :: R)) (labelsHit_assoc a b R) m k).symm

theorem tailCount_balance {a b : ℕ} (hab : a + 1 ≤ b) (R : List ℕ) (m k : ℕ) :
    tailCount (a :: b :: R) m k ≤ tailCount ((a + 1) :: (b - 1) :: R) m k := by
  rw [tailCount_two_heads, tailCount_two_heads]
  exact fullAbove_balance_le hab (Population R) (labelsHit R) m k

theorem tailCount_concentrate {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (R : List ℕ) (m k : ℕ) :
    tailCount ((a - 1) :: (b + 1) :: R) m k ≤ tailCount (a :: b :: R) m k := by
  have hrev : a - 1 + 1 ≤ b + 1 := by omega
  have ha' : a - 1 + 1 = a := by omega
  simpa only [ha', Nat.add_sub_cancel] using tailCount_balance hrev R m k

theorem tailCount_extrema (xs : List ℕ) (hne : xs ≠ []) (hp : FiberProfile.PositiveProfile xs)
    (m k : ℕ) :
    tailCount (FiberProfile.concentratedProfile xs) m k ≤ tailCount xs m k ∧
      tailCount xs m k ≤ tailCount (FiberProfile.balancedCanonical xs) m k := by
  let score : List ℕ → ℕ := fun R => tailCount R m k
  exact ⟨FiberProfile.concentrated_le score (fun h => tailCount_perm h m k)
      (fun ha hab _ => tailCount_concentrate ha hab _ m k) xs hne hp,
    FiberProfile.balanced_canonical_ge score (fun h => tailCount_perm h m k)
      (fun hab _ => tailCount_balance (by omega) _ m k) xs hne hp⟩

theorem occupancy_extrema_valid {xs : List ℕ} (hne : xs ≠ []) (hp : FiberProfile.PositiveProfile xs) :
    ((FiberProfile.balancedCanonical xs).length = xs.length ∧
      (FiberProfile.balancedCanonical xs).sum = xs.sum ∧
      FiberProfile.PositiveProfile (FiberProfile.balancedCanonical xs)) ∧
    ((FiberProfile.concentratedProfile xs).length = xs.length ∧
      (FiberProfile.concentratedProfile xs).sum = xs.sum ∧
      FiberProfile.PositiveProfile (FiberProfile.concentratedProfile xs)) :=
  ⟨FiberProfile.balanced_canonical_valid hne hp, FiberProfile.concentrated_profile_valid hne hp⟩

end FiberOccupancy

