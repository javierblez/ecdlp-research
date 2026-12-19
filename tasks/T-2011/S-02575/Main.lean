import Mathlib

open Finset

namespace IdentitySparse

/-!
Identity-aware pair-collision bounds for sparse linear-form queries.

A query is an affine linear form `(a, b)` over `ZMod r`, labelled on a secret
`n` by `a + b*n`.  In addition to equality collisions between two distinct
queried forms and one final guess, the adversary is given the value at the
known identity label `0` for free: every query with nonzero slope `b != 0`
wins at its unique zero root `n = -a/b`.  After `t` queries the win set has
cardinality at most `C(t,2) + t + 1 = C(t+1,2) + 1`.
-/

/-! Pair counting -/

theorem pairs_card (t : ℕ) (pairs : Finset (Fin t × Fin t))
    (h : ∀ p ∈ pairs, p.1 < p.2) : pairs.card ≤ t.choose 2 := by
  classical
  have h1 : pairs.card = ∑ j : Fin t, (pairs.filter (fun p => p.2 = j)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p.2) (t := Finset.univ) (by simp)]
  have h2 : ∀ j : Fin t, (pairs.filter (fun p => p.2 = j)).card ≤ (j : ℕ) := by
    intro j
    have hle : (pairs.filter (fun p => p.2 = j)).card ≤
        (Finset.univ.filter (fun i : Fin t => i < j)).card := by
      apply Finset.card_le_card_of_injOn (fun p => p.1)
      · intro p hp
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp ⊢
        simpa [hp.2] using h p hp.1
      · intro p hp q hq hpq
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
        exact Prod.ext hpq (hp.2.trans hq.2.symm)
    have e : (Finset.univ.filter (fun i : Fin t => i < j)) = Finset.Iio j := by
      ext i; simp
    rw [e, Fin.card_Iio] at hle
    exact hle
  calc pairs.card = ∑ j : Fin t, (pairs.filter (fun p => p.2 = j)).card := h1
    _ ≤ ∑ j : Fin t, (j : ℕ) := Finset.sum_le_sum (fun j _ => h2 j)
    _ = Finset.sum (Finset.range t) (fun j => j) := Fin.sum_univ_eq_sum_range (fun j => j) t
    _ = t.choose 2 := by
        rw [Nat.choose_two_right, Finset.sum_range_id]

/-! Linear forms, labels, and unique zero roots -/

abbrev Form (r : ℕ) := ZMod r × ZMod r

def label (f : Form r) (n : ZMod r) : ZMod r := f.1 + f.2 * n

/-- A nonzero-slope form has at most one zero root in any candidate set. -/
theorem zeroRoot_le_one (r : ℕ) [Fact r.Prime] (f : Form r) (hf : f.2 ≠ 0)
    (W : Finset (ZMod r)) :
    (W.filter (fun n => label f n = 0)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  obtain ⟨_, hx0⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hy0⟩ := Finset.mem_filter.mp hy
  simp only [label] at hx0 hy0
  have hx' : f.2 * x = -f.1 := by linear_combination hx0
  have hy' : f.2 * y = -f.1 := by linear_combination hy0
  exact mul_left_cancel₀ hf (hx'.trans hy'.symm)

/-- Distinct linear forms agree on at most one secret in any candidate set. -/
theorem collide_le_one (r : ℕ) [Fact r.Prime] (f g : Form r) (hfg : f ≠ g)
    (W : Finset (ZMod r)) :
    (W.filter (fun n => label f n = label g n)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  obtain ⟨_, hx2⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hy2⟩ := Finset.mem_filter.mp hy
  simp only [label] at hx2 hy2
  by_cases hb : f.2 = g.2
  · exfalso
    apply hfg
    have ha : f.1 = g.1 := by
      have := hx2
      rw [hb] at this
      exact add_right_cancel this
    exact Prod.ext ha hb
  · have hb' : f.2 - g.2 ≠ 0 := sub_ne_zero.mpr hb
    have hx' : (f.2 - g.2) * x = g.1 - f.1 := by linear_combination hx2
    have hy' : (f.2 - g.2) * y = g.1 - f.1 := by linear_combination hy2
    exact mul_left_cancel₀ hb' (hx'.trans hy'.symm)

/-! Non-adaptive identity-aware win set and probability bound -/

def WinPred (r : ℕ) (t : ℕ) (q : Fin t → Form r) (g : ZMod r) (n : ZMod r) : Prop :=
  n = g ∨
    (∃ i : Fin t, (q i).2 ≠ 0 ∧ label (q i) n = 0) ∨
    (∃ i j : Fin t, i < j ∧ q i ≠ q j ∧ label (q i) n = label (q j) n)

noncomputable def winSet (r : ℕ) (t : ℕ) (q : Fin t → Form r) (g : ZMod r)
    (W : Finset (ZMod r)) : Finset (ZMod r) := by
  classical
  exact W.filter (fun n => WinPred r t q g n)

lemma mem_winSet {r : ℕ} {t : ℕ} {q : Fin t → Form r} {g : ZMod r}
    {W : Finset (ZMod r)} {n : ZMod r} :
    n ∈ winSet r t q g W ↔ n ∈ W ∧ WinPred r t q g n := by
  classical
  simp [winSet]

/-- Zero roots contributed by all nonzero-slope queries number at most `t`. -/
theorem zeroRoots_card_le (r : ℕ) [Fact r.Prime] (t : ℕ) (q : Fin t → Form r)
    (W : Finset (ZMod r)) :
    (W.filter (fun n => ∃ i : Fin t, (q i).2 ≠ 0 ∧ label (q i) n = 0)).card ≤ t := by
  classical
  let s : Finset (Fin t) := Finset.univ.filter (fun i => (q i).2 ≠ 0)
  have hsub : W.filter (fun n => ∃ i : Fin t, (q i).2 ≠ 0 ∧ label (q i) n = 0) ⊆
      s.biUnion (fun i => W.filter (fun n => label (q i) n = 0)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnW, i, hbi, hzero⟩ := hn
    simp only [Finset.mem_biUnion, s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hbi, hnW, hzero⟩
  calc (W.filter (fun n => ∃ i : Fin t, (q i).2 ≠ 0 ∧ label (q i) n = 0)).card
      ≤ (s.biUnion (fun i => W.filter (fun n => label (q i) n = 0))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ s, (W.filter (fun n => label (q i) n = 0)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ s, (1 : ℕ) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hbi : (q i).2 ≠ 0 := (Finset.mem_filter.mp hi).2
        exact zeroRoot_le_one r (q i) hbi W
    _ = s.card := by simp
    _ ≤ t := by
        have hle : s.card ≤ (Finset.univ : Finset (Fin t)).card :=
          Finset.card_le_card (Finset.subset_univ s)
        simpa using hle

/-- Identity-aware cardinality bound: `C(t,2) + t + 1 = C(t+1,2) + 1`. -/
theorem win_card_le (r : ℕ) [Fact r.Prime] (t : ℕ) (q : Fin t → Form r)
    (g : ZMod r) (W : Finset (ZMod r)) :
    (winSet r t q g W).card ≤ (t + 1).choose 2 + 1 := by
  classical
  let zset : Finset (ZMod r) :=
    W.filter (fun n => ∃ i : Fin t, (q i).2 ≠ 0 ∧ label (q i) n = 0)
  let pairs : Finset (Fin t × Fin t) :=
    Finset.univ.filter (fun p => p.1 < p.2 ∧ q p.1 ≠ q p.2)
  let cset : Finset (ZMod r) :=
    pairs.biUnion (fun p => W.filter (fun n => label (q p.1) n = label (q p.2) n))
  have hsub : winSet r t q g W ⊆ {g} ∪ (zset ∪ cset) := by
    intro n hn
    rw [mem_winSet] at hn
    simp only [Finset.mem_union, Finset.mem_singleton, zset, cset, pairs,
      Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rcases hn.2 with h | hz | ⟨i, j, hij, hne, hl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hn.1, hz⟩)
    · exact Or.inr (Or.inr ⟨(i, j), ⟨hij, hne⟩, hn.1, hl⟩)
  have hz : zset.card ≤ t := zeroRoots_card_le r t q W
  have hc : cset.card ≤ t.choose 2 := by
    have hpairs : pairs.card ≤ t.choose 2 :=
      pairs_card t pairs (fun p hp => (Finset.mem_filter.mp hp).2.1)
    calc cset.card
        ≤ ∑ p ∈ pairs, (W.filter (fun n => label (q p.1) n = label (q p.2) n)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ pairs, (1 : ℕ) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hne : q p.1 ≠ q p.2 := (Finset.mem_filter.mp hp).2.2
          exact collide_le_one r (q p.1) (q p.2) hne W
      _ = pairs.card := by simp
      _ ≤ t.choose 2 := hpairs
  have hcard : (winSet r t q g W).card ≤ 1 + (t + t.choose 2) := by
    calc (winSet r t q g W).card
        ≤ ({g} ∪ (zset ∪ cset)).card := Finset.card_le_card hsub
      _ ≤ ({g} : Finset (ZMod r)).card + (zset ∪ cset).card := Finset.card_union_le _ _
      _ ≤ 1 + (zset.card + cset.card) := by
          refine add_le_add (by simp) ?_
          exact Finset.card_union_le _ _
      _ ≤ 1 + (t + t.choose 2) := by omega
  have hchoose : (t + 1).choose 2 = t.choose 2 + t := by
    have h := Nat.choose_succ_succ t 1
    rw [Nat.choose_one_right] at h
    rw [h, Nat.add_comm]
  omega

/-- Probability bound `(C(t+1,2)+1)/|W|` for uniform secrets on a nonempty set. -/
theorem prob_le (r : ℕ) [Fact r.Prime] (t : ℕ) (q : Fin t → Form r) (g : ZMod r)
    (W : Finset (ZMod r)) (hW : W.Nonempty) :
    ((winSet r t q g W).card : ℚ) / W.card ≤
      (((t + 1).choose 2 : ℚ) + 1) / W.card := by
  have hpos : (0 : ℚ) < W.card := by exact_mod_cast hW.card_pos
  rw [div_le_div_iff_of_pos_right hpos]
  have hb := win_card_le r t q g W
  have hbq : ((winSet r t q g W).card : ℚ) ≤ ((t + 1).choose 2 : ℚ) + 1 := by
    exact_mod_cast hb
  exact hbq

/-- Uniform secret set: bound `(C(t+1,2)+1)/r`. -/
theorem uniform_bound (r : ℕ) [Fact r.Prime] (t : ℕ) (q : Fin t → Form r)
    (g : ZMod r) :
    ((winSet r t q g Finset.univ).card : ℚ) / r ≤
      (((t + 1).choose 2 : ℚ) + 1) / r := by
  have h := prob_le r t q g Finset.univ Finset.univ_nonempty
  simpa [ZMod.card] using h

/-! Interval specialisation -/

def intervalSet (r L : ℕ) : Finset (ZMod r) :=
  (Finset.range L).image (fun i : ℕ => (i : ZMod r))

theorem intervalSet_card (r L : ℕ) (hL : L ≤ r) :
    (intervalSet r L).card = L := by
  unfold intervalSet
  rw [Finset.card_image_of_injOn]
  · simp
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    have hmod : x % r = y % r := (ZMod.natCast_eq_natCast_iff' x y r).mp hxy
    rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hx hL),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hy hL)] at hmod

theorem interval_prob_le (r L t : ℕ) [Fact r.Prime] (hL0 : 0 < L) (hLr : L ≤ r)
    (q : Fin t → Form r) (g : ZMod r) :
    ((winSet r t q g (intervalSet r L)).card : ℚ) / L ≤
      (((t + 1).choose 2 : ℚ) + 1) / L := by
  have hc := intervalSet_card r L hLr
  have hne : (intervalSet r L).Nonempty := by
    rw [← Finset.card_pos, hc]
    exact hL0
  have h := prob_le r t q g (intervalSet r L) hne
  rw [hc] at h
  exact h

/-! Weight-w sparse secret sets -/

def weightSet (r : ℕ) (A : Finset ℕ) (w : ℕ) : Finset (ZMod r) :=
  (A.powersetCard w).image (fun S => ((∑ i ∈ S, 2 ^ i : ℕ) : ZMod r))

theorem weightSet_card (r : ℕ) (A : Finset ℕ) (w b : ℕ)
    (hA : ∀ i ∈ A, i < b) (hr : 2 ^ b ≤ r) :
    (weightSet r A w).card = A.card.choose w := by
  unfold weightSet
  rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
  intro S hS T hT hST
  have hS := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS)
  have hT := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT)
  have hSb : ∑ i ∈ S, 2 ^ i < 2 ^ b :=
    Nat.geomSum_lt (le_refl 2) (fun k hk => hA k (hS.1 hk))
  have hTb : ∑ i ∈ T, 2 ^ i < 2 ^ b :=
    Nat.geomSum_lt (le_refl 2) (fun k hk => hA k (hT.1 hk))
  have h1 : ∑ i ∈ S, 2 ^ i = ∑ i ∈ T, 2 ^ i := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ r).mp hST
    rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hSb hr),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hTb hr)] at this
  have := congrArg Finset.equivBitIndices h1
  simpa using this

theorem sparse_prob_le (r b w t : ℕ) [Fact r.Prime] (hr : 2 ^ b ≤ r) (hw : w ≤ b)
    (q : Fin t → Form r) (g : ZMod r) :
    (((winSet r t q g (weightSet r (Finset.range b) w)).card : ℚ) / (b.choose w : ℚ))
      ≤ (((t + 1).choose 2 : ℚ) + 1) / (b.choose w : ℚ) := by
  have hc := weightSet_card r (Finset.range b) w b (fun i hi => Finset.mem_range.mp hi) hr
  have hne : (weightSet r (Finset.range b) w).Nonempty := by
    rw [← Finset.card_pos, hc]
    simpa using Nat.choose_pos hw
  have h := prob_le r t q g (weightSet r (Finset.range b) w) hne
  rw [hc] at h
  simpa using h

theorem known_positions_prob_le (r b s w t : ℕ) [Fact r.Prime]
    (A : Finset ℕ) (hA : ∀ i ∈ A, i < b) (hAc : A.card = s)
    (hr : 2 ^ b ≤ r) (hw : w ≤ s) (q : Fin t → Form r) (g : ZMod r) :
    (((winSet r t q g (weightSet r A w)).card : ℚ) / (s.choose w : ℚ))
      ≤ (((t + 1).choose 2 : ℚ) + 1) / (s.choose w : ℚ) := by
  have hc := weightSet_card r A w b hA hr
  rw [hAc] at hc
  have hne : (weightSet r A w).Nonempty := by
    rw [← Finset.card_pos, hc]
    simpa using Nat.choose_pos hw
  have h := prob_le r t q g (weightSet r A w) hne
  rw [hc] at h
  simpa using h

theorem exact_support_prob_le (r b w t : ℕ) [Fact r.Prime]
    (S : Finset ℕ) (hS : ∀ i ∈ S, i < b) (hSc : S.card = w)
    (hr : 2 ^ b ≤ r) (q : Fin t → Form r) (g : ZMod r) :
    (((winSet r t q g (weightSet r S w)).card : ℚ) / (w.choose w : ℚ)) ≤ 1 := by
  have hc := weightSet_card r S w b hS hr
  rw [hSc] at hc
  have hcard : (weightSet r S w).card = 1 := by
    rw [hc, Nat.choose_self]
  have hle : (winSet r t q g (weightSet r S w)).card ≤ (weightSet r S w).card := by
    classical
    exact Finset.card_filter_le _ _
  rw [hcard, Nat.choose_self] at *
  have hle' : (winSet r t q g (weightSet r S w)).card ≤ 1 := by simpa using hle
  have hq : ((winSet r t q g (weightSet r S w)).card : ℚ) ≤ 1 := by exact_mod_cast hle'
  simpa using hq

/-! Adaptive identity-aware strategies -/

structure Strategy (r t : ℕ) where
  query : (i : Fin t) → (Fin i → Bool) → Form r
  guess : (Fin t → Bool) → ZMod r

def Strategy.branchForm {r t : ℕ} (S : Strategy r t) (i : Fin t) : Form r :=
  S.query i (fun _ => false)

def Strategy.branchGuess {r t : ℕ} (S : Strategy r t) : ZMod r :=
  S.guess (fun _ => false)

def pathForm {r t : ℕ} (S : Strategy r t) (p : Fin t → Bool) (i : Fin t) : Form r :=
  S.query i (fun j : Fin i => p ⟨j.val, lt_trans j.isLt i.isLt⟩)

def PathValid {r t : ℕ} (S : Strategy r t) (n : ZMod r) (p : Fin t → Bool) : Prop :=
  ∀ i : Fin t,
    (p i = true →
      (((pathForm S p i).2 ≠ 0 ∧ label (pathForm S p i) n = 0) ∨
        ∃ j : Fin t, j < i ∧ pathForm S p j ≠ pathForm S p i ∧
          label (pathForm S p j) n = label (pathForm S p i) n)) ∧
    (p i = false →
      (¬((pathForm S p i).2 ≠ 0 ∧ label (pathForm S p i) n = 0)) ∧
        (∀ j : Fin t, j < i → pathForm S p j ≠ pathForm S p i →
          label (pathForm S p j) n ≠ label (pathForm S p i) n))

def AdaptiveWins {r t : ℕ} (S : Strategy r t) (n : ZMod r) : Prop :=
  ∃ p : Fin t → Bool, PathValid S n p ∧
    (((∀ i : Fin t, p i = false) ∧ n = S.guess p) ∨ (∃ i : Fin t, p i = true))

lemma pathForm_eq_branch_of_all_false {r t : ℕ} (S : Strategy r t)
    (p : Fin t → Bool) (h : ∀ i : Fin t, p i = false) :
    ∀ i : Fin t, pathForm S p i = S.branchForm i := by
  intro i
  unfold pathForm Strategy.branchForm
  congr 1
  funext j
  exact h _

theorem adaptive_win_subset {r t : ℕ} (S : Strategy r t) (n : ZMod r)
    (hwin : AdaptiveWins S n) :
    WinPred r t S.branchForm S.branchGuess n := by
  classical
  rcases hwin with ⟨p, hvalid, hwin⟩
  rcases hwin with ⟨hall, hguess⟩ | ⟨i0, hi0⟩
  · left
    have hp : p = fun _ => false := funext hall
    have hgf : S.guess p = S.branchGuess := by
      unfold Strategy.branchGuess
      rw [hp]
    have hguess' : n = S.guess p := hguess
    exact hguess'.trans hgf
  · let P : ℕ → Prop := fun k => ∃ hk : k < t, p ⟨k, hk⟩ = true
    have hex : ∃ k : ℕ, P k := ⟨i0.val, i0.isLt, hi0⟩
    let k := Nat.find hex
    have hkspec : P k := Nat.find_spec hex
    let j0 : Fin t := ⟨k, hkspec.1⟩
    have hj0 : p j0 = true := hkspec.2
    have hprev : ∀ j : Fin t, j < j0 → p j = false := by
      intro j hj
      by_contra hne
      have hjtrue : p j = true := by
        cases h : p j <;> simp_all
      have hexj : P j.val := ⟨j.isLt, hjtrue⟩
      have hle : k ≤ j.val := Nat.find_min' (p := P) (m := j.val) hex hexj
      exact absurd hj (not_lt.mpr hle)
    have hbranch : ∀ i : Fin t, i ≤ j0 → pathForm S p i = S.branchForm i := by
      intro i hi
      unfold pathForm Strategy.branchForm
      congr 1
      funext l
      have hlt : (⟨l.val, lt_trans l.isLt i.isLt⟩ : Fin t) < j0 := by
        change l.val < k
        exact lt_of_lt_of_le l.isLt (Fin.le_def.mp hi)
      exact hprev ⟨l.val, lt_trans l.isLt i.isLt⟩ hlt
    have hvalid0 := (hvalid j0).1 hj0
    have hbj := hbranch j0 (le_refl j0)
    rcases hvalid0 with hzero | hcoll
    · right; left
      refine ⟨j0, ?_, ?_⟩
      · simpa [hbj] using hzero.1
      · simpa [hbj] using hzero.2
    · rcases hcoll with ⟨j, hjlt, hne, hl⟩
      have hle : j ≤ j0 := le_of_lt hjlt
      have hbj2 := hbranch j hle
      right; right
      refine ⟨j, j0, hjlt, ?_, ?_⟩
      · simpa [hbj2, hbj] using hne
      · simpa [hbj2, hbj] using hl

noncomputable def adaptiveWinSet {r t : ℕ} (S : Strategy r t)
    (W : Finset (ZMod r)) : Finset (ZMod r) := by
  classical
  exact W.filter (fun n => AdaptiveWins S n)

theorem adaptive_card_le {r : ℕ} [Fact r.Prime] {t : ℕ} (S : Strategy r t)
    (W : Finset (ZMod r)) :
    (adaptiveWinSet S W).card ≤ (t + 1).choose 2 + 1 := by
  classical
  have hsub : adaptiveWinSet S W ⊆ winSet r t S.branchForm S.branchGuess W := by
    intro n hn
    have hn' : n ∈ W ∧ AdaptiveWins S n := by
      simpa [adaptiveWinSet] using hn
    rw [mem_winSet]
    exact ⟨hn'.1, adaptive_win_subset S n hn'.2⟩
  exact (Finset.card_le_card hsub).trans (win_card_le r t S.branchForm S.branchGuess W)

theorem adaptive_prob_le {r : ℕ} [Fact r.Prime] {t : ℕ} (S : Strategy r t)
    (W : Finset (ZMod r)) (hW : W.Nonempty) :
    ((adaptiveWinSet S W).card : ℚ) / W.card ≤
      (((t + 1).choose 2 : ℚ) + 1) / W.card := by
  have hpos : (0 : ℚ) < W.card := by exact_mod_cast hW.card_pos
  rw [div_le_div_iff_of_pos_right hpos]
  have hb := adaptive_card_le S W
  have hbq : ((adaptiveWinSet S W).card : ℚ) ≤ ((t + 1).choose 2 : ℚ) + 1 := by
    exact_mod_cast hb
  exact hbq

end IdentitySparse
