import Mathlib

open Finset

namespace SparseGameV2

/-!
Finite generic-group bounds for sparse secrets under linear-form equality queries

This file formalizes the finite oracle game behind the pair-collision bound.
A linear form `f = (a, b)` labels a secret `n` in `ZMod r` by `a + b * n`.
After at most `t` linear-form queries the adversary either guesses one secret
or wins through a collision between two distinct queried forms.  The main
results are:

* `collide_le_one` and `win_card_le`: any non-adaptive strategy wins on at most
  `C(t,2) + 1` secrets of any candidate set `W` (over a prime field `ZMod r`).
* `prob_le`, `uniform_bound` and `interval_prob_le`: the probability bound
  `(C(t,2) + 1) / |W|`, with the uniform specialisation `(C(t,2) + 1) / r` and
  the interval specialisation `(C(t,2) + 1) / L`.
* `weightSet_card`, `sparse_prob_le` and `known_positions_prob_le`: the
  weight-`w` sparse-secret set with unknown positions (cardinality `C(b,w)`)
  and the known-superset variant (cardinality `C(s,w)`), plus the exact-support
  observation (`C(w,w) = 1`).
* `adaptive_card_le` and `adaptive_prob_le`: the same bound holds for fully
  adaptive strategies against an equality oracle.  The proof assigns to each
  winning run its valid answer path and shows that every such win is already
  certified by the single all-distinct (no-collision) branch of the strategy.
-/

/-! Pair counting -/

/-- The number of ordered pairs of query positions `(i, j)` with `i < j` is at
most `t.choose 2`. -/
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
    _ = ∑ j ∈ Finset.range t, j := Fin.sum_univ_eq_sum_range (fun j => j) t
    _ = t.choose 2 := by
        rw [Nat.choose_two_right, Finset.sum_range_id]

/-! Linear forms and collision uniqueness -/

/-- A linear form `(a, b)` in `ZMod r`. -/
abbrev Form (r : ℕ) := ZMod r × ZMod r

/-- The label returned by form `f` on secret `n`. -/
def label (f : Form r) (n : ZMod r) : ZMod r := f.1 + f.2 * n

/-- Two distinct linear forms collide on at most one secret in any candidate
set `W`, because `ZMod r` is a field when `r` is prime. -/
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

/-! Non-adaptive win set and probability bound -/

/-- The predicate that secret `n` is won by a fixed list of queries `q` and a
final guess `g`: either the guess is correct, or two distinct queried forms
collide at `n` (a collision is credited to the adversary, i.e. over-credits). -/
def WinPred (r : ℕ) (t : ℕ) (q : Fin t → Form r) (g : ZMod r) (n : ZMod r) : Prop :=
  n = g ∨ ∃ i j : Fin t, i < j ∧ q i ≠ q j ∧ label (q i) n = label (q j) n

/-- The set of secrets of `W` won by the fixed strategy `(q, g)`. -/
noncomputable def winSet (r : ℕ) (t : ℕ) (q : Fin t → Form r) (g : ZMod r)
    (W : Finset (ZMod r)) : Finset (ZMod r) := by
  classical
  exact W.filter (fun n => WinPred r t q g n)

lemma mem_winSet {r : ℕ} {t : ℕ} {q : Fin t → Form r} {g : ZMod r}
    {W : Finset (ZMod r)} {n : ZMod r} :
    n ∈ winSet r t q g W ↔ n ∈ W ∧ WinPred r t q g n := by
  classical
  simp [winSet]

/-- Core counting bound: after `t` non-adaptive queries, any strategy wins on
at most `C(t,2) + 1` secrets of any candidate set `W`. -/
theorem win_card_le (r : ℕ) [Fact r.Prime] (t : ℕ) (q : Fin t → Form r)
    (g : ZMod r) (W : Finset (ZMod r)) :
    (winSet r t q g W).card ≤ t.choose 2 + 1 := by
  classical
  let pairs : Finset (Fin t × Fin t) :=
    Finset.univ.filter (fun p => p.1 < p.2 ∧ q p.1 ≠ q p.2)
  have hsub : winSet r t q g W ⊆ {g} ∪ pairs.biUnion
      (fun p => W.filter (fun n => label (q p.1) n = label (q p.2) n)) := by
    intro n hn
    rw [mem_winSet] at hn
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, pairs]
    rcases hn.2 with h | ⟨i, j, hij, hne, hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨(i, j), ⟨hij, hne⟩, hn.1, hl⟩
  have hpairs : pairs.card ≤ t.choose 2 :=
    pairs_card t pairs (fun p hp => by
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp.1)
  calc (winSet r t q g W).card
      ≤ ({g} ∪ pairs.biUnion
          (fun p => W.filter (fun n => label (q p.1) n = label (q p.2) n))).card :=
        Finset.card_le_card hsub
    _ ≤ ({g} : Finset (ZMod r)).card + (pairs.biUnion
          (fun p => W.filter (fun n => label (q p.1) n = label (q p.2) n))).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + pairs.card := by
        refine add_le_add (by simp) ?_
        refine (Finset.card_biUnion_le).trans ?_
        calc ∑ p ∈ pairs, (W.filter (fun n => label (q p.1) n = label (q p.2) n)).card
            ≤ ∑ _p ∈ pairs, 1 := Finset.sum_le_sum (fun p hp => by
              simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact collide_le_one r (q p.1) (q p.2) hp.2 W)
          _ = pairs.card := by simp
    _ ≤ t.choose 2 + 1 := by omega

/-- Success probability for a secret drawn uniformly from a nonempty finite
candidate set `W`, bounded by `(C(t,2)+1) / |W|`. -/
theorem prob_le (r : ℕ) [Fact r.Prime] (t : ℕ) (q : Fin t → Form r) (g : ZMod r)
    (W : Finset (ZMod r)) (hW : W.Nonempty) :
    ((winSet r t q g W).card : ℚ) / W.card ≤ ((t.choose 2 : ℚ) + 1) / W.card := by
  have hpos : (0 : ℚ) < W.card := by exact_mod_cast hW.card_pos
  rw [div_le_div_iff_of_pos_right hpos]
  exact_mod_cast win_card_le r t q g W

/-- Uniform secret (`W` is all of `ZMod r`): the pair-collision bound
`(C(t,2)+1)/r` of R8/R9. -/
theorem uniform_bound (r : ℕ) [Fact r.Prime] (t : ℕ) (q : Fin t → Form r)
    (g : ZMod r) :
    ((winSet r t q g Finset.univ).card : ℚ) / r ≤ ((t.choose 2 : ℚ) + 1) / r := by
  have h := prob_le r t q g Finset.univ Finset.univ_nonempty
  simpa [ZMod.card] using h

/-! Interval specialisation (R25-style difference-basis barrier) -/

/-- The interval candidate set `{0, 1, ..., L-1}` inside `ZMod r`. -/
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

/-- Interval candidate set of size `L`: success probability is at most
`(C(t,2)+1)/L`. -/
theorem interval_prob_le (r L t : ℕ) [Fact r.Prime] (hL0 : 0 < L) (hLr : L ≤ r)
    (q : Fin t → Form r) (g : ZMod r) :
    ((winSet r t q g (intervalSet r L)).card : ℚ) / L ≤
      ((t.choose 2 : ℚ) + 1) / L := by
  have hc := intervalSet_card r L hLr
  have hne : (intervalSet r L).Nonempty := by
    rw [← Finset.card_pos, hc]
    exact hL0
  have h := prob_le r t q g (intervalSet r L) hne
  rw [hc] at h
  exact h

/-! Weight-`w` sparse secret sets -/

/-- The candidate set of weight-`w` sums of powers of two with positions in
`A`, reduced modulo `r`. -/
def weightSet (r : ℕ) (A : Finset ℕ) (w : ℕ) : Finset (ZMod r) :=
  (A.powersetCard w).image (fun S => ((∑ i ∈ S, 2 ^ i : ℕ) : ZMod r))

/-- Under `A ⊆ {0,...,b-1}` and `2^b ≤ r`, binary sums below `2^b` are
distinct modulo `r`, so the weight-`w` candidate set has cardinality
`C(|A|, w)`. -/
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
  have h1 : (∑ i ∈ S, 2 ^ i) = (∑ i ∈ T, 2 ^ i) := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ r).mp hST
    rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hSb hr),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hTb hr)] at this
  have := congrArg Finset.equivBitIndices h1
  simpa using this

/-- Unknown-position weight-`w` secrets among `b` bit positions: success
probability is at most `(C(t,2)+1) / C(b,w)`. -/
theorem sparse_prob_le (r b w t : ℕ) [Fact r.Prime] (hr : 2 ^ b ≤ r) (hw : w ≤ b)
    (q : Fin t → Form r) (g : ZMod r) :
    (((winSet r t q g (weightSet r (Finset.range b) w)).card : ℚ) / (b.choose w : ℚ))
      ≤ ((t.choose 2 : ℚ) + 1) / (b.choose w : ℚ) := by
  have hc := weightSet_card r (Finset.range b) w b (fun i hi => Finset.mem_range.mp hi) hr
  have hne : (weightSet r (Finset.range b) w).Nonempty := by
    rw [← Finset.card_pos, hc]
    simpa using Nat.choose_pos hw
  have h := prob_le r t q g (weightSet r (Finset.range b) w) hne
  rw [hc] at h
  simpa using h

/-- Known-position-superset variant: the adversary knows that all ones lie in
`A` with `|A| = s`, so the candidate set has size `C(s,w)` and the bound is
`(C(t,2)+1) / C(s,w)`. -/
theorem known_positions_prob_le (r b s w t : ℕ) [Fact r.Prime]
    (A : Finset ℕ) (hA : ∀ i ∈ A, i < b) (hAc : A.card = s)
    (hr : 2 ^ b ≤ r) (hw : w ≤ s) (q : Fin t → Form r) (g : ZMod r) :
    (((winSet r t q g (weightSet r A w)).card : ℚ) / (s.choose w : ℚ))
      ≤ ((t.choose 2 : ℚ) + 1) / (s.choose w : ℚ) := by
  have hc := weightSet_card r A w b hA hr
  rw [hAc] at hc
  have hne : (weightSet r A w).Nonempty := by
    rw [← Finset.card_pos, hc]
    simpa using Nat.choose_pos hw
  have h := prob_le r t q g (weightSet r A w) hne
  rw [hc] at h
  simpa using h

/-- Exact support (`s = w`): the candidate set has `C(w,w) = 1` element, so
the secret is already determined and the general ratio bound is vacuous at
`(C(t,2)+1)/1`; the correct statement in this degenerate limit is simply that
the win probability is at most one. -/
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

/-! Adaptive strategies against an equality oracle -/

/-- An adaptive strategy of depth `t`: at step `i` it chooses a linear form
based on the previous oracle collision flags, and after `t` steps it outputs a
guess based on the full flag vector.  The oracle returns only equality /
collision information, never a numeric label. -/
structure Strategy (r t : ℕ) where
  query : (i : Fin t) → (Fin i → Bool) → Form r
  guess : (Fin t → Bool) → ZMod r

/-- The form queried at step `i` when no collision has been reported before. -/
def Strategy.branchForm {r t : ℕ} (S : Strategy r t) (i : Fin t) : Form r :=
  S.query i (fun _ => false)

/-- The final guess when no collision has been reported. -/
def Strategy.branchGuess {r t : ℕ} (S : Strategy r t) : ZMod r :=
  S.guess (fun _ => false)

/-- The form queried at step `i` along a proposed oracle answer path `p`. -/
def pathForm {r t : ℕ} (S : Strategy r t) (p : Fin t → Bool) (i : Fin t) : Form r :=
  S.query i (fun j : Fin i => p ⟨j.val, lt_trans j.isLt i.isLt⟩)

/-- A Boolean path `p` is valid for secret `n` if its `true` answers are
witnessed by collisions with earlier distinct queried forms and its `false`
answers have no such collision. -/
def PathValid {r t : ℕ} (S : Strategy r t) (n : ZMod r) (p : Fin t → Bool) : Prop :=
  ∀ i : Fin t,
    (p i = true →
      ∃ j : Fin t, j < i ∧ pathForm S p j ≠ pathForm S p i ∧
        label (pathForm S p j) n = label (pathForm S p i) n) ∧
    (p i = false →
      ∀ j : Fin t, j < i → pathForm S p j ≠ pathForm S p i →
        label (pathForm S p j) n ≠ label (pathForm S p i) n)

/-- An adaptive run wins if it follows a valid path on which either a
collision is reported, or all answers are "no collision" and the final guess is
correct. -/
def AdaptiveWins {r t : ℕ} (S : Strategy r t) (n : ZMod r) : Prop :=
  ∃ p : Fin t → Bool, PathValid S n p ∧
    (((∀ i : Fin t, p i = false) ∧ n = S.guess p) ∨ (∃ i : Fin t, p i = true))

/-- Along the all-false path, every form equals the no-collision branch. -/
lemma pathForm_eq_branch_of_all_false {r t : ℕ} (S : Strategy r t)
    (p : Fin t → Bool) (h : ∀ i : Fin t, p i = false) :
    ∀ i : Fin t, pathForm S p i = S.branchForm i := by
  intro i
  unfold pathForm Strategy.branchForm
  congr 1
  funext j
  exact h _

/-- Key adaptivity lemma: every secret won by an adaptive strategy is already
in the win set of its single no-collision branch. -/
theorem adaptive_win_subset {r t : ℕ} (S : Strategy r t) (n : ZMod r)
    (hwin : AdaptiveWins S n) :
    WinPred r t S.branchForm S.branchGuess n := by
  classical
  rcases hwin with ⟨p, hvalid, hwin⟩
  rcases hwin with ⟨hall, hguess⟩ | ⟨i0, hi0⟩
  · -- No collision anywhere: all forms are the branch forms.
    left
    have hp : p = fun _ => false := funext hall
    have hgf : S.guess p = S.branchGuess := by
      unfold Strategy.branchGuess
      rw [hp]
    have hguess' : n = S.guess p := hguess
    exact hguess'.trans hgf
  · -- First collision at the earliest `true` answer along `p`.
    right
    let P : ℕ → Prop := fun k => ∃ hk : k < t, p ⟨k, hk⟩ = true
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
    have hcoll := (hvalid j0).1 hj0
    rcases hcoll with ⟨j, hjlt, hne, hl⟩
    have hle : j ≤ j0 := le_of_lt hjlt
    have hbj := hbranch j hle
    have hbi := hbranch j0 (le_refl j0)
    rw [hbj, hbi] at hne hl
    exact ⟨j, j0, hjlt, hne, hl⟩

/-- The set of secrets of `W` won by adaptive strategy `S`. -/
noncomputable def adaptiveWinSet {r t : ℕ} (S : Strategy r t)
    (W : Finset (ZMod r)) : Finset (ZMod r) := by
  classical
  exact W.filter (fun n => AdaptiveWins S n)

/-- Adaptive counting bound: an adaptive strategy still wins on at most
`C(t,2) + 1` secrets of any candidate set `W`. -/
theorem adaptive_card_le {r : ℕ} [Fact r.Prime] {t : ℕ} (S : Strategy r t)
    (W : Finset (ZMod r)) :
    (adaptiveWinSet S W).card ≤ t.choose 2 + 1 := by
  classical
  have hsub : adaptiveWinSet S W ⊆ winSet r t S.branchForm S.branchGuess W := by
    intro n hn
    have hn' : n ∈ W ∧ AdaptiveWins S n := by
      simpa [adaptiveWinSet] using hn
    rw [mem_winSet]
    exact ⟨hn'.1, adaptive_win_subset S n hn'.2⟩
  exact (Finset.card_le_card hsub).trans
    (win_card_le r t S.branchForm S.branchGuess W)

/-- Adaptive success probability bound for a uniform nonempty candidate set:
`Pr[win] ≤ (C(t,2)+1) / |W|`, with no adaptivity gap. -/
theorem adaptive_prob_le {r : ℕ} [Fact r.Prime] {t : ℕ} (S : Strategy r t)
    (W : Finset (ZMod r)) (hW : W.Nonempty) :
    ((adaptiveWinSet S W).card : ℚ) / W.card ≤ ((t.choose 2 : ℚ) + 1) / W.card := by
  have hpos : (0 : ℚ) < W.card := by exact_mod_cast hW.card_pos
  rw [div_le_div_iff_of_pos_right hpos]
  exact_mod_cast adaptive_card_le S W

end SparseGameV2
