import Mathlib.Data.List.Nodup
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

import Mathlib.Data.Nat.Choose.Basic
/-! A subset is encoded by a choice within each disjoint fiber. For an ordered
list of labelled fibers, take in each block the members indicated by its choice.
The inverse records the intersection of the subset with each block. This is a
bijection even when two distinct blocks have the same size. `FiberOccupancy`
computes size and number of completely selected pairs in this encoding.
`RepeatLaw` gives the normalization for uniform finite subsets and reserves
`none` for an impossible draw. `TwoDraws` proves the repeat event directly on
unordered two-element subsets of the underlying population. -/

namespace FiberOccupancy

inductive Block where | single | double
  deriving DecidableEq, Repr
inductive Pick where | absent | left | right | both
  deriving DecidableEq, Repr

def choices : Block → List Pick
  | .single => [.absent, .left]
  | .double => [.absent, .left, .right, .both]

/-- Coordinates are labelled within each doubleton, so left and right are separate choices. -/
def configs : List Block → List (List Pick)
  | [] => [[]]
  | b :: bs => (choices b).flatMap (fun x => (configs bs).map (List.cons x))

theorem configs_cons {b : Block} {bs : List Block} {x : Pick} {xs : List Pick} :
    x :: xs ∈ configs (b :: bs) ↔ x ∈ choices b ∧ xs ∈ configs bs := by
  simp [configs]

theorem configs_nodup (bs : List Block) : (configs bs).Nodup := by
  induction bs with
  | nil => simp [configs]
  | cons b bs ih =>
    change ((choices b).flatMap (fun x => (configs bs).map (List.cons x))).Nodup
    apply List.nodup_flatMap.mpr
    constructor
    · intro x _
      exact ih.map (fun _ _ h => (List.cons.inj h).2)
    · have hchoices : (choices b).Nodup := by cases b <;> decide
      apply hchoices.imp
      intro x y hxy
      apply List.disjoint_left.mpr
      intro z hx hy
      obtain ⟨lx, _, he⟩ := List.mem_map.mp hx
      obtain ⟨ly, _, hf⟩ := List.mem_map.mp hy
      exact hxy (List.cons.inj (he.trans hf.symm)).1

def width : Pick → ℤ
  | .absent => 0
  | .left | .right => 1
  | .both => 2

def doubled : Pick → ℤ
  | .both => 1
  | _ => 0

def selected : List Pick → ℤ
  | [] => 0
  | x :: xs => width x + selected xs

def collisions : List Pick → ℤ
  | [] => 0
  | x :: xs => doubled x + collisions xs

def fits (m j : ℤ) (xs : List Pick) : Bool := decide (selected xs = m ∧ collisions xs = j)

/-- Coefficients of an empty product, followed by multiplication by
1+z for a singleton and by 1+2z+wz² for a doubleton. Integer indices
keep shifts below zero distinct from the constant coefficient. -/
def coeff : List Block → ℤ → ℤ → ℕ
  | [], m, j => if 0 = m ∧ 0 = j then 1 else 0
  | .single :: bs, m, j => coeff bs m j + coeff bs (m-1) j
  | .double :: bs, m, j => coeff bs m j + 2 * coeff bs (m-1) j + coeff bs (m-2) (j-1)

private def tally (xs : List (List Pick)) (m j : ℤ) : ℕ := xs.countP (fits m j)

private theorem tally_append (xs ys : List (List Pick)) (m j : ℤ) :
    tally (xs ++ ys) m j = tally xs m j + tally ys m j := List.countP_append

private theorem tally_prefix (a : Pick) (xs : List (List Pick)) (m j : ℤ) :
    tally (xs.map (List.cons a)) m j = tally xs (m-width a) (j-doubled a) := by
  unfold tally
  rw [List.countP_map]
  apply congrArg (fun p : List Pick → Bool => xs.countP p)
  funext ys
  have he : (selected (a :: ys) = m ∧ collisions (a :: ys) = j) ↔
      (selected ys = m - width a ∧ collisions ys = j - doubled a) := by
    simp only [selected, collisions]
    omega
  change decide (selected (a :: ys) = m ∧ collisions (a :: ys) = j) = _
  simp only [fits, he]

private theorem tally_configs (bs : List Block) (m j : ℤ) :
    tally (configs bs) m j = coeff bs m j := by
  induction bs generalizing m j with
  | nil =>
    by_cases he : 0 = m ∧ 0 = j <;> simp [configs, coeff, tally, fits, selected, collisions, he]
  | cons b bs ih =>
    cases b <;>
      simp only [configs, choices, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        tally_append, tally_prefix, width, doubled, Int.sub_zero, coeff, ih]
    omega

/-- Count by directly filtering the enumeration of subsets represented by block choices. -/
theorem count_eq_coeff (bs : List Block) (m j : ℤ) :
    ((configs bs).filter (fits m j)).length = coeff bs m j := by
  rw [← List.countP_eq_length_filter]
  exact tally_configs bs m j

theorem count_eq_coeff_nat (bs : List Block) (m j : ℕ) :
    ((configs bs).filter (fits m j)).length = coeff bs m j := count_eq_coeff bs m j

private theorem stats_bounds (xs : List Pick) : 0 ≤ collisions xs ∧ 2 * collisions xs ≤ selected xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    cases a <;> simp only [selected, collisions, width, doubled] <;> omega

/-- Impossible exponent pairs have coefficient zero, even on the empty list of blocks. -/
theorem coeff_zero_impossible (bs : List Block) (m j : ℤ)
    (h : m < 0 ∨ j < 0 ∨ m < 2*j) : coeff bs m j = 0 := by
  rw [← count_eq_coeff]
  have hz : (configs bs).filter (fits m j) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro xs _ hfit
    have he : selected xs = m ∧ collisions xs = j := of_decide_eq_true hfit
    have hb := stats_bounds xs
    omega
  rw [hz]
  rfl
end FiberOccupancy

namespace FiberOccupancy

open scoped BigOperators

def capacity : List Block → ℕ
  | [] => 0
  | .single :: bs => capacity bs + 1
  | .double :: bs => capacity bs + 2

private def binomZ (n : ℕ) : ℤ → ℕ
  | .ofNat m => n.choose m
  | .negSucc _ => 0

private theorem binomZ_pascal (n : ℕ) (m : ℤ) :
    binomZ (n + 1) m = binomZ n m + binomZ n (m-1) := by
  cases m with
  | negSucc a => rfl
  | ofNat a =>
    cases a with
    | zero => change (n+1).choose 0 = n.choose 0 + 0; simp
    | succ a =>
      rw [show (Int.ofNat (a+1) - 1) = Int.ofNat a by change (a : ℤ) + 1 - 1 = (a : ℤ); omega]
      change (n+1).choose (a+1) = n.choose (a+1) + n.choose a
      rw [Nat.choose_succ_succ, Nat.add_comm]

private def sizeTally (xs : List (List Pick)) (m : ℤ) : ℕ :=
  xs.countP (fun ys => decide (selected ys = m))

private theorem sizeTally_append (xs ys : List (List Pick)) (m : ℤ) :
    sizeTally (xs ++ ys) m = sizeTally xs m + sizeTally ys m := List.countP_append

private theorem sizeTally_prefix (a : Pick) (xs : List (List Pick)) (m : ℤ) :
    sizeTally (xs.map (List.cons a)) m = sizeTally xs (m-width a) := by
  unfold sizeTally
  rw [List.countP_map]
  apply congrArg (fun p : List Pick → Bool => xs.countP p)
  funext ys
  have he : selected (a :: ys) = m ↔ selected ys = m - width a := by
    simp only [selected]
    omega
  change decide (selected (a :: ys) = m) = _
  simp only [he]

private theorem sizeTally_configs (bs : List Block) (m : ℤ) :
    sizeTally (configs bs) m = binomZ (capacity bs) m := by
  induction bs generalizing m with
  | nil =>
    cases m with
    | negSucc a => simp [configs, binomZ, sizeTally, selected]
    | ofNat a =>
      cases a with
      | zero => rfl
      | succ a =>
        have hne : ¬ (0 : ℤ) = ↑a + 1 := by omega
        simp [configs, capacity, binomZ, sizeTally, selected, hne]
  | cons b bs ih =>
    cases b with
    | single =>
      simp only [configs, choices, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        sizeTally_append, sizeTally_prefix, width, Int.sub_zero, ih, capacity]
      exact (binomZ_pascal (capacity bs) m).symm
    | double =>
      simp only [configs, choices, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        sizeTally_append, sizeTally_prefix, width, Int.sub_zero, ih, capacity]
      rw [show capacity bs + 2 = (capacity bs + 1) + 1 by omega,
        binomZ_pascal (capacity bs + 1), binomZ_pascal (capacity bs) m,
        binomZ_pascal (capacity bs) (m-1)]
      rw [show m-1-1 = m-2 by omega]
      omega

def samples (bs : List Block) (m : ℕ) : Finset (List Pick) :=
  (configs bs).toFinset.filter (fun xs => selected xs = m)

theorem samples_card (bs : List Block) (m : ℕ) :
    (samples bs m).card = (capacity bs).choose m := by
  rw [samples, List.filter_toFinset, List.toFinset_card_of_nodup ((configs_nodup bs).filter _),
    ← List.countP_eq_length_filter]
  exact sizeTally_configs bs (m : ℤ)

theorem samples_fiber_card (bs : List Block) (m : ℕ) (j : ℤ) :
    ((samples bs m).filter (fun xs => collisions xs = j)).card = coeff bs (m : ℤ) j := by
  have he : (samples bs m).filter (fun xs => collisions xs = j) =
      ((configs bs).filter (fits (m : ℤ) j)).toFinset := by
    ext x
    simp [samples, fits, and_assoc]
  rw [he, List.toFinset_card_of_nodup ((configs_nodup bs).filter _), count_eq_coeff]

/-- Summing the joint coefficients over the attainable repeat counts gives
the sample-space size for uniform size-m sampling without replacement. -/
theorem coeff_normalization (bs : List Block) (m : ℕ) :
    (∑ j ∈ (samples bs m).image collisions, coeff bs (m : ℤ) j) = (capacity bs).choose m := by
  simp_rw [← samples_fiber_card]
  rw [← Finset.card_eq_sum_card_fiberwise
    (fun s hs => Finset.mem_image_of_mem collisions hs), samples_card]

private theorem singleton_at_zero (n : ℕ) (m : ℤ) :
    coeff (List.replicate n Block.single) m 0 = binomZ n m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | negSucc a => simp [coeff, binomZ]
    | ofNat a =>
      cases a with
      | zero => rfl
      | succ a =>
        have hne : ¬ (0 : ℤ) = ↑a + 1 := by omega
        simp [coeff, binomZ, hne]
  | succ n ih =>
    rw [List.replicate_succ, coeff, ih, ih, binomZ_pascal]

private theorem singleton_off_zero (n : ℕ) (m j : ℤ) (hj : j ≠ 0) :
    coeff (List.replicate n Block.single) m j = 0 := by
  induction n generalizing m with
  | zero => simp [coeff, Ne.symm hj]
  | succ n ih => rw [List.replicate_succ, coeff, ih, ih, Nat.zero_add]

theorem coeff_singletons (n m j : ℕ) :
    coeff (List.replicate n Block.single) (m : ℤ) (j : ℤ) =
      if j = 0 then n.choose m else 0 := by
  by_cases hj : j = 0
  · subst j
    exact singleton_at_zero n (m : ℤ)
  · rw [ite_eq_right hj]
    exact singleton_off_zero _ _ _ (by omega)

end FiberOccupancy

open scoped BigOperators
namespace RepeatLaw

variable {α : Type*}

/-- Count size-m subsets of the population on which the repeat statistic is j. -/
def repeatCount (pop : Finset α) (m : ℕ) (stat : Finset α → ℕ) (j : ℕ) : ℕ :=
  ((pop.powersetCard m).filter fun s => stat s = j).card

/-- The labels actually attained by at least one size-m subset. -/
def feasibleLabels (pop : Finset α) (m : ℕ) (stat : Finset α → ℕ) : Finset ℕ :=
  (pop.powersetCard m).image stat

/-- Requesting more elements than the population contains does not define a probability law. -/
def repeatProbability (pop : Finset α) (m : ℕ) (stat : Finset α → ℕ) (j : ℕ) : Option ℚ :=
  if m ≤ pop.card then some ((repeatCount pop m stat j : ℚ) / (pop.card.choose m : ℚ))
  else none

theorem probability_outside (pop : Finset α) (m : ℕ) (stat : Finset α → ℕ) (j : ℕ)
    (hm : pop.card < m) : repeatProbability pop m stat j = none := by
  simp [repeatProbability, not_le.mpr hm]

theorem probability_valid (pop : Finset α) (m : ℕ) (stat : Finset α → ℕ) (j : ℕ)
    (hm : m ≤ pop.card) :
    repeatProbability pop m stat j = some ((repeatCount pop m stat j : ℚ) /
      (pop.card.choose m : ℚ)) := by
  simp [repeatProbability, hm]

theorem sum_repeatCount_on (pop : Finset α) (m : ℕ) (stat : Finset α → ℕ) (labels : Finset ℕ)
    (cover : ∀ s ∈ pop.powersetCard m, stat s ∈ labels) :
    (∑ j ∈ labels, repeatCount pop m stat j) = pop.card.choose m := by
  calc
    (∑ j ∈ labels, repeatCount pop m stat j) = (pop.powersetCard m).card :=
      (Finset.card_eq_sum_card_fiberwise (s := pop.powersetCard m) (t := labels)
        (f := stat) cover).symm
    _ = pop.card.choose m := Finset.card_powersetCard m pop

/-- Normalize over any finite set which contains every possible outcome. -/
theorem probability_normalized_on (pop : Finset α) (m : ℕ) (stat : Finset α → ℕ)
    (labels : Finset ℕ) (hm : m ≤ pop.card)
    (cover : ∀ s ∈ pop.powersetCard m, stat s ∈ labels) :
    (∑ j ∈ labels, (repeatProbability pop m stat j).getD 0) = 1 := by
  have hden : (pop.card.choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  simp only [repeatProbability, ite_eq_left hm, Option.getD_some, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_repeatCount_on pop m stat labels cover]
  exact mul_inv_cancel₀ hden

theorem probability_normalized (pop : Finset α) (m : ℕ) (stat : Finset α → ℕ)
    (hm : m ≤ pop.card) :
    (∑ j ∈ feasibleLabels pop m stat, (repeatProbability pop m stat j).getD 0) = 1 :=
  probability_normalized_on pop m stat _ hm (fun _ hs => Finset.mem_image_of_mem stat hs)

theorem probability_nonnegative (pop : Finset α) (m : ℕ) (stat : Finset α → ℕ) (j : ℕ)
    (hm : m ≤ pop.card) : 0 ≤ (repeatProbability pop m stat j).getD 0 := by
  rw [probability_valid pop m stat j hm]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem probability_unattained (pop : Finset α) (m : ℕ) (stat : Finset α → ℕ) (j : ℕ)
    (hm : m ≤ pop.card) (hj : j ∉ feasibleLabels pop m stat) :
    repeatProbability pop m stat j = some 0 := by
  have he : ((pop.powersetCard m).filter fun s => stat s = j) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hs,hval⟩ := Finset.mem_filter.mp hs
    exact hj (Finset.mem_image.mpr ⟨s,hs,hval⟩)
  simp [repeatProbability, hm, repeatCount, he]

theorem probability_empty (pop : Finset α) (stat : Finset α → ℕ) (j : ℕ) :
    repeatProbability pop 0 stat j = some (if stat ∅ = j then 1 else 0) := by
  by_cases hj : stat ∅ = j <;> simp [repeatProbability, repeatCount, Finset.filter_singleton, hj]

theorem probability_full (pop : Finset α) (stat : Finset α → ℕ) (j : ℕ) :
    repeatProbability pop pop.card stat j = some (if stat pop = j then 1 else 0) := by
  by_cases hj : stat pop = j <;> simp [repeatProbability, repeatCount, Finset.filter_singleton, hj]

end RepeatLaw

namespace TwoDraws

open Finset

variable {α : Type*} [DecidableEq α]

/-- Nonempty fibers are represented by their disjoint sets of elements. -/
def support (F : Finset (Finset α)) := F.biUnion id

def blocksOf (F : Finset (Finset α)) (k : ℕ) := F.filter (fun b => b.card = k)

/-- All unordered draws of two distinct population elements. -/
def pairs (F : Finset (Finset α)) := (support F).powersetCard 2

/-- A label repeats exactly when the two selected elements belong to one fiber. -/
def repeats (F : Finset (Finset α)) :=
  (pairs F).filter (fun s => ∃ b ∈ F, s ⊆ b)

theorem repeats_eq_doubletons (F : Finset (Finset α))
    (hsize : ∀ b ∈ F, b.card = 1 ∨ b.card = 2) :
    repeats F = blocksOf F 2 := by
  ext s
  constructor
  · intro hs
    obtain ⟨hp, b, hb, hsub⟩ := mem_filter.mp hs
    have hc := (mem_powersetCard.mp hp).2
    have he : s = b := eq_of_subset_of_card_le hsub (by
      rcases hsize b hb with h | h <;> omega)
    subst b
    exact mem_filter.mpr ⟨hb, hc⟩
  · intro hs
    obtain ⟨hb, hc⟩ := mem_filter.mp hs
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨?_, hc⟩, s, hb, Subset.rfl⟩
    intro a ha
    exact mem_biUnion.mpr ⟨s, hb, ha⟩

theorem support_card (F : Finset (Finset α))
    (hdisj : (F : Set (Finset α)).PairwiseDisjoint id)
    (hsize : ∀ b ∈ F, b.card = 1 ∨ b.card = 2) :
    (support F).card = (blocksOf F 1).card + 2 * (blocksOf F 2).card := by
  calc
    (support F).card = ∑ b ∈ F, b.card := Finset.card_biUnion hdisj
    _ = ∑ b ∈ F, ((if b.card = 1 then 1 else 0) +
        (if b.card = 2 then 2 else 0)) := by
      apply sum_congr rfl
      intro b hb
      rcases hsize b hb with h | h <;> simp [h]
    _ = (blocksOf F 1).card + 2 * (blocksOf F 2).card := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter]
      simp [blocksOf, Nat.mul_comm]

/-- The uniform two-subset probability, applicable when the population has at least two elements. -/
def probability (F : Finset (Finset α)) : ℚ := (repeats F).card / ((pairs F).card : ℚ)

theorem two_draw_probability (F : Finset (Finset α))
    (hdisj : (F : Set (Finset α)).PairwiseDisjoint id)
    (hsize : ∀ b ∈ F, b.card = 1 ∨ b.card = 2) :
    probability F = ((blocksOf F 2).card : ℚ) /
      (((blocksOf F 1).card + 2 * (blocksOf F 2).card).choose 2 : ℚ) := by
  unfold probability pairs
  rw [repeats_eq_doubletons F hsize, card_powersetCard, support_card F hdisj hsize]

private theorem twice_choose_two (n : ℕ) :
    n.choose 2 * 2 = n * (n - 1) := by
  cases n with
  | zero => decide
  | succ k =>
    simpa [Nat.choose_one_right] using (Nat.add_one_mul_choose_eq k 1).symm

theorem no_singletons (F : Finset (Finset α)) (r : ℕ)
    (hdisj : (F : Set (Finset α)).PairwiseDisjoint id)
    (hsize : ∀ b ∈ F, b.card = 1 ∨ b.card = 2)
    (hT : (blocksOf F 1).card = 0)
    (hr : r = 2 * (blocksOf F 2).card + 1) (hr3 : 3 ≤ r) :
    probability F = 1 / ((r - 2 : ℕ) : ℚ) := by
  rw [two_draw_probability F hdisj hsize, hT, Nat.zero_add]
  let u := (blocksOf F 2).card
  change (u : ℚ) / ((2 * u).choose 2 : ℚ) = 1 / ((r - 2 : ℕ) : ℚ)
  change r = 2 * u + 1 at hr
  have hA : (2 * u).choose 2 ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hB : r - 2 ≠ 0 := by omega
  apply (div_eq_div_iff (by exact_mod_cast hA) (by exact_mod_cast hB)).mpr
  rw [one_mul]
  have he := twice_choose_two (2 * u)
  rw [show 2*u-1 = r-2 by omega] at he
  exact_mod_cast (show u * (r-2) = (2*u).choose 2 by nlinarith)

theorem one_singleton (F : Finset (Finset α)) (r : ℕ)
    (hdisj : (F : Set (Finset α)).PairwiseDisjoint id)
    (hsize : ∀ b ∈ F, b.card = 1 ∨ b.card = 2)
    (hT : (blocksOf F 1).card = 1)
    (hr : r = 2 * (blocksOf F 2).card + 1) (hr3 : 3 ≤ r) :
    probability F = 1 / (r : ℚ) := by
  rw [two_draw_probability F hdisj hsize, hT, Nat.add_comm, ← hr]
  let u := (blocksOf F 2).card
  change (u : ℚ) / (r.choose 2 : ℚ) = 1 / (r : ℚ)
  change r = 2 * u + 1 at hr
  have hA : r.choose 2 ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hB : r ≠ 0 := by omega
  apply (div_eq_div_iff (by exact_mod_cast hA) (by exact_mod_cast hB)).mpr
  rw [one_mul]
  have he := twice_choose_two r
  rw [show r-1 = 2*u by omega] at he
  exact_mod_cast (show u * r = r.choose 2 by nlinarith)

/-- Two singleton and two doubleton labels on six actual elements. -/
def mixed : Finset (Finset ℕ) := {{0}, {1}, {2,3}, {4,5}}

example : (repeats mixed).card = 2 ∧ (pairs mixed).card = 15 ∧ probability mixed = 2/15 := by
  have hn : (repeats mixed).card = 2 := by decide
  have hd : (pairs mixed).card = 15 := by decide
  exact ⟨hn, hd, by norm_num [probability, hn, hd]⟩

end TwoDraws

