import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RationalLeaf

/-- Increasing pairs of selected labels having the same residue. -/
def equalPairs (p : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun z => z.1 < z.2 ∧ z.1 % p = z.2 % p

private theorem quotient_cases {q : ℕ} (hq : q < 2) : q = 0 ∨ q = 1 := by omega

theorem ordered_same_remainder_endpoints {p a b : ℕ}
    (hb : b < 2 * p) (hab : a < b) (hmod : a % p = b % p) :
    b = a + p ∧ a < p ∧ p ≤ b := by
  have hp : 0 < p := by omega
  have haq : a / p < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
  have hbq : b / p < 2 := (Nat.div_lt_iff_lt_mul hp).2 hb
  have hadecomp := Nat.mod_add_div a p
  have hbdecomp := Nat.mod_add_div b p
  have hacases := quotient_cases haq
  have hbcases := quotient_cases hbq
  rcases hacases with ha | ha <;> rcases hbcases with hb | hb <;>
    rw [ha] at hadecomp <;> rw [hb] at hbdecomp <;> omega

theorem equalPairs_double_card_le {p r : ℕ} (S : Finset ℕ)
    (hr : r - 1 < 2 * p) (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ r - 1) :
    2 * (equalPairs p S).card ≤ S.card := by
  let pairs := equalPairs p S
  let lower := pairs.image Prod.fst
  let upper := pairs.image Prod.snd
  have hmem {z : ℕ × ℕ} (hz : z ∈ pairs) : z.1 ∈ S ∧ z.2 ∈ S := by
    change z ∈ equalPairs p S at hz
    exact Finset.mem_product.mp (Finset.mem_filter.mp hz).1
  have hshape {z : ℕ × ℕ} (hz : z ∈ pairs) :
      z.2 = z.1 + p ∧ z.1 < p ∧ p ≤ z.2 := by
    change z ∈ equalPairs p S at hz
    obtain ⟨_, hlt, hmodeq⟩ := Finset.mem_filter.mp hz
    exact ordered_same_remainder_endpoints
      (lt_of_le_of_lt (hS z.2 (hmem hz).2).2 hr) hlt hmodeq
  have hlower_card : lower.card = pairs.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb heq
    exact Prod.ext heq (by have ha' := (hshape ha).1; have hb' := (hshape hb).1; omega)
  have hupper_card : upper.card = pairs.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb heq
    exact Prod.ext (by have ha' := (hshape ha).1; have hb' := (hshape hb).1; omega) heq
  have hlower_sub : lower ⊆ S := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    exact (hmem ha).1
  have hupper_sub : upper ⊆ S := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    exact (hmem ha).2
  have hdisjoint : Disjoint lower upper := by
    apply Finset.disjoint_left.mpr
    intro n hnlo hnup
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hnlo
    obtain ⟨b, hb, hem⟩ := Finset.mem_image.mp hnup
    have hlo := (hshape ha).2.1
    have hup := (hshape hb).2.2
    omega
  have hcard := Finset.card_le_card (Finset.union_subset hlower_sub hupper_sub)
  rw [Finset.card_union_of_disjoint hdisjoint, hlower_card, hupper_card] at hcard
  change 2 * pairs.card ≤ S.card
  omega

end RationalLeaf


open scoped BigOperators

namespace RationalLeaf

/-- Bound the number of unordered pairs in one successful leaf, charging
equal-residue pairs separately. The geometric input is a hypothesis. -/
def PerLeafPairBound (shifts occupancy collisions degree : ℕ) : Prop :=
  occupancy.choose 2 ≤ collisions + 2 * shifts * degree

theorem twice_choose_two_add (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change 2 * (n + 1).choose (1 + 1) + (n + 1) = (n + 1) ^ 2
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
      nlinarith only [ih]

theorem one_leaf_squared {shifts occupancy collisions degree : ℕ}
    (h : PerLeafPairBound shifts occupancy collisions degree) :
    occupancy ^ 2 ≤ occupancy + 2 * collisions + 4 * shifts * degree := by
  unfold PerLeafPairBound at h
  nlinarith only [twice_choose_two_add occupancy, h]

theorem total_degree_bound {ι : Type*} (leaves : Finset ι) (shifts : ℕ)
    (size collisions degree : ι → ℕ)
    (bounds : ∀ i ∈ leaves, PerLeafPairBound shifts (size i) (collisions i) (degree i)) :
    (∑ i ∈ leaves, size i) ^ 2 ≤
      leaves.card * (∑ i ∈ leaves, size i) + 2 * leaves.card * (∑ i ∈ leaves, collisions i) +
        4 * leaves.card * shifts * (∑ i ∈ leaves, degree i) := by
  have hsum : (∑ i ∈ leaves, size i ^ 2) ≤
      ∑ i ∈ leaves, (size i + 2 * collisions i + 4 * shifts * degree i) :=
    Finset.sum_le_sum fun i hi => one_leaf_squared (bounds i hi)
  have hcauchy : (∑ i ∈ leaves, size i) ^ 2 ≤ leaves.card * ∑ i ∈ leaves, size i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) leaves 1 size
  refine hcauchy.trans ((Nat.mul_le_mul_left leaves.card hsum).trans_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem common_degree_bound {ι : Type*} (leaves : Finset ι) (shifts : ℕ)
    (size collisions degree : ι → ℕ) (cap : ℕ)
    (bounds : ∀ i ∈ leaves, PerLeafPairBound shifts (size i) (collisions i) (degree i))
    (hcap : ∀ i ∈ leaves, degree i ≤ cap) :
    (∑ i ∈ leaves, size i) ^ 2 ≤
      leaves.card * (∑ i ∈ leaves, size i) + 2 * leaves.card * (∑ i ∈ leaves, collisions i) +
        4 * leaves.card ^ 2 * shifts * cap := by
  have hsum : (∑ i ∈ leaves, degree i) ≤ leaves.card * cap := by
    calc
      _ ≤ ∑ _i ∈ leaves, cap := Finset.sum_le_sum hcap
      _ = _ := by simp
  have hdegree := Nat.mul_le_mul_left (4 * leaves.card * shifts) hsum
  nlinarith only [total_degree_bound leaves shifts size collisions degree bounds, hdegree]

theorem dense_matching_degree_bound {ι : Type*} (leaves : Finset ι) (shifts : ℕ)
    (size collisions degree : ι → ℕ) (cap : ℕ)
    (bounds : ∀ i ∈ leaves, PerLeafPairBound shifts (size i) (collisions i) (degree i))
    (hcap : ∀ i ∈ leaves, degree i ≤ cap)
    (hmatching : ∀ i ∈ leaves, 2 * collisions i ≤ size i)
    (hdense : 4 * leaves.card ≤ ∑ i ∈ leaves, size i) :
    (∑ i ∈ leaves, size i) ^ 2 ≤ 8 * leaves.card ^ 2 * shifts * cap := by
  have hsum := Finset.sum_le_sum hmatching
  rw [← Finset.mul_sum] at hsum
  have hci := Nat.mul_le_mul_left leaves.card hsum
  have hdi := Nat.mul_le_mul_right (∑ i ∈ leaves, size i) hdense
  nlinarith only [common_degree_bound leaves shifts size collisions degree cap bounds hcap, hci, hdi]

theorem singleton_pair_bound (shifts : ℕ) : PerLeafPairBound shifts 1 0 0 := by
  simp [PerLeafPairBound]

theorem two_equal_labels_pair_bound (shifts : ℕ) : PerLeafPairBound shifts 2 1 0 := by
  simp [PerLeafPairBound]

end RationalLeaf

namespace RationalLeaf

structure LabelPartition (ι : Type*) where
  leaves : Finset ι
  labelSet : ι → Finset ℕ
  nonempty : ∀ i ∈ leaves, (labelSet i).Nonempty
  disjoint : (leaves : Set ι).PairwiseDisjoint labelSet

def LabelPartition.successful {ι : Type*} (P : LabelPartition ι) : Finset ℕ :=
  P.leaves.biUnion P.labelSet

theorem LabelPartition.successful_card {ι : Type*} (P : LabelPartition ι) :
    P.successful.card = ∑ i ∈ P.leaves, (P.labelSet i).card :=
  Finset.card_biUnion P.disjoint

/-- Positive shifts whose residue is nonzero. -/
def activeShifts (p r : ℕ) : Finset ℕ :=
  (Finset.range r).filter fun a => a ≠ 0 ∧ a % p ≠ 0

theorem finite_label_tradeoff {ι : Type*} (P : LabelPartition ι) (p r : ℕ) (degree : ι → ℕ)
    (hgeometry : ∀ i ∈ P.leaves, PerLeafPairBound (activeShifts p r).card
      (P.labelSet i).card (equalPairs p (P.labelSet i)).card (degree i)) :
    P.successful.card ^ 2 ≤ P.leaves.card * P.successful.card +
      2 * P.leaves.card * (∑ i ∈ P.leaves, (equalPairs p (P.labelSet i)).card) +
      4 * P.leaves.card * (activeShifts p r).card * (∑ i ∈ P.leaves, degree i) := by
  rw [P.successful_card]
  exact total_degree_bound P.leaves _ _ _ degree hgeometry

theorem finite_label_dense_cap {ι : Type*} (P : LabelPartition ι) {p r : ℕ}
    (degree : ι → ℕ) (cap : ℕ) (hr : r - 1 < 2 * p)
    (hlabels : ∀ i ∈ P.leaves, ∀ n ∈ P.labelSet i, 1 ≤ n ∧ n ≤ r - 1)
    (hgeometry : ∀ i ∈ P.leaves, PerLeafPairBound (activeShifts p r).card
      (P.labelSet i).card (equalPairs p (P.labelSet i)).card (degree i))
    (hcap : ∀ i ∈ P.leaves, degree i ≤ cap)
    (hdense : 4 * P.leaves.card ≤ P.successful.card) :
    P.successful.card ^ 2 ≤ 8 * P.leaves.card ^ 2 * (activeShifts p r).card * cap := by
  rw [P.successful_card] at hdense ⊢
  exact dense_matching_degree_bound P.leaves _ _ _ degree cap hgeometry hcap
    (fun i hi => equalPairs_double_card_le _ hr (hlabels i hi)) hdense

theorem actual_singleton_zero_degree (p r a : ℕ) :
    PerLeafPairBound (activeShifts p r).card ({a} : Finset ℕ).card (equalPairs p {a}).card 0 := by
  unfold PerLeafPairBound
  simp

theorem actual_colliding_pair_zero_degree :
    PerLeafPairBound (activeShifts 5 7).card ({1, 6} : Finset ℕ).card (equalPairs 5 {1, 6}).card 0 := by
  unfold PerLeafPairBound
  decide

end RationalLeaf

