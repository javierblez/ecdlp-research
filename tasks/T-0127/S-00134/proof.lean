import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

namespace AffineSharpness

open scoped BigOperators

def restrictedSum {K : Type*} [AddCommMonoid K] (s : Finset K) : K :=
  ∑ x ∈ s, x

def RestrictedSidon {K : Type*} [AddCommMonoid K] (s : Finset K) : Prop :=
  Set.InjOn restrictedSum (↑(s.powersetCard 2) : Set (Finset K))

private def excluded {K : Type*} [Field K] [DecidableEq K] (s : Finset K) : Finset K :=
  s ∪ (s.powersetCard 3).biUnion fun t => t.image fun a => restrictedSum t - 2 * a

private theorem excluded_card_le {K : Type*} [Field K] [DecidableEq K] (s : Finset K) :
    (excluded s).card ≤ s.card + 3 * s.card.choose 3 := by
  let family (t : Finset K) := t.image fun a => restrictedSum t - 2 * a
  have hfamily (t : Finset K) (ht : t ∈ s.powersetCard 3) : (family t).card ≤ 3 := by
    exact Finset.card_image_le.trans (Finset.mem_powersetCard.mp ht).2.le
  calc
    (excluded s).card ≤ s.card + ((s.powersetCard 3).biUnion family).card :=
      Finset.card_union_le _ _
    _ ≤ s.card + (s.powersetCard 3).card * 3 :=
      Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _ hfamily) _
    _ = s.card + 3 * s.card.choose 3 := by rw [Finset.card_powersetCard, Nat.mul_comm]

/-- A two-element set containing `x` contains a unique other element. -/
private theorem pair_of_mem {K : Type*} [DecidableEq K] {u : Finset K} {x : K}
    (hu : u.card = 2) (hx : x ∈ u) : ∃ a ∈ u, x ≠ a ∧ u = {x, a} := by
  have hcard : (u.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx, hu]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have hmem : a ∈ u.erase x := by simp [ha]
  exact ⟨a, (Finset.mem_erase.mp hmem).2, (Finset.mem_erase.mp hmem).1.symm,
    by rw [← ha, Finset.insert_erase hx]⟩

private theorem restrictedSum_pair {K : Type*} [AddCommMonoid K] [DecidableEq K]
    {x a : K} (hne : x ≠ a) : restrictedSum ({x, a} : Finset K) = x + a := by
  simp [restrictedSum, Finset.sum_insert, hne]

private theorem absent_of_not_excluded {K : Type*} [Field K] [DecidableEq K]
    {s : Finset K} {x : K} (hx : x ∉ excluded s) : x ∉ s :=
  fun hxs => hx (Finset.mem_union.mpr (Or.inl hxs))

/-- A new pair and an old pair cannot agree unless the new value was excluded. -/
private theorem no_mixed_collision {K : Type*} [Field K] [DecidableEq K]
    {s v : Finset K} {x a : K} (hx : x ∉ excluded s) (ha : a ∈ s)
    (hv : v ∈ s.powersetCard 2) (heq : x + a = restrictedSum v) : False := by
  obtain ⟨hvs, hvc⟩ := Finset.mem_powersetCard.mp hv
  have hav : a ∉ v := by
    intro hav
    obtain ⟨b, hb, hab, hs⟩ := pair_of_mem hvc hav
    have hsum : restrictedSum v = b + a := by rw [hs, restrictedSum_pair hab, add_comm]
    have hxb := add_right_cancel (heq.trans hsum)
    exact absent_of_not_excluded hx (hxb ▸ hvs hb)
  let t := insert a v
  have ht : t ∈ s.powersetCard 3 := Finset.mem_powersetCard.mpr
    ⟨Finset.insert_subset_iff.mpr ⟨ha, hvs⟩, by rw [Finset.card_insert_of_notMem hav, hvc]⟩
  have hsum : restrictedSum t = a + restrictedSum v := Finset.sum_insert hav
  have he : restrictedSum t - 2 * a = x := by rw [hsum, ← heq]; ring
  exact hx (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
    ⟨t, ht, Finset.mem_image.mpr ⟨a, Finset.mem_insert_self _ _, he⟩⟩)))

private theorem subset_of_absent {K : Type*} [DecidableEq K] {s u : Finset K} {x : K}
    (hu : u ⊆ insert x s) (hx : x ∉ u) : u ⊆ s := by
  intro y hy
  rcases Finset.mem_insert.mp (hu hy) with h | h
  · subst y
    exact (hx hy).elim
  · exact h

private theorem old_of_other {K : Type*} [DecidableEq K] {s u : Finset K} {x a : K}
    (hu : u ⊆ insert x s) (ha : a ∈ u) (hne : x ≠ a) : a ∈ s :=
  (Finset.mem_insert.mp (hu ha)).resolve_left hne.symm

private theorem sidon_insert {K : Type*} [Field K] [DecidableEq K]
    {s : Finset K} {x : K} (hs : RestrictedSidon s) (hx : x ∉ excluded s) :
    RestrictedSidon (insert x s) := by
  intro u hu v hv heq
  change u ∈ (insert x s).powersetCard 2 at hu
  change v ∈ (insert x s).powersetCard 2 at hv
  obtain ⟨hus, huc⟩ := Finset.mem_powersetCard.mp hu
  obtain ⟨hvs, hvc⟩ := Finset.mem_powersetCard.mp hv
  by_cases hxu : x ∈ u
  · obtain ⟨a, ha, hxa, hU⟩ := pair_of_mem huc hxu
    have has := old_of_other hus ha hxa
    have hsumu : restrictedSum u = x + a := by rw [hU, restrictedSum_pair hxa]
    by_cases hxv : x ∈ v
    · obtain ⟨b, _, hxb, hV⟩ := pair_of_mem hvc hxv
      have hsumv : restrictedSum v = x + b := by rw [hV, restrictedSum_pair hxb]
      have hab := add_left_cancel (hsumu.symm.trans (heq.trans hsumv))
      rw [hU, hV, hab]
    · exact (no_mixed_collision hx has
        (Finset.mem_powersetCard.mpr ⟨subset_of_absent hvs hxv, hvc⟩)
        (hsumu.symm.trans heq)).elim
  · by_cases hxv : x ∈ v
    · obtain ⟨b, hb, hxb, hV⟩ := pair_of_mem hvc hxv
      have hbs := old_of_other hvs hb hxb
      have hsumv : restrictedSum v = x + b := by rw [hV, restrictedSum_pair hxb]
      exact (no_mixed_collision hx hbs
        (Finset.mem_powersetCard.mpr ⟨subset_of_absent hus hxu, huc⟩)
        (hsumv.symm.trans heq.symm)).elim
    · exact hs (Finset.mem_powersetCard.mpr ⟨subset_of_absent hus hxu, huc⟩)
        (Finset.mem_powersetCard.mpr ⟨subset_of_absent hvs hxv, hvc⟩) heq

/-- Greedy construction of a family whose sums of distinct unordered pairs are distinct. -/
theorem exists_sidon {K : Type*} [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (h : (q - 1) + 3 * (q - 1).choose 3 < Fintype.card K) :
    ∃ s : Finset K, s.card = q ∧ RestrictedSidon s := by
  induction q with
  | zero =>
    refine ⟨∅, rfl, ?_⟩
    intro u hu
    change u ∈ (∅ : Finset K).powersetCard 2 at hu
    have hcard := (Finset.mem_powersetCard.mp hu).2
    have hempty := Finset.subset_empty.mp (Finset.mem_powersetCard.mp hu).1
    simp [hempty] at hcard
  | succ q ih =>
    have hq : q + 3 * q.choose 3 < Fintype.card K := by simpa using h
    have hprev : (q - 1) + 3 * (q - 1).choose 3 < Fintype.card K :=
      lt_of_le_of_lt (Nat.add_le_add (Nat.sub_le _ _)
        (Nat.mul_le_mul_left _ (Nat.choose_le_choose 3 (Nat.sub_le _ _)))) hq
    obtain ⟨s, hsc, hs⟩ := ih hprev
    have hex : (excluded s).card < (Finset.univ : Finset K).card := by
      simpa [hsc] using (excluded_card_le s).trans_lt (by simpa [hsc] using hq)
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hex
    exact ⟨insert x s, by rw [Finset.card_insert_of_notMem (absent_of_not_excluded hx), hsc],
      sidon_insert hs hx⟩

variable {K : Type*} [Field K]

/-- The affine form of slope a, with intercept a squared. -/
def affineFamily {s : Finset K} (a : {x : K // x ∈ s}) (x : K) : K :=
  a.val ^ 2 + a.val * x

/-- The two forms collide exactly at the negative of the sum of their slopes. -/
theorem affine_collision_iff {a b x : K} (hab : a ≠ b) :
    a ^ 2 + a * x = b ^ 2 + b * x ↔ x = -(a + b) := by
  constructor
  · intro h
    have hprod : (a - b) * (x + (a + b)) = 0 := by linear_combination h
    have hsum : x + (a + b) = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hab)
    linear_combination hsum
  · intro h
    rw [h]
    ring

/-- Inputs where two distinctly indexed affine forms agree. -/
def collisionSet (s : Finset K) : Set K :=
  {x | ∃ a b : {y : K // y ∈ s},
    a ≠ b ∧ affineFamily a x = affineFamily b x}

/-- A finite representative consisting of all negated sums of two distinct slopes. -/
noncomputable def collisionPoints (s : Finset K) : Finset K := by
  classical
  exact (s.powersetCard 2).image fun t => -restrictedSum t

theorem collisionSet_eq (s : Finset K) : collisionSet s = (collisionPoints s : Set K) := by
  classical
  ext x
  constructor
  · rintro ⟨a, b, hab, he⟩
    have hv : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    refine Finset.mem_image.mpr ⟨{a.val, b.val}, ?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact a.property
        · exact b.property
      · simp [hv]
    · rw [restrictedSum_pair hv]
      exact ((affine_collision_iff hv).mp he).symm
  · intro hx
    obtain ⟨pair, hp, he⟩ := Finset.mem_image.mp hx
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha : a ∈ s := hsub (by simp)
    have hb : b ∈ s := hsub (by simp)
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, (fun h => hab (congrArg Subtype.val h)), ?_⟩
    exact (affine_collision_iff hab).mpr (by simpa [restrictedSum_pair hab] using he.symm)

/-- For a restricted Sidon set each unordered pair yields its own collision point. -/
theorem collisionPoints_card {s : Finset K} (hs : RestrictedSidon s) :
    (collisionPoints s).card = s.card.choose 2 := by
  classical
  have hinj : Set.InjOn (fun t : Finset K => -restrictedSum t)
      (↑(s.powersetCard 2) : Set (Finset K)) := by
    intro a ha b hb he
    exact hs ha hb (neg_inj.mp he)
  rw [collisionPoints, Finset.card_image_of_injOn hinj, Finset.card_powersetCard]


/-- Different slopes give different affine functions. -/
theorem affineFamily_injective (s : Finset K) : Function.Injective (affineFamily (s := s)) := by
  intro a b hab
  apply Subtype.ext
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  unfold affineFamily at h0 h1
  simp only [mul_zero, add_zero] at h0
  simp only [mul_one] at h1
  rw [h0] at h1
  exact add_left_cancel h1

/-- Under the stated field-size condition the affine collision bound is attained. -/
theorem exists_attaining_affine_family [Fintype K] [DecidableEq K] (q : ℕ)
    (h : (q - 1) + 3 * (q - 1).choose 3 < Fintype.card K) :
    ∃ s : Finset K, s.card = q ∧ Function.Injective (affineFamily (s := s)) ∧
      (collisionPoints s).card = q.choose 2 := by
  obtain ⟨s, hsc, hs⟩ := exists_sidon (K := K) q h
  exact ⟨s, hsc, affineFamily_injective s, by simpa only [hsc] using collisionPoints_card hs⟩

end AffineSharpness
