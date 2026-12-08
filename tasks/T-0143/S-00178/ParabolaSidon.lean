import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace ParabolaSidon

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The two coordinates along `1` and `t` have trivial kernel. -/
def CoordinateIndependent (t : K) : Prop :=
  ∀ a b : F, algebraMap F K a + t * algebraMap F K b = 0 → a = 0 ∧ b = 0

/-- The two coordinates are independent when `t` lies outside the base field. -/
theorem coordinateIndependent_of_notMem_range (t : K)
    (ht : t ∉ Set.range (algebraMap F K)) : CoordinateIndependent (F := F) t := by
  have map_ne_zero {a : F} (ha : a ≠ 0) : algebraMap F K a ≠ 0 := by
    intro h
    have hmul := congrArg (algebraMap F K) (mul_inv_cancel₀ ha)
    rw [map_mul, map_one, h, zero_mul] at hmul
    exact zero_ne_one hmul
  intro a b hab
  by_cases hb : b = 0
  · refine ⟨?_, hb⟩
    have ha : algebraMap F K a = 0 := by simpa only [hb, map_zero, mul_zero, add_zero] using hab
    by_contra h
    exact map_ne_zero h ha
  · exfalso
    apply ht
    refine ⟨-a / b, ?_⟩
    rw [map_div₀, map_neg, div_eq_iff (map_ne_zero hb)]
    calc
      -algebraMap F K a = -algebraMap F K a + 0 := (add_zero _).symm
      _ = -algebraMap F K a + (algebraMap F K a + t * algebraMap F K b) := by rw [hab]
      _ = t * algebraMap F K b := by ring

/-- The parabola expressed in the two coordinates of the extension field. -/
def parabola (t : K) (x : F) : K := algebraMap F K x + t * algebraMap F K (x ^ 2)

theorem parabola_injective (t : K) (hcoords : CoordinateIndependent (F := F) t) :
    Function.Injective (parabola (F := F) t) := by
  intro x y heq
  have hz : algebraMap F K (x - y) + t * algebraMap F K (x ^ 2 - y ^ 2) = 0 := by
    simp only [map_sub]
    calc
      _ = parabola t x - parabola t y := by unfold parabola; ring
      _ = 0 := sub_eq_zero.mpr heq
  exact sub_eq_zero.mp (hcoords _ _ hz).1

/-- Equality of two parabola sums determines the summands up to order. -/
theorem pair_sum_eq_swap (t : K) (hcoords : CoordinateIndependent (F := F) t)
    (h2 : (2 : F) ≠ 0) {x y z w : F}
    (hsum : parabola t x + parabola t y = parabola t z + parabola t w) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  have hz : algebraMap F K ((x + y) - (z + w)) +
      t * algebraMap F K ((x ^ 2 + y ^ 2) - (z ^ 2 + w ^ 2)) = 0 := by
    simp only [map_sub, map_add]
    calc
      _ = (parabola t x + parabola t y) - (parabola t z + parabola t w) := by
        unfold parabola
        ring
      _ = 0 := sub_eq_zero.mpr hsum
  obtain ⟨hs, hss⟩ := hcoords _ _ hz
  have hsum' : x + y = z + w := sub_eq_zero.mp hs
  have hsq : x ^ 2 + y ^ 2 = z ^ 2 + w ^ 2 := sub_eq_zero.mp hss
  have hdouble : 2 * (x * y) = 2 * (z * w) := by
    calc
      2 * (x * y) = (x + y) ^ 2 - (x ^ 2 + y ^ 2) := by ring
      _ = (z + w) ^ 2 - (z ^ 2 + w ^ 2) := by rw [hsum', hsq]
      _ = 2 * (z * w) := by ring
  have hprod : x * y = z * w := mul_left_cancel₀ h2 hdouble
  have hfactor : (x - z) * (x - w) = 0 := by
    calc
      (x - z) * (x - w) = x ^ 2 - (z + w) * x + z * w := by ring
      _ = x ^ 2 - (x + y) * x + x * y := by rw [← hsum', ← hprod]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfactor with hxz | hxw
  · have hx : x = z := sub_eq_zero.mp hxz
    exact Or.inl ⟨hx, add_left_cancel (by simpa only [hx] using hsum')⟩
  · have hx : x = w := sub_eq_zero.mp hxw
    have hy : y = z := add_left_cancel (by simpa only [hx, add_comm z w] using hsum')
    exact Or.inr ⟨hx, hy⟩

end ParabolaSidon

open scoped BigOperators

namespace ECDLP

variable {I K : Type*} [CommRing K]

/-- An affine family in which the intercept is the square of the slope. -/
def sidonAffine (s : I → K) (x : I) (z : K) : K :=
  s x * z + (s x) ^ 2

/-- Different slopes give equal affine values exactly at the negative of their sum. -/
theorem sidonAffine_eq_iff [NoZeroDivisors K] (s : I → K) (hinj : Function.Injective s)
    {x y : I} (hxy : x ≠ y) (z : K) :
    sidonAffine s x z = sidonAffine s y z ↔ z = -(s x + s y) := by
  have hfactor : sidonAffine s x z - sidonAffine s y z = (s x - s y) * (z + (s x + s y)) := by
    unfold sidonAffine
    ring
  have hdiff : s x - s y ≠ 0 := sub_ne_zero.mpr (hinj.ne hxy)
  rw [← sub_eq_zero, hfactor, mul_eq_zero, eq_neg_iff_add_eq_zero]
  simp only [hdiff, false_or]

variable [Fintype I]

/-- Negatives of the restricted sums, formed by taking the sum over each two-element
set of indices. -/
noncomputable def sidonCollisionInputs (s : I → K) : Finset K := by
  classical
  exact ((Finset.univ : Finset I).powersetCard 2).image fun pair => -(∑ x ∈ pair, s x)

theorem mem_sidonCollisionInputs_iff_neg_sum (s : I → K) (z : K) :
    z ∈ sidonCollisionInputs s ↔ ∃ x y : I, x ≠ y ∧ z = -(s x + s y) := by
  classical
  rw [sidonCollisionInputs]
  constructor
  · intro hz
    obtain ⟨pair, hpair, hsum⟩ := Finset.mem_image.mp hz
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hpair).2
    exact ⟨x, y, hxy, by simpa only [Finset.sum_pair hxy] using hsum.symm⟩
  · rintro ⟨x, y, hxy, hz⟩
    refine Finset.mem_image.mpr ⟨{x, y}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_eq_two.mpr ⟨x, y, hxy, rfl⟩⟩, ?_⟩
    simpa only [Finset.sum_pair hxy] using hz.symm

theorem mem_sidonCollisionInputs [NoZeroDivisors K] (s : I → K)
    (hinj : Function.Injective s) (z : K) :
    z ∈ sidonCollisionInputs s ↔
      ∃ x y : I, x ≠ y ∧ sidonAffine s x z = sidonAffine s y z := by
  rw [mem_sidonCollisionInputs_iff_neg_sum]
  constructor
  · rintro ⟨x, y, hxy, hz⟩
    exact ⟨x, y, hxy, (sidonAffine_eq_iff s hinj hxy z).2 hz⟩
  · rintro ⟨x, y, hxy, hval⟩
    exact ⟨x, y, hxy, (sidonAffine_eq_iff s hinj hxy z).1 hval⟩

/-- When a restricted slope sum determines the unordered pair, the collision inputs
are counted by the two-element subsets of the index type. -/
theorem card_sidonCollisionInputs (s : I → K)
    (hsums : ∀ x y u v : I, x ≠ y → u ≠ v → s x + s y = s u + s v →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    (sidonCollisionInputs s).card = (Fintype.card I).choose 2 := by
  classical
  have hinj : Set.InjOn (fun pair : Finset I => -(∑ x ∈ pair, s x))
      ((Finset.univ : Finset I).powersetCard 2 : Set (Finset I)) := by
    intro p hp q hq hsum
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hq).2
    have h : s x + s y = s u + s v := by
      simpa only [Finset.sum_pair hxy, Finset.sum_pair huv] using neg_injective hsum
    rcases hsums x y u v hxy huv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.pair_comm _ _
  rw [sidonCollisionInputs, Finset.card_image_iff.mpr hinj, Finset.card_powersetCard, Finset.card_univ]

end ECDLP

namespace ParabolaSidon

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Fintype F]

theorem parabola_affine_collision_card (t : K) (ht : t ∉ Set.range (algebraMap F K))
    (h2 : (2 : F) ≠ 0) :
    (ECDLP.sidonCollisionInputs (parabola (F := F) t)).card = (Fintype.card F).choose 2 := by
  apply ECDLP.card_sidonCollisionInputs
  intro x y z w _ _ hs
  exact pair_sum_eq_swap t (coordinateIndependent_of_notMem_range t ht) h2 hs

end ParabolaSidon
