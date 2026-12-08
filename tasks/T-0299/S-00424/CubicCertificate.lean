import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Finset.Option
import Mathlib.Algebra.CubicDiscriminant

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Frobenius
/-! Classifying a separable short cubic by the action of the coordinate Frobenius
on three roots, then counting actual projective points over the prime field. -/

namespace CubicSign

variable {K : Type*} [Field K]

def vand (x y z : K) := (x-y)*(x-z)*(y-z)
def aa (x y z : K) := x*y+x*z+y*z
def bb (x y z : K) := -(x*y*z)

theorem disc_vand (x y z : K) (hs : x+y+z=0) :
    -4*(aa x y z)^3-27*(bb x y z)^2 = (vand x y z)^2 := by
  have hz : z = -(x+y) := by linear_combination hs
  rw [hz]
  unfold aa bb vand
  ring

theorem cubic_factor (x y z v : K) (hs : x+y+z=0) :
    v^3+aa x y z*v+bb x y z = (v-x)*(v-y)*(v-z) := by
  unfold aa bb
  linear_combination v^2*hs

def fixedSquare (F : K →+* K) (a : K) : Prop := ∃ w : K, F w = w ∧ w^2 = a

theorem square_iff_vand_fixed (F : K →+* K) (v : K) :
    fixedSquare F (v^2) ↔ F v = v := by
  constructor
  · rintro ⟨w, hw, hsq⟩
    have hmul : (w-v)*(w+v)=0 := by linear_combination hsq
    rcases mul_eq_zero.mp hmul with h | h
    · exact (sub_eq_zero.mp h) ▸ hw
    · have hneg : w = -v := by linear_combination h
      rw [hneg, map_neg, neg_inj] at hw
      exact hw
  · intro hv
    exact ⟨v,hv,rfl⟩

noncomputable def fixedCount (F : K →+* K) (x y z : K) : ℕ := by
  classical
  exact (if F x = x then 1 else 0) + (if F y=y then 1 else 0) +
    (if F z=z then 1 else 0)

theorem sign_and_count (F : K →+* K) (x y z : K)
    (hinj : Function.Injective F)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hs : x+y+z=0)
    (ha : F (aa x y z) = aa x y z) (hb : F (bb x y z) = bb x y z) :
    (F (vand x y z) = vand x y z ∧ (fixedCount F x y z = 0 ∨ fixedCount F x y z = 3)) ∨
    (F (vand x y z) = -(vand x y z) ∧ fixedCount F x y z = 1) := by
  classical
  have him (v : K) (hv : v=x ∨ v=y ∨ v=z) : F v=x ∨ F v=y ∨ F v=z := by
    have hzero : v^3 + aa x y z*v+bb x y z=0 := by
      rw [cubic_factor x y z v hs]
      rcases hv with rfl | rfl | rfl <;> simp
    have hm := congrArg F hzero
    simp only [map_add, map_mul, map_pow, map_zero, ha, hb] at hm
    rw [cubic_factor x y z (F v) hs] at hm
    simp only [mul_eq_zero, sub_eq_zero] at hm
    tauto
  have dxy : F x ≠ F y := fun hh => hxy (hinj hh)
  have dxz : F x ≠ F z := fun hh => hxz (hinj hh)
  have dyz : F y ≠ F z := fun hh => hyz (hinj hh)
  have hyx := Ne.symm hxy
  have hzx := Ne.symm hxz
  have hzy := Ne.symm hyz
  have ex := him x (Or.inl rfl)
  have ey := him y (Or.inr (Or.inl rfl))
  have ez := him z (Or.inr (Or.inr rfl))
  rcases ex with h1|h1|h1 <;> rcases ey with h2|h2|h2 <;> rcases ez with h3|h3|h3
  all_goals simp_all [fixedCount, vand]
  all_goals ring_nf

end CubicSign

namespace CubicSign
variable {K : Type*} [Field K]

theorem fixed_square_classifies (F : K →+* K) (x y z : K)
    (hinj : Function.Injective F) (h2 : (2:K)≠0)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hs : x+y+z=0)
    (ha : F (aa x y z) = aa x y z) (hb : F (bb x y z) = bb x y z) :
    (fixedSquare F (-4*(aa x y z)^3-27*(bb x y z)^2) ∧
        (fixedCount F x y z = 0 ∨ fixedCount F x y z = 3)) ∨
    (¬fixedSquare F (-4*(aa x y z)^3-27*(bb x y z)^2) ∧ fixedCount F x y z = 1) := by
  rw [disc_vand x y z hs, square_iff_vand_fixed]
  have vn : vand x y z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz)) (sub_ne_zero.mpr hyz)
  rcases sign_and_count F x y z hinj hxy hxz hyz hs ha hb with h | ⟨neg, one⟩
  · exact Or.inl h
  · right
    refine ⟨?_, one⟩
    intro pos
    have hz : (2:K)*vand x y z = 0 := by linear_combination pos.symm.trans neg
    exact (mul_ne_zero h2 vn) hz

theorem decide_from_parity (N T U : ℕ) (square : Prop)
    (hp : N=1+T+2*U)
    (h : (square ∧ (T=0 ∨ T=3)) ∨ (¬square ∧ T=1)) :
    (square ∧ N % 2 = 1 ↔ T=0) ∧ (square ∧ N % 2 = 0 ↔ T=3) ∧
    (¬ square ↔ T=1) ∧ (¬ square → N % 2=0) := by
  rcases h with ⟨hs, h0|h3⟩ | ⟨hs,h1⟩
  all_goals subst T; simp [hs, hp]
end CubicSign

namespace ShortCurveCount

open Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def cubic (a b x : K) := x^3 + a*x + b

def fiber (a b x : K) : Finset K := univ.filter (fun y => y^2 = cubic a b x)

def roots (a b : K) : Finset K := univ.filter (fun x => cubic a b x = 0)

def doubles (a b : K) : Finset K := univ.filter (fun x => (fiber a b x).card = 2)

/-- A finite projective short curve: the point at infinity, together with actual
affine pairs indexed first by their x-coordinate. -/
def points (a b : K) : Finset (Option (Σ _ : K, K)) :=
  (univ.sigma (fun x => fiber a b x)).insertNone

theorem fiber_at_root (a b x : K) (hr : cubic a b x = 0) : fiber a b x = {0} := by
  ext y
  simp [fiber, hr]

theorem fiber_through (a b x y : K) (hy : y ∈ fiber a b x) :
    fiber a b x = {y, -y} := by
  have hym : y^2 = cubic a b x := (mem_filter.mp hy).2
  ext z
  simp [fiber, ← hym, sq_eq_sq_iff_eq_or_eq_neg]

theorem fiber_count (h2 : (2 : K) ≠ 0) (a b x : K) :
    (fiber a b x).card =
      (if cubic a b x = 0 then 1 else 0) + (if (fiber a b x).card = 2 then 2 else 0) := by
  by_cases hr : cubic a b x = 0
  · simp [hr, fiber_at_root a b x hr]
  · by_cases he : (fiber a b x).Nonempty
    · obtain ⟨y, hy⟩ := he
      have hym := (mem_filter.mp hy).2
      have hy0 : y ≠ 0 := by
        intro hz
        subst y
        apply hr
        simpa using hym.symm
      have hdistinct : y ≠ -y := by
        intro h
        have hprod : (2 : K) * y = 0 := by
          rw [two_mul]
          exact eq_neg_iff_add_eq_zero.mp h
        exact hy0 ((mul_eq_zero.mp hprod).resolve_left h2)
      simp [fiber_through a b x y hy, hdistinct, hr]
    · simp [Finset.not_nonempty_iff_eq_empty.mp he, hr]

theorem projective_card (h2 : (2 : K) ≠ 0) (a b : K) :
    (points a b).card = 1 + (roots a b).card + 2 * (doubles a b).card := by
  unfold points
  rw [card_insertNone, card_sigma]
  calc
    (∑ x : K, (fiber a b x).card) + 1 =
        (∑ x : K, ((if cubic a b x = 0 then 1 else 0) +
          (if (fiber a b x).card = 2 then 2 else 0))) + 1 := by
          simp_rw [← fiber_count h2]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter]
      simp [roots, doubles, Nat.mul_comm, Nat.add_comm]
      omega

theorem parity (h2 : (2 : K) ≠ 0) (a b : K) :
    (points a b).card % 2 = (1 + (roots a b).card) % 2 := by
  rw [projective_card h2]
  omega

theorem odd_iff_no_root (h2 : (2 : K) ≠ 0) (a b : K)
    (hbranches : (roots a b).card = 0 ∨ (roots a b).card = 1 ∨ (roots a b).card = 3) :
    (points a b).card % 2 = 1 ↔ (roots a b).card = 0 := by
  rw [parity h2]
  omega

def discriminant (a b : K) := -4*a^3 - 27*b^2

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Irreducible branch: zero roots, square discriminant and five points. -/
example : (roots (3 : ZMod 5) 2).card = 0 ∧ (doubles (3 : ZMod 5) 2).card = 2 ∧
    (points (3 : ZMod 5) 2).card = 5 ∧ discriminant (3 : ZMod 5) 2 = 2^2 := by decide

/-- One-root branch: nonsquare discriminant and six points. -/
example : (roots (0 : ZMod 5) 1).card = 1 ∧ (doubles (0 : ZMod 5) 1).card = 2 ∧
    (points (0 : ZMod 5) 1).card = 6 ∧
    (∀ y : ZMod 5, y^2 ≠ discriminant (0 : ZMod 5) 1) := by decide

/-- Split branch: three roots, square discriminant and twelve points. -/
example : (roots (0 : ZMod 7) 1).card = 3 ∧ (doubles (0 : ZMod 7) 1).card = 4 ∧
    (points (0 : ZMod 7) 1).card = 12 ∧ discriminant (0 : ZMod 7) 1 = 1^2 := by decide

/-- SEC 2 secp256k1 constants. The order here is the documented full order
(subgroup order times public cofactor one). Only its parity is computed. -/
def secpP : ℕ := 2^256 - 2^32 - 977

/-- The published full order ends with byte 0x41 (65). Its high bytes do not affect parity. -/
theorem secp_order_odd (highBytes : ℕ) : (256*highBytes + 65) % 2 = 1 := by omega

end ShortCurveCount

namespace CubicDescent

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]

/-- Every element of the prime field is a natural-number cast, so Frobenius fixes its image. -/
theorem fixes_base (u : ZMod p) :
    frobenius K p (algebraMap (ZMod p) K u) = algebraMap (ZMod p) K u := by
  rw [← ZMod.natCast_zmod_val u]
  simp only [map_natCast]

/-- The prime field already supplies all p possible roots of X^p-X. -/
theorem fixed_iff_base (v : K) :
    frobenius K p v = v ↔ ∃ u : ZMod p, algebraMap (ZMod p) K u = v := by
  classical
  constructor
  · intro hv
    let I := Finset.univ.image (algebraMap (ZMod p) K)
    have hcard : I.card = p := by
      simp [I, Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective, ZMod.card]
    suffices h : v ∈ I by
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp h
      exact ⟨u,hu⟩
    by_contra hn
    let f : Polynomial K := Polynomial.X ^ p - Polynomial.X
    have hdeg : f.natDegree = p := Polynomial.natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt
    have hne : f ≠ 0 := by
      intro hz
      have h := (Fact.out : p.Prime).ne_zero
      simp [hz] at hdeg
      exact h hdeg.symm
    have hs : (insert v I).val ⊆ f.roots := by
      intro w hw
      have hw' : w ∈ insert v I := hw
      have hfix : frobenius K p w = w := by
        rcases Finset.mem_insert.mp hw' with rfl | hwI
        · exact hv
        · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hwI
          exact fixes_base u
      refine Polynomial.mem_roots'.mpr ⟨hne,?_⟩
      change (Polynomial.eval w (Polynomial.X ^ p - Polynomial.X)) = 0
      simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        using (show w ^ p = w from hfix)
    have hmax := Polynomial.card_le_degree_of_subset_roots hs
    rw [Finset.card_insert_of_notMem hn, hcard, hdeg] at hmax
    omega
  · rintro ⟨u,rfl⟩
    exact fixes_base u

theorem fixedSquare_iff_base_square (d : ZMod p) :
    CubicSign.fixedSquare (frobenius K p) (algebraMap (ZMod p) K d) ↔
      ∃ s : ZMod p, s^2 = d := by
  constructor
  · rintro ⟨w,hw,hwd⟩
    obtain ⟨s,rfl⟩ := (fixed_iff_base w).mp hw
    refine ⟨s,(algebraMap (ZMod p) K).injective ?_⟩
    rwa [map_pow]
  · rintro ⟨s,rfl⟩
    exact ⟨algebraMap (ZMod p) K s,fixes_base s,(map_pow _ _ _).symm⟩

def baseRoots (a b : ZMod p) : Finset (ZMod p) :=
  Finset.univ.filter fun t => t^3 + a*t + b = 0

/-- If the short cubic splits into three distinct roots in K, the count of
its roots in the base field equals the number of fixed entries of that triple. -/
theorem baseRoots_card (a b : ZMod p) (x y z : K)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hs : x+y+z=0)
    (ha : algebraMap (ZMod p) K a = CubicSign.aa x y z)
    (hb : algebraMap (ZMod p) K b = CubicSign.bb x y z) :
    (baseRoots a b).card = CubicSign.fixedCount (frobenius K p) x y z := by
  classical
  let F := frobenius K p
  let S := ({x,y,z} : Finset K).filter (fun v => F v = v)
  have he : (baseRoots a b).image (algebraMap (ZMod p) K) = S := by
    ext v
    constructor
    · intro hv
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
      have hzero := congrArg (algebraMap (ZMod p) K) (Finset.mem_filter.mp ht).2
      simp only [map_add, map_mul, map_pow, map_zero, ha, hb] at hzero
      rw [CubicSign.cubic_factor x y z _ hs] at hzero
      simp only [mul_eq_zero, sub_eq_zero] at hzero
      refine Finset.mem_filter.mpr ⟨?_, fixes_base t⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · intro hv
      obtain ⟨htriple,hfixed⟩ := Finset.mem_filter.mp hv
      obtain ⟨t,ht⟩ := (fixed_iff_base v).mp hfixed
      refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,ht⟩
      apply (algebraMap (ZMod p) K).injective
      simp only [map_add, map_mul, map_pow, map_zero, ha, hb, ht]
      rw [CubicSign.cubic_factor x y z v hs]
      simp only [Finset.mem_insert, Finset.mem_singleton] at htriple
      rcases htriple with rfl | rfl | rfl <;> simp
  calc
    (baseRoots a b).card = ((baseRoots a b).image (algebraMap (ZMod p) K)).card :=
      (Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective).symm
    _ = S.card := congrArg Finset.card he
    _ = CubicSign.fixedCount (frobenius K p) x y z := by
      change (({x,y,z} : Finset K).filter (fun v => F v = v)).card = CubicSign.fixedCount F x y z
      by_cases ex : F x = x <;> by_cases ey : F y = y <;> by_cases ez : F z = z <;>
        simp [Finset.filter_insert, Finset.filter_singleton, CubicSign.fixedCount,
          ex,ey,ez,hxy,hxz,hyz]

end CubicDescent

namespace CubicSign
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]

/-- Classify the base polynomial using any splitting presentation. Its projective
order here is the cardinality of the actual finite point set over the base field. -/
theorem curve_criterion (a b : ZMod p) (h2 : (2 : ZMod p) ≠ 0) (x y z : K)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hs : x+y+z=0)
    (ha : algebraMap (ZMod p) K a = aa x y z)
    (hb : algebraMap (ZMod p) K b = bb x y z) :
    let S := ∃ s : ZMod p, s^2=ShortCurveCount.discriminant a b
    let N := (ShortCurveCount.points a b).card
    let T := (ShortCurveCount.roots a b).card
    ((S ∧ N % 2 = 1) ↔ T=0) ∧ ((S ∧ N % 2 = 0) ↔ T=3) ∧
      (¬S ↔ T=1) ∧ (¬S → N % 2=0) := by
  dsimp only
  have hh : (2 : K) ≠ 0 := by
    intro h
    apply h2
    apply (algebraMap (ZMod p) K).injective
    rw [show (algebraMap (ZMod p) K) (2 : ZMod p) = (2 : K) from map_natCast _ 2, map_zero]
    exact h
  have fa : frobenius K p (aa x y z) = aa x y z := by
    rw [← ha]; exact CubicDescent.fixes_base a
  have fb : frobenius K p (bb x y z) = bb x y z := by
    rw [← hb]; exact CubicDescent.fixes_base b
  have hc := fixed_square_classifies (frobenius K p) x y z (frobenius K p).injective
    hh hxy hxz hyz hs fa fb
  have hd : algebraMap (ZMod p) K (ShortCurveCount.discriminant a b) =
      -4*(aa x y z)^3-27*(bb x y z)^2 := by
    have h4 : algebraMap (ZMod p) K (4 : ZMod p) = (4 : K) := map_natCast _ 4
    have h27 : algebraMap (ZMod p) K (27 : ZMod p) = (27 : K) := map_natCast _ 27
    simp only [ShortCurveCount.discriminant, map_sub, map_neg, map_mul, map_pow, ha, hb, h4, h27]
  have hcard : (ShortCurveCount.roots a b).card = fixedCount (frobenius K p) x y z :=
    CubicDescent.baseRoots_card a b x y z hxy hxz hyz hs ha hb
  rw [← hd, CubicDescent.fixedSquare_iff_base_square, ← hcard] at hc
  exact decide_from_parity _ _ _ _ (ShortCurveCount.projective_card h2 a b) hc

end CubicSign

namespace ShortCubicPresentation

variable {k K : Type*} [Field k] [Field K]

def short (a b : k) : Cubic k := ⟨1, 0, a, b⟩

/-- Vieta coefficients and an evaluated factorization certifying that these are all roots. -/
def HasPresentation (a b : K) : Prop :=
  ∃ x y z : K, (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧ x+y+z=0 ∧
    x*y+x*z+y*z=a ∧ -(x*y*z)=b ∧
    ∀ v : K, v^3+a*v+b=(v-x)*(v-y)*(v-z)

theorem of_splits (φ : k →+* K) (a b : k) (hΔ : -4*a^3-27*b^2 ≠ 0)
    (hs : ((short a b).toPoly.map φ).Splits) : HasPresentation (φ a) (φ b) := by
  have ha : (short a b).a ≠ 0 := one_ne_zero
  obtain ⟨x, y, z, hr⟩ := (Cubic.splits_iff_roots_eq_three ha).mp hs
  have hD : (short a b).discr ≠ 0 := by
    simpa [Cubic.discr, short, neg_mul] using hΔ
  have hdistinct := (Cubic.discr_ne_zero_iff_roots_ne ha hr).mp hD
  have hsum : x+y+z=0 := by
    have h := Cubic.b_eq_three_roots ha hr
    change φ 0 = φ 1 * -(x+y+z) at h
    rw [map_zero, map_one, one_mul] at h
    exact neg_eq_zero.mp h.symm
  have hpa : x*y+x*z+y*z=φ a := by
    simpa [short] using (Cubic.c_eq_three_roots ha hr).symm
  have hpb : -(x*y*z)=φ b := by
    simpa [short] using (Cubic.d_eq_three_roots ha hr).symm
  refine ⟨x,y,z,hdistinct,hsum,hpa,hpb,?_⟩
  intro v
  rw [← hpa, ← hpb]
  linear_combination v^2*hsum

/-- The hypothesis on K is the standard definition of algebraic closedness,
namely the field `IsAlgClosed.splits` in Mathlib. -/
theorem of_algebraically_closed (φ : k →+* K) (a b : k)
    (hK : ∀ f : Polynomial K, f.Splits) (hΔ : -4*a^3-27*b^2 ≠ 0) :
    HasPresentation (φ a) (φ b) :=
  of_splits φ a b hΔ (hK _)

end ShortCubicPresentation

namespace CubicSign

/-- All four implications in the form returned by the certificate. -/
def BaseClassification {p : ℕ} [Fact p.Prime] (a b : ZMod p) : Prop :=
  let S := ∃ s : ZMod p, s^2=ShortCurveCount.discriminant a b
  let N := (ShortCurveCount.points a b).card
  let T := (ShortCurveCount.roots a b).card
  ((S ∧ N % 2 = 1) ↔ T=0) ∧ ((S ∧ N % 2 = 0) ↔ T=3) ∧ (¬S ↔ T=1) ∧ (¬S → N % 2=0)

theorem certificate_of_splits {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] [CharP K p] [Algebra (ZMod p) K]
    (hp : 3 < p) (a b : ZMod p) (hd : ShortCurveCount.discriminant a b ≠ 0)
    (hs : (((ShortCubicPresentation.short a b).toPoly.map (algebraMap (ZMod p) K))).Splits) :
    BaseClassification a b := by
  have two : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  obtain ⟨x,y,z,⟨hxy,hxz,hyz⟩,hsum,ha,hb,_⟩ :=
    ShortCubicPresentation.of_splits (algebraMap (ZMod p) K) a b hd hs
  exact curve_criterion a b two x y z hxy hxz hyz hsum ha.symm hb.symm
end CubicSign

namespace CubicSign

/-- A nonsingular short model over the prime field has the claimed complete
classification. Its polynomial splitting field is constructed internally. -/
theorem prime_field_certificate {p : ℕ} [Fact p.Prime] (hp : 3 < p) (a b : ZMod p)
    (hd : ShortCurveCount.discriminant a b ≠ 0) : BaseClassification a b := by
  let f := (ShortCubicPresentation.short a b).toPoly
  exact certificate_of_splits (K := Polynomial.SplittingField f) hp a b hd
    (Polynomial.SplittingField.splits f)

theorem secp_disc_nonzero : -4*(0 : ZMod ShortCurveCount.secpP)^3-27*7^2 ≠ 0 := by decide

/-- SEC 2 supplies primality and the final byte of the full order. From this
public metadata alone, the classification certifies a nonzero square and zero roots. -/
theorem secp_square_and_no_rational_root {p : ℕ} [Fact p.Prime] (hp : p = ShortCurveCount.secpP) (highBytes : ℕ)
    (hN : (ShortCurveCount.points (0 : ZMod p) 7).card =
      256*highBytes+65) :
    (∃ w : ZMod p, w^2 = ShortCurveCount.discriminant (0 : ZMod p) 7) ∧
      (ShortCurveCount.roots (0 : ZMod p) 7).card = 0 := by
  subst p
  have hd : ShortCurveCount.discriminant (0 : ZMod ShortCurveCount.secpP) 7 ≠ 0 := secp_disc_nonzero
  have hl := prime_field_certificate (p := ShortCurveCount.secpP)
    (by decide) 0 7 hd
  have ho : (ShortCurveCount.points (0 : ZMod ShortCurveCount.secpP) 7).card % 2 = 1 :=
    hN ▸ ShortCurveCount.secp_order_odd highBytes
  have hsq : ∃ w : ZMod ShortCurveCount.secpP, w^2 = ShortCurveCount.discriminant 0 7 := by
    by_contra hn
    have he := hl.2.2.2 hn
    omega
  exact ⟨hsq, hl.1.mp ⟨hsq, ho⟩⟩
end CubicSign

