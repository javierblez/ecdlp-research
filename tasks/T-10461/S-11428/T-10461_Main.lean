import Mathlib

/-!
# ECDLP.R10339 — bivariate generic-group lower bound for prime-order CDH

This file formalizes the finite-field counting core of the Shoup
generic-group lower bound for Computational Diffie–Hellman (CDH) over a
prime-order group `E(F_r)` with `r` prime.

For a prime `r`, write `F = ZMod r` and identify affine group query triples
with linear forms `(a, b, c) ↦ (a + b*x + c*y)`.  The main results are:

1. `affine_linear_root_count`: a nonzero affine linear form over `F_r^2`
   has `0` roots when `B = C = 0, A ≠ 0`, and exactly `r` roots otherwise
   (when `(B,C) ≠ 0`); as a consequence it has at most `r` roots.
2. `conic_root_count_zero` / `conic_root_count_ne_zero` and
   `conic_root_count_le`: the hyperbolic conic
   `x*y = u + v*x + w*y`, rewritten as `(x-w)(y-v) = u + v*w`, has exactly
   `2*r - 1` roots when `u + v*w = 0`, exactly `r - 1` roots otherwise, and
   hence at most `2*r - 1` roots.
3. `winning_set_card_le`: for `q` pairwise-distinct query triples and one
   output triple, the winning set `S_win` of `(x,y)` where two queries
   collide or the output satisfies `x*y = u + v*x + w*y` satisfies
   `|S_win| ≤ C(q,2)*r + (2*r - 1)`.
4. `generic_cdh_query_lower_bound`: if `2*|S_win| ≥ r^2` (success
   probability at least `1/2` under the uniform distribution on `F_r^2`),
   then `q*(q - 1)*r + 4*r - 2 ≥ r^2`, and consequently
   `q*(q - 1) + 4 ≥ r` (the `Ω(sqrt(r))` query lower bound).

The formalization is purely combinatorial over `ZMod r`; all proofs use only
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).  No `sorry`,
`native_decide`, custom axioms, or macros are used.
-/

namespace ECDLP.R10461

open Finset

/-- Affine points over `ZMod r`. -/
abbrev Point (r : ℕ) := ZMod r × ZMod r

/-- Root set in `F_r^2` of the affine linear form `A + B*x + C*y`. -/
def linRoots (r : ℕ) [NeZero r] (A B C : ZMod r) : Finset (Point r) :=
  Finset.univ.filter (fun p => A + B * p.1 + C * p.2 = 0)

/-- Root set of the product equation `x*y = s` in `F_r^2`. -/
def prodRoots (r : ℕ) [NeZero r] (s : ZMod r) : Finset (Point r) :=
  Finset.univ.filter (fun p => p.1 * p.2 = s)

/-- Root set of the hyperbolic conic `x*y = u + v*x + w*y`. -/
def conicRoots (r : ℕ) [NeZero r] (u v w : ZMod r) : Finset (Point r) :=
  Finset.univ.filter (fun p => p.1 * p.2 = u + v * p.1 + w * p.2)

/-! ## Criterion 1: affine linear forms over `F_r^2` -/

lemma linRoots_card_of_const_ne
    (r : ℕ) [NeZero r] (A B C : ZMod r) (hB : B = 0) (hC : C = 0)
    (hA : A ≠ 0) : (linRoots r A B C).card = 0 := by
  apply Finset.card_eq_zero.mpr
  ext p
  simp [linRoots, hB, hC, hA]

lemma linRoots_card_of_B_ne
    (r : ℕ) [NeZero r] [Fact r.Prime] (A B C : ZMod r) (hB : B ≠ 0) :
    (linRoots r A B C).card = r := by
  classical
  let x0 : ZMod r → ZMod r := fun y => -B⁻¹ * (A + C * y)
  have hBx : ∀ y, B * x0 y = -(A + C * y) := by
    intro y
    dsimp [x0]
    rw [show B * (-B⁻¹ * (A + C * y)) = -(B * B⁻¹) * (A + C * y) by ring,
      mul_inv_cancel₀ hB]
    ring
  have hmem : ∀ y, (x0 y, y) ∈ linRoots r A B C := by
    intro y
    have hval : A + B * x0 y + C * y = 0 := by
      rw [hBx y]
      ring
    simp [linRoots, hval]
  have hset : linRoots r A B C =
      Finset.univ.image (fun y : ZMod r => (x0 y, y)) := by
    ext p
    constructor
    · intro hp
      have hlin : A + B * p.1 + C * p.2 = 0 :=
        (Finset.mem_filter.mp hp).2
      have hzero : B * (p.1 - x0 p.2) = 0 := by
        calc
          B * (p.1 - x0 p.2) = B * p.1 - B * x0 p.2 := by ring
          _ = B * p.1 + (A + C * p.2) := by rw [hBx p.2]; ring
          _ = A + B * p.1 + C * p.2 := by ring
          _ = 0 := hlin
      have hx : p.1 = x0 p.2 := by
        have hsub : p.1 - x0 p.2 = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hB
        exact sub_eq_zero.mp hsub
      refine Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, ?_⟩
      ext <;> simp [hx]
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨y, _, rfl⟩
      exact hmem y
  rw [hset, Finset.card_image_of_injective _
    (fun y1 y2 h => congrArg Prod.snd h), Finset.card_univ, ZMod.card]

lemma linRoots_card_of_C_ne
    (r : ℕ) [NeZero r] [Fact r.Prime] (A B C : ZMod r) (hC : C ≠ 0) :
    (linRoots r A B C).card = r := by
  classical
  let y0 : ZMod r → ZMod r := fun x => -C⁻¹ * (A + B * x)
  have hCy : ∀ x, C * y0 x = -(A + B * x) := by
    intro x
    dsimp [y0]
    rw [show C * (-C⁻¹ * (A + B * x)) = -(C * C⁻¹) * (A + B * x) by ring,
      mul_inv_cancel₀ hC]
    ring
  have hmem : ∀ x, (x, y0 x) ∈ linRoots r A B C := by
    intro x
    have hval : A + B * x + C * y0 x = 0 := by
      rw [hCy x]
      ring
    simp [linRoots, hval]
  have hset : linRoots r A B C =
      Finset.univ.image (fun x : ZMod r => (x, y0 x)) := by
    ext p
    constructor
    · intro hp
      have hlin : A + B * p.1 + C * p.2 = 0 :=
        (Finset.mem_filter.mp hp).2
      have hzero : C * (p.2 - y0 p.1) = 0 := by
        calc
          C * (p.2 - y0 p.1) = C * p.2 - C * y0 p.1 := by ring
          _ = C * p.2 + (A + B * p.1) := by rw [hCy p.1]; ring
          _ = A + B * p.1 + C * p.2 := by ring
          _ = 0 := hlin
      have hy : p.2 = y0 p.1 := by
        have hsub : p.2 - y0 p.1 = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hC
        exact sub_eq_zero.mp hsub
      refine Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, ?_⟩
      ext <;> simp [hy]
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      exact hmem x
  rw [hset, Finset.card_image_of_injective _
    (fun x1 x2 h => congrArg Prod.fst h), Finset.card_univ, ZMod.card]

/-- Criterion 1: exact root count for every nonzero affine linear form. -/
theorem affine_linear_root_count
    (r : ℕ) [NeZero r] (hr : r.Prime) (A B C : ZMod r) :
    ((B = 0 ∧ C = 0 ∧ A ≠ 0) → (linRoots r A B C).card = 0) ∧
    ((B ≠ 0 ∨ C ≠ 0) → (linRoots r A B C).card = r) := by
  have : Fact r.Prime := ⟨hr⟩
  constructor
  · intro h
    exact linRoots_card_of_const_ne r A B C h.1 h.2.1 h.2.2
  · intro h
    rcases h with hB | hC
    · exact linRoots_card_of_B_ne r A B C hB
    · exact linRoots_card_of_C_ne r A B C hC

/-- Any affine linear form not identically zero has at most `r` roots. -/
theorem affine_linear_root_count_le
    (r : ℕ) [NeZero r] (hr : r.Prime) (A B C : ZMod r)
    (h : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    (linRoots r A B C).card ≤ r := by
  have : Fact r.Prime := ⟨hr⟩
  by_cases hB : B = 0
  · by_cases hC : C = 0
    · have hA : A ≠ 0 := by
        rcases h with hA | hBne | hCne
        · exact hA
        · exact absurd hB hBne
        · exact absurd hC hCne
      rw [linRoots_card_of_const_ne r A B C hB hC hA]
      exact Nat.zero_le r
    · rw [linRoots_card_of_C_ne r A B C hC]
  · rw [linRoots_card_of_B_ne r A B C hB]

/-! ## Criterion 2: hyperbolic conic root counts -/

lemma conic_step_iff
    (r : ℕ) [Fact r.Prime] (u v w : ZMod r) (p : Point r) :
    (p.1 * p.2 = u + v * p.1 + w * p.2) ↔
      ((p.1 - w) * (p.2 - v) = u + v * w) := by
  constructor
  · intro h
    calc
      (p.1 - w) * (p.2 - v)
          = p.1 * p.2 - v * p.1 - w * p.2 + w * v := by ring
      _ = (u + v * p.1 + w * p.2) - v * p.1 - w * p.2 + w * v := by rw [h]
      _ = u + v * w := by ring
  · intro h
    have h' : (p.1 - w) * (p.2 - v) = u + v * w := h
    calc
      p.1 * p.2
          = (p.1 - w) * (p.2 - v) + v * p.1 + w * p.2 - w * v := by ring
      _ = (u + v * w) + v * p.1 + w * p.2 - w * v := by rw [h']
      _ = u + v * p.1 + w * p.2 := by ring

lemma conicRoots_card_eq_prodRoots
    (r : ℕ) [NeZero r] [Fact r.Prime] (u v w : ZMod r) :
    (conicRoots r u v w).card = (prodRoots r (u + v * w)).card := by
  classical
  refine Finset.card_bij'
    (fun p _ => (p.1 - w, p.2 - v))
    (fun q _ => (q.1 + w, q.2 + v))
    ?hi ?hj ?hleft ?hright
  · intro p hp
    have hc : p.1 * p.2 = u + v * p.1 + w * p.2 :=
      (Finset.mem_filter.mp hp).2
    have hstep := (conic_step_iff r u v w p).mp hc
    simp [prodRoots, hstep]
  · intro q hq
    have hp : q.1 * q.2 = u + v * w := (Finset.mem_filter.mp hq).2
    have hiff : ((q.1 + w) - w) * ((q.2 + v) - v) = u + v * w := by
      simpa using hp
    have hc := (conic_step_iff r u v w (q.1 + w, q.2 + v)).mpr hiff
    simp [conicRoots, hc]
  · intro p _
    ext <;> simp
  · intro q _
    ext <;> simp

lemma prodRoots_card_zero
    (r : ℕ) [NeZero r] [Fact r.Prime] :
    (prodRoots r 0).card = 2 * r - 1 := by
  classical
  have hpred : Fact r.Prime := inferInstance
  have hr2 : 2 ≤ r := hpred.out.two_le
  let V : Finset (Point r) := Finset.univ.filter (fun p => p.1 = 0)
  let H : Finset (Point r) := Finset.univ.filter (fun p => p.2 = 0)
  have hVcard : V.card = r := by
    have hset : V = Finset.univ.image (fun y : ZMod r => ((0 : ZMod r), y)) := by
      ext p
      rw [show p ∈ V ↔ p.1 = 0 by simp [V], Finset.mem_image]
      constructor
      · intro hp
        exact ⟨p.2, Finset.mem_univ _, by ext <;> simp [hp]⟩
      · rintro ⟨y, -, rfl⟩
        simp
    rw [hset, Finset.card_image_of_injective _
      (fun y1 y2 h => congrArg Prod.snd h), Finset.card_univ, ZMod.card]
  have hHcard : H.card = r := by
    have hset : H = Finset.univ.image (fun x : ZMod r => (x, (0 : ZMod r))) := by
      ext p
      rw [show p ∈ H ↔ p.2 = 0 by simp [H], Finset.mem_image]
      constructor
      · intro hp
        exact ⟨p.1, Finset.mem_univ _, by ext <;> simp [hp]⟩
      · rintro ⟨x, -, rfl⟩
        simp
    rw [hset, Finset.card_image_of_injective _
      (fun x1 x2 h => congrArg Prod.fst h), Finset.card_univ, ZMod.card]
  have hInter : V ∩ H = {((0 : ZMod r), 0)} := by
    ext p
    simp only [V, H, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      ext <;> simp [h1, h2]
    · intro hp
      rw [hp]
      simp
  have hEq : prodRoots r 0 = V ∪ H := by
    ext p
    simp only [prodRoots, V, H, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · intro h
      exact mul_eq_zero.mp h
    · intro h
      rcases h with hp | hp <;> rw [hp] <;> ring
  have hunion := Finset.card_union_add_card_inter V H
  rw [← hEq, hVcard, hHcard, hInter] at hunion
  simp only [Finset.card_singleton] at hunion
  omega

lemma prodRoots_card_ne_zero
    (r : ℕ) [NeZero r] [Fact r.Prime] (s : ZMod r) (hs : s ≠ 0) :
    (prodRoots r s).card = r - 1 := by
  classical
  let D : Finset (ZMod r) := Finset.univ.filter (fun x => x ≠ 0)
  have hDcard : D.card = r - 1 := by
    have hset : D = Finset.univ.erase (0 : ZMod r) := by
      ext x
      simp [D]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod r)),
      Finset.card_univ, ZMod.card]
  have hbij : D.card = (prodRoots r s).card := by
    refine Finset.card_bij (fun x _ => (x, s * x⁻¹)) ?hi ?hinj ?hsurj
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_filter.mp hx).2
      have hval : x * (s * x⁻¹) = s := by
        rw [mul_comm s x⁻¹, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
      simp [prodRoots, hval]
    · intro x1 _ x2 _ h
      exact congrArg Prod.fst h
    · intro p hp
      have hps : p.1 * p.2 = s := (Finset.mem_filter.mp hp).2
      have hp1 : p.1 ≠ 0 := by
        intro h0
        apply hs
        rw [← hps, h0, zero_mul]
      have hp2 : p.2 = s * p.1⁻¹ := by
        calc
          p.2 = (p.1⁻¹ * p.1) * p.2 := by
            rw [inv_mul_cancel₀ hp1, one_mul]
          _ = p.1⁻¹ * (p.1 * p.2) := by ring
          _ = p.1⁻¹ * s := by rw [hps]
          _ = s * p.1⁻¹ := by ring
      refine ⟨p.1, ?_, ?_⟩
      · simp [D, hp1]
      · ext
        · simp
        · simp [hp2]
  rw [← hbij, hDcard]

theorem conic_root_count_zero
    (r : ℕ) [NeZero r] (hr : r.Prime) (u v w : ZMod r)
    (hs : u + v * w = 0) :
    (conicRoots r u v w).card = 2 * r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  rw [conicRoots_card_eq_prodRoots r u v w, hs]
  exact prodRoots_card_zero r

theorem conic_root_count_ne_zero
    (r : ℕ) [NeZero r] (hr : r.Prime) (u v w : ZMod r)
    (hs : u + v * w ≠ 0) :
    (conicRoots r u v w).card = r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  rw [conicRoots_card_eq_prodRoots r u v w]
  exact prodRoots_card_ne_zero r (u + v * w) hs

/-- Criterion 2: every hyperbolic conic has at most `2*r - 1` roots. -/
theorem conic_root_count_le
    (r : ℕ) [NeZero r] (hr : r.Prime) (u v w : ZMod r) :
    (conicRoots r u v w).card ≤ 2 * r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  by_cases hs : u + v * w = 0
  · rw [conic_root_count_zero r hr u v w hs]
  · rw [conic_root_count_ne_zero r hr u v w hs]
    have hr2 : 2 ≤ r := hr.two_le
    omega

/-! ## Criterion 3: winning-set union bound -/

/-- Unordered pairs of query indices `i < j`. -/
def pairSet (q : ℕ) : Finset (Fin q × Fin q) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2)

lemma pairSet_card (q : ℕ) : (pairSet q).card = q.choose 2 := by
  classical
  have h := Finset.card_product_filter_lt
    (s := (Finset.univ : Finset (Fin q)))
  simpa [pairSet] using h

/-- Root set where query triples `i` and `j` collide. -/
def pairCollision (r q : ℕ) [NeZero r] (a b c : Fin q → ZMod r)
    (ij : Fin q × Fin q) : Finset (Point r) :=
  linRoots r (a ij.1 - a ij.2) (b ij.1 - b ij.2) (c ij.1 - c ij.2)

/-- Winning set of `(x,y)` for `q` queries and one output triple `(u,v,w)`. -/
def winningSet (r q : ℕ) [NeZero r] (a b c : Fin q → ZMod r) (u v w : ZMod r) :
    Finset (Point r) :=
  ((pairSet q).biUnion (fun ij => pairCollision r q a b c ij)) ∪
    conicRoots r u v w

lemma pairCollision_card_le
    (r q : ℕ) [NeZero r] (hr : r.Prime) (a b c : Fin q → ZMod r)
    (hdistinct : Function.Injective (fun i : Fin q => (a i, b i, c i)))
    {ij : Fin q × Fin q} (hij : ij ∈ pairSet q) :
    (pairCollision r q a b c ij).card ≤ r := by
  have : Fact r.Prime := ⟨hr⟩
  have hlt : ij.1 < ij.2 := by
    simpa [pairSet] using hij
  have hne : ij.1 ≠ ij.2 := ne_of_lt hlt
  have htriple : (a ij.1, b ij.1, c ij.1) ≠ (a ij.2, b ij.2, c ij.2) := by
    intro heq
    exact hne (hdistinct heq)
  have hnotall : ¬ (a ij.1 - a ij.2 = 0 ∧ b ij.1 - b ij.2 = 0 ∧
      c ij.1 - c ij.2 = 0) := by
    rintro ⟨hA, hB, hC⟩
    apply htriple
    ext
    · exact sub_eq_zero.mp hA
    · exact sub_eq_zero.mp hB
    · exact sub_eq_zero.mp hC
  have hsome : (a ij.1 - a ij.2 ≠ 0) ∨ (b ij.1 - b ij.2 ≠ 0) ∨
      (c ij.1 - c ij.2 ≠ 0) := by
    by_cases hA : a ij.1 - a ij.2 ≠ 0
    · exact Or.inl hA
    · by_cases hB : b ij.1 - b ij.2 ≠ 0
      · exact Or.inr (Or.inl hB)
      · by_cases hC : c ij.1 - c ij.2 ≠ 0
        · exact Or.inr (Or.inr hC)
        · exfalso
          apply hnotall
          exact ⟨by by_contra hA0; exact hA (by simpa using hA0),
            by by_contra hB0; exact hB (by simpa using hB0),
            by by_contra hC0; exact hC (by simpa using hC0)⟩
  exact affine_linear_root_count_le r hr _ _ _ hsome

/-- Criterion 3: union bound for the winning set. -/
theorem winning_set_card_le
    (r q : ℕ) [NeZero r] (hr : r.Prime) (a b c : Fin q → ZMod r)
    (hdistinct : Function.Injective (fun i : Fin q => (a i, b i, c i)))
    (u v w : ZMod r) :
    (winningSet r q a b c u v w).card
      ≤ q.choose 2 * r + (2 * r - 1) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let U : Finset (Point r) :=
    (pairSet q).biUnion (fun ij => pairCollision r q a b c ij)
  let C : Finset (Point r) := conicRoots r u v w
  have hW : winningSet r q a b c u v w = U ∪ C := rfl
  rw [hW]
  have hUnion : (U ∪ C).card ≤ U.card + C.card :=
    Finset.card_union_le U C
  have hU : U.card ≤ q.choose 2 * r := by
    have hbi : U.card ≤
        ∑ ij ∈ pairSet q, (pairCollision r q a b c ij).card := by
      exact Finset.card_biUnion_le
    have hsum : (∑ ij ∈ pairSet q, (pairCollision r q a b c ij).card)
        ≤ ∑ _ij ∈ pairSet q, r := by
      exact Finset.sum_le_sum (fun ij hij =>
        pairCollision_card_le r q hr a b c hdistinct hij)
    have hconst : (∑ _ij ∈ pairSet q, r) = (pairSet q).card * r := by
      simp
    calc
      U.card ≤ ∑ ij ∈ pairSet q, (pairCollision r q a b c ij).card := hbi
      _ ≤ ∑ _ij ∈ pairSet q, r := hsum
      _ = (pairSet q).card * r := hconst
      _ = q.choose 2 * r := by rw [pairSet_card]
  have hC : C.card ≤ 2 * r - 1 := conic_root_count_le r hr u v w
  calc
    (U ∪ C).card ≤ U.card + C.card := hUnion
    _ ≤ q.choose 2 * r + (2 * r - 1) := Nat.add_le_add hU hC

/-! ## Criterion 4: `Ω(√r)` query lower bound -/

lemma two_mul_choose_two (q : ℕ) : 2 * q.choose 2 = q * (q - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one q)

/-- Criterion 4: success probability at least `1/2` forces
`q*(q - 1) + 4 ≥ r`. -/
theorem generic_cdh_query_lower_bound
    (r q : ℕ) [NeZero r] (hr : r.Prime) (a b c : Fin q → ZMod r)
    (hdistinct : Function.Injective (fun i : Fin q => (a i, b i, c i)))
    (u v w : ZMod r)
    (hwin : r ^ 2 ≤ 2 * (winningSet r q a b c u v w).card) :
    q * (q - 1) + 4 ≥ r := by
  have hcard := winning_set_card_le r q hr a b c hdistinct u v w
  have hr2 : 2 ≤ r := hr.two_le
  have hle : r ^ 2 ≤ q * (q - 1) * r + 4 * r := by
    calc
      r ^ 2 ≤ 2 * (winningSet r q a b c u v w).card := hwin
      _ ≤ 2 * (q.choose 2 * r + (2 * r - 1)) :=
        Nat.mul_le_mul_left 2 hcard
      _ ≤ 2 * (q.choose 2 * r + 2 * r) :=
        Nat.mul_le_mul_left 2 (by omega)
      _ = (2 * q.choose 2) * r + 4 * r := by ring
      _ = q * (q - 1) * r + 4 * r := by rw [two_mul_choose_two]
  have hcancel : r * r ≤ r * (q * (q - 1) + 4) := by
    calc
      r * r = r ^ 2 := by ring
      _ ≤ q * (q - 1) * r + 4 * r := hle
      _ = (q * (q - 1) + 4) * r := by ring
      _ = r * (q * (q - 1) + 4) := by ring
  exact Nat.le_of_mul_le_mul_left hcancel (Nat.Prime.pos hr)


/-! ## T-10461: DDH-specific exact counts, pairwise collision bounds, and final lower bound -/

/-- A point of `F_r^3`. -/
structure Pt3 (r : ℕ) [NeZero r] where
  x : ZMod r
  y : ZMod r
  z : ZMod r
deriving DecidableEq, Fintype

/-- Root set in `F_r^3` of `A + B*x + C*y + D*z = 0`. -/
def linRoots3 (r : ℕ) [NeZero r] (A B C D : ZMod r) : Finset (Pt3 r) :=
  Finset.univ.filter (fun p => A + B * p.x + C * p.y + D * p.z = 0)

/-- Root set in `F_r^2` of `c + a*x + b*y + d*x*y = 0`. -/
def ddhRoots (r : ℕ) [NeZero r] (c a b d : ZMod r) : Finset (ZMod r × ZMod r) :=
  Finset.univ.filter (fun p => c + a * p.1 + b * p.2 + d * (p.1 * p.2) = 0)

lemma linRoots3_card_le_of_B_ne
    (r : ℕ) [NeZero r] [Fact r.Prime] (A B C D : ZMod r) (hB : B ≠ 0) :
    (linRoots3 r A B C D).card ≤ r ^ 2 := by
  classical
  let x0 : ZMod r × ZMod r → ZMod r := fun yz => -B⁻¹ * (A + C * yz.1 + D * yz.2)
  have hBx : ∀ yz, B * x0 yz = -(A + C * yz.1 + D * yz.2) := by
    intro yz
    dsimp [x0]
    calc
      B * (-B⁻¹ * (A + C * yz.1 + D * yz.2))
          = -(B * (B⁻¹ * (A + C * yz.1 + D * yz.2))) := by ring
      _ = -((B * B⁻¹) * (A + C * yz.1 + D * yz.2)) := by ring
      _ = -(A + C * yz.1 + D * yz.2) := by
        rw [mul_inv_cancel₀ hB]
        ring
  have hsubset : linRoots3 r A B C D ⊆
      Finset.univ.image (fun yz : ZMod r × ZMod r =>
        (⟨x0 yz, yz.1, yz.2⟩ : Pt3 r)) := by
    intro p hp
    refine Finset.mem_image.mpr ⟨(p.y, p.z), Finset.mem_univ _, ?_⟩
    cases p with
    | mk x y z =>
      have hlin : A + B * x + C * y + D * z = 0 := (Finset.mem_filter.mp hp).2
      have hzero : B * (x - x0 (y, z)) = 0 := by
        calc
          B * (x - x0 (y, z)) = B * x - B * x0 (y, z) := by ring
          _ = B * x + (A + C * y + D * z) := by
            rw [hBx (y, z)]
            ring
          _ = A + B * x + C * y + D * z := by ring
          _ = 0 := hlin
      have hx : x = x0 (y, z) := by
        have hsub : x - x0 (y, z) = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hB
        exact sub_eq_zero.mp hsub
      simp [hx]
  calc
    (linRoots3 r A B C D).card ≤
        (Finset.univ.image (fun yz : ZMod r × ZMod r =>
          (⟨x0 yz, yz.1, yz.2⟩ : Pt3 r))).card :=
      Finset.card_le_card hsubset
    _ ≤ (Finset.univ : Finset (ZMod r × ZMod r)).card := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (ZMod r × ZMod r)))
        (f := fun yz : ZMod r × ZMod r => (⟨x0 yz, yz.1, yz.2⟩ : Pt3 r))
    _ = r ^ 2 := by simp [Fintype.card_prod, ZMod.card, pow_two]

lemma linRoots3_card_le_of_C_ne
    (r : ℕ) [NeZero r] [Fact r.Prime] (A B C D : ZMod r) (hC : C ≠ 0) :
    (linRoots3 r A B C D).card ≤ r ^ 2 := by
  classical
  let y0 : ZMod r × ZMod r → ZMod r := fun xz => -C⁻¹ * (A + B * xz.1 + D * xz.2)
  have hCy : ∀ xz, C * y0 xz = -(A + B * xz.1 + D * xz.2) := by
    intro xz
    dsimp [y0]
    calc
      C * (-C⁻¹ * (A + B * xz.1 + D * xz.2))
          = -(C * (C⁻¹ * (A + B * xz.1 + D * xz.2))) := by ring
      _ = -((C * C⁻¹) * (A + B * xz.1 + D * xz.2)) := by ring
      _ = -(A + B * xz.1 + D * xz.2) := by
        rw [mul_inv_cancel₀ hC]
        ring
  have hsubset : linRoots3 r A B C D ⊆
      Finset.univ.image (fun xz : ZMod r × ZMod r =>
        (⟨xz.1, y0 xz, xz.2⟩ : Pt3 r)) := by
    intro p hp
    refine Finset.mem_image.mpr ⟨(p.x, p.z), Finset.mem_univ _, ?_⟩
    cases p with
    | mk x y z =>
      have hlin : A + B * x + C * y + D * z = 0 := (Finset.mem_filter.mp hp).2
      have hzero : C * (y - y0 (x, z)) = 0 := by
        calc
          C * (y - y0 (x, z)) = C * y - C * y0 (x, z) := by ring
          _ = C * y + (A + B * x + D * z) := by
            rw [hCy (x, z)]
            ring
          _ = A + B * x + C * y + D * z := by ring
          _ = 0 := hlin
      have hy : y = y0 (x, z) := by
        have hsub : y - y0 (x, z) = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hC
        exact sub_eq_zero.mp hsub
      simp [hy]
  calc
    (linRoots3 r A B C D).card ≤
        (Finset.univ.image (fun xz : ZMod r × ZMod r =>
          (⟨xz.1, y0 xz, xz.2⟩ : Pt3 r))).card :=
      Finset.card_le_card hsubset
    _ ≤ (Finset.univ : Finset (ZMod r × ZMod r)).card := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (ZMod r × ZMod r)))
        (f := fun xz : ZMod r × ZMod r => (⟨xz.1, y0 xz, xz.2⟩ : Pt3 r))
    _ = r ^ 2 := by simp [Fintype.card_prod, ZMod.card, pow_two]

lemma linRoots3_card_le_of_D_ne
    (r : ℕ) [NeZero r] [Fact r.Prime] (A B C D : ZMod r) (hD : D ≠ 0) :
    (linRoots3 r A B C D).card ≤ r ^ 2 := by
  classical
  let z0 : ZMod r × ZMod r → ZMod r := fun xy => -D⁻¹ * (A + B * xy.1 + C * xy.2)
  have hDz : ∀ xy, D * z0 xy = -(A + B * xy.1 + C * xy.2) := by
    intro xy
    dsimp [z0]
    calc
      D * (-D⁻¹ * (A + B * xy.1 + C * xy.2))
          = -(D * (D⁻¹ * (A + B * xy.1 + C * xy.2))) := by ring
      _ = -((D * D⁻¹) * (A + B * xy.1 + C * xy.2)) := by ring
      _ = -(A + B * xy.1 + C * xy.2) := by
        rw [mul_inv_cancel₀ hD]
        ring
  have hsubset : linRoots3 r A B C D ⊆
      Finset.univ.image (fun xy : ZMod r × ZMod r =>
        (⟨xy.1, xy.2, z0 xy⟩ : Pt3 r)) := by
    intro p hp
    refine Finset.mem_image.mpr ⟨(p.x, p.y), Finset.mem_univ _, ?_⟩
    cases p with
    | mk x y z =>
      have hlin : A + B * x + C * y + D * z = 0 := (Finset.mem_filter.mp hp).2
      have hzero : D * (z - z0 (x, y)) = 0 := by
        calc
          D * (z - z0 (x, y)) = D * z - D * z0 (x, y) := by ring
          _ = D * z + (A + B * x + C * y) := by
            rw [hDz (x, y)]
            ring
          _ = A + B * x + C * y + D * z := by ring
          _ = 0 := hlin
      have hz : z = z0 (x, y) := by
        have hsub : z - z0 (x, y) = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hD
        exact sub_eq_zero.mp hsub
      simp [hz]
  calc
    (linRoots3 r A B C D).card ≤
        (Finset.univ.image (fun xy : ZMod r × ZMod r =>
          (⟨xy.1, xy.2, z0 xy⟩ : Pt3 r))).card :=
      Finset.card_le_card hsubset
    _ ≤ (Finset.univ : Finset (ZMod r × ZMod r)).card := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (ZMod r × ZMod r)))
        (f := fun xy : ZMod r × ZMod r => (⟨xy.1, xy.2, z0 xy⟩ : Pt3 r))
    _ = r ^ 2 := by simp [Fintype.card_prod, ZMod.card, pow_two]

/-- Any nonzero affine linear form on `F_r^3` has at most `r^2` roots. -/
theorem linRoots3_card_le
    (r : ℕ) [NeZero r] (hr : r.Prime) (A B C D : ZMod r)
    (hne : (A, B, C, D) ≠ 0) :
    (linRoots3 r A B C D).card ≤ r ^ 2 := by
  have : Fact r.Prime := ⟨hr⟩
  by_cases hB : B = 0
  · by_cases hC : C = 0
    · by_cases hD : D = 0
      · have hA : A ≠ 0 := by
          intro hA0
          apply hne
          simp [hB, hC, hD, hA0]
        have hcard0 : (linRoots3 r A B C D).card = 0 := by
          apply Finset.card_eq_zero.mpr
          ext p
          simp [linRoots3, hB, hC, hD, hA]
        rw [hcard0]
        exact Nat.zero_le _
      · exact linRoots3_card_le_of_D_ne r A B C D (fun h => hD h)
    · exact linRoots3_card_le_of_C_ne r A B C D (fun h => hC h)
  · exact linRoots3_card_le_of_B_ne r A B C D (fun h => hB h)

/-- `Q(x,y) = c + a*x + b*y + d*x*y` does not vanish identically on `F_r^2`
whenever `(c,a,b,d) ≠ 0`. -/
theorem ddh_pullback_not_identically_zero
    (r : ℕ) [NeZero r] (hr : r.Prime) (c a b d : ZMod r)
    (hne : (c, a, b, d) ≠ 0) :
    ¬ (∀ x y : ZMod r, c + a * x + b * y + d * (x * y) = 0) := by
  intro h
  have h00 := h 0 0
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  have hc : c = 0 := by simpa using h00
  have ha : a = 0 := by simpa [hc] using h10
  have hb : b = 0 := by simpa [hc, ha] using h01
  have hd : d = 0 := by simpa [hc, ha, hb] using h11
  apply hne
  ext <;> simp [hc, ha, hb, hd]

lemma ddhRoots_eq_conicRoots_of_ne_zero
    (r : ℕ) [NeZero r] [Fact r.Prime] (c a b d : ZMod r) (hd : d ≠ 0) :
    ddhRoots r c a b d =
      conicRoots r (-c * d⁻¹) (-a * d⁻¹) (-b * d⁻¹) := by
  apply Finset.ext
  intro p
  simp only [ddhRoots, conicRoots, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have h' : d * (p.1 * p.2) = -(c + a * p.1 + b * p.2) := by
      linear_combination h
    calc
      p.1 * p.2 = (d * (p.1 * p.2)) / d := by field_simp [hd]
      _ = (-(c + a * p.1 + b * p.2)) / d := by rw [h']
      _ = -c * d⁻¹ + (-a * d⁻¹) * p.1 + (-b * d⁻¹) * p.2 := by
        field_simp [hd]
        ring
  · intro h
    have h' : d * (p.1 * p.2) = -(c + a * p.1 + b * p.2) := by
      field_simp [hd] at h
      linear_combination h
    rw [h']
    ring

/-- Exact hyperbolic-conic root count on `F_r^2`: the `d = 0` affine case gives
`0` or `r`; the `d ≠ 0` case gives `2*r - 1` when `a*b = c*d`, otherwise `r - 1`. -/
theorem ddh_root_count_exact
    (r : ℕ) [NeZero r] (hr : r.Prime) (c a b d : ZMod r)
    (hne : (c, a, b, d) ≠ 0) :
    (ddhRoots r c a b d).card =
      if d = 0 then
        (if a = 0 ∧ b = 0 then 0 else r)
      else if a * b = c * d then 2 * r - 1 else r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  by_cases hd0 : d = 0
  · have hset : ddhRoots r c a b 0 = linRoots r c a b := by
      ext p
      simp [ddhRoots, linRoots]
    rw [hd0, hset, if_pos rfl]
    by_cases hab : a = 0 ∧ b = 0
    · have hc0 : c ≠ 0 := by
        intro hc
        apply hne
        simp [hc, hab, hd0]
      rw [if_pos hab]
      exact (affine_linear_root_count r hr c a b).1 ⟨hab.1, hab.2, hc0⟩
    · have hdisj : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h
        apply hab
        push_neg at h
        exact h
      rw [if_neg hab]
      exact (affine_linear_root_count r hr c a b).2 hdisj
  · rw [if_neg hd0]
    have huv : (-c * d⁻¹) + (-a * d⁻¹) * (-b * d⁻¹) = 0 ↔ a * b = c * d := by
      constructor
      · intro h
        field_simp [hd0] at h
        linear_combination h
      · intro h
        field_simp [hd0]
        rw [h]
        ring
    by_cases hAB : a * b = c * d
    · rw [if_pos hAB]
      rw [ddhRoots_eq_conicRoots_of_ne_zero r c a b d hd0]
      have hcard := conic_root_count_zero r hr (-c * d⁻¹) (-a * d⁻¹) (-b * d⁻¹) (huv.mpr hAB)
      rw [hcard]
    · rw [if_neg hAB]
      rw [ddhRoots_eq_conicRoots_of_ne_zero r c a b d hd0]
      have hcard := conic_root_count_ne_zero r hr (-c * d⁻¹) (-a * d⁻¹) (-b * d⁻¹) (fun hP => hAB (huv.mp hP))
      rw [hcard]

/-- Every hyperbolic conic has at most `2*r - 1` roots. -/
theorem ddh_root_count_le
    (r : ℕ) [NeZero r] (hr : r.Prime) (c a b d : ZMod r)
    (hne : (c, a, b, d) ≠ 0) :
    (ddhRoots r c a b d).card ≤ 2 * r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  by_cases hd0 : d = 0
  · have hset : ddhRoots r c a b 0 = linRoots r c a b := by
      ext p
      simp [ddhRoots, linRoots]
    rw [hd0, hset]
    have hnot : c ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push_neg at h
      apply hne
      simp [hd0, h]
    exact le_trans (affine_linear_root_count_le r hr c a b hnot) (by omega : r ≤ 2 * r - 1)
  · rw [ddhRoots_eq_conicRoots_of_ne_zero r c a b d hd0]
    exact conic_root_count_le r hr _ _ _

/-- Affine-linear form `L_i(x,y,z) = C i + A i*x + B i*y + D i*z`. -/
def linForm (r q : ℕ) [NeZero r]
    (C A B D : Fin q → ZMod r) (i : Fin q) (x y z : ZMod r) : ZMod r :=
  C i + A i * x + B i * y + D i * z

/-- Bad DDH set: points where two distinct forms collide after `z = x*y`. -/
def badDDH (r q : ℕ) [NeZero r]
    (C A B D : Fin q → ZMod r) : Finset (ZMod r × ZMod r) :=
  (pairSet q).biUnion (fun ij =>
    ddhRoots r (C ij.1 - C ij.2) (A ij.1 - A ij.2) (B ij.1 - B ij.2) (D ij.1 - D ij.2))

/-- Bad random set: points in `F_r^3` where two distinct forms collide. -/
def badRand (r q : ℕ) [NeZero r]
    (C A B D : Fin q → ZMod r) : Finset (Pt3 r) :=
  (pairSet q).biUnion (fun ij =>
    linRoots3 r (C ij.1 - C ij.2) (A ij.1 - A ij.2) (B ij.1 - B ij.2) (D ij.1 - D ij.2))

lemma pair_coeffs_ne
    (r q : ℕ) [NeZero r]
    (C A B D : Fin q → ZMod r)
    (hdistinct : Function.Injective (fun i => (C i, A i, B i, D i)))
    {ij : Fin q × Fin q} (hij : ij ∈ pairSet q) :
    (C ij.1 - C ij.2, A ij.1 - A ij.2, B ij.1 - B ij.2, D ij.1 - D ij.2) ≠ 0 := by
  have hlt : ij.1 < ij.2 := by simpa [pairSet] using hij
  have hne : ij.1 ≠ ij.2 := ne_of_lt hlt
  intro h
  apply hne
  apply hdistinct
  have hC : C ij.1 - C ij.2 = 0 := by
    have := congrArg (fun t => t.1) h
    simpa using this
  have hA : A ij.1 - A ij.2 = 0 := by
    have := congrArg (fun t => t.2.1) h
    simpa using this
  have hB : B ij.1 - B ij.2 = 0 := by
    have := congrArg (fun t => t.2.2.1) h
    simpa using this
  have hD : D ij.1 - D ij.2 = 0 := by
    have := congrArg (fun t => t.2.2.2) h
    simpa using this
  ext
  · exact sub_eq_zero.mp hC
  · exact sub_eq_zero.mp hA
  · exact sub_eq_zero.mp hB
  · exact sub_eq_zero.mp hD

/-- Pairwise collision union bound for the DDH bad set. -/
theorem badDDH_card_le
    (r q : ℕ) [NeZero r] (hr : r.Prime)
    (C A B D : Fin q → ZMod r)
    (hdistinct : Function.Injective (fun i => (C i, A i, B i, D i))) :
    (badDDH r q C A B D).card ≤ q.choose 2 * (2 * r - 1) := by
  classical
  have hU : (badDDH r q C A B D).card ≤ ∑ ij ∈ pairSet q,
      (ddhRoots r (C ij.1 - C ij.2) (A ij.1 - A ij.2)
        (B ij.1 - B ij.2) (D ij.1 - D ij.2)).card := by
    exact Finset.card_biUnion_le
  have hsum : (∑ ij ∈ pairSet q,
      (ddhRoots r (C ij.1 - C ij.2) (A ij.1 - A ij.2)
        (B ij.1 - B ij.2) (D ij.1 - D ij.2)).card) ≤
      ∑ _ij ∈ pairSet q, (2 * r - 1) := by
    exact Finset.sum_le_sum (fun ij hij =>
      ddh_root_count_le r hr _ _ _ _ (pair_coeffs_ne r q C A B D hdistinct hij))
  have hconst : (∑ _ij ∈ pairSet q, (2 * r - 1)) = (pairSet q).card * (2 * r - 1) := by
    simp
  calc
    (badDDH r q C A B D).card ≤ ∑ ij ∈ pairSet q,
        (ddhRoots r (C ij.1 - C ij.2) (A ij.1 - A ij.2)
          (B ij.1 - B ij.2) (D ij.1 - D ij.2)).card := hU
    _ ≤ ∑ _ij ∈ pairSet q, (2 * r - 1) := hsum
    _ = (pairSet q).card * (2 * r - 1) := hconst
    _ = q.choose 2 * (2 * r - 1) := by rw [pairSet_card]

/-- Pairwise collision union bound for the random bad set. -/
theorem badRand_card_le
    (r q : ℕ) [NeZero r] (hr : r.Prime)
    (C A B D : Fin q → ZMod r)
    (hdistinct : Function.Injective (fun i => (C i, A i, B i, D i))) :
    (badRand r q C A B D).card ≤ q.choose 2 * r ^ 2 := by
  classical
  have hU : (badRand r q C A B D).card ≤ ∑ ij ∈ pairSet q,
      (linRoots3 r (C ij.1 - C ij.2) (A ij.1 - A ij.2)
        (B ij.1 - B ij.2) (D ij.1 - D ij.2)).card := by
    exact Finset.card_biUnion_le
  have hsum : (∑ ij ∈ pairSet q,
      (linRoots3 r (C ij.1 - C ij.2) (A ij.1 - A ij.2)
        (B ij.1 - B ij.2) (D ij.1 - D ij.2)).card) ≤
      ∑ _ij ∈ pairSet q, r ^ 2 := by
    exact Finset.sum_le_sum (fun ij hij =>
      linRoots3_card_le r hr _ _ _ _ (pair_coeffs_ne r q C A B D hdistinct hij))
  have hconst : (∑ _ij ∈ pairSet q, r ^ 2) = (pairSet q).card * r ^ 2 := by
    simp
  calc
    (badRand r q C A B D).card ≤ ∑ ij ∈ pairSet q,
        (linRoots3 r (C ij.1 - C ij.2) (A ij.1 - A ij.2)
          (B ij.1 - B ij.2) (D ij.1 - D ij.2)).card := hU
    _ ≤ ∑ _ij ∈ pairSet q, r ^ 2 := hsum
    _ = (pairSet q).card * r ^ 2 := hconst
    _ = q.choose 2 * r ^ 2 := by rw [pairSet_card]



lemma ddh_factor (r : ℕ) (hr : 0 < r) :
    r * (2 * r - 1) + r ^ 2 = r * (3 * r - 1) := by
  cases r with
  | zero => omega
  | succ n =>
      have h1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      have h2 : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
      rw [h1, h2]
      ring

/-- Shoup's `Ω(√r)` DDH query lower bound. -/
theorem shoup_ddh_query_lower_bound
    (r q : ℕ) [NeZero r] (hr : r.Prime)
    (C A B D : Fin q → ZMod r)
    (hdistinct : Function.Injective (fun i => (C i, A i, B i, D i)))
    (hbound : 2 * (r * (badDDH r q C A B D).card +
        (badRand r q C A B D).card) ≥ r ^ 3) :
    q * (q - 1) * (3 * r - 1) ≥ r ^ 2 ∧ 3 * q * (q - 1) ≥ r := by
  have hDDH := badDDH_card_le r q hr C A B D hdistinct
  have hRand := badRand_card_le r q hr C A B D hdistinct
  have hQ : 2 * q.choose 2 = q * (q - 1) := two_mul_choose_two q
  have hsum : r * (badDDH r q C A B D).card + (badRand r q C A B D).card ≤
      q.choose 2 * (r * (2 * r - 1) + r ^ 2) := by
    calc
      r * (badDDH r q C A B D).card + (badRand r q C A B D).card
          ≤ r * (q.choose 2 * (2 * r - 1)) + q.choose 2 * r ^ 2 :=
        Nat.add_le_add (Nat.mul_le_mul_left r hDDH) hRand
      _ = q.choose 2 * (r * (2 * r - 1)) + q.choose 2 * r ^ 2 := by ring
      _ = q.choose 2 * (r * (2 * r - 1) + r ^ 2) := by ring
  have hmain : r ^ 3 ≤ 2 * (q.choose 2) * (r * (2 * r - 1) + r ^ 2) := by
    calc
      r ^ 3 ≤ 2 * (r * (badDDH r q C A B D).card +
          (badRand r q C A B D).card) := hbound
      _ ≤ 2 * (q.choose 2 * (r * (2 * r - 1) + r ^ 2)) :=
        Nat.mul_le_mul_left 2 hsum
      _ = 2 * (q.choose 2) * (r * (2 * r - 1) + r ^ 2) := by ring
  have hfac : r * (2 * r - 1) + r ^ 2 = r * (3 * r - 1) :=
    ddh_factor r hr.pos
  have hmain' : r ^ 3 ≤ 2 * (q.choose 2) * r * (3 * r - 1) := by
    rw [hfac] at hmain
    convert hmain using 1 <;> ring
  have hmul : r * r ^ 2 ≤ r * (2 * (q.choose 2) * (3 * r - 1)) := by
    convert hmain' using 1 <;> ring
  have hcancel1 : r ^ 2 ≤ 2 * (q.choose 2) * (3 * r - 1) :=
    Nat.le_of_mul_le_mul_left hmul hr.pos
  have hfirst : r ^ 2 ≤ q * (q - 1) * (3 * r - 1) := by
    rw [hQ] at hcancel1
    exact hcancel1
  have hle2 : r ^ 2 ≤ q * (q - 1) * (3 * r) := by
    have h3 : 3 * r - 1 ≤ 3 * r := by omega
    calc
      r ^ 2 ≤ q * (q - 1) * (3 * r - 1) := hfirst
      _ = (3 * r - 1) * (q * (q - 1)) := by ring
      _ ≤ (3 * r) * (q * (q - 1)) := Nat.mul_le_mul_right (q * (q - 1)) h3
      _ = q * (q - 1) * (3 * r) := by ring
  have hmul2 : r * r ≤ r * (3 * q * (q - 1)) := by
    convert hle2 using 1 <;> ring
  have hcancel2 : r ≤ 3 * q * (q - 1) :=
    Nat.le_of_mul_le_mul_left hmul2 hr.pos
  exact ⟨hfirst, hcancel2⟩

end ECDLP.R10461
