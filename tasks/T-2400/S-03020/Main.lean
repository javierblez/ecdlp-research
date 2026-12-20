import Mathlib

/-!
# T-2400 (partial): composite-order coset-fiber bijection, collision dichotomy,
# bad-residue counting and per-coset recovery bound

This file formalizes the finite combinatorial core of Shoup's Theorem 1 for composite
order `N = m * p` with `p` prime: the coset-fiber bijection `Fin m × ZMod p ≃ ZMod (m*p)`,
the exact collision dichotomy for affine-linear forms on a coset, the bad-residue
counting bound `≤ C(n,2)` per coset, and the per-coset recovery bound
`|successSet| ≤ 1 + C(n,2)` (hence `Pr ≤ (1 + C(n,2))/p`).
-/

open Finset

namespace ShoupComposite

section CosetFiber

/-- The coset-fiber bijection `Fin m × ZMod p ≃ ZMod (m * p)`, `(c, y) ↦ c + m*y`. -/
noncomputable def cosetFiberEquiv (m p : ℕ) (hm : 0 < m) (hp : 0 < p) :
    Fin m × ZMod p ≃ ZMod (m * p) := by
  haveI : NeZero (m * p) :=
    ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp hm) (Nat.pos_iff_ne_zero.mp hp)⟩
  haveI : NeZero p := ⟨Nat.pos_iff_ne_zero.mp hp⟩
  refine
  { toFun := fun x => ((x.1.val + m * x.2.val : ℕ) : ZMod (m * p))
    invFun := fun z => (⟨z.val % m, Nat.mod_lt _ hm⟩, ((z.val / m : ℕ) : ZMod p))
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    have hx1 : x.1.val < m := x.1.isLt
    have hx2 : x.2.val < p := ZMod.val_lt x.2
    have hlt : x.1.val + m * x.2.val < m * p := by nlinarith
    have hval : (((x.1.val + m * x.2.val : ℕ) : ZMod (m * p))).val = x.1.val + m * x.2.val :=
      ZMod.val_cast_of_lt hlt
    ext
    · simp only
      rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx1]
    · apply ZMod.val_injective
      simp only
      rw [ZMod.val_natCast, hval]
      have hdiv : (x.1.val + m * x.2.val) / m = x.2.val := by
        rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hx1, zero_add]
      rw [hdiv, Nat.mod_eq_of_lt hx2]
  · intro z
    have hz : z.val < m * p := ZMod.val_lt z
    have hdiv : z.val / m < p := Nat.div_lt_of_lt_mul hz
    have hdecomp : z.val % m + m * (z.val / m) = z.val := Nat.mod_add_div z.val m
    have hlt : z.val % m + m * (z.val / m) < m * p := by rw [hdecomp]; exact hz
    have hval : (((z.val % m + m * ((z.val / m : ℕ) : ZMod p).val : ℕ) : ZMod (m * p))).val =
        z.val % m + m * (z.val / m) := by
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv]
      exact Nat.mod_eq_of_lt hlt
    apply ZMod.val_injective
    simp only
    rw [hval, hdecomp]

/-- The coset-fiber bijection is given explicitly by `(c, y) ↦ c + m*y`. -/
theorem cosetFiberEquiv_apply (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (c : Fin m) (y : ZMod p) :
    (cosetFiberEquiv m p hm hp (c, y) : ZMod (m * p)) =
      ((c.val + m * y.val : ℕ) : ZMod (m * p)) := rfl

end CosetFiber

section CollisionDichotomy

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- Affine-linear form `y ↦ a + b*y` on `ZMod p`, represented by `(a, b)`. -/
def Aff.eval (L : ZMod p × ZMod p) (y : ZMod p) : ZMod p := L.1 + L.2 * y

/-- Collision set of two affine-linear forms on `ZMod p`. -/
def collSet (L1 L2 : ZMod p × ZMod p) : Finset (ZMod p) :=
  univ.filter (fun y => Aff.eval p L1 y = Aff.eval p L2 y)

lemma mem_collSet {L1 L2 : ZMod p × ZMod p} {y : ZMod p} :
    y ∈ collSet p L1 L2 ↔ L1.1 + L1.2 * y = L2.1 + L2.2 * y := by
  unfold collSet Aff.eval
  simp

/-- **Exact collision dichotomy**: two affine-linear forms on `ZMod p` (`p` prime) either
collide on ALL `y` (identical as functions) or on AT MOST ONE `y`. -/
theorem coll_dichotomy (L1 L2 : ZMod p × ZMod p) :
    collSet p L1 L2 = univ ∨ (collSet p L1 L2).card ≤ 1 := by
  by_cases hb : L1.2 = L2.2
  · by_cases ha : L1.1 = L2.1
    · left
      ext y
      simp [collSet, Aff.eval, hb, ha]
    · right
      rw [Finset.card_le_one]
      intro y1 hy1 y2 hy2
      exfalso
      apply ha
      have h1 := (mem_collSet p).mp hy1
      have h2 : L1.2 * y1 = L2.2 * y1 := by rw [hb]
      linear_combination h1 - h2
  · right
    rw [Finset.card_le_one]
    intro y1 hy1 y2 hy2
    have h1 := (mem_collSet p).mp hy1
    have h2 := (mem_collSet p).mp hy2
    have h : (L1.2 - L2.2) * (y1 - y2) = 0 := by linear_combination h1 - h2
    have hne : L1.2 - L2.2 ≠ 0 := sub_ne_zero.mpr hb
    have hzero : y1 - y2 = 0 := (mul_eq_zero.mp h).resolve_left hne
    exact sub_eq_zero.mp hzero

end CollisionDichotomy

section BadSet

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- The set of "bad" values `y ∈ ZMod p` where two DISTINCT (non-identical) affine-linear
forms among `L : Fin n → ZMod p × ZMod p` collide. -/
def badSet (n : ℕ) (L : Fin n → ZMod p × ZMod p) : Finset (ZMod p) :=
  univ.filter (fun y => ∃ i j : Fin n, i ≠ j ∧ Aff.eval p (L i) y = Aff.eval p (L j) y ∧
    ¬ (L i = L j))

/-- **Bad-residue counting**: at most `C(n,2) = n*(n-1)/2` bad residues per coset. -/
theorem badSet_card_le (n : ℕ) (L : Fin n → ZMod p × ZMod p) :
    (badSet p n L).card ≤ n * (n - 1) / 2 := by
  let P : Finset (Fin n × Fin n) := univ.filter (fun ij => ij.1 < ij.2 ∧ L ij.1 ≠ L ij.2)
  have hsub : badSet p n L ⊆ P.biUnion (fun ij => collSet p (L ij.1) (L ij.2)) := by
    intro y hy
    obtain ⟨i, j, hij, heq, hne⟩ := (Finset.mem_filter.mp hy).2
    have heq' : (L i).1 + (L i).2 * y = (L j).1 + (L j).2 * y := by simpa [Aff.eval] using heq
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine mem_biUnion.mpr ⟨(i, j), ?_, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hlt, hne⟩
      · simp only [collSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact heq'
    · refine mem_biUnion.mpr ⟨(j, i), ?_, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hgt, Ne.symm hne⟩
      · simp only [collSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact heq'.symm
  have h1 : (badSet p n L).card ≤
      ∑ ij ∈ P, (collSet p (L ij.1) (L ij.2)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have h2 : ∑ ij ∈ P, (collSet p (L ij.1) (L ij.2)).card ≤ ∑ _ij ∈ P, 1 := by
    apply Finset.sum_le_sum
    intro ij hij
    have hij' := (Finset.mem_filter.mp hij).2
    rcases coll_dichotomy p (L ij.1) (L ij.2) with hall | hle
    · exfalso
      have hfun : ∀ y, Aff.eval p (L ij.1) y = Aff.eval p (L ij.2) y := by
        intro y
        have : y ∈ collSet p (L ij.1) (L ij.2) := by rw [hall]; exact mem_univ y
        have h' := (mem_collSet p).mp this
        simpa [Aff.eval] using h'
      have hb : (L ij.1).2 = (L ij.2).2 := by
        by_contra hbne
        have h0 := hfun 0
        have h1 := hfun 1
        simp only [Aff.eval, mul_zero, add_zero, mul_one] at h0 h1
        have hsub2 : (L ij.1).2 - (L ij.2).2 = 0 := by linear_combination h1 - h0
        exact hbne (sub_eq_zero.mp hsub2)
      have ha : (L ij.1).1 = (L ij.2).1 := by
        have h0 := hfun 0
        simp only [Aff.eval, mul_zero, add_zero] at h0
        exact h0
      exact hij'.2 (Prod.ext ha hb)
    · exact hle
  have h3 : (∑ _ij ∈ P, (1 : ℕ)) = P.card := by simp
  have hcardP : P.card ≤ n * (n - 1) / 2 := by
    let P0 : Finset (Fin n × Fin n) := univ.filter (fun ij => ij.1 < ij.2)
    have hsubP : P ⊆ P0 := by
      intro ij hij
      have hij' := (Finset.mem_filter.mp hij).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij'.1⟩
    have hoff : (univ.offDiag : Finset (Fin n × Fin n)).card = n * (n - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      rw [Nat.mul_sub_one]
    have hsplit : (univ.offDiag : Finset (Fin n × Fin n)) =
        P0 ∪ univ.filter (fun ij : Fin n × Fin n => ij.2 < ij.1) := by
      ext ij
      constructor
      · intro hij
        rw [Finset.mem_offDiag] at hij
        rcases lt_or_gt_of_ne hij.2.2 with hlt | hgt
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      · intro hij
        rcases Finset.mem_union.mp hij with h1 | h2
        · rw [Finset.mem_offDiag]
          exact ⟨Finset.mem_univ _, Finset.mem_univ _, ne_of_lt (Finset.mem_filter.mp h1).2⟩
        · rw [Finset.mem_offDiag]
          exact ⟨Finset.mem_univ _, Finset.mem_univ _, ne_of_gt (Finset.mem_filter.mp h2).2⟩
    have hsymm : (univ.filter (fun ij : Fin n × Fin n => ij.2 < ij.1)).card = P0.card := by
      apply Finset.card_bij (fun ij _ => (ij.2, ij.1))
      · intro ij hij
        have hij' := (Finset.mem_filter.mp hij).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij'⟩
      · intro a _ b _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro ij hij
        have hij' := (Finset.mem_filter.mp hij).2
        exact ⟨(ij.2, ij.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij'⟩, rfl⟩
    have h2P : 2 * P0.card = n * (n - 1) := by
      have := congrArg Finset.card hsplit
      rw [Finset.card_union_of_disjoint, hsymm, hoff] at this
      · omega
      · rw [Finset.disjoint_filter]
        intro ij _ h1 h2
        exact absurd h1 (not_lt.mpr (le_of_lt h2))
    have := Finset.card_le_card hsubP
    omega
  calc (badSet p n L).card ≤ ∑ ij ∈ P, (collSet p (L ij.1) (L ij.2)).card := h1
    _ ≤ ∑ _ij ∈ P, 1 := h2
    _ = P.card := h3
    _ ≤ n * (n - 1) / 2 := hcardP

/-- **Per-coset recovery bound**: if the success set on a coset is contained in `{y0} ∪ badSet`,
then it has at most `1 + C(n,2)` elements (hence recovery probability `≤ (1 + C(n,2))/p`). -/
theorem per_coset_recovery_bound (n : ℕ) (L : Fin n → ZMod p × ZMod p) (y0 : ZMod p)
    (S : Finset (ZMod p)) (hS : S ⊆ insert y0 (badSet p n L)) :
    S.card ≤ 1 + n * (n - 1) / 2 := by
  have h1 : S.card ≤ (insert y0 (badSet p n L)).card := Finset.card_le_card hS
  have h2 : (insert y0 (badSet p n L)).card ≤ (badSet p n L).card + 1 :=
    Finset.card_insert_le _ _
  have h3 : (badSet p n L).card ≤ n * (n - 1) / 2 := badSet_card_le p n L
  omega

/-- **Per-coset recovery probability**: `|S| / p ≤ (1 + C(n,2)) / p`. -/
theorem per_coset_recovery_prob (n : ℕ) (L : Fin n → ZMod p × ZMod p) (y0 : ZMod p)
    (S : Finset (ZMod p)) (hS : S ⊆ insert y0 (badSet p n L)) :
    (S.card : ℚ) / (p : ℚ) ≤ ((1 + n * (n - 1) / 2 : ℕ) : ℚ) / (p : ℚ) := by
  have hp : (0 : ℚ) < (p : ℚ) := by
    have := (Fact.out : Nat.Prime p).pos
    exact_mod_cast this
  apply div_le_div_of_nonneg_right _ (le_of_lt hp)
  have h := per_coset_recovery_bound p n L y0 S hS
  exact_mod_cast h

end BadSet

end ShoupComposite
