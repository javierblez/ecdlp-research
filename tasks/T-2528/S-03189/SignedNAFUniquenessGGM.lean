import Mathlib

/-!
# T-2528 (R65.1): Signed NAF Uniqueness, Exact Cardinality `2^W * C(L - W + 1, W)`,
# and Finite-r Generic-Group Lower Bound in Lean 4

Standalone Lean 4 + Mathlib formalization of the exact combinatorics and finite-`r`
generic-group lower bound for `L`-digit weight-`W` signed Non-Adjacent Form (NAF) scalars:

1. **Signed NAF Digit Representation & Integer-Value Uniqueness**:
   - `NAFDigit` (`neg`, `zero`, `pos`), `isValidNAF`, `nafWeight`, `nafVal`,
   - `nafVal_abs_lt_two_pow`: `|nafVal xs| < 2 ^ xs.length` for every valid NAF,
   - `naf_unique_of_val_eq`: any two valid NAF vectors of equal length with equal integer
     value `∑ d_i * 2^i` are IDENTICAL (`xs = ys`),
   - `naf_mod_r_injective_of_gt`: when `2 ^ (L + 1) ≤ r`, `xs ↦ (nafVal xs : ZMod r)` is
     injective on all valid length-`L` NAF vectors.
2. **Exact Cardinality `|NAF(L, W)| = 2^W * C(L - W + 1, W)`**:
   - Explicit finite enumeration `nafFinset L W : Finset (List NAFDigit)`,
   - `mem_nafFinset_iff`: `xs ∈ nafFinset L W ↔ xs.length = L ∧ isValidNAF xs ∧ nafWeight xs = W`,
   - `nafFinset_card`: `(nafFinset L W).card = 2 ^ W * (L - W + 1).choose W` for all `0 ≤ W ≤ L + 1`
     (in particular all `0 ≤ W ≤ (L + 1) / 2`),
   - `nafValImage_card`: the set of distinct integer NAF values has exact size `2^W * C(L - W + 1, W)`,
   - `nafModImage_card`: when `(nafVal · : ZMod r)` is injective on `nafFinset L W`, the modular
     scalar subset of `ZMod r` has exact size `2^W * C(L - W + 1, W)`.
3. **Finite-`r` Generic-Group Lower Bound & Query-Barrier Corollary**:
   - `linear_collision_card_le_one`: each nontrivial GGM collision equation `a + b * k = 0` (`b ≠ 0`)
     matches at most `1` secret `k : ZMod r`,
   - `naf_ggm_lower_bound`: for any `t` group queries (`M = C(t + 2, 2)` handle pairs) and any blind
     final guess, `Pr[solve in t queries] ≤ (C(t + 2, 2) + 1) / (2^W * C(L - W + 1, W))` in `ℚ`,
   - `naf_ggm_query_barrier`: reaching success probability `≥ 1 / 2` requires
     `2^W * C(L - W + 1, W) ≤ (t + 2)^2 + 2` (exact `Ω(sqrt(2^W * C(L - W + 1, W)))` barrier).

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace SignedNAFUniquenessGGM

open Finset

-- ============================================================================
-- Section 1: Signed NAF Digits, Validity & Exact Integer-Value Uniqueness
-- ============================================================================

section NAFUniqueness

/-- Signed binary NAF digit in `{-1, 0, +1}`. -/
inductive NAFDigit : Type
  | neg : NAFDigit
  | zero : NAFDigit
  | pos : NAFDigit
  deriving DecidableEq

/-- Integer value of a `NAFDigit`. -/
def NAFDigit.toInt : NAFDigit → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

/-- Non-Adjacent Form validity on a little-endian `List NAFDigit`:
    no two adjacent digits are both non-zero. -/
def isValidNAF : List NAFDigit → Prop
  | [] => True
  | [_] => True
  | d0 :: d1 :: rest => (d0 = .zero ∨ d1 = .zero) ∧ isValidNAF (d1 :: rest)

/-- Hamming weight (number of non-zero digits) of a `List NAFDigit`. -/
def nafWeight : List NAFDigit → ℕ
  | [] => 0
  | d :: rest => (if d = .zero then 0 else 1) + nafWeight rest

/-- Signed integer evaluation `∑ d_i * 2^i` of a little-endian `List NAFDigit`. -/
def nafVal : List NAFDigit → ℤ
  | [] => 0
  | d :: rest => d.toInt + 2 * nafVal rest

theorem isValidNAF_tail {d : NAFDigit} {rest : List NAFDigit} (h : isValidNAF (d :: rest)) :
    isValidNAF rest := by
  cases rest with
  | nil => trivial
  | cons d1 tl => exact h.2

/-- Every NAF digit satisfies `|d.toInt| ≤ 1`. -/
theorem NAFDigit.abs_toInt_le_one (d : NAFDigit) : |d.toInt| ≤ 1 := by
  cases d <;> decide

/-- Magnitude bound: every `List NAFDigit` satisfies `|nafVal xs| < 2 ^ xs.length`. -/
theorem nafVal_abs_lt_two_pow (xs : List NAFDigit) :
    |nafVal xs| < (2 : ℤ) ^ xs.length := by
  induction xs with
  | nil => simp [nafVal]
  | cons d rest ih =>
    have hd : |d.toInt| ≤ 1 := d.abs_toInt_le_one
    simp only [nafVal, List.length_cons, pow_succ]
    have htri : |d.toInt + 2 * nafVal rest| ≤ |d.toInt| + |2 * nafVal rest| :=
      abs_add_le d.toInt (2 * nafVal rest)
    have hmul : |2 * nafVal rest| = 2 * |nafVal rest| := by
      rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    linarith

/-- **Signed NAF Uniqueness Theorem**:
    Two valid NAF vectors `xs, ys` of equal length with equal integer value `nafVal xs = nafVal ys`
    are IDENTICAL (`xs = ys`)! -/
theorem naf_unique_of_val_eq (xs ys : List NAFDigit)
    (hlen : xs.length = ys.length)
    (hxs : isValidNAF xs) (hys : isValidNAF ys)
    (hval : nafVal xs = nafVal ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a xs' ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys' =>
      have hlen' : xs'.length = ys'.length := by simpa using hlen
      have hxs' : isValidNAF xs' := isValidNAF_tail hxs
      have hys' : isValidNAF ys' := isValidNAF_tail hys
      simp only [nafVal] at hval
      cases a <;> cases b
      · -- neg, neg
        have htail : nafVal xs' = nafVal ys' := by simp [NAFDigit.toInt] at hval; omega
        rw [ih ys' hlen' hxs' hys' htail]
      · -- neg, zero: odd = even contradiction
        simp [NAFDigit.toInt] at hval; omega
      · -- neg, pos: difference is 2, impossible since next digits must be zero (divisible by 4)
        cases xs' with
        | nil =>
          cases ys' with
          | nil => simp [NAFDigit.toInt, nafVal] at hval
          | cons _ _ => simp at hlen'
        | cons a1 xt =>
          cases ys' with
          | nil => simp at hlen'
          | cons b1 yt =>
            have ha1 : a1 = .zero := hxs.1.resolve_left (by decide)
            have hb1 : b1 = .zero := hys.1.resolve_left (by decide)
            subst ha1; subst hb1
            simp [NAFDigit.toInt, nafVal] at hval
            omega
      · -- zero, neg: even = odd contradiction
        simp [NAFDigit.toInt] at hval; omega
      · -- zero, zero
        have htail : nafVal xs' = nafVal ys' := by simp [NAFDigit.toInt] at hval; omega
        rw [ih ys' hlen' hxs' hys' htail]
      · -- zero, pos: even = odd contradiction
        simp [NAFDigit.toInt] at hval; omega
      · -- pos, neg: difference is 2, impossible since next digits must be zero (divisible by 4)
        cases xs' with
        | nil =>
          cases ys' with
          | nil => simp [NAFDigit.toInt, nafVal] at hval
          | cons _ _ => simp at hlen'
        | cons a1 xt =>
          cases ys' with
          | nil => simp at hlen'
          | cons b1 yt =>
            have ha1 : a1 = .zero := hxs.1.resolve_left (by decide)
            have hb1 : b1 = .zero := hys.1.resolve_left (by decide)
            subst ha1; subst hb1
            simp [NAFDigit.toInt, nafVal] at hval
            omega
      · -- pos, zero: odd = even contradiction
        simp [NAFDigit.toInt] at hval; omega
      · -- pos, pos
        have htail : nafVal xs' = nafVal ys' := by simp [NAFDigit.toInt] at hval; omega
        rw [ih ys' hlen' hxs' hys' htail]

/-- **Sufficient Condition for Modular Injectivity**:
    Whenever `2 ^ (L + 1) ≤ r`, the modular evaluation map `xs ↦ (nafVal xs : ZMod r)` is
    injective on all length-`L` valid NAF vectors! -/
theorem naf_mod_r_injective_of_gt (r L : ℕ) (hr : 2 ^ (L + 1) ≤ r)
    (xs ys : List NAFDigit) (hlx : xs.length = L) (hly : ys.length = L)
    (hxs : isValidNAF xs) (hys : isValidNAF ys)
    (hmod : (nafVal xs : ZMod r) = (nafVal ys : ZMod r)) : xs = ys := by
  have hsub0 : ((nafVal xs - nafVal ys : ℤ) : ZMod r) = 0 := by
    push_cast; exact sub_eq_zero.mpr hmod
  have hdvd : (r : ℤ) ∣ (nafVal xs - nafVal ys) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
  have hbx : |nafVal xs| < (2 : ℤ) ^ L := by rw [← hlx]; exact nafVal_abs_lt_two_pow xs
  have hby : |nafVal ys| < (2 : ℤ) ^ L := by rw [← hly]; exact nafVal_abs_lt_two_pow ys
  have hdiff_lt : |nafVal xs - nafVal ys| < (r : ℤ) := by
    have htri : |nafVal xs - nafVal ys| ≤ |nafVal xs| + |nafVal ys| := abs_sub _ _
    have hrZ : (2 : ℤ) ^ (L + 1) ≤ (r : ℤ) := by exact_mod_cast hr
    have h2 : (2 : ℤ) ^ (L + 1) = (2 : ℤ) ^ L + (2 : ℤ) ^ L := by rw [pow_succ]; ring
    linarith
  have hzero : nafVal xs - nafVal ys = 0 := by
    rcases hdvd with ⟨q, hq⟩
    by_contra hne
    have hq_ne : q ≠ 0 := by
      intro hq0; rw [hq0, mul_zero] at hq; exact hne hq
    have hq_abs : 1 ≤ |q| := Int.one_le_abs hq_ne
    have hr_pos : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
    have hge : (r : ℤ) ≤ |nafVal xs - nafVal ys| := by
      rw [hq, abs_mul, abs_of_nonneg hr_pos]
      nlinarith
    linarith
  exact naf_unique_of_val_eq xs ys (hlx.trans hly.symm) hxs hys (sub_eq_zero.mp hzero)

end NAFUniqueness

-- ============================================================================
-- Section 2: Exact Cardinality |NAF(L, W)| = 2^W * C(L - W + 1, W)
-- ============================================================================

section NAFCardinality

/-- Exact recursive `Finset` enumeration of all length-`L`, weight-`W` valid NAF vectors. -/
def nafFinset : ℕ → ℕ → Finset (List NAFDigit)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | 1, 0 => {[.zero]}
  | 1, 1 => {[.pos], [.neg]}
  | 1, _ + 2 => ∅
  | L + 2, 0 => (nafFinset (L + 1) 0).image (NAFDigit.zero :: ·)
  | L + 2, W + 1 =>
      (nafFinset (L + 1) (W + 1)).image (NAFDigit.zero :: ·) ∪
      (nafFinset L W).image (fun xs => NAFDigit.pos :: NAFDigit.zero :: xs) ∪
      (nafFinset L W).image (fun xs => NAFDigit.neg :: NAFDigit.zero :: xs)

/-- **Exact Membership Characterization**:
    `xs ∈ nafFinset L W ↔ xs.length = L ∧ isValidNAF xs ∧ nafWeight xs = W`. -/
theorem mem_nafFinset_iff (L W : ℕ) (xs : List NAFDigit) :
    xs ∈ nafFinset L W ↔ xs.length = L ∧ isValidNAF xs ∧ nafWeight xs = W := by
  induction L using Nat.strong_induction_on generalizing W xs with
  | _ L ih =>
    match L, W with
    | 0, 0 =>
      simp only [nafFinset, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, trivial, rfl⟩
      · rintro ⟨hl, _, _⟩; exact List.eq_nil_of_length_eq_zero hl
    | 0, W + 1 =>
      simp only [nafFinset, Finset.notMem_empty, false_iff, not_and]
      intro hl _ hw
      have hnil := List.eq_nil_of_length_eq_zero hl
      subst hnil
      simp [nafWeight] at hw
    | 1, 0 =>
      simp only [nafFinset, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, trivial, by decide⟩
      · rintro ⟨hl, _, hw⟩
        cases xs with
        | nil => simp at hl
        | cons d rest =>
          have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
          subst hnil
          cases d <;> simp [nafWeight] at hw ⊢
    | 1, 1 =>
      simp only [nafFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl) <;> exact ⟨rfl, trivial, by decide⟩
      · rintro ⟨hl, _, hw⟩
        cases xs with
        | nil => simp at hl
        | cons d rest =>
          have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
          subst hnil
          cases d <;> simp [nafWeight] at hw ⊢
    | 1, W + 2 =>
      simp only [nafFinset, Finset.notMem_empty, false_iff, not_and]
      intro hl _ hw
      cases xs with
      | nil => simp at hl
      | cons d rest =>
        have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
        subst hnil
        cases d <;> simp [nafWeight] at hw
    | L + 2, 0 =>
      simp only [nafFinset, Finset.mem_image]
      constructor
      · rintro ⟨ys, hys, rfl⟩
        have ⟨hl, hv, hw⟩ := (ih (L + 1) (by omega) 0 ys).mp hys
        refine ⟨by simp [hl], ?_, by simp [nafWeight, hw]⟩
        cases ys with
        | nil => simp at hl
        | cons d1 tl => exact ⟨Or.inl rfl, hv⟩
      · rintro ⟨hl, hv, hw⟩
        cases xs with
        | nil => simp at hl
        | cons d ys =>
          have hd : d = .zero := by
            cases d <;> simp [nafWeight] at hw ⊢
          subst hd
          refine ⟨ys, (ih (L + 1) (by omega) 0 ys).mpr ⟨by simpa using hl, isValidNAF_tail hv, ?_⟩, rfl⟩
          simpa [nafWeight] using hw
    | L + 2, W + 1 =>
      simp only [nafFinset, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ((⟨ys, hys, rfl⟩ | ⟨ys, hys, rfl⟩) | ⟨ys, hys, rfl⟩)
        · have ⟨hl, hv, hw⟩ := (ih (L + 1) (by omega) (W + 1) ys).mp hys
          refine ⟨by simp [hl], ?_, by simp [nafWeight, hw]⟩
          cases ys with
          | nil => simp at hl
          | cons d1 tl => exact ⟨Or.inl rfl, hv⟩
        · have ⟨hl, hv, hw⟩ := (ih L (by omega) W ys).mp hys
          refine ⟨by simp [hl], ?_, by simp [nafWeight, hw]; omega⟩
          refine ⟨Or.inr rfl, ?_⟩
          cases ys with
          | nil => trivial
          | cons d2 tl => exact ⟨Or.inl rfl, hv⟩
        · have ⟨hl, hv, hw⟩ := (ih L (by omega) W ys).mp hys
          refine ⟨by simp [hl], ?_, by simp [nafWeight, hw]; omega⟩
          refine ⟨Or.inr rfl, ?_⟩
          cases ys with
          | nil => trivial
          | cons d2 tl => exact ⟨Or.inl rfl, hv⟩
      · rintro ⟨hl, hv, hw⟩
        cases xs with
        | nil => simp at hl
        | cons d0 rest =>
          cases rest with
          | nil => simp at hl
          | cons d1 tl =>
            cases d0
            · -- neg: must have d1 = zero
              have hd1 : d1 = .zero := hv.1.resolve_left (by decide)
              subst hd1
              right
              refine ⟨tl, (ih L (by omega) W tl).mpr ⟨by simpa using hl, isValidNAF_tail hv.2, ?_⟩, rfl⟩
              simp [nafWeight] at hw; omega
            · -- zero
              left; left
              refine ⟨d1 :: tl, (ih (L + 1) (by omega) (W + 1) (d1 :: tl)).mpr
                ⟨by simpa using hl, hv.2, ?_⟩, rfl⟩
              simpa [nafWeight] using hw
            · -- pos: must have d1 = zero
              have hd1 : d1 = .zero := hv.1.resolve_left (by decide)
              subst hd1
              left; right
              refine ⟨tl, (ih L (by omega) W tl).mpr ⟨by simpa using hl, isValidNAF_tail hv.2, ?_⟩, rfl⟩
              simp [nafWeight] at hw; omega

/-- **Exact Cardinality Theorem `|NAF(L, W)| = 2^W * C(L + 1 - W, W)`** (for all `L, W : ℕ`). -/
theorem nafFinset_card_all (L W : ℕ) :
    (nafFinset L W).card = 2 ^ W * (L + 1 - W).choose W := by
  induction L using Nat.strong_induction_on generalizing W with
  | _ L ih =>
    match L, W with
    | 0, 0 => simp [nafFinset]
    | 0, W + 1 =>
      simp only [nafFinset, Finset.card_empty]
      have h0 : 0 + 1 - (W + 1) = 0 := by omega
      rw [h0, Nat.choose_zero_succ, mul_zero]
    | 1, 0 => simp [nafFinset]
    | 1, 1 =>
      have hne : ([NAFDigit.pos] : List NAFDigit) ≠ [.neg] := by decide
      simp [nafFinset, hne]
    | 1, W + 2 =>
      simp only [nafFinset, Finset.card_empty]
      have h0 : 1 + 1 - (W + 2) = 0 := by omega
      rw [h0, Nat.choose_zero_succ, mul_zero]
    | L + 2, 0 =>
      simp only [nafFinset]
      rw [Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)]
      rw [ih (L + 1) (by omega) 0]
      simp
    | L + 2, W + 1 =>
      simp only [nafFinset]
      let A := (nafFinset (L + 1) (W + 1)).image (NAFDigit.zero :: ·)
      let B := (nafFinset L W).image (fun xs => NAFDigit.pos :: NAFDigit.zero :: xs)
      let C := (nafFinset L W).image (fun xs => NAFDigit.neg :: NAFDigit.zero :: xs)
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        rcases Finset.mem_image.mp hxA with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hxB with ⟨_, _, h⟩
        exact NAFDigit.noConfusion (List.cons.inj h).1
      have hABC : Disjoint (A ∪ B) C := by
        rw [Finset.disjoint_left]
        intro x hxAB hxC
        rcases Finset.mem_image.mp hxC with ⟨_, _, rfl⟩
        rcases Finset.mem_union.mp hxAB with hxA | hxB
        · rcases Finset.mem_image.mp hxA with ⟨_, _, h⟩
          exact NAFDigit.noConfusion (List.cons.inj h).1
        · rcases Finset.mem_image.mp hxB with ⟨_, _, h⟩
          exact NAFDigit.noConfusion (List.cons.inj h).1
      have hA_card : A.card = (nafFinset (L + 1) (W + 1)).card :=
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
      have hB_card : B.card = (nafFinset L W).card :=
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2)
      have hC_card : C.card = (nafFinset L W).card :=
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2)
      change (A ∪ B ∪ C).card = _
      rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB,
        hA_card, hB_card, hC_card, ih (L + 1) (by omega) (W + 1), ih L (by omega) W]
      by_cases hWL : W ≤ L + 1
      · have h1 : L + 1 + 1 - (W + 1) = L + 1 - W := by omega
        have h2 : L + 2 + 1 - (W + 1) = (L + 1 - W) + 1 := by omega
        rw [h1, h2, Nat.choose_succ_succ, pow_succ]
        ring
      · have h1 : L + 1 + 1 - (W + 1) = 0 := by omega
        have h2 : L + 1 - W = 0 := by omega
        have h3 : L + 2 + 1 - (W + 1) ≤ W := by omega
        have hc3 : (L + 2 + 1 - (W + 1)).choose (W + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hc2 : (0 : ℕ).choose W = 0 := by
          cases W with
          | zero => omega
          | succ _ => exact Nat.choose_zero_succ _
        rw [h1, h2, hc3, hc2, Nat.choose_zero_succ]
        ring

/-- **Exact Cardinality `|NAF(L, W)| = 2^W * C(L - W + 1, W)`** for all `0 ≤ W ≤ (L + 1) / 2`
    (in fact all `W ≤ L + 1`). -/
theorem nafFinset_card (L W : ℕ) (hW : W ≤ (L + 1) / 2) :
    (nafFinset L W).card = 2 ^ W * (L - W + 1).choose W := by
  have hWL : W ≤ L := by omega
  have heq : L + 1 - W = L - W + 1 := by omega
  rw [nafFinset_card_all L W, heq]

/-- Positivity of `|NAF(L, W)|` for every `0 ≤ W ≤ (L + 1) / 2`. -/
theorem nafCard_pos (L W : ℕ) (hW : W ≤ (L + 1) / 2) :
    0 < 2 ^ W * (L - W + 1).choose W := by
  have h1 : W ≤ L - W + 1 := by omega
  exact Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (Nat.choose_pos h1)

/-- **Exact Distinct Integer NAF Scalar Count**:
    By NAF uniqueness, `(nafFinset L W).image nafVal` has exact cardinality `2^W * C(L - W + 1, W)`. -/
theorem nafValImage_card (L W : ℕ) (hW : W ≤ (L + 1) / 2) :
    ((nafFinset L W).image nafVal).card = 2 ^ W * (L - W + 1).choose W := by
  rw [Finset.card_image_of_injOn, nafFinset_card L W hW]
  intro xs hxs ys hys heq
  have ⟨hlx, hvx, _⟩ := (mem_nafFinset_iff L W xs).mp hxs
  have ⟨hly, hvy, _⟩ := (mem_nafFinset_iff L W ys).mp hys
  exact naf_unique_of_val_eq xs ys (hlx.trans hly.symm) hvx hvy heq

/-- **Exact Modular NAF Scalar Count in `ZMod r`**:
    Whenever `xs ↦ (nafVal xs : ZMod r)` is injective on `nafFinset L W`, its image in `ZMod r`
    has exact cardinality `2^W * C(L - W + 1, W)`. -/
theorem nafModImage_card (r L W : ℕ) (hW : W ≤ (L + 1) / 2)
    (hinj : Set.InjOn (fun xs => (nafVal xs : ZMod r)) ↑(nafFinset L W)) :
    ((nafFinset L W).image (fun xs => (nafVal xs : ZMod r))).card =
    2 ^ W * (L - W + 1).choose W := by
  rw [Finset.card_image_of_injOn hinj, nafFinset_card L W hW]

end NAFCardinality

-- ============================================================================
-- Section 3: Finite-r Generic-Group Lower Bound & Query-Barrier Corollary
-- ============================================================================

section NAFGenericGroupBound

variable {r : ℕ} [Fact r.Prime]

/-- Each nontrivial linear collision equation `a + b * k = 0` (`b ≠ 0`) in `ZMod r` matches
    at most `1` secret scalar `k ∈ S`. -/
theorem linear_collision_card_le_one (S : Finset (ZMod r)) (a b : ZMod r) (hb : b ≠ 0) :
    (S.filter (fun k : ZMod r => a + b * k = 0)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro k1 h1 k2 h2
  simp only [Finset.mem_filter] at h1 h2
  have hmul : b * (k1 - k2) = 0 := by linear_combination h1.2 - h2.2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb)

/-- **Finite-`r` Generic-Group Lower Bound for `NAF(L, W)` Scalars**:
    In a generic group of prime order `r`, when `xs ↦ (nafVal xs : ZMod r)` is injective on
    `nafFinset L W` (`0 ≤ W ≤ (L + 1) / 2`), ANY `t`-query generic adversary (producing
    `M = C(t + 2, 2)` nontrivial collision relations `a_j + b_j * k = 0` with `b_j ≠ 0` plus
    1 blind guess `k_guess`) succeeds with probability at most
    `(C(t + 2, 2) + 1) / (2^W * C(L - W + 1, W))` in `ℚ`! -/
theorem naf_ggm_lower_bound (L W t : ℕ) (hW : W ≤ (L + 1) / 2)
    (hinj : Set.InjOn (fun xs => (nafVal xs : ZMod r)) ↑(nafFinset L W))
    (a b : Fin ((t + 2).choose 2) → ZMod r) (hb : ∀ j, b j ≠ 0) (k_guess : ZMod r) :
    let S := (nafFinset L W).image (fun xs => (nafVal xs : ZMod r))
    let Win := S.filter (fun k : ZMod r =>
      k = k_guess ∨ ∃ j : Fin ((t + 2).choose 2), a j + b j * k = 0)
    (Win.card : ℚ) / (S.card : ℚ) ≤
    (((t + 2).choose 2 + 1 : ℕ) : ℚ) / ((2 ^ W * (L - W + 1).choose W : ℕ) : ℚ) := by
  intro S Win
  have hScard : S.card = 2 ^ W * (L - W + 1).choose W := nafModImage_card r L W hW hinj
  have hpos : (0 : ℚ) < ((2 ^ W * (L - W + 1).choose W : ℕ) : ℚ) := by
    exact_mod_cast nafCard_pos L W hW
  have hsub : Win ⊆ S.filter (fun k => k = k_guess) ∪
      Finset.univ.biUnion (fun j : Fin ((t + 2).choose 2) => S.filter (fun k => a j + b j * k = 0)) := by
    intro k hk
    simp only [Win, Finset.mem_filter] at hk
    rcases hk.2 with hEq | ⟨j, hj⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk.1, hEq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hk.1, hj⟩⟩)
  have hguess : (S.filter (fun k : ZMod r => k = k_guess)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp only [Finset.mem_filter] at hx hy
    exact hx.2.trans hy.2.symm
  have hwin_le : Win.card ≤ (t + 2).choose 2 + 1 := by
    calc Win.card
        ≤ (S.filter (fun k => k = k_guess) ∪
            Finset.univ.biUnion (fun j : Fin ((t + 2).choose 2) =>
              S.filter (fun k => a j + b j * k = 0))).card := Finset.card_le_card hsub
      _ ≤ (S.filter (fun k => k = k_guess)).card +
            (Finset.univ.biUnion (fun j : Fin ((t + 2).choose 2) =>
              S.filter (fun k => a j + b j * k = 0))).card := Finset.card_union_le _ _
      _ ≤ 1 + ∑ j : Fin ((t + 2).choose 2), (S.filter (fun k => a j + b j * k = 0)).card :=
            Nat.add_le_add hguess Finset.card_biUnion_le
      _ ≤ 1 + ∑ _j : Fin ((t + 2).choose 2), 1 := by
            apply Nat.add_le_add_left
            exact Finset.sum_le_sum (fun j _ => linear_collision_card_le_one S (a j) (b j) (hb j))
      _ = (t + 2).choose 2 + 1 := by simp [add_comm]
  rw [hScard]
  have hq : (Win.card : ℚ) ≤ (((t + 2).choose 2 + 1 : ℕ) : ℚ) := by exact_mod_cast hwin_le
  exact div_le_div_of_nonneg_right hq (le_of_lt hpos)

omit [Fact r.Prime] in
/-- **Square-Root Query-Barrier Corollary**:
    Whenever `(C(t + 2, 2) + 1) / (2^W * C(L - W + 1, W)) ≥ 1 / 2` (for `0 ≤ W ≤ (L + 1) / 2`),
    we have `2^W * C(L - W + 1, W) ≤ (t + 2)^2 + 2`, establishing the exact
    `Ω(sqrt(2^W * C(L - W + 1, W)))` generic-group query lower bound! -/
theorem naf_ggm_query_barrier (L W t : ℕ) (hW : W ≤ (L + 1) / 2)
    (hadv : (1 / 2 : ℚ) ≤
      (((t + 2).choose 2 + 1 : ℕ) : ℚ) / ((2 ^ W * (L - W + 1).choose W : ℕ) : ℚ)) :
    2 ^ W * (L - W + 1).choose W ≤ (t + 2) ^ 2 + 2 := by
  have hpos : (0 : ℚ) < ((2 ^ W * (L - W + 1).choose W : ℕ) : ℚ) := by
    exact_mod_cast nafCard_pos L W hW
  have hmul := (le_div_iff₀ hpos).mp hadv
  have hq : ((2 ^ W * (L - W + 1).choose W : ℕ) : ℚ) ≤
      ((2 * (t + 2).choose 2 + 2 : ℕ) : ℚ) := by
    push_cast at hmul ⊢
    linarith
  have hnat : 2 ^ W * (L - W + 1).choose W ≤ 2 * (t + 2).choose 2 + 2 := by exact_mod_cast hq
  have hch : 2 * (t + 2).choose 2 ≤ (t + 2) ^ 2 := by
    have h2 : 2 * (t + 2).choose 2 = (t + 2) * (t + 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (t + 2) |>.two_dvd)
    have hle_sq : (t + 2) * (t + 1) ≤ (t + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega
  omega

end NAFGenericGroupBound

end SignedNAFUniquenessGGM
