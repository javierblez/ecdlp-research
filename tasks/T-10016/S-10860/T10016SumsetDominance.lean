import Mathlib

/-!
# T-10016 (D-03): Exact Sumset Dominance of `f3` over `f2` Decomposition Rates

Formalization in `ECDLP.D03.SumsetDominance` (zero `sorry`, zero warnings, standard axioms only):
1. Universal weak dominance in any finite `AddCommGroup G`: for any nonempty factor base
   `F : Finset G`, `|(F + F)| ≤ |(F + F + F)|`, and when `F` is negation-closed (`-F = F`),
   `0 ∈ F + F` and `|(F + F).erase 0| ≤ |(F + F + F).erase 0|`.
2. Rational decomposition-rate dominance `rate_f2 ≤ rate_f3` (both over all `G` and over
   nonzero targets `G \ {0}`).
3. Strict dominance over prime-order `ZMod r` via Cauchy–Davenport (`ZMod.cauchy_davenport`):
   whenever `r` is prime, `2 ≤ F.card`, and `(F + F).card < r` (i.e., `f2` has not already
   saturated the entire group), strictly `(F + F).card < (F + F + F).card` and
   `rate_f2 < rate_f3` (both full-group and nonzero-target for negation-closed `F`).
-/

namespace ECDLP.D03.SumsetDominance

open scoped Pointwise

/-- Theorem 1 (Universal translation bound): In any commutative additive group `G`,
for any finite subsets `A, F : Finset G` with `F.Nonempty`, `A.card ≤ (A + F).card`. -/
theorem card_le_card_add_right {G : Type} [AddCommGroup G] [DecidableEq G]
    (A F : Finset G) (hF : F.Nonempty) :
    A.card ≤ (A + F).card := by
  rcases hF with ⟨a₀, ha₀⟩
  refine Finset.card_le_card_of_injOn (fun x => x + a₀) ?_ ?_
  · intro x hx
    exact Finset.add_mem_add hx ha₀
  · intro x _ y _ hxy
    exact add_right_cancel hxy

/-- Theorem 2 (Universal `f3 ≥ f2` full-group cardinality): For any nonempty factor base
`F : Finset G`, the 3-fold sumset is at least as large as the 2-fold sumset. -/
theorem card_sum2_le_card_sum3 {G : Type} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (hF : F.Nonempty) :
    (F + F).card ≤ (F + F + F).card :=
  card_le_card_add_right (F + F) F hF

/-- Theorem 3 (Negation-closed factor base contains `0` in `2F`):
If `F` is nonempty and negation-closed (`∀ x ∈ F, -x ∈ F`), then `0 ∈ F + F`. -/
theorem zero_mem_sum2_of_neg_closed {G : Type} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (hF : F.Nonempty) (hneg : ∀ x ∈ F, -x ∈ F) :
    (0 : G) ∈ F + F := by
  rcases hF with ⟨x, hx⟩
  have hmem : x + (-x) ∈ F + F := Finset.add_mem_add hx (hneg x hx)
  rwa [add_neg_cancel] at hmem

/-- Theorem 4 (Universal `f3 ≥ f2` nonzero-target cardinality): For any nonempty
negation-closed factor base `F : Finset G`, `|(F + F).erase 0| ≤ |(F + F + F).erase 0|`. -/
theorem card_sum2_erase_zero_le_card_sum3_erase_zero {G : Type} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (hF : F.Nonempty) (hneg : ∀ x ∈ F, -x ∈ F) :
    ((F + F).erase 0).card ≤ ((F + F + F).erase 0).card := by
  have h0 : (0 : G) ∈ F + F := zero_mem_sum2_of_neg_closed F hF hneg
  have h23 : (F + F).card ≤ (F + F + F).card := card_sum2_le_card_sum3 F hF
  rw [Finset.card_erase_of_mem h0]
  by_cases h03 : (0 : G) ∈ F + F + F
  · rw [Finset.card_erase_of_mem h03]
    omega
  · rw [Finset.erase_eq_of_notMem h03]
    omega

/-- Theorem 5 (Universal `f3 ≥ f2` rational decomposition rate over all `r` elements of `ZMod r`). -/
theorem f2_rate_le_f3_rate (r : ℕ) [NeZero r] (F : Finset (ZMod r)) (hF : F.Nonempty) :
    ((F + F).card : ℚ) / (r : ℚ) ≤ ((F + F + F).card : ℚ) / (r : ℚ) := by
  have hr : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_sum2_le_card_sum3 F hF)) hr

/-- Theorem 6 (Universal `f3 ≥ f2` rational nonzero-target rate over `r - 1` nonzero points). -/
theorem f2_nonzero_rate_le_f3_nonzero_rate (r : ℕ) [NeZero r] (F : Finset (ZMod r))
    (hF : F.Nonempty) (hneg : ∀ x ∈ F, -x ∈ F) :
    (((F + F).erase 0).card : ℚ) / ((r - 1 : ℕ) : ℚ) ≤
      (((F + F + F).erase 0).card : ℚ) / ((r - 1 : ℕ) : ℚ) := by
  have hr : (0 : ℚ) ≤ ((r - 1 : ℕ) : ℚ) := Nat.cast_nonneg (r - 1)
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_sum2_erase_zero_le_card_sum3_erase_zero F hF hneg)) hr

/-- Theorem 7 (Cauchy–Davenport strict sumset growth in prime-order `ZMod r`):
For prime `r`, if `2 ≤ F.card` and `(F + F).card < r` (non-saturated `2F`), then
strictly `(F + F).card < (F + F + F).card`. -/
theorem card_sum2_lt_card_sum3_prime (r : ℕ) (hr : r.Prime)
    (F : Finset (ZMod r)) (hF2 : 2 ≤ F.card) (hnsat : (F + F).card < r) :
    (F + F).card < (F + F + F).card := by
  have : Fact r.Prime := ⟨hr⟩
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  have h2ne : (F + F).Nonempty := Finset.Nonempty.add hFne hFne
  have hcd : min r ((F + F).card + F.card - 1) ≤ (F + F + F).card :=
    ZMod.cauchy_davenport hr h2ne hFne
  have hlt : (F + F).card < min r ((F + F).card + F.card - 1) := by
    rw [lt_min_iff]
    exact ⟨hnsat, by omega⟩
  exact lt_of_lt_of_le hlt hcd

/-- Theorem 8 (Strict `f3 > f2` full-group rational rate in prime-order `ZMod r`):
Under `r` prime, `2 ≤ F.card`, and `(F + F).card < r`, strictly `rate_f2 < rate_f3`. -/
theorem f2_rate_lt_f3_rate_prime (r : ℕ) (hr : r.Prime)
    (F : Finset (ZMod r)) (hF2 : 2 ≤ F.card) (hnsat : (F + F).card < r) :
    ((F + F).card : ℚ) / (r : ℚ) < ((F + F + F).card : ℚ) / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr.pos
  exact div_lt_div_of_pos_right
    (Nat.cast_lt.mpr (card_sum2_lt_card_sum3_prime r hr F hF2 hnsat)) hrpos

/-- Theorem 9 (Strict `f3 > f2` nonzero-target rational rate in prime-order `ZMod r`):
For prime `r`, negation-closed `F` with `2 ≤ F.card` and `(F + F).card < r`,
strictly `|2F \ {0}| / (r - 1) < |3F \ {0}| / (r - 1)`. -/
theorem f2_nonzero_rate_lt_f3_nonzero_rate_prime (r : ℕ) (hr : r.Prime)
    (F : Finset (ZMod r)) (hF2 : 2 ≤ F.card) (hneg : ∀ x ∈ F, -x ∈ F)
    (hnsat : (F + F).card < r) :
    (((F + F).erase 0).card : ℚ) / ((r - 1 : ℕ) : ℚ) <
      (((F + F + F).erase 0).card : ℚ) / ((r - 1 : ℕ) : ℚ) := by
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  have h0 : (0 : ZMod r) ∈ F + F := zero_mem_sum2_of_neg_closed F hFne hneg
  have hlt_full : (F + F).card < (F + F + F).card :=
    card_sum2_lt_card_sum3_prime r hr F hF2 hnsat
  have hpos2 : 0 < (F + F).card := Finset.card_pos.mpr ⟨0, h0⟩
  have hlt_nz : ((F + F).erase 0).card < ((F + F + F).erase 0).card := by
    rw [Finset.card_erase_of_mem h0]
    by_cases h03 : (0 : ZMod r) ∈ F + F + F
    · rw [Finset.card_erase_of_mem h03]
      omega
    · rw [Finset.erase_eq_of_notMem h03]
      omega
  have hr1 : (0 : ℚ) < ((r - 1 : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr.one_lt)
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt_nz) hr1

/-- Theorem 10 (Saturation boundary characterization): When `(F + F).card = r`
(full-group `f2` saturation), `(F + F + F).card = r` as well, giving exact equality
`rate_f3 = rate_f2 = 1` (showing why `≥` is unconditional while strict `>` requires
non-saturation `(F + F).card < r`). -/
theorem saturation_boundary_eq (r : ℕ) [NeZero r] (F : Finset (ZMod r))
    (hF : F.Nonempty) (hsat : (F + F).card = r) :
    (F + F + F).card = r := by
  have hle : (F + F + F).card ≤ r := by
    have hcard : (F + F + F).card ≤ Fintype.card (ZMod r) := Finset.card_le_univ (F + F + F)
    rwa [ZMod.card] at hcard
  have h23 : (F + F).card ≤ (F + F + F).card := card_sum2_le_card_sum3 F hF
  omega

end ECDLP.D03.SumsetDominance
