import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

namespace Threshold

noncomputable def cost (m τ α : ℝ) : ℝ :=
  max (2 * α) (α + τ + max 0 (1 - m * α))

noncomputable def minimizer (m τ : ℝ) : ℝ :=
  if τ ≤ 1 / m then (1 + τ) / (m + 1) else 1 / m

noncomputable def beta (m τ : ℝ) : ℝ :=
  if τ ≤ 1 / m then 2 * ((1 + τ) / (m + 1)) else 1 / m + τ

theorem minimax {m τ : ℝ} (hm : 2 ≤ m) (hτ : 0 ≤ τ) :
    0 < minimizer m τ ∧ cost m τ (minimizer m τ) = beta m τ ∧
      ∀ α : ℝ, beta m τ ≤ cost m τ α := by
  have hmpos : 0 < m := by linarith
  have hm1pos : 0 < m + 1 := by linarith
  have hm1 : 0 ≤ m - 1 := by linarith
  unfold minimizer beta
  split_ifs with hsplit
  · let a : ℝ := (1 + τ) / (m + 1)
    change 0 < a ∧ cost m τ a = 2 * a ∧ ∀ α : ℝ, 2 * a ≤ cost m τ α
    have ha : a * (m + 1) = 1 + τ := (div_mul_cancel₀ _ (ne_of_gt hm1pos))
    have ht : τ * m ≤ 1 := (le_div_iff₀ hmpos).mp hsplit
    have hamScaled : a * m * (m + 1) ≤ 1 * (m + 1) := by
      calc
        a * m * (m + 1) = (a * (m + 1)) * m := by ring
        _ = (1 + τ) * m := by rw [ha]
        _ ≤ 1 * (m + 1) := by nlinarith only [ht]
    have ham : a * m ≤ 1 := by
      by_contra hn
      exact (not_lt_of_ge hamScaled) (mul_lt_mul_of_pos_right (lt_of_not_ge hn) hm1pos)
    have hv : a + τ + (1 - m * a) = 2 * a := by nlinarith only [ha]
    refine ⟨div_pos (by linarith) hm1pos, ?_, ?_⟩
    · unfold cost
      rw [max_eq_right (show 0 ≤ 1 - m * a by nlinarith only [ham]), hv, max_self]
    · intro α
      unfold cost
      by_cases halpha : a ≤ α
      · exact le_trans (by linarith) (le_max_left _ _)
      · have hSlope := mul_le_mul_of_nonneg_left (le_of_not_ge halpha) hm1
        calc
          2 * a = a + τ + (1 - m * a) := hv.symm
          _ ≤ α + τ + (1 - m * α) := by nlinarith only [hSlope]
          _ ≤ α + τ + max 0 (1 - m * α) := add_le_add (le_refl _) (le_max_right _ _)
          _ ≤ max (2 * α) (α + τ + max 0 (1 - m * α)) := le_max_right _ _
  · let a : ℝ := 1 / m
    change 0 < a ∧ cost m τ a = a + τ ∧ ∀ α : ℝ, a + τ ≤ cost m τ α
    have ha : a * m = 1 := div_mul_cancel₀ _ (ne_of_gt hmpos)
    have hta : a < τ := lt_of_not_ge hsplit
    refine ⟨div_pos one_pos hmpos, ?_, ?_⟩
    · unfold cost
      rw [show 1 - m * a = 0 by nlinarith only [ha], max_self, add_zero,
        max_eq_right (show 2 * a ≤ a + τ by linarith)]
    · intro α
      unfold cost
      by_cases halpha : a ≤ α
      · have hz : (0 : ℝ) ≤ max 0 (1 - m * α) := le_max_left _ _
        exact le_trans (by linarith) (le_max_right _ _)
      · have hSlope := mul_le_mul_of_nonneg_left (le_of_not_ge halpha) hm1
        calc
          a + τ ≤ α + τ + (1 - m * α) := by nlinarith only [ha, hSlope]
          _ ≤ α + τ + max 0 (1 - m * α) := add_le_add (le_refl _) (le_max_right _ _)
          _ ≤ max (2 * α) (α + τ + max 0 (1 - m * α)) := le_max_right _ _

theorem infimum {m τ : ℝ} (hm : 2 ≤ m) (hτ : 0 ≤ τ) :
    sInf (cost m τ '' Set.Ioi 0) = beta m τ := by
  obtain ⟨hpos, hval, hle⟩ := minimax hm hτ
  apply IsLeast.csInf_eq
  refine ⟨⟨minimizer m τ, hpos, hval⟩, ?_⟩
  rintro _ ⟨α, _, rfl⟩
  exact hle α

theorem at_breakpoint {m : ℝ} (hm : 2 ≤ m) :
    minimizer m (1 / m) = 1 / m ∧ beta m (1 / m) = 1 / m + 1 / m := by
  have hmpos : 0 < m := by linarith
  have hm1pos : 0 < m + 1 := by linarith
  have hone : (1 / m) * m = 1 := div_mul_cancel₀ _ (ne_of_gt hmpos)
  have hratio : (1 + 1 / m) / (m + 1) = 1 / m := by
    apply (div_eq_iff (ne_of_gt hm1pos)).mpr
    rw [mul_add, hone, mul_one]
  simp only [minimizer, beta, ite_eq_left (le_refl (1 / m : ℝ)), hratio]
  exact ⟨True.intro, two_mul _⟩

theorem threshold {m : ℕ} {τ : ℝ} (hm : 2 ≤ m) (hτ : 0 ≤ τ) :
    beta (m : ℝ) τ < 1 / 2 ↔ 4 ≤ m ∧ τ < ((m : ℝ) - 2) / (2 * (m : ℝ)) := by
  have hmReal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hm1pos : 0 < (m : ℝ) + 1 := by linarith
  have hden : 0 < 2 * (m : ℝ) := by linarith
  have hone : (1 / (m : ℝ)) * (m : ℝ) = 1 := div_mul_cancel₀ _ (ne_of_gt hmpos)
  unfold beta
  split_ifs with hs
  · have hEquiv :
        2 * ((1 + τ) / ((m : ℝ) + 1)) < (1 : ℝ) / 2 ↔
          4 * (1 + τ) < (m : ℝ) + 1 := by
      rw [← mul_div_assoc, div_lt_iff₀ hm1pos]
      constructor <;> intro H <;> linarith
    rw [hEquiv]
    by_cases hsmall : m < 4
    · have hle : m ≤ 3 := by omega
      have hleReal : (m : ℝ) ≤ 3 := by exact_mod_cast hle
      constructor
      · intro H
        exfalso
        linarith
      · intro H
        exact (not_le_of_gt hsmall H.1).elim
    · have hfour : 4 ≤ m := by omega
      by_cases heq : m = 4
      · subst m
        norm_num
        constructor <;> intro H <;> linarith
      · have hfive : 5 ≤ m := by omega
        have hfiveReal : (5 : ℝ) ≤ m := by exact_mod_cast hfive
        have hprod : τ * (m : ℝ) ≤ 1 := (le_div_iff₀ hmpos).mp hs
        have hτQuarter : τ ≤ 1 / 4 := by
          have hmul := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ m by linarith) hτ
          nlinarith only [hprod, hmul]
        have hleft : 4 * (1 + τ) < (m : ℝ) + 1 := by linarith
        have hright : τ < ((m : ℝ) - 2) / (2 * (m : ℝ)) := by
          apply (lt_div_iff₀ hden).mpr
          nlinarith only [hprod, hfiveReal]
        exact ⟨fun _ => ⟨hfour, hright⟩, fun _ => hleft⟩
  · have hEquiv : (1 / (m : ℝ)) + τ < 1 / 2 ↔
        τ < ((m : ℝ) - 2) / (2 * (m : ℝ)) := by
      rw [lt_div_iff₀ hden]
      constructor
      · intro H
        have H' := mul_lt_mul_of_pos_right H hmpos
        nlinarith only [H', hone]
      · intro H
        by_contra hn
        have H' := mul_le_mul_of_nonneg_right (le_of_not_gt hn) (le_of_lt hmpos)
        nlinarith only [H, H', hone]
    rw [hEquiv]
    constructor
    · intro H
      have htLower : 1 < τ * (m : ℝ) := (div_lt_iff₀ hmpos).mp (lt_of_not_ge hs)
      have htUpper := (lt_div_iff₀ hden).mp H
      have hfourReal : (4 : ℝ) ≤ m := by nlinarith only [htLower, htUpper]
      exact ⟨by exact_mod_cast hfourReal, H⟩
    · exact And.right

theorem integral_threshold {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / 2 < ((1 + m / 2 : ℕ) : ℝ) / (m : ℝ) := by
  have hmReal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hNat : m < 2 * (1 + m / 2) := by omega
  have hReal : (m : ℝ) < 2 * ((1 + m / 2 : ℕ) : ℝ) := by exact_mod_cast hNat
  exact (lt_div_iff₀ hmpos).mpr (by linarith)

end Threshold
