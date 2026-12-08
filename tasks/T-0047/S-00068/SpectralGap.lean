import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace ECDLP

/-- Two residues in the same one of `N` bins are less than `r / N` apart. -/
private theorem same_bin_distance {r N x y : ℕ} (hr : 0 < r) (hN : 0 < N)
    (hsame : (N * x) / r = (N * y) / r) :
    |(y : ℝ) - (x : ℝ)| < (r : ℝ) / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let q := (N * y) / r
  have hxlow : q * r ≤ N * x := by
    rw [show q = (N * x) / r from hsame.symm]
    exact Nat.div_mul_le_self (N * x) r
  have hylow : q * r ≤ N * y := Nat.div_mul_le_self (N * y) r
  have hxhigh : N * x < (q + 1) * r := by
    apply (Nat.div_lt_iff_lt_mul hr).mp
    rw [hsame]
    exact Nat.lt_succ_self q
  have hyhigh : N * y < (q + 1) * r :=
    (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self q)
  have hxlow' : (q : ℝ) * (r : ℝ) ≤ (N : ℝ) * (x : ℝ) := by exact_mod_cast hxlow
  have hylow' : (q : ℝ) * (r : ℝ) ≤ (N : ℝ) * (y : ℝ) := by exact_mod_cast hylow
  have hxhigh' : (N : ℝ) * (x : ℝ) < ((q : ℝ) + 1) * (r : ℝ) := by exact_mod_cast hxhigh
  have hyhigh' : (N : ℝ) * (y : ℝ) < ((q : ℝ) + 1) * (r : ℝ) := by exact_mod_cast hyhigh
  apply (lt_div_iff₀ hN').2
  rw [← abs_of_pos hN', ← abs_mul, abs_lt]
  exact ⟨by nlinarith only [hxhigh', hylow'], by nlinarith only [hyhigh', hxlow']⟩

/-- Replacing an angle by a nonnegative angle within distance `2π / N` of zero
gives the cosine lower bound, since `N ≥ 2`. -/
private theorem cos_lower_of_close {r N : ℕ} (hr : 0 < r) (hN : 2 ≤ N) {x : ℝ}
    (hclose : |x| < (r : ℝ) / (N : ℝ)) :
    Real.cos (2 * Real.pi / (N : ℝ)) ≤ Real.cos (2 * Real.pi * x / (r : ℝ)) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith only [hN']
  have hπ : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  let θ : ℝ := 2 * Real.pi * x / (r : ℝ)
  have hθ : |θ| ≤ 2 * Real.pi / (N : ℝ) := by
    dsimp [θ]
    rw [abs_div, abs_mul, abs_of_pos hr', abs_of_pos hπ]
    calc
      (2 * Real.pi) * |x| / (r : ℝ) ≤ (2 * Real.pi) * ((r : ℝ) / (N : ℝ)) / (r : ℝ) :=
        (div_le_div_iff_of_pos_right hr').2 (mul_le_mul_of_nonneg_left hclose.le hπ.le)
      _ = 2 * Real.pi / (N : ℝ) := by field_simp [hr'.ne', hNpos.ne']
  have hupper : 2 * Real.pi / (N : ℝ) ≤ Real.pi := by
    apply (div_le_iff₀ hNpos).2
    simpa only [mul_comm Real.pi (N : ℝ)] using
      (mul_le_mul_of_nonneg_right hN' Real.pi_pos.le)
  have habs : Real.cos |θ| = Real.cos θ := by
    by_cases h : 0 ≤ θ
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), Real.cos_neg]
  change _ ≤ Real.cos θ
  rw [← habs]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hupper hθ

/-- Pigeonholing all cyclic shifts yields a single nonzero frequency with the
desired lower bound for each generator, and hence for their mean. -/
theorem cyclic_cosine_average {r k N : ℕ} (hr : 3 ≤ r) (hk : 0 < k) (hN : 2 ≤ N)
    (hsize : N ^ k ≤ r - 1) (d : Fin k → ZMod r) :
    ∃ m : ℕ, 1 ≤ m ∧ m < r ∧
      Real.cos (2 * Real.pi / (N : ℝ)) ≤
        (1 / (k : ℝ)) * ∑ j : Fin k,
          Real.cos (2 * Real.pi * (m : ℝ) * ((d j).val : ℝ) / (r : ℝ)) := by
  classical
  have hrpos : 0 < r := by omega
  have hNpos : 0 < N := by omega
  let D (j : Fin k) := (d j).val
  let residue (a : Fin r) (j : Fin k) := (a.val * D j) % r
  let bin (a : Fin r) (j : Fin k) : Fin N :=
    ⟨(N * residue a j) / r, (Nat.div_lt_iff_lt_mul hrpos).mpr (by
      exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hrpos) hNpos)⟩
  have hcard : Fintype.card (Fin k → Fin N) < Fintype.card (Fin r) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨a₀, b₀, habne, hbin₀⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  have hvalne : a₀.val ≠ b₀.val := fun h => habne (Fin.val_injective h)
  obtain ⟨a, b, hab, hbin⟩ : ∃ a b : Fin r, a.val < b.val ∧ bin a = bin b := by
    rcases lt_or_gt_of_ne hvalne with h | h
    · exact ⟨a₀, b₀, h, hbin₀⟩
    · exact ⟨b₀, a₀, h, hbin₀.symm⟩
  let m := b.val - a.val
  have hmlo : 1 ≤ m := by dsimp [m]; omega
  have hmhi : m < r := (Nat.sub_le _ _).trans_lt b.isLt
  have hmcast : (m : ℝ) = (b.val : ℝ) - (a.val : ℝ) := Nat.cast_sub hab.le
  have hr' : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpoint (j : Fin k) :
      Real.cos (2 * Real.pi / (N : ℝ)) ≤
        Real.cos (2 * Real.pi * (m : ℝ) * ((d j).val : ℝ) / (r : ℝ)) := by
    have hsame : (N * residue a j) / r = (N * residue b j) / r :=
      congrArg Fin.val (congrFun hbin j)
    let qa := (a.val * D j) / r
    let qb := (b.val * D j) / r
    let z : ℤ := (qb : ℤ) - (qa : ℤ)
    let θ : ℝ := 2 * Real.pi * ((residue b j : ℝ) - (residue a j : ℝ)) / (r : ℝ)
    have haN : a.val * D j = residue a j + r * qa := (Nat.mod_add_div _ _).symm
    have hbN : b.val * D j = residue b j + r * qb := (Nat.mod_add_div _ _).symm
    have ha : (a.val : ℝ) * (D j : ℝ) = (residue a j : ℝ) + (r : ℝ) * (qa : ℝ) := by
      exact_mod_cast haN
    have hb : (b.val : ℝ) * (D j : ℝ) = (residue b j : ℝ) + (r : ℝ) * (qb : ℝ) := by
      exact_mod_cast hbN
    have hphase : 2 * Real.pi * (m : ℝ) * (D j : ℝ) / (r : ℝ) = θ + (z : ℝ) * (2 * Real.pi) := by
      calc
        _ = 2 * Real.pi * ((b.val : ℝ) * (D j : ℝ) - (a.val : ℝ) * (D j : ℝ)) / (r : ℝ) := by
          rw [hmcast]
          ring
        _ = θ + (z : ℝ) * (2 * Real.pi) := by
          rw [ha, hb]
          dsimp [θ, z]
          push_cast
          field_simp [hr'.ne']
          ring
    change _ ≤ Real.cos (2 * Real.pi * (m : ℝ) * (D j : ℝ) / (r : ℝ))
    rw [hphase, Real.cos_add_int_mul_two_pi]
    exact cos_lower_of_close hrpos hN (same_bin_distance hrpos hNpos hsame)
  have hsum : ∑ _j : Fin k, Real.cos (2 * Real.pi / (N : ℝ)) ≤
      ∑ j : Fin k, Real.cos (2 * Real.pi * (m : ℝ) * ((d j).val : ℝ) / (r : ℝ)) := by
    exact Finset.sum_le_sum (fun j _ => hpoint j)
  refine ⟨m, hmlo, hmhi, ?_⟩
  calc
    Real.cos (2 * Real.pi / (N : ℝ)) =
        (1 / (k : ℝ)) * ((k : ℝ) * Real.cos (2 * Real.pi / (N : ℝ))) := by
          field_simp [hk'.ne']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one hk'.le)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum

end ECDLP
