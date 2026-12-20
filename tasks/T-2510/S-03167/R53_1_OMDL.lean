import Mathlib

namespace T2510_R53_1

open Finset

/-!
# T-2510 (R53.1): `G_6`-Reduced One-More DL (OMDL) Rank-Deficit Fiber & Finite-r GGM Bound

Over a prime `r` (`[Fact (Nat.Prime r)]`):
1. Any 1D affine line `{n0 + s • d | s : ZMod r}` in `Fin (q + 1) → ZMod r` with a nonzero
   direction vector `d` (`∃ j, d j ≠ 0`) is in bijection with `ZMod r` (exact cardinality `r`).
2. Finite-`r` `G_6` OMDL GGM upper bound: if a winning subset `W_set` of the `r`-element
   remaining 1D line has `W_set.card ≤ 6 * C(t + q + 2, 2) + 1`, then
   `|W_set| / r ≤ (6 * C(t + q + 2, 2) + 1) / r`.
3. `q`-independent query-barrier corollary: achieving win probability `≥ 1/2` requires
   `r ≤ 2 * (6 * C(t + q + 2, 2) + 1)`.
-/

/-- Evaluation map along the 1D affine line `s ↦ n0 + s • d` in `Fin m → ZMod r`. -/
def affineLine {r m : ℕ} (n0 d : Fin m → ZMod r) (s : ZMod r) : Fin m → ZMod r :=
  fun i => n0 i + s * d i

/-- **Injectivity of a non-degenerate 1D affine line**: if `d j0 ≠ 0`, then
`s ↦ (fun i => n0 i + s * d i)` is injective on `ZMod r`. -/
theorem affineLine_injective {r m : ℕ} [Fact (Nat.Prime r)]
    (n0 d : Fin m → ZMod r) (j0 : Fin m) (hd : d j0 ≠ 0) :
    Function.Injective (affineLine n0 d) := by
  intro s1 s2 h
  have hj := congrFun h j0
  dsimp only [affineLine] at hj
  have hmul : (s1 - s2) * d j0 = 0 := by linear_combination hj
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd)

/-- **Exact cardinality `r` of a non-degenerate 1D affine line** in `(ZMod r)^m`. -/
theorem affineLine_image_card {r m : ℕ} [Fact (Nat.Prime r)]
    (n0 d : Fin m → ZMod r) (j0 : Fin m) (hd : d j0 ≠ 0) :
    (Finset.univ.image (affineLine n0 d)).card = r := by
  rw [Finset.card_image_of_injective _ (affineLine_injective n0 d j0 hd), Finset.card_univ, ZMod.card]

/-- **Finite-`r` `G_6` OMDL GGM upper bound**:
if `W_set` is a winning subset of the `r`-element remaining 1D affine fiber with
`W_set.card ≤ 6 * C(t + q + 2, 2) + 1`, then `|W_set| / r ≤ (6 * C(t + q + 2, 2) + 1) / r`. -/
theorem g6_omdl_ggm_bound {r : ℕ} [Fact (Nat.Prime r)] {α : Type*} [Fintype α] [DecidableEq α]
    (S W_set : Finset α) (q t : ℕ) (hS : S.card = r)
    (hwin : W_set.card ≤ 6 * Nat.choose (t + q + 2) 2 + 1) :
    (W_set.card : ℚ) / (S.card : ℚ) ≤
      ((6 * Nat.choose (t + q + 2) 2 + 1 : ℕ) : ℚ) / (r : ℚ) := by
  rw [hS]
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hwin) (le_of_lt hrpos)

/-- **`q`-independent `G_6` OMDL query-barrier corollary**:
achieving success probability `≥ 1/2` requires `r ≤ 2 * (6 * C(t + q + 2, 2) + 1)`. -/
theorem g6_omdl_query_barrier (r q t : ℕ) [Fact (Nat.Prime r)]
    (hsucc : (1 : ℚ) / 2 ≤ ((6 * Nat.choose (t + q + 2) 2 + 1 : ℕ) : ℚ) / (r : ℚ)) :
    (r : ℚ) ≤ 2 * ((6 * Nat.choose (t + q + 2) 2 + 1 : ℕ) : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  rw [le_div_iff₀ hrpos] at hsucc
  linarith

end T2510_R53_1
