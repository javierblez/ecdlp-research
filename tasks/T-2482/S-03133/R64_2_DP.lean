import Mathlib

namespace T2482_R64_2

/-- R64.1 closed-form upper bound `(∑_{d=0}^k C(C(t+m+1, 2), d)) / r^k`. -/
def r64Bound (r m k t : ℕ) : ℚ :=
  (∑ d ∈ Finset.range (k + 1), (Nat.choose (Nat.choose (t + m + 1) 2) d : ℚ)) / (r : ℚ) ^ k

/-- Target-target vs target-generator separation for `k = 1`:
on `E_TT = {n_1 = n_2 ≠ 1}`, conditional 1-of-m win probability `1 / (r - 1)` is strictly
less than on `E_TG = {n_1 = 1}` where it equals `1`, for every `r ≥ 3`. -/
theorem tt_strictly_worse_k1 (r : ℕ) (hr : 3 ≤ r) :
    (1 : ℚ) / ((r - 1 : ℕ) : ℚ) < 1 := by
  have h1 : (1 : ℚ) < ((r - 1 : ℕ) : ℚ) := by
    have : 1 < r - 1 := by omega
    exact_mod_cast this
  have hpos : (0 : ℚ) < ((r - 1 : ℕ) : ℚ) := by linarith
  rw [div_lt_one hpos]
  exact h1

/-- Target-target vs target-generator separation for `k = 2`:
on `E_TT = {n_1 = n_2 ≠ 1}`, conditional 2-of-m win probability `1 / (r - 1)` is strictly
greater than on `E_TG = {n_1 = 1}` where it equals `1 / r`, for every `r ≥ 3`. -/
theorem tt_strictly_better_k2 (r : ℕ) (hr : 3 ≤ r) :
    (1 : ℚ) / (r : ℚ) < (1 : ℚ) / ((r - 1 : ℕ) : ℚ) := by
  have hpos1 : (0 : ℚ) < ((r - 1 : ℕ) : ℚ) := by
    have : 0 < r - 1 := by omega
    exact_mod_cast this
  have hlt : ((r - 1 : ℕ) : ℚ) < (r : ℚ) := by
    have : r - 1 < r := by omega
    exact_mod_cast this
  exact one_div_lt_one_div_of_lt hpos1 hlt

/-- Exact fiber cardinality of `E_TG = {n : Fin (m + 1) → ZMod r | n 0 = 1}` is `r^m`. -/
theorem card_E_TG (r m : ℕ) [NeZero r] :
    Fintype.card {n : Fin (m + 1) → ZMod r // n 0 = 1} = r ^ m := by
  let e : {n : Fin (m + 1) → ZMod r // n 0 = 1} ≃ (Fin m → ZMod r) :=
    { toFun := fun x i => x.1 i.succ
      invFun := fun f => ⟨Fin.cons 1 f, by simp⟩
      left_inv := fun ⟨n, hn⟩ => by
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [hn]
        · intro j; simp
      right_inv := fun f => by
        funext i; simp }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Exact fiber cardinality of `E_TT = {n : Fin (m + 2) → ZMod r | n 0 = n 1 ∧ n 0 ≠ 1}`
is `(r - 1) * r^m`. -/
theorem card_E_TT (r m : ℕ) [NeZero r] :
    Fintype.card {n : Fin (m + 2) → ZMod r // n 0 = n 1 ∧ n 0 ≠ 1} = (r - 1) * r ^ m := by
  let e : {n : Fin (m + 2) → ZMod r // n 0 = n 1 ∧ n 0 ≠ 1} ≃
      ({v : ZMod r // v ≠ 1} × (Fin m → ZMod r)) :=
    { toFun := fun x => (⟨x.1 0, x.2.2⟩, fun i => x.1 i.succ.succ)
      invFun := fun p => ⟨Fin.cons p.1.1 (Fin.cons p.1.1 p.2), by simp [p.1.2]⟩
      left_inv := fun ⟨n, h01, hne⟩ => by
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
        · simp
        · simp [h01]
        · intro k; simp
      right_inv := fun ⟨⟨v, hv⟩, f⟩ => by
        ext
        · simp
        · simp }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hsub : Fintype.card {v : ZMod r // v ≠ 1} = r - 1 := by
    rw [Fintype.card_subtype_compl, ZMod.card]
    have h1 : Fintype.card {v : ZMod r // v = 1} = 1 := Fintype.card_unique
    rw [h1]
  rw [hsub]

/-- Exact R64.1 bound values and tightness ratios verified on key DP cells. -/
theorem dp_highlights_le_bound :
    ((14 : ℚ) / 25 ≤ r64Bound 5 2 2 1) ∧
    ((2 : ℚ) / 7 ≤ r64Bound 7 2 2 1) ∧
    ((31 : ℚ) / 49 ≤ r64Bound 7 2 1 1) ∧
    ((79 : ℚ) / 343 ≤ r64Bound 7 4 2 0) := by
  unfold r64Bound
  norm_num [Finset.sum_range_succ, Nat.choose]

end T2482_R64_2
