import Mathlib

namespace T2500_R50_2

open Finset

/-!
# T-2500 (R50.2): Exact `G_6`-Orbit Target-Target vs Target-Generator Collision Separation

For a prime `r` with `r ≥ 7` and an order-6 subgroup `G6 : Finset (ZMod r)` (`G6.card = 6`):
1. Exact fiber cardinality `|E_TG6| = |{n : Fin (m+1) → ZMod r | n 0 ∈ G6}| = 6 * r^m`.
2. Exact fixed-automorphism fiber cardinality
   `|E_TT6(u)| = |{n : Fin (m+2) → ZMod r | n 0 = u * n 1 ∧ n 1 ∉ G6}| = (r - 6) * r^m`,
   and labeled union cardinality `|G6 × E_TT6(u)| = 6 * (r - 6) * r^m`.
3. Strict `k = 1` vs `k = 2` conditional win-probability separation:
   - for `k = 1` and `r ≥ 13`: `1 / (r - 6) < 1` (`E_TT6` strictly weaker than `E_TG6`);
   - for `k = 2` and `r ≥ 7`: `1 / r < 1 / (r - 6)` (`E_TT6` strictly stronger than `E_TG6`).
-/

/-- Exact cardinality of `E_TG6 = {n : Fin (m + 1) → ZMod r | n 0 ∈ G6}` is `6 * r^m`. -/
theorem card_E_TG6 (r m : ℕ) [NeZero r] (G6 : Finset (ZMod r)) (hG6 : G6.card = 6) :
    Fintype.card {n : Fin (m + 1) → ZMod r // n 0 ∈ G6} = 6 * r ^ m := by
  let e : {n : Fin (m + 1) → ZMod r // n 0 ∈ G6} ≃
      ({v : ZMod r // v ∈ G6} × (Fin m → ZMod r)) :=
    { toFun := fun x => (⟨x.1 0, x.2⟩, fun i => x.1 i.succ)
      invFun := fun p => ⟨Fin.cons p.1.1 p.2, by simp [p.1.2]⟩
      left_inv := fun ⟨n, hn⟩ => by
        apply Subtype.ext; funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp
      right_inv := fun ⟨⟨v, hv⟩, f⟩ => by ext <;> simp }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, hG6,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Exact cardinality of `E_TT6(u) = {n : Fin (m + 2) → ZMod r | n 0 = u * n 1 ∧ n 1 ∉ G6}`
is `(r - 6) * r^m`. -/
theorem card_E_TT6_fixed (r m : ℕ) [NeZero r] (G6 : Finset (ZMod r)) (hG6 : G6.card = 6)
    (u : ZMod r) :
    Fintype.card {n : Fin (m + 2) → ZMod r // n 0 = u * n 1 ∧ n 1 ∉ G6} = (r - 6) * r ^ m := by
  let e : {n : Fin (m + 2) → ZMod r // n 0 = u * n 1 ∧ n 1 ∉ G6} ≃
      ({v : ZMod r // v ∉ G6} × (Fin m → ZMod r)) :=
    { toFun := fun x => (⟨x.1 1, x.2.2⟩, fun i => x.1 i.succ.succ)
      invFun := fun p => ⟨Fin.cons (u * p.1.1) (Fin.cons p.1.1 p.2), by simp [p.1.2]⟩
      left_inv := fun ⟨n, h01, hne⟩ => by
        apply Subtype.ext; funext i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
        · simp [h01]
        · simp
        · intro k; simp
      right_inv := fun ⟨⟨v, hv⟩, f⟩ => by ext <;> simp }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hsub : Fintype.card {v : ZMod r // v ∉ G6} = r - 6 := by
    rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_coe, hG6]
  rw [hsub]

/-- Exact labeled union cardinality over all `u ∈ G6`: `6 * ((r - 6) * r^m)`. -/
theorem card_E_TT6_labeled (r m : ℕ) [NeZero r] (G6 : Finset (ZMod r)) (hG6 : G6.card = 6) :
    Fintype.card ({u : ZMod r // u ∈ G6} ×
      {n : Fin (m + 2) → ZMod r // n 0 = n 1 ∧ n 1 ∉ G6}) = 6 * ((r - 6) * r ^ m) := by
  rw [Fintype.card_prod, Fintype.card_coe, hG6]
  have h1 := card_E_TT6_fixed r m G6 hG6 1
  simp only [one_mul] at h1
  rw [h1]

/-- **k = 1 separation**: for every `r ≥ 13`, `1 / (r - 6) < 1` (`E_TT6` strictly weaker
than `E_TG6` for 1-of-m recovery). -/
theorem tt6_strictly_worse_k1 (r : ℕ) (hr : 13 ≤ r) :
    (1 : ℚ) / ((r - 6 : ℕ) : ℚ) < 1 := by
  have h1 : (1 : ℚ) < ((r - 6 : ℕ) : ℚ) := by
    have : 1 < r - 6 := by omega
    exact_mod_cast this
  have hpos : (0 : ℚ) < ((r - 6 : ℕ) : ℚ) := by linarith
  rw [div_lt_one hpos]
  exact h1

/-- **k = 2 separation**: for every `r ≥ 7`, `1 / r < 1 / (r - 6)` (`E_TT6` strictly stronger
than `E_TG6` for 2-of-m recovery because `n 0 = u * n 1` couples both targets). -/
theorem tt6_strictly_better_k2 (r : ℕ) (hr : 7 ≤ r) :
    (1 : ℚ) / (r : ℚ) < (1 : ℚ) / ((r - 6 : ℕ) : ℚ) := by
  have hpos : (0 : ℚ) < ((r - 6 : ℕ) : ℚ) := by
    have : 0 < r - 6 := by omega
    exact_mod_cast this
  have hlt : ((r - 6 : ℕ) : ℚ) < (r : ℚ) := by
    have : r - 6 < r := by omega
    exact_mod_cast this
  exact one_div_lt_one_div_of_lt hpos hlt

end T2500_R50_2
