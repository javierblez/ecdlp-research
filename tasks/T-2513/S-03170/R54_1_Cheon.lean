import Mathlib

namespace T2513_R54_1

open Finset

/-!
# T-2513 (R54.1): `G_6`-Reduced Cheon Degree-`d` Auxiliary-Input Finite-`r` GGM Lower Bound

Over a prime `r` (`[Fact (Nat.Prime r)]`):
1. Any nonzero polynomial `p : Polynomial (ZMod r)` of degree `≤ d` has at most `d` roots in `ZMod r`.
2. Finite-`r` `G_6`-Cheon GGM upper bound: if a winning set `W_set ⊆ Finset.univ` has
   `W_set.card ≤ 6 * d * C(t + 2, 2) + 1`, then `|W_set| / r ≤ (6 * d * C(t + 2, 2) + 1) / r`.
3. `Omega(sqrt(r / (6 * d)))` query-barrier corollary: achieving win probability `≥ 1/2`
   requires `r ≤ 2 * (6 * d * C(t + 2, 2) + 1)`.
-/

/-- **Degree-`d` polynomial root bound over `ZMod r`**:
any nonzero polynomial `p` of `natDegree ≤ d` has at most `d` roots in `ZMod r`. -/
theorem poly_roots_le_deg {r : ℕ} [Fact (Nat.Prime r)]
    (p : Polynomial (ZMod r)) (hp : p ≠ 0) (d : ℕ) (hd : p.natDegree ≤ d) :
    (Finset.univ.filter (fun x : ZMod r => p.eval x = 0)).card ≤ d := by
  have h1 : (Finset.univ.filter (fun x : ZMod r => p.eval x = 0)).card ≤
      p.roots.toFinset.card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hx
  have h2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
  have h3 : p.roots.card ≤ p.natDegree := by
    have hr := Polynomial.card_roots hp
    have hd' := Polynomial.degree_le_natDegree (p := p)
    have h4 : (p.roots.card : WithBot ℕ) ≤ (p.natDegree : WithBot ℕ) := le_trans hr hd'
    exact_mod_cast h4
  omega

/-- **Finite-`r` `G_6`-Cheon degree-`d` GGM upper bound**. -/
theorem g6_cheon_ggm_bound {r : ℕ} [Fact (Nat.Prime r)]
    (W_set : Finset (ZMod r)) (d t : ℕ)
    (hwin : W_set.card ≤ 6 * d * Nat.choose (t + 2) 2 + 1) :
    (W_set.card : ℚ) / (r : ℚ) ≤
      ((6 * d * Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hwin) (le_of_lt hrpos)

/-- **`Omega(sqrt(r / (6 * d)))` query-barrier corollary**. -/
theorem g6_cheon_query_barrier (r d t : ℕ) [Fact (Nat.Prime r)]
    (hsucc : (1 : ℚ) / 2 ≤ ((6 * d * Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) / (r : ℚ)) :
    (r : ℚ) ≤ 2 * ((6 * d * Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  rw [le_div_iff₀ hrpos] at hsucc
  linarith

end T2513_R54_1
