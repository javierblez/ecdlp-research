import Mathlib
import Mathlib.Tactic

/-!
# `ECDLP.R1129.H2`: Auxiliary-Curve Smoothness Search & Hasse-Tradeoff Conservation

This file proves, with zero `sorry` and zero custom axioms, the arithmetic
smoothness-search and Hasse-tradeoff conservation statement `ECDLP.R1129.H2`.

## Mathematical setting

Maurer's CDH-to-ECDLP reduction locates a `B`-smooth auxiliary elliptic curve
`E~ / F_r` in the Hasse interval around `r + 1`.  We model the cost accounting
abstractly over `Nat`:

* smoothness density `num / den` with `1 <= num` and
  `den <= N_cand * num`;
* per-candidate point-counting cost `C_SEA >= 1` with
  `N_cand * C_SEA <= W_find`;
* sub-DLP smoothness floor `B <= W_sub ^ 2`;
* total work `W_find + W_sub <= W_all`.

The proved content is the following three conjuncts over `Nat`:

1. **Candidate-search work.**  `den * C_SEA <= num * W_find`.
2. **Squared combined-work conservation.**
   `(den * C_SEA) ^ 2 + num ^ 2 * B <= (num * W_all) ^ 2`.
3. **Hasse-interval AM-GM balance.**  Under the smoothness-search tradeoff
   `r <= W_find ^ 2 * B`, one has `16 * r <= W_all ^ 4`.

The statement treats all parameters as abstract natural numbers; no curve or
field axioms are needed.  The file is standalone, imports only `Mathlib`, and
contains no `sorry`, no custom axioms, and no `#eval` / `#command` artifacts.
-/

namespace ECDLP
namespace R1129

/-- Auxiliary-curve smoothness search and Hasse-interval
AM-GM conservation.

For natural numbers `num`, `den`, `N_cand`, `C_SEA`, `W_find`, `B`,
`W_sub`, `W_all`, and `r`, assume `1 <= num`, `den <= N_cand * num`,
`1 <= C_SEA`, `N_cand * C_SEA <= W_find`,
`B <= W_sub ^ 2`, and `W_find + W_sub <= W_all`.  Then

* `den * C_SEA <= num * W_find`;
* `(den * C_SEA) ^ 2 + num ^ 2 * B <= (num * W_all) ^ 2`;
* if `r <= W_find ^ 2 * B`, then `16 * r <= W_all ^ 4`. -/
theorem H2 (num den N_cand C_SEA W_find B W_sub W_all r : ℕ)
    (h_num : 1 ≤ num)
    (h_den : den ≤ N_cand * num)
    (h_CSEA : 1 ≤ C_SEA)
    (h_find : N_cand * C_SEA ≤ W_find)
    (h_B : B ≤ W_sub * W_sub)
    (h_all : W_find + W_sub ≤ W_all) :
    den * C_SEA ≤ num * W_find ∧
    (den * C_SEA) ^ 2 + num ^ 2 * B
      ≤ (num * W_all) ^ 2 ∧
    (r ≤ W_find ^ 2 * B → 16 * r ≤ W_all ^ 4) := by
  -- (i) Combine `den <= N_cand * num` with `N_cand * C_SEA <= W_find`.
  have h1 : den * C_SEA ≤ num * W_find := by
    calc
      den * C_SEA ≤ (N_cand * num) * C_SEA :=
        Nat.mul_le_mul_right C_SEA h_den
      _ = num * (N_cand * C_SEA) := by ring
      _ ≤ num * W_find := Nat.mul_le_mul_left num h_find

  -- (ii) Bound each squared term and combine via `(a + b) ^ 2` monotonicity.
  have hterm1 :
      (den * C_SEA) ^ 2 ≤ (num * W_find) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  have hterm2 : num ^ 2 * B ≤ (num * W_sub) ^ 2 := by
    calc
      num ^ 2 * B ≤ num ^ 2 * (W_sub * W_sub) :=
        Nat.mul_le_mul_left (num ^ 2) h_B
      _ = (num * W_sub) ^ 2 := by ring
  have hsum_le :
      (den * C_SEA) ^ 2 + num ^ 2 * B
        ≤ (num * W_find) ^ 2 + (num * W_sub) ^ 2 :=
    Nat.add_le_add hterm1 hterm2
  have hsq_sum :
      (num * W_find) ^ 2 + (num * W_sub) ^ 2
        ≤ (num * W_all) ^ 2 := by
    have hlin : num * W_find + num * W_sub ≤ num * W_all := by
      calc
        num * W_find + num * W_sub = num * (W_find + W_sub) := by ring
        _ ≤ num * W_all := Nat.mul_le_mul_left num h_all
    have hsq : (num * W_find + num * W_sub) ^ 2 ≤ (num * W_all) ^ 2 :=
      Nat.pow_le_pow_left hlin 2
    have hmid : (num * W_find) ^ 2 + (num * W_sub) ^ 2
        ≤ (num * W_find + num * W_sub) ^ 2 := by
      have he : (num * W_find + num * W_sub) ^ 2
          = (num * W_find) ^ 2 + (num * W_sub) ^ 2
            + 2 * (num * W_find) * (num * W_sub) := by ring
      rw [he]
      exact Nat.le_add_right _ _
    exact le_trans hmid hsq
  have h2 :
      (den * C_SEA) ^ 2 + num ^ 2 * B
        ≤ (num * W_all) ^ 2 := by
    exact le_trans hsum_le hsq_sum

  -- (iii) AM-GM on the smoothness search tradeoff.
  refine ⟨h1, h2, ?_⟩
  intro htrade
  have hbase : r ≤ (W_find * W_sub) ^ 2 := by
    calc
      r ≤ W_find ^ 2 * B := htrade
      _ ≤ W_find ^ 2 * (W_sub * W_sub) :=
        Nat.mul_le_mul_left (W_find ^ 2) h_B
      _ = (W_find * W_sub) ^ 2 := by ring
  -- `16 * (a * b)^2 <= (a + b)^4 <= W_all^4`.
  have hamgm : 16 * (W_find * W_sub) ^ 2 ≤ W_all ^ 4 := by
    have h4 : 4 * ((W_find : ℤ) * (W_sub : ℤ))
        ≤ ((W_find : ℤ) + (W_sub : ℤ)) ^ 2 := by
      nlinarith [sq_nonneg ((W_find : ℤ) - (W_sub : ℤ))]
    have h4nonneg : (0 : ℤ) ≤ 4 * ((W_find : ℤ) * (W_sub : ℤ)) := by
      have hmn : (0 : ℤ) ≤ (W_find : ℤ) * (W_sub : ℤ) :=
        mul_nonneg (by exact_mod_cast Nat.zero_le W_find)
          (by exact_mod_cast Nat.zero_le W_sub)
      linarith
    have hsumle : (W_find : ℤ) + (W_sub : ℤ) ≤ (W_all : ℤ) := by
      exact_mod_cast h_all
    have hsumle_nonneg : (0 : ℤ) ≤ (W_find : ℤ) + (W_sub : ℤ) := by
      exact_mod_cast Nat.zero_le (W_find + W_sub)
    have hsumsq : ((W_find : ℤ) + (W_sub : ℤ)) ^ 2 ≤ (W_all : ℤ) ^ 2 :=
      pow_le_pow_left₀ hsumle_nonneg hsumle 2
    have hs1 : (4 * ((W_find : ℤ) * (W_sub : ℤ))) ^ 2
        ≤ (((W_find : ℤ) + (W_sub : ℤ)) ^ 2) ^ 2 :=
      pow_le_pow_left₀ h4nonneg h4 2
    have hs2 : (((W_find : ℤ) + (W_sub : ℤ)) ^ 2) ^ 2
        ≤ ((W_all : ℤ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg ((W_find : ℤ) + (W_sub : ℤ))) hsumsq 2
    have hcomb : (16 : ℤ) * ((W_find : ℤ) * (W_sub : ℤ)) ^ 2
        ≤ (W_all : ℤ) ^ 4 := by
      calc
        (16 : ℤ) * ((W_find : ℤ) * (W_sub : ℤ)) ^ 2
            = (4 * ((W_find : ℤ) * (W_sub : ℤ))) ^ 2 := by ring
        _ ≤ (((W_find : ℤ) + (W_sub : ℤ)) ^ 2) ^ 2 := hs1
        _ ≤ ((W_all : ℤ) ^ 2) ^ 2 := hs2
        _ = (W_all : ℤ) ^ 4 := by ring
    have hcast : ((16 * (W_find * W_sub) ^ 2 : ℕ) : ℤ)
        ≤ ((W_all ^ 4 : ℕ) : ℤ) := by
      push_cast
      exact hcomb
    exact_mod_cast hcast
  calc
    16 * r ≤ 16 * ((W_find * W_sub) ^ 2) :=
      Nat.mul_le_mul_left 16 hbase
    _ ≤ W_all ^ 4 := hamgm

end R1129
end ECDLP
