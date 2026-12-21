import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

namespace B07G_1

/-- Prime-field (`n = 1`) Weil-descent subfield barrier: no divisor `d > 1` divides `1`,
    so `F_p` admits no proper subfield for Gaudry-Hess-Smart Weil restriction. -/
theorem prime_field_no_proper_subfield (d : ℕ) (hd : d ∣ 1) : d = 1 :=
  Nat.dvd_one.mp hd

/-- Prime-degree extension (`F_{p^q}`, `q` prime) intermediate-subfield barrier:
    there is no intermediate subfield degree `1 < d < q` dividing `q`. -/
theorem prime_ext_no_intermediate_subfield (q d : ℕ) (hq : Nat.Prime q)
    (hd : d ∣ q) (hgt : 1 < d) : d = q := by
  rcases hq.eq_one_or_self_of_dvd d hd with rfl | rfl
  · omega
  · rfl

/-- Exponential genus explosion inequality for GHS descent over binary/prime extensions:
    for every `n ≥ 2`, `n + 1 < 2^n` (so `2^(n-1) - 1` grows exponentially beyond `n`). -/
theorem exp_genus_beats_linear : ∀ n : ℕ, 2 ≤ n → n + 1 < 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | n + 1, h => by
    by_cases hn : 2 ≤ n
    · have ih := exp_genus_beats_linear n hn
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, Nat.mul_comm]
      omega
    · have : n = 1 := by omega
      subst this
      decide

end B07G_1
