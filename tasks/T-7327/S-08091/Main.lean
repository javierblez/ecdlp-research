import Mathlib

/-!
# `ECDLP.R322.H1` — supersingular embedding-degree `k = 2` divisibility

For a supersingular elliptic curve `E : y^2 = x^3 + x` over `F_p` with `p ≡ 3 (mod 4)`,
the Frobenius trace is `0`, hence `#E(F_p) = p + 1`.  The embedding degree of an
order-`r` subgroup is the least `k` with `r ∣ p^k - 1`.  Since
`p^2 - 1 = (p - 1) * (p + 1)`, every `r ∣ p + 1` satisfies `r ∣ p^2 - 1`, so
`k = 2` suffices (`ECDLP.R322.H1`).
-/

namespace ECDLP
namespace R322

/-- `ECDLP.R322.H1`: for every natural number `p`, `(p + 1) ∣ (p^2 - 1)`. -/
theorem H1 (p : ℕ) : (p + 1) ∣ (p ^ 2 - 1) := by
  cases p with
  | zero => norm_num
  | succ q =>
    cases q with
    | zero => norm_num
    | succ n =>
      refine ⟨n + 1, ?_⟩
      have h : (n + 2) ^ 2 = (n + 3) * (n + 1) + 1 := by ring
      rw [h, Nat.add_sub_cancel]

/-- The same divisibility over `ℤ`, valid for every integer `p`. -/
theorem H1_int (p : ℤ) : (p + 1) ∣ (p ^ 2 - 1) :=
  ⟨p - 1, by ring⟩

/-- Prime-indexed form of `ECDLP.R322.H1` (hypothesis kept explicit for reuse). -/
theorem H1_prime (p : ℕ) (_hp : Nat.Prime p) : (p + 1) ∣ (p ^ 2 - 1) :=
  H1 p

/-- Explicit factorization identity behind `H1`. -/
theorem sq_sub_one_eq (p : ℕ) : p ^ 2 - 1 = (p - 1) * (p + 1) := by
  cases p with
  | zero => simp
  | succ q =>
    cases q with
    | zero => simp
    | succ n =>
      have h2 : n + 2 - 1 = n + 1 := by omega
      have h : (n + 2) ^ 2 = (n + 1) * (n + 3) + 1 := by ring
      rw [h, Nat.add_sub_cancel, h2]

/-- Embedding-degree consequence: every `r` dividing `p + 1` divides `p^2 - 1`,
i.e. the embedding degree of any order-`r` subgroup divides `2`. -/
theorem dvd_pow_two_sub_one_of_dvd {r p : ℕ} (hr : r ∣ p + 1) : r ∣ p ^ 2 - 1 :=
  dvd_trans hr (H1 p)

end R322
end ECDLP
