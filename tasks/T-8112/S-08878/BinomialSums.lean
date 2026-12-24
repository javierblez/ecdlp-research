import Mathlib

/-!
# T-8112 companion: binomial theorem, binomial coefficient sum identities, and Vandermonde convolution

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for binomial identities:

1. `binomial_theorem`: the binomial theorem over any `CommSemiring R`,
   `(a + b)^n = ∑_{k<n+1} C(n,k) a^k b^(n-k)`;
2. `choose_sum_two_pow`: `∑_{k<n+1} C(n,k) = 2^n`;
3. `alternating_choose_sum`: over `ℤ`,
   `∑_{k<n+1} (-1)^k C(n,k) = if n = 0 then 1 else 0`, and
   `alternating_choose_sum_eq_zero` for `n > 0`;
4. `choose_symm`: `C(n, n-k) = C(n, k)` for `k ≤ n`;
5. `vandermonde`: the range-form Vandermonde convolution
   `C(m+n, r) = ∑_{k<r+1} C(m,k) C(n,r-k)`.
-/

namespace BinomialSums

/-- **Binomial theorem** over any commutative semiring:
`(a + b)^n = ∑_{k<n+1} C(n,k) * a^k * b^(n-k)`. -/
theorem binomial_theorem {R : Type*} [CommSemiring R] (a b : R) (n : ℕ) :
    (a + b) ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a ^ k * b ^ (n - k) := by
  rw [add_pow]
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

/-- **Sum of binomial coefficients**: `∑_{k=0}^n C(n,k) = 2^n`. -/
theorem choose_sum_two_pow (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n :=
  Nat.sum_range_choose n

/-- **Alternating binomial sum**: for `n : ℕ`,
`∑_{k=0}^n (-1)^k C(n,k) = if n = 0 then 1 else 0` over `ℤ`. -/
theorem alternating_choose_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ)) =
      if n = 0 then 1 else 0 :=
  Int.alternating_sum_range_choose

/-- Alternatively, over `ZMod 2`, `(-1)^k = 1`, showing the mod-2 sum is `2^n`. -/
theorem alternating_choose_sum_eq_zero (n : ℕ) (hn : n ≠ 0) :
    (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ)) = 0 := by
  rw [alternating_choose_sum n]
  simp [hn]

/-- **Binomial coefficient symmetry**: `C(n, n-k) = C(n, k)` for `k ≤ n`. -/
theorem choose_symm {n k : ℕ} (hk : k ≤ n) :
    n.choose (n - k) = n.choose k :=
  Nat.choose_symm hk

/-- **Vandermonde convolution** in range form:
`C(m+n, r) = ∑_{k<r+1} C(m,k) C(n,r-k)`. -/
theorem vandermonde (m n r : ℕ) :
    (m + n).choose r =
      ∑ k ∈ Finset.range (r + 1), m.choose k * n.choose (r - k) := by
  rw [Nat.add_choose_eq]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => m.choose a * n.choose b) r

end BinomialSums
