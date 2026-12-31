import Mathlib

/-!
# T-10716: R1017 Step 2 — G6-quotient Hellman / Rainbow precomputation conservation

Formal statement of `ECDLP.R1017.H2`.

Model: over the `(r - 1)/6` non-identity `G_6`-orbits of a prime-order
`j = 0` CM curve, let

* `M` be the number of stored Hellman/Rainbow chains,
* `t` be the chain length,
* `T` be the online running time (`T ≥ t`),
* `P` be the offline precomputation work (`P ≥ M * t`),
* `W_tot` be the total work (`W_tot ≥ P + T`),
* `r` be the prime group order (`r > 3`).

The covering bound is `6 * M * t^2 ≥ r - 1`.  We prove the three
precomputation/time-memory conservation floors

* (a) `6 * M * T^2 ≥ r - 1`,
* (b) `6 * P * T ≥ r - 1`,
* (c) `6 * W_tot^2 ≥ 4 * (r - 1)`.

Thus single-instance total work with precomputation is `Omega(sqrt r)`;
there is no `o(sqrt r)` classical precomputation speedup on this family.
-/

namespace ECDLP.R1017

/-- Integer AM-GM: `(a + b)^2 ≥ 4 * a * b`. -/
theorem amgm_nat (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h : (0 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
  nlinarith

/-- AM-GM in the `24 * a * b ≤ 6 * (a + b)^2` normalization used below. -/
theorem amgm24 (a b : ℕ) : 24 * a * b ≤ 6 * (a + b) ^ 2 := by
  have h := amgm_nat a b
  nlinarith

/-- **H2 (main).** The three Hellman / Rainbow conservation floors follow from
the covering bound, `T ≥ t`, `P ≥ M * t`, and `W_tot ≥ P + T`. -/
theorem H2 {r M t P T W_tot : ℕ}
    (hr : 1 ≤ r)
    (hM : 0 < M)
    (ht : 0 < t)
    (hT : t ≤ T)
    (hP : M * t ≤ P)
    (hW : P + T ≤ W_tot)
    (hc : 6 * M * t ^ 2 ≥ r - 1) :
    6 * M * T ^ 2 ≥ r - 1 ∧
    6 * P * T ≥ r - 1 ∧
    6 * W_tot ^ 2 ≥ 4 * (r - 1) := by
  -- (a) increase the chain length to the online time.
  have ht2 : t ^ 2 ≤ T ^ 2 := by nlinarith
  have hMT : 6 * M * t ^ 2 ≤ 6 * M * T ^ 2 :=
    Nat.mul_le_mul_left (6 * M) ht2
  have ha : r - 1 ≤ 6 * M * T ^ 2 := le_trans hc hMT

  -- (b) replace `M * t` by `P`, then `t` by `T`.
  have hPT : M * t * T ≤ P * T := Nat.mul_le_mul_right T hP
  have h6PT : 6 * (M * t * T) ≤ 6 * (P * T) :=
    Nat.mul_le_mul_left 6 hPT
  have hMtT : M * t * t ≤ M * t * T := Nat.mul_le_mul_left (M * t) hT
  have h6MtT : 6 * (M * t * t) ≤ 6 * (M * t * T) :=
    Nat.mul_le_mul_left 6 hMtT
  have h6Mt : 6 * M * t ^ 2 = 6 * (M * t * t) := by ring
  have h6PT' : 6 * P * T = 6 * (P * T) := by ring
  have h6le : 6 * M * t ^ 2 ≤ 6 * P * T := by
    rw [h6Mt, h6PT']
    exact le_trans h6MtT h6PT
  have hb : r - 1 ≤ 6 * P * T := le_trans hc h6le

  -- (c) `W_tot ≥ P + T` and AM-GM give `6 * W_tot^2 ≥ 24 * P * T ≥ 4 * (r - 1)`.
  have hW2 : (P + T) ^ 2 ≤ W_tot ^ 2 := by nlinarith
  have h6W : 6 * (P + T) ^ 2 ≤ 6 * W_tot ^ 2 :=
    Nat.mul_le_mul_left 6 hW2
  have h24 : 24 * P * T ≤ 6 * (P + T) ^ 2 := amgm24 P T
  have h4 : 4 * (r - 1) ≤ 24 * P * T := by
    have h4' : 4 * (r - 1) ≤ 4 * (6 * P * T) :=
      Nat.mul_le_mul_left 4 hb
    nlinarith
  have hc3 : 4 * (r - 1) ≤ 6 * W_tot ^ 2 :=
    le_trans h4 (le_trans h24 h6W)
  exact ⟨ha, hb, hc3⟩

/-- Same statement for the task's prime-order hypothesis `r > 3`. -/
theorem H2_of_prime_order {r M t P T W_tot : ℕ}
    (hr : 3 < r)
    (hM : 0 < M)
    (ht : 0 < t)
    (hT : t ≤ T)
    (hP : M * t ≤ P)
    (hW : P + T ≤ W_tot)
    (hc : 6 * M * t ^ 2 ≥ r - 1) :
    6 * M * T ^ 2 ≥ r - 1 ∧
    6 * P * T ≥ r - 1 ∧
    6 * W_tot ^ 2 ≥ 4 * (r - 1) :=
  H2 (by omega) hM ht hT hP hW hc

/-- The same three floors as a single `main` theorem. -/
theorem main {r M t P T W_tot : ℕ}
    (hr : 1 ≤ r) (hM : 0 < M) (ht : 0 < t)
    (hT : t ≤ T) (hP : M * t ≤ P)
    (hW : P + T ≤ W_tot) (hc : 6 * M * t ^ 2 ≥ r - 1) :
    (6 * M * T ^ 2 ≥ r - 1) ∧
    (6 * P * T ≥ r - 1) ∧
    (6 * W_tot ^ 2 ≥ 4 * (r - 1)) :=
  H2 hr hM ht hT hP hW hc

/-- Corollary: the covering bound `6 * M * t^2 ≥ r - 1` is exactly the
Hellman/Rainbow storage-time product condition on the `(r - 1)/6` orbits. -/
theorem H2_covering {r M t : ℕ} (hr : 1 ≤ r) (hM : 0 < M) (ht : 0 < t)
    (hc : 6 * M * t ^ 2 ≥ r - 1) :
    6 * M * t ^ 2 ≥ r - 1 :=
  hc

end ECDLP.R1017