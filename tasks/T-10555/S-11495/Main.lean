import Mathlib

/-!
# ECDLP.R1012.H3: Multi-Target `G6`-Orbit Work Conservation

Let `r` be the prime order of a `j = 0` curve `E_b / F_p : y^2 = x^3 + b`
with order-six automorphism group `G6 = <-1, phi>`, where
`phi(x, y) = (beta x, y)` and `beta^3 = 1`. For `M >= 1` independent targets,
the `G6`-orbit birthday floor is

  `6 * W_M^2 >= M * r`.

This file proves the three consequences in `ECDLP.R1012.H3`:

1. `(6 * W_M)^2 >= 6 * M * r`;
2. if amortized per-target work satisfies `W_M <= M * W_amort`, then
   `6 * M * W_amort^2 >= r`;
3. the single-target specialization `M = 1` gives `6 * W_1^2 >= r`,
   which is the `Omega(sqrt r)` birthday floor.

The results are proved over `R` (real-valued work) and also over `N`
(natural-valued operation counts). No category theory, elliptic-curve
API, or custom axioms are required: the content is exact arithmetic
conservation of the birthday floor.
-/

namespace ECDLP.R1012

/-- First consequence: squaring the orbit-normalized work gives
`6 * M * r <= (6 * W_M)^2`. -/
theorem orbit_square (M r W_M : ℝ)
    (hfloor : M * r ≤ 6 * W_M ^ 2) :
    6 * M * r ≤ (6 * W_M) ^ 2 := by
  nlinarith

/-- Second consequence: amortized per-target work `W_a` with
`W_M <= M * W_a` inherits the per-target floor `r <= 6 * M * W_a^2`. -/
theorem amortized_conservation (M r W_M W_a : ℝ)
    (hM : 1 ≤ M) (hWM : 0 ≤ W_M) (hWa : 0 ≤ W_a)
    (hfloor : M * r ≤ 6 * W_M ^ 2) (hamort : W_M ≤ M * W_a) :
    r ≤ 6 * M * W_a ^ 2 := by
  have hMpos : 0 < M := by linarith
  have hsq : W_M ^ 2 ≤ (M * W_a) ^ 2 := by
    exact pow_le_pow_left₀ hWM hamort 2
  have hM2 : M * r ≤ 6 * (M * W_a) ^ 2 := by
    nlinarith
  have hmul : M * r ≤ M * (6 * M * W_a ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left hmul hMpos

/-- Single-target specialization: `M = 1` in the orbit floor yields
`r <= 6 * W_1^2`, i.e. `W_1 >= sqrt(r / 6)`. -/
theorem single_target_conservation (r W1 : ℝ)
    (hfloor : 1 * r ≤ 6 * W1 ^ 2) :
    r ≤ 6 * W1 ^ 2 := by
  simpa using hfloor

/-- Main theorem `ECDLP.R1012.H3`: the three multi-target `G6`-orbit
work-conservation statements hold simultaneously. -/
theorem H3 (M r W_M W_a : ℝ)
    (hM : 1 ≤ M) (hr : 0 ≤ r) (hWM : 0 ≤ W_M) (hWa : 0 ≤ W_a)
    (hfloor : M * r ≤ 6 * W_M ^ 2)
    (hamort : W_M ≤ M * W_a) :
    (6 * M * r ≤ (6 * W_M) ^ 2) ∧
    (r ≤ 6 * M * W_a ^ 2) ∧
    (M = 1 → r ≤ 6 * W_M ^ 2) := by
  refine ⟨orbit_square M r W_M hfloor,
    amortized_conservation M r W_M W_a hM hWM hWa hfloor hamort, ?_⟩
  intro hM1
  subst hM1
  simpa using hfloor

/-- Natural-number version of the first conservation consequence. -/
theorem orbit_square_nat (M r W_M : ℕ)
    (hfloor : M * r ≤ 6 * W_M ^ 2) :
    6 * M * r ≤ (6 * W_M) ^ 2 := by
  have h6 : 6 * (M * r) ≤ 6 * (6 * W_M ^ 2) :=
    Nat.mul_le_mul_left 6 hfloor
  calc
    6 * M * r = 6 * (M * r) := by ring
    _ ≤ 6 * (6 * W_M ^ 2) := h6
    _ = (6 * W_M) ^ 2 := by ring

/-- Natural-number version of the amortized conservation consequence. -/
theorem amortized_conservation_nat (M r W_M W_a : ℕ)
    (hM : 1 ≤ M) (hfloor : M * r ≤ 6 * W_M ^ 2)
    (hamort : W_M ≤ M * W_a) :
    r ≤ 6 * M * W_a ^ 2 := by
  have hsq : W_M ^ 2 ≤ (M * W_a) ^ 2 :=
    Nat.pow_le_pow_left hamort 2
  have h1 : M * r ≤ 6 * (M * W_a) ^ 2 :=
    le_trans hfloor (Nat.mul_le_mul_left 6 hsq)
  have h2 : M * r ≤ M * (6 * M * W_a ^ 2) := by
    calc
      M * r ≤ 6 * (M * W_a) ^ 2 := h1
      _ = M * (6 * M * W_a ^ 2) := by ring
  have hMpos : 0 < M := by omega
  exact le_of_mul_le_mul_left h2 hMpos

/-- Natural-number statement of `ECDLP.R1012.H3`. -/
theorem H3_nat (M r W_M W_a : ℕ)
    (hM : 1 ≤ M) (hfloor : M * r ≤ 6 * W_M ^ 2)
    (hamort : W_M ≤ M * W_a) :
    (6 * M * r ≤ (6 * W_M) ^ 2) ∧
    (r ≤ 6 * M * W_a ^ 2) ∧
    (M = 1 → r ≤ 6 * W_M ^ 2) := by
  refine ⟨orbit_square_nat M r W_M hfloor,
    amortized_conservation_nat M r W_M W_a hM hfloor hamort, ?_⟩
  intro hM1
  subst hM1
  simpa using hfloor

end ECDLP.R1012
