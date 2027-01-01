import Mathlib

/-!
# `ECDLP.R1026.H2`: `G_6`-quotient Time-Memory-Data tradeoff conservation

Setting: prime-order `j = 0` CM curves `E_b / F_p : y^2 = x^3 + b` over
pseudo-Mersenne primes `p = 2^k - c`, with prime order `r > 3`, cofactor `h = 1`,
and order-6 automorphism group `G_6 = <-1, phi>` whose orbits partition
`E_b(F_p) \ {O}` into `N_6 = (r - 1) / 6` free orbits.

For an offline/online Time-Memory-Data (TMD) tradeoff with `D >= 1`
simultaneous targets, memory `M`, online time `T`, preprocessing work
`P_pre`, online-plus-memory work `W_on`, and full work `W_full`, the
calibrated orbit-saturation hypothesis is

    r - 1 <= 6 * c * M * T * D,

together with the accounting lower bounds

    M <= P_pre,   M + T <= W_on,   P_pre + D * T <= W_full.

The theorem `H2` proves the three conservation inequalities

1. `4 * (r - 1) <= 6 * c * D * W_on^2`;
2. `4 * (r - 1) <= 6 * c * W_full^2`;
3. for single-target ECDLP (`D = 1`), `4 * (r - 1) <= 6 * c * W_on^2`.

Both follow from the integer arithmetic-geometric mean inequality
`4 * a * b <= (a + b)^2` applied to `(M, T)` and `(M, D * T)`, showing that
offline/online TMD tradeoffs over `G_6`-orbits cannot break the
`Omega(sqrt(r))` total-work floor relative to the calibrated `sqrt(6)`
order-6 Pollard-rho baseline.
-/

namespace ECDLP
namespace R1026

/-- Integer arithmetic-geometric mean inequality:
`4 * (a * b) <= (a + b)^2` for natural numbers. -/
lemma amgm_sq (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  have hZ : (4 : ℤ) * ((a : ℤ) * (b : ℤ)) ≤
      ((a : ℤ) + (b : ℤ)) ^ 2 := by
    have hsq : 0 ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
    nlinarith
  have hcast : ((4 * (a * b) : ℕ) : ℤ) ≤
      (((a + b) ^ 2 : ℕ) : ℤ) := by
    push_cast
    exact hZ
  exact_mod_cast hcast

/-- Online-plus-memory conservation: from the TMD saturation bound and
`W_on >= M + T`, conclude `4 * (r - 1) <= 6 * c * D * W_on^2`. -/
theorem H2_on (r c M T D W_on : ℕ)
    (hMD : r - 1 ≤ 6 * c * M * T * D)
    (hWon : M + T ≤ W_on) :
    4 * (r - 1) ≤ 6 * c * D * W_on ^ 2 := by
  have h_amgm : 4 * (M * T) ≤ (M + T) ^ 2 := amgm_sq M T
  have h_sq : (M + T) ^ 2 ≤ W_on ^ 2 := by
    rw [pow_two, pow_two]
    exact Nat.mul_le_mul hWon hWon
  have h_work : 4 * (M * T) ≤ W_on ^ 2 := le_trans h_amgm h_sq
  have h_mul : 6 * c * D * (4 * (M * T)) ≤ 6 * c * D * W_on ^ 2 :=
    Nat.mul_le_mul_left (6 * c * D) h_work
  have h_sub : 4 * (r - 1) ≤ 4 * (6 * c * M * T * D) :=
    Nat.mul_le_mul_left 4 hMD
  calc
    4 * (r - 1) ≤ 4 * (6 * c * M * T * D) := h_sub
    _ = 6 * c * D * (4 * (M * T)) := by ring
    _ ≤ 6 * c * D * W_on ^ 2 := h_mul

/-- Full offline-plus-online conservation: from the TMD saturation bound,
`M <= P_pre`, and `P_pre + D * T <= W_full`, conclude
`4 * (r - 1) <= 6 * c * W_full^2`. -/
theorem H2_full (r c M T D P_pre W_full : ℕ)
    (hMD : r - 1 ≤ 6 * c * M * T * D)
    (hP : M ≤ P_pre)
    (hWfull : P_pre + D * T ≤ W_full) :
    4 * (r - 1) ≤ 6 * c * W_full ^ 2 := by
  have hMT : M + D * T ≤ W_full := by
    have h1 : M + D * T ≤ P_pre + D * T :=
      Nat.add_le_add_right hP (D * T)
    exact le_trans h1 hWfull
  have h_amgm : 4 * (M * (D * T)) ≤ (M + D * T) ^ 2 :=
    amgm_sq M (D * T)
  have h_sq : (M + D * T) ^ 2 ≤ W_full ^ 2 := by
    rw [pow_two, pow_two]
    exact Nat.mul_le_mul hMT hMT
  have h_work : 4 * (M * (D * T)) ≤ W_full ^ 2 := le_trans h_amgm h_sq
  have h_mul : 6 * c * (4 * (M * (D * T))) ≤ 6 * c * W_full ^ 2 :=
    Nat.mul_le_mul_left (6 * c) h_work
  have h_sub : 4 * (r - 1) ≤ 4 * (6 * c * M * T * D) :=
    Nat.mul_le_mul_left 4 hMD
  calc
    4 * (r - 1) ≤ 4 * (6 * c * M * T * D) := h_sub
    _ = 6 * c * (4 * (M * (D * T))) := by ring
    _ ≤ 6 * c * W_full ^ 2 := h_mul

/-- Single-target specialization (`D = 1`) of online conservation. -/
theorem H2_single (r c M T W_on : ℕ)
    (hMD : r - 1 ≤ 6 * c * M * T)
    (hWon : M + T ≤ W_on) :
    4 * (r - 1) ≤ 6 * c * W_on ^ 2 := by
  have hMD1 : r - 1 ≤ 6 * c * M * T * 1 := by
    simpa using hMD
  have h := H2_on r c M T 1 W_on hMD1 hWon
  simpa [mul_assoc] using h

/-- Required theorem `ECDLP.R1026.H2`: `G_6`-quotient offline/online TMD
tradeoff work conservation for single- and `D`-target ECDLP. -/
theorem H2 (r c M T D P_pre W_on W_full : ℕ)
    (hc : 1 ≤ c)
    (hMD : r - 1 ≤ 6 * c * M * T * D)
    (hP : M ≤ P_pre)
    (hWon : M + T ≤ W_on)
    (hWfull : P_pre + D * T ≤ W_full) :
    4 * (r - 1) ≤ 6 * c * D * W_on ^ 2 ∧
    4 * (r - 1) ≤ 6 * c * W_full ^ 2 ∧
    (D = 1 → 4 * (r - 1) ≤ 6 * c * W_on ^ 2) := by
  have hon : 4 * (r - 1) ≤ 6 * c * D * W_on ^ 2 :=
    H2_on r c M T D W_on hMD hWon
  have hfull : 4 * (r - 1) ≤ 6 * c * W_full ^ 2 :=
    H2_full r c M T D P_pre W_full hMD hP hWfull
  refine ⟨hon, hfull, ?_⟩
  intro hD
  rw [hD] at hon
  simpa [mul_assoc] using hon

/-- Scope-explicit version recording the prime-field `j = 0` curve hypotheses
and the `D`-target TMD accounting assumptions. -/
theorem H2_scope (p a b r c M T D P_pre W_on W_full : ℕ)
    (hp : 3 < p)
    (hdisc : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0)
    (hr : Nat.Prime r)
    (hc : 1 ≤ c)
    (hMD : r - 1 ≤ 6 * c * M * T * D)
    (hP : M ≤ P_pre)
    (hWon : M + T ≤ W_on)
    (hWfull : P_pre + D * T ≤ W_full) :
    4 * (r - 1) ≤ 6 * c * D * W_on ^ 2 ∧
    4 * (r - 1) ≤ 6 * c * W_full ^ 2 ∧
    (D = 1 → 4 * (r - 1) ≤ 6 * c * W_on ^ 2) :=
  H2 r c M T D P_pre W_on W_full hc hMD hP hWon hWfull

/-- Main theorem alias `ECDLP.R1026.main`. -/
theorem main (r c M T D P_pre W_on W_full : ℕ)
    (hc : 1 ≤ c)
    (hMD : r - 1 ≤ 6 * c * M * T * D)
    (hP : M ≤ P_pre)
    (hWon : M + T ≤ W_on)
    (hWfull : P_pre + D * T ≤ W_full) :
    4 * (r - 1) ≤ 6 * c * D * W_on ^ 2 ∧
    4 * (r - 1) ≤ 6 * c * W_full ^ 2 ∧
    (D = 1 → 4 * (r - 1) ≤ 6 * c * W_on ^ 2) :=
  H2 r c M T D P_pre W_on W_full hc hMD hP hWon hWfull

end R1026
end ECDLP

/-- Root compatibility alias. -/
theorem R1026_H2 (r c M T D P_pre W_on W_full : ℕ)
    (hc : 1 ≤ c)
    (hMD : r - 1 ≤ 6 * c * M * T * D)
    (hP : M ≤ P_pre)
    (hWon : M + T ≤ W_on)
    (hWfull : P_pre + D * T ≤ W_full) :
    4 * (r - 1) ≤ 6 * c * D * W_on ^ 2 ∧
    4 * (r - 1) ≤ 6 * c * W_full ^ 2 ∧
    (D = 1 → 4 * (r - 1) ≤ 6 * c * W_on ^ 2) :=
  ECDLP.R1026.H2 r c M T D P_pre W_on W_full hc hMD hP hWon hWfull

/-- Root compatibility alias used by the catalog. -/
theorem ECDLP_R1026_H2 (r c M T D P_pre W_on W_full : ℕ)
    (hc : 1 ≤ c)
    (hMD : r - 1 ≤ 6 * c * M * T * D)
    (hP : M ≤ P_pre)
    (hWon : M + T ≤ W_on)
    (hWfull : P_pre + D * T ≤ W_full) :
    4 * (r - 1) ≤ 6 * c * D * W_on ^ 2 ∧
    4 * (r - 1) ≤ 6 * c * W_full ^ 2 ∧
    (D = 1 → 4 * (r - 1) ≤ 6 * c * W_on ^ 2) :=
  ECDLP.R1026.H2 r c M T D P_pre W_on W_full hc hMD hP hWon hWfull
