import Mathlib
import Mathlib.Tactic.Ring

/-!
# ECDLP.R1118 — Multi-target BSGS and first-collision work conservation

Step 1 (`ECDLP.R1118.H1`) formalizes the arithmetic core of multi-target
baby-step giant-step (BSGS) and first-collision work conservation for a
prime-order subgroup of order `r` and `M >= 1` targets.

Model assumptions:
* baby-step table size `B`, giant-step count `G` per target, with `B * G >= r`;
* total work `W_batch >= B + M * G`;
* amortized per-target work `W_avg` with `M * W_avg >= W_batch`;
* first-collision work `W_first` with `M * W_first^2 >= r`.

Conclusions:
(a) `W_batch^2 >= 4 * M * r`;
(b) `M * W_avg^2 >= 4 * r`;
(c) at `M = 1`, `W_first^2 >= r`.

All proofs are intrinsic natural-number arithmetic with no `sorry` and no
custom axioms.
-/

namespace ECDLP.R1118

/-- Integer AM-GM inequality `(x + y)^2 >= 4*x*y` transferred to `Nat`. -/
theorem amgm_sq (x y : ℕ) : (x + y) ^ 2 ≥ 4 * (x * y) := by
  have h_int : (4 : ℤ) * ((x * y : ℕ) : ℤ) ≤ (((x + y : ℕ) ^ 2) : ℤ) := by
    push_cast
    nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]
  exact_mod_cast h_int

/-- Part (a): multi-target BSGS total-work conservation. -/
theorem H1_batch
    (M B G r W_batch : ℕ)
    (hBG : B * G ≥ r)
    (hW : W_batch ≥ B + M * G) :
    W_batch ^ 2 ≥ 4 * M * r := by
  have hamgm : (B + M * G) ^ 2 ≥ 4 * (B * (M * G)) := amgm_sq B (M * G)
  have hprod : B * (M * G) = M * (B * G) := by ring
  have hscale : 4 * (B * (M * G)) ≥ 4 * (M * r) := by
    rw [hprod]
    exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left M hBG)
  have hsq : W_batch ^ 2 ≥ (B + M * G) ^ 2 :=
    Nat.pow_le_pow_left hW 2
  calc
    W_batch ^ 2 ≥ (B + M * G) ^ 2 := hsq
    _ ≥ 4 * (B * (M * G)) := hamgm
    _ ≥ 4 * (M * r) := hscale
    _ = 4 * M * r := by ring

/-- Part (b): amortized per-target work conservation by cancelling `M >= 1`. -/
theorem H1_avg
    (M r W_batch W_avg : ℕ)
    (hM : M ≥ 1)
    (hbatch : W_batch ^ 2 ≥ 4 * M * r)
    (hWavg : M * W_avg ≥ W_batch) :
    M * W_avg ^ 2 ≥ 4 * r := by
  have hMpos : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM
  have hsq : (M * W_avg) ^ 2 ≥ W_batch ^ 2 :=
    Nat.pow_le_pow_left hWavg 2
  have hchain : M * (M * W_avg ^ 2) ≥ M * (4 * r) := by
    calc
      M * (M * W_avg ^ 2) = (M * W_avg) ^ 2 := by ring
      _ ≥ W_batch ^ 2 := hsq
      _ ≥ 4 * M * r := hbatch
      _ = M * (4 * r) := by ring
  exact Nat.le_of_mul_le_mul_left hchain hMpos

/-- Part (c): first-collision bound collapses at `M = 1`. -/
theorem H1_first_single
    (W_first r : ℕ)
    (hfirst : 1 * W_first ^ 2 ≥ r) :
    W_first ^ 2 ≥ r := by
  simpa using hfirst

/-- Combined theorem `ECDLP.R1118.H1`: batch BSGS, amortized per-target, and
first-collision work conservation. -/
theorem H1
    (M B G r W_batch W_avg W_first : ℕ)
    (hM : M ≥ 1)
    (hBG : B * G ≥ r)
    (hWbatch : W_batch ≥ B + M * G)
    (hWavg : M * W_avg ≥ W_batch)
    (hWfirst : M * W_first ^ 2 ≥ r) :
    W_batch ^ 2 ≥ 4 * M * r ∧
      M * W_avg ^ 2 ≥ 4 * r ∧
      (M = 1 → W_first ^ 2 ≥ r) := by
  have hbatch : W_batch ^ 2 ≥ 4 * M * r :=
    H1_batch M B G r W_batch hBG hWbatch
  have havg : M * W_avg ^ 2 ≥ 4 * r :=
    H1_avg M r W_batch W_avg hM hbatch hWavg
  refine ⟨hbatch, havg, ?_⟩
  intro hMone
  subst hMone
  exact H1_first_single W_first r hWfirst

/-- Main theorem of reduction wave R1118, Step 1. -/
theorem main
    (M B G r W_batch W_avg W_first : ℕ)
    (hM : M ≥ 1)
    (hBG : B * G ≥ r)
    (hWbatch : W_batch ≥ B + M * G)
    (hWavg : M * W_avg ≥ W_batch)
    (hWfirst : M * W_first ^ 2 ≥ r) :
    W_batch ^ 2 ≥ 4 * M * r ∧
      M * W_avg ^ 2 ≥ 4 * r ∧
      (M = 1 → W_first ^ 2 ≥ r) :=
  H1 M B G r W_batch W_avg W_first hM hBG hWbatch hWavg hWfirst

/-- Semantic barrier form: amortized per-target work `O(sqrt(r / M))` cannot
beat total work `Omega(sqrt(M * r))`; at `M = 1` the first-collision floor is
`W_first^2 >= r`. -/
theorem barrier
    (M B G r W_batch W_avg W_first : ℕ)
    (hM : M ≥ 1)
    (hBG : B * G ≥ r)
    (hWbatch : W_batch ≥ B + M * G)
    (hWavg : M * W_avg ≥ W_batch)
    (hWfirst : M * W_first ^ 2 ≥ r) :
    W_batch ^ 2 ≥ 4 * M * r ∧
      M * W_avg ^ 2 ≥ 4 * r ∧
      (M = 1 → W_first ^ 2 ≥ r) :=
  main M B G r W_batch W_avg W_first hM hBG hWbatch hWavg hWfirst

end ECDLP.R1118

-- Endpoint abbreviations matching task names `ECDLP.R1118.H1` and
-- `ECDLP.R1118.main`.
theorem ECDLP_R1118_H1
    (M B G r W_batch W_avg W_first : ℕ)
    (hM : M ≥ 1)
    (hBG : B * G ≥ r)
    (hWbatch : W_batch ≥ B + M * G)
    (hWavg : M * W_avg ≥ W_batch)
    (hWfirst : M * W_first ^ 2 ≥ r) :
    W_batch ^ 2 ≥ 4 * M * r ∧
      M * W_avg ^ 2 ≥ 4 * r ∧
      (M = 1 → W_first ^ 2 ≥ r) :=
  ECDLP.R1118.H1 M B G r W_batch W_avg W_first hM hBG hWbatch hWavg hWfirst

theorem ECDLP_R1118_main
    (M B G r W_batch W_avg W_first : ℕ)
    (hM : M ≥ 1)
    (hBG : B * G ≥ r)
    (hWbatch : W_batch ≥ B + M * G)
    (hWavg : M * W_avg ≥ W_batch)
    (hWfirst : M * W_first ^ 2 ≥ r) :
    W_batch ^ 2 ≥ 4 * M * r ∧
      M * W_avg ^ 2 ≥ 4 * r ∧
      (M = 1 → W_first ^ 2 ≥ r) :=
  ECDLP.R1118.main M B G r W_batch W_avg W_first hM hBG hWbatch hWavg hWfirst
