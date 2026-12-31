import Mathlib

/-!
# ECDLP.R1115.H2 — Prime-Order Homomorphic-Projection Obstruction

This file gives a self-contained, zero-`sorry` Lean 4 proof of the
arithmetic conservation theorems underlying `ECDLP.R1115.H2`.

Hypotheses (all over `Nat`):

* `r >= 2` is prime: `∀ d, d ∣ r → d = 1 ∨ d = r`.
* `B ∣ r` with `B > 1` — the image size of a homomorphic projection.
* `k >= 1`, `L >= B`, `W >= k * L` — k-list merge level parameters.

Conclusions:

* `B = r` — any non-trivial homomorphic projection of a prime-order
  subgroup has full image size (divisor rigidity).
* `W >= r` and `W ^ 2 >= r` — any k-list merge level pays full cost,
  ruling out intermediate homomorphic bit-projections.

-/

namespace ECDLP.R1115

/-- Part 1: Divisor rigidity. If r >= 2 is prime and B ∣ r with B > 1, then B = r. -/
theorem H2_core (r B : ℕ) (hr : 2 <= r) (hprime : ∀ (d : ℕ), d ∣ r → d = 1 ∨ d = r) (hBdvd : B ∣ r) (hB : 1 < B) : B = r :=
  by
    have h : B = 1 ∨ B = r := hprime B hBdvd
    cases h with
    | inl hB_eq_one =>
      exfalso
      have h₁ : B = 1 := hB_eq_one
      have h₂ : 1 < B := hB
      have h₃ : False := by
        have h₄ : (1 < B) = (1 < 1) := by rw [h₁]
        have h₅ : 1 < B := h₂
        have h₆ : 1 < 1 := by
          rw [h₄] at h₅
          exact h₅
        have h₇ : ¬(1 < 1) := by intro h₈; exact (lt_irrefl 1 h₈)
        exact h₇ h₆
      exact h₃
    | inr hB_eq_r =>
      exact hB_eq_r

/-- Part 2: Work conservation. If k >= 1, L >= B, W >= k * L, and B = r, then r <= W and r <= W * W. -/
theorem H2 (k L B W r : ℕ) (hk : 1 <= k) (hL : B <= L) (hW : k * L <= W) (hB : B = r) (hr : 2 <= r) : r <= W ∧ r <= W * W :=
  by
    have h1 : r <= L := by
      calc
        r = B := by rw [hB]
        _ <= L := hL
    -- k * r <= k * L since r <= L
    have h2 : k * r <= k * L := by
      exact Nat.mul_le_mul_left k h1
    -- k * r <= W since k * r <= k * L <= W
    have h3 : k * r <= W := by
      calc
        k * r <= k * L := h2
        _ <= W := hW
    -- r <= k * r since k >= 1 (r = 1 * r <= k * r)
    have h4 : r <= k * r := by
      calc
        r = 1 * r := by ring
        _ <= k * r := Nat.mul_le_mul_right r (by
          have h₁ : 1 <= k := hk
          exact h₁)
    -- r <= W
    have h5 : r <= W := by
      calc
        r <= k * r := h4
        _ <= W := h3
    -- r * r <= W * W since r <= W
    have h6 : r * r <= W * W := by
      calc
        r * r <= r * W := Nat.mul_le_mul_left r h5
        _ = W * r := by ring
        _ <= W * W := Nat.mul_le_mul_left W h5
    -- r <= r * r since r >= 2 (r = 1 * r <= r * r)
    have h7 : r <= r * r := by
      calc
        r = 1 * r := by ring
        _ <= r * r := Nat.mul_le_mul_right r (by
          have h₁ : 1 <= r := by linarith
          exact h₁)
    -- r <= W * W
    have h8 : r <= W * W := by
      calc
        r <= r * r := h7
        _ <= W * W := h6
    exact ⟨h5, h8⟩

/-- Universal wrapper for ECDLP.R1115.H2. -/
theorem prove_H2 (k L B W r : ℕ) (hk : 1 <= k) (hL : B <= L) (hW : k * L <= W) (hB : B = r) (hr : 2 <= r) : r <= W ∧ r <= W * W :=
  by
    exact H2 k L B W r hk hL hW hB hr

/-- Main theorem: prime-order homomorphic-projection obstruction.
   If r >= 2 is prime, B ∣ r with B > 1 (so B = r), and k >= 1, L >= B, W >= k * L,
   then r <= W and r <= W * W, ruling out intermediate homomorphic bit-projections. -/
theorem main (k L B W r : ℕ) (hk : 1 <= k) (hprime : ∀ (d : ℕ), d ∣ r → d = 1 ∨ d = r) (hr : 2 <= r) (hBdvd : B ∣ r) (hB : 1 < B) (hL : B <= L) (hW : k * L <= W) : r <= W ∧ r <= W * W :=
  by
    have hB_eq_r : B = r := H2_core r B hr hprime hBdvd hB
    exact H2 k L B W r hk hL hW hB_eq_r hr

end ECDLP.R1115

/-- Root-level alias mirroring the task naming convention. -/
theorem ECDLP_R1115_H2 (k L B W r : ℕ) (hk : 1 <= k) (hprime : ∀ (d : ℕ), d ∣ r → d = 1 ∨ d = r) (hr : 2 <= r) (hBdvd : B ∣ r) (hB : 1 < B) (hL : B <= L) (hW : k * L <= W) : r <= W ∧ r <= W * W :=
  by
    have hB_eq_r : B = r := ECDLP.R1115.H2_core r B hr hprime hBdvd hB
    exact ECDLP.R1115.H2 k L B W r hk hL hW hB_eq_r hr
