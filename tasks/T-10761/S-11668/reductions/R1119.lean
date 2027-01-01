import Mathlib
import Mathlib.Tactic.Ring

/-!
# ECDLP.R1119 — Non-uniform advice / preprocessing conservation

Step 1 (`ECDLP.R1119.H1`) formalizes the arithmetic core of the
Corrigan-Gibbs--Kogan non-uniform generic-group lower bound for the elliptic
curve discrete logarithm problem on a prime-order subgroup of order `r`.

Scope and model assumptions (generic non-uniform group model):
* `S` is the curve- and instance-specific preprocessing advice size;
* `T` is the online query budget;
* `r` is the prime subgroup order;
* the Corrigan-Gibbs--Kogan non-uniform generic bound is
  `(S + 1) * T^2 >= r`;
* total work is `W_tot`, with `W_tot >= S + T` charging both preprocessing
  and online queries;
* `B_adv` is an upper bound on the advice size (`S <= B_adv`);
* the uniform case has no advice (`S = 0`).

Conclusions:
(a) exact cubic AM-GM `4 * (S + T)^3 >= 27 * S * T^2`;
(b) for `S >= 1`, `8 * W_tot^3 >= 27 * r` and `W_tot^3 >= 3 * r`;
(c) for `S <= B_adv`, `(B_adv + 1) * T^2 >= r`;
(d) for uniform algorithms `S = 0`, `T^2 >= r`.

All proofs use only intrinsic natural-number arithmetic with no `sorry` and no
custom axioms.
-/

namespace ECDLP.R1119

/-- Exact cubic AM-GM inequality, with the explicit nonnegative factor
identity `4(S+T)^3 - 27 S T^2 = (T - 2S)^2 * (4T + S)`. -/
theorem cubic_amgm (S T : ℕ) : 4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 := by
  have hid : (4 : ℤ) * ((S + T : ℕ) : ℤ) ^ 3
      = 27 * (S : ℤ) * (T : ℤ) ^ 2
        + ((T : ℤ) - 2 * (S : ℤ)) ^ 2 * (4 * (T : ℤ) + (S : ℤ)) := by
    push_cast
    ring
  have hnonneg : (0 : ℤ) ≤
      ((T : ℤ) - 2 * (S : ℤ)) ^ 2 * (4 * (T : ℤ) + (S : ℤ)) := by
    apply mul_nonneg (sq_nonneg _)
    positivity
  have hcast : (27 * S * T ^ 2 : ℤ) ≤ 4 * ((S + T : ℕ) : ℤ) ^ 3 := by
    rw [hid]
    linarith
  exact_mod_cast hcast

/-- Part (a) alias: the cubic AM-GM inequality in the form used by the
preprocessing conservation bound. -/
theorem H1_amgm (S T : ℕ) : 4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 :=
  cubic_amgm S T

/-- Part (b): for nontrivial preprocessing advice `S >= 1`, total work
`W_tot >= S + T` satisfies `8 W_tot^3 >= 27 r` and `W_tot^3 >= 3 r`. -/
theorem H1_cubic_work
    (S T r W_tot : ℕ)
    (hS : S ≥ 1)
    (hCGK : (S + 1) * T ^ 2 ≥ r)
    (hW : W_tot ≥ S + T) :
    8 * W_tot ^ 3 ≥ 27 * r ∧ W_tot ^ 3 ≥ 3 * r := by
  have hamgm : 4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 := cubic_amgm S T
  have hWcube : W_tot ^ 3 ≥ (S + T) ^ 3 := Nat.pow_le_pow_left hW 3
  have hmono : 8 * W_tot ^ 3 ≥ 8 * (S + T) ^ 3 :=
    Nat.mul_le_mul_left 8 hWcube
  have hA : 8 * (S + T) ^ 3 ≥ 54 * S * T ^ 2 := by
    calc
      8 * (S + T) ^ 3 = 2 * (4 * (S + T) ^ 3) := by ring
      _ ≥ 2 * (27 * S * T ^ 2) := Nat.mul_le_mul_left 2 hamgm
      _ = 54 * S * T ^ 2 := by ring
  have hcoef : 54 * S ≥ 27 * (S + 1) := by omega
  have hB : 54 * S * T ^ 2 ≥ 27 * (S + 1) * T ^ 2 := by
    calc
      54 * S * T ^ 2 = (54 * S) * T ^ 2 := by ring
      _ ≥ (27 * (S + 1)) * T ^ 2 := Nat.mul_le_mul_right (T ^ 2) hcoef
      _ = 27 * (S + 1) * T ^ 2 := by ring
  have hC : 27 * (S + 1) * T ^ 2 ≥ 27 * r := by
    have h := Nat.mul_le_mul_left 27 hCGK
    simpa [Nat.mul_assoc] using h
  have h27 : 8 * W_tot ^ 3 ≥ 27 * r := by
    calc
      8 * W_tot ^ 3 ≥ 8 * (S + T) ^ 3 := hmono
      _ ≥ 54 * S * T ^ 2 := hA
      _ ≥ 27 * (S + 1) * T ^ 2 := hB
      _ ≥ 27 * r := hC
  have h24 : 27 * r ≥ 24 * r := Nat.mul_le_mul_right r (by omega)
  have hchain : 8 * (3 * r) ≤ 8 * W_tot ^ 3 := by
    calc
      8 * (3 * r) = 24 * r := by ring
      _ ≤ 27 * r := h24
      _ ≤ 8 * W_tot ^ 3 := h27
  have h3 : W_tot ^ 3 ≥ 3 * r :=
    Nat.le_of_mul_le_mul_left hchain (by omega)
  exact ⟨h27, h3⟩

/-- Part (c): monotonicity of the non-uniform bound in the advice cap
`S <= B_adv`. -/
theorem H1_advice_bound
    (S T B_adv r : ℕ)
    (hS : S ≤ B_adv)
    (hCGK : (S + 1) * T ^ 2 ≥ r) :
    (B_adv + 1) * T ^ 2 ≥ r := by
  have hcoef : S + 1 ≤ B_adv + 1 := by omega
  have hmul : (S + 1) * T ^ 2 ≤ (B_adv + 1) * T ^ 2 :=
    Nat.mul_le_mul_right (T ^ 2) hcoef
  exact le_trans hCGK hmul

/-- Part (d): uniform algorithms (`S = 0`) collapse to `T^2 >= r`. -/
theorem H1_uniform
    (S T r : ℕ)
    (hS : S = 0)
    (hCGK : (S + 1) * T ^ 2 ≥ r) :
    T ^ 2 ≥ r := by
  subst S
  simpa using hCGK

/-- Combined theorem `ECDLP.R1119.H1`: cubic AM-GM, preprocessing total-work
conservation, advice-cap monotonicity, and the uniform collapse. -/
theorem H1
    (S T r B_adv W_tot : ℕ)
    (hCGK : (S + 1) * T ^ 2 ≥ r)
    (hW : W_tot ≥ S + T) :
    4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 ∧
      (S ≥ 1 → 8 * W_tot ^ 3 ≥ 27 * r) ∧
      (S ≥ 1 → W_tot ^ 3 ≥ 3 * r) ∧
      (S ≤ B_adv → (B_adv + 1) * T ^ 2 ≥ r) ∧
      (S = 0 → T ^ 2 ≥ r) := by
  refine ⟨cubic_amgm S T, ?_, ?_, ?_, ?_⟩
  · intro hS
    exact (H1_cubic_work S T r W_tot hS hCGK hW).1
  · intro hS
    exact (H1_cubic_work S T r W_tot hS hCGK hW).2
  · intro hle
    exact H1_advice_bound S T B_adv r hle hCGK
  · intro h0
    exact H1_uniform S T r h0 hCGK

/-- Main theorem of reduction wave R1119, Step 1. -/
theorem main
    (S T r B_adv W_tot : ℕ)
    (hCGK : (S + 1) * T ^ 2 ≥ r)
    (hW : W_tot ≥ S + T) :
    4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 ∧
      (S ≥ 1 → 8 * W_tot ^ 3 ≥ 27 * r) ∧
      (S ≥ 1 → W_tot ^ 3 ≥ 3 * r) ∧
      (S ≤ B_adv → (B_adv + 1) * T ^ 2 ≥ r) ∧
      (S = 0 → T ^ 2 ≥ r) :=
  H1 S T r B_adv W_tot hCGK hW

/-- Semantic barrier form: with advice, the Corrigan-Gibbs--Kogan bound
enforces `W_tot^3 >= (27/8) r`, hence `W_tot = Omega(r^{1/3})`, while an
`S = 0` uniform algorithm collapses to the `Omega(sqrt r)` online bound. -/
theorem barrier
    (S T r B_adv W_tot : ℕ)
    (hCGK : (S + 1) * T ^ 2 ≥ r)
    (hW : W_tot ≥ S + T) :
    4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 ∧
      (S ≥ 1 → 8 * W_tot ^ 3 ≥ 27 * r) ∧
      (S ≥ 1 → W_tot ^ 3 ≥ 3 * r) ∧
      (S ≤ B_adv → (B_adv + 1) * T ^ 2 ≥ r) ∧
      (S = 0 → T ^ 2 ≥ r) :=
  main S T r B_adv W_tot hCGK hW

end ECDLP.R1119

-- Endpoint abbreviations matching task names `ECDLP.R1119.H1` and
-- `ECDLP.R1119.main`.
theorem ECDLP_R1119_H1
    (S T r B_adv W_tot : ℕ)
    (hCGK : (S + 1) * T ^ 2 ≥ r)
    (hW : W_tot ≥ S + T) :
    4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 ∧
      (S ≥ 1 → 8 * W_tot ^ 3 ≥ 27 * r) ∧
      (S ≥ 1 → W_tot ^ 3 ≥ 3 * r) ∧
      (S ≤ B_adv → (B_adv + 1) * T ^ 2 ≥ r) ∧
      (S = 0 → T ^ 2 ≥ r) :=
  ECDLP.R1119.H1 S T r B_adv W_tot hCGK hW

theorem ECDLP_R1119_main
    (S T r B_adv W_tot : ℕ)
    (hCGK : (S + 1) * T ^ 2 ≥ r)
    (hW : W_tot ≥ S + T) :
    4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 ∧
      (S ≥ 1 → 8 * W_tot ^ 3 ≥ 27 * r) ∧
      (S ≥ 1 → W_tot ^ 3 ≥ 3 * r) ∧
      (S ≤ B_adv → (B_adv + 1) * T ^ 2 ≥ r) ∧
      (S = 0 → T ^ 2 ≥ r) :=
  ECDLP.R1119.main S T r B_adv W_tot hCGK hW
