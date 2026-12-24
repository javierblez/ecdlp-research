import Mathlib.Tactic

/-!
# T-8097: Barrett Modular Reduction Congruence & Tight `0 ≤ r < 2 * p` Remainder Bound

Standalone Lean 4 formalization in namespace `ECDLP.R350` (zero `sorry`,
standard axioms only, no `native_decide`, `#` commands, or custom syntax):

1. `ECDLP.R350.H1`: for `p > 0`, `R > 0`, `0 ≤ x < R`, `μ * p ≤ R < (μ + 1) * p`,
   and `q * R ≤ x * μ < (q + 1) * R`, the Barrett remainder `r = x - q * p`
   satisfies `p ∣ (x - r)` and `0 ≤ r ∧ r < 2 * p`.
2. `ECDLP.R350.barrett_cond_sub_exact`: at most ONE conditional subtraction
   (`r_final = if p ≤ r then r - p else r`) produces `0 ≤ r_final < p` and
   `r_final = x % p`.
3. `ECDLP.R350.barrett_floor_instantiation`: direct instantiation of `H1` with
   `μ = R / p` and `q = (x * (R / p)) / R`.
4. `ECDLP.R350.barrett_p256_secp256k1_params`: concrete verification of
   `R = 2^512`, `μ = R / p`, `p^2 < R`, and `μ * p ≤ R < (μ + 1) * p` for
   both NIST P-256 and secp256k1.
-/

namespace ECDLP.R350

/-- **`ECDLP.R350.H1`**: Barrett modular reduction congruence and tight
`0 ≤ r < 2 * p` bound. -/
theorem H1 (p R x μ q : ℤ)
    (hp : 0 < p) (hR : 0 < R)
    (hx0 : 0 ≤ x) (hxR : x < R)
    (hμ1 : μ * p ≤ R) (hμ2 : R < (μ + 1) * p)
    (hq1 : q * R ≤ x * μ) (hq2 : x * μ < (q + 1) * R) :
    let r : ℤ := x - q * p
    p ∣ (x - r) ∧ 0 ≤ r ∧ r < 2 * p := by
  intro r
  refine ⟨⟨q, by dsimp only [r]; ring⟩, ?_, ?_⟩
  · -- Prove 0 ≤ x - q * p via q * p * R ≤ x * (μ * p) ≤ x * R
    have h1 : q * R * p ≤ x * μ * p := by nlinarith
    have h2 : x * (μ * p) ≤ x * R := by nlinarith
    have h3 : q * p * R ≤ x * R := by linarith
    have h4 : q * p ≤ x := by nlinarith
    dsimp only [r]
    linarith
  · -- Prove x - q * p < 2 * p via x * R ≤ x * ((μ + 1) * p) < (q + 2) * p * R
    have h1 : x * R ≤ x * ((μ + 1) * p) := by nlinarith
    have h2 : x * μ * p < (q + 1) * R * p := by nlinarith
    have h3 : x * p < R * p := by nlinarith
    have h4 : x * R < (q + 2) * p * R := by nlinarith
    have h5 : x < (q + 2) * p := by nlinarith
    dsimp only [r]
    linarith

/-- **Single conditional subtraction yields exact `x % p`**:
given `0 < p`, `p ∣ (x - r)`, and `0 ≤ r < 2 * p`, the single conditional
subtraction `r_final = if p ≤ r then r - p else r` satisfies
`0 ≤ r_final < p` and `r_final = x % p`. -/
theorem barrett_cond_sub_exact (p x r : ℤ)
    (_hp : 0 < p) (hdvd : p ∣ (x - r)) (hr0 : 0 ≤ r) (hr2 : r < 2 * p) :
    let r_final : ℤ := if p ≤ r then r - p else r
    0 ≤ r_final ∧ r_final < p ∧ r_final = x % p := by
  intro r_final
  rcases hdvd with ⟨k, hk⟩
  by_cases hge : p ≤ r
  · have hrf : r_final = r - p := by simp [r_final, hge]
    rw [hrf]
    refine ⟨by omega, by omega, ?_⟩
    have hx : x = (r - p) + p * (k + 1) := by linarith
    rw [hx, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  · have hrf : r_final = r := by simp [r_final, hge]
    rw [hrf]
    refine ⟨hr0, by omega, ?_⟩
    have hx : x = r + p * k := by linarith
    rw [hx, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 (by omega)]

/-- **Direct Euclidean floor instantiation of `ECDLP.R350.H1`**:
with `μ = R / p` and `q = (x * (R / p)) / R`, `r = x - q * p` satisfies
`p ∣ (x - r)`, `0 ≤ r < 2 * p`, and `barrett_cond_sub_exact`. -/
theorem barrett_floor_instantiation (p R x : ℤ)
    (hp : 0 < p) (hR : 0 < R) (hx0 : 0 ≤ x) (hxR : x < R) :
    let μ : ℤ := R / p
    let q : ℤ := (x * μ) / R
    let r : ℤ := x - q * p
    p ∣ (x - r) ∧ 0 ≤ r ∧ r < 2 * p := by
  intro μ q r
  have hμ1 : μ * p ≤ R := by
    have h := Int.emod_add_mul_ediv R p
    have hrem : 0 ≤ R % p := Int.emod_nonneg R (ne_of_gt hp)
    dsimp only [μ]
    nlinarith
  have hμ2 : R < (μ + 1) * p := by
    have h := Int.emod_add_mul_ediv R p
    have hrem : R % p < p := Int.emod_lt_of_pos R hp
    dsimp only [μ]
    nlinarith
  have hq1 : q * R ≤ x * μ := by
    have h := Int.emod_add_mul_ediv (x * μ) R
    have hrem : 0 ≤ (x * μ) % R := Int.emod_nonneg (x * μ) (ne_of_gt hR)
    dsimp only [q]
    nlinarith
  have hq2 : x * μ < (q + 1) * R := by
    have h := Int.emod_add_mul_ediv (x * μ) R
    have hrem : (x * μ) % R < R := Int.emod_lt_of_pos (x * μ) hR
    dsimp only [q]
    nlinarith
  exact H1 p R x μ q hp hR hx0 hxR hμ1 hμ2 hq1 hq2

/-- Concrete Barrett parameter certification (`R = 2^512`, `p^2 < R`,
`μ * p ≤ R < (μ + 1) * p`) for NIST P-256 and secp256k1. -/
theorem barrett_p256_secp256k1_params :
    let pow256 : ℤ := 2 ^ 256
    let R : ℤ := pow256 * pow256
    let p256 : ℤ := pow256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1
    let secp : ℤ := pow256 - 2 ^ 32 - 977
    let mu256 : ℤ := R / p256
    let muSecp : ℤ := R / secp
    p256 ^ 2 < R ∧ mu256 * p256 ≤ R ∧ R < (mu256 + 1) * p256 ∧
    secp ^ 2 < R ∧ muSecp * secp ≤ R ∧ R < (muSecp + 1) * secp := by
  decide

end ECDLP.R350
