import Mathlib.Tactic

/-!
# T-8099: Pseudo-Mersenne `p = B - c` multi-limb folding congruence and overflow bounds

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R350` proving:
1. `ECDLP.R350.H3`: exact 2-limb and 3-limb pseudo-Mersenne folding quotient identities
   `(x0 + x1 * B) - (x0 + c * x1) = (B - c) * x1`,
   `(x0 + x1 * B + x2 * B^2) - (x0 + c * x1 + c^2 * x2) = (B - c) * (x1 + x2 * (B + c))`,
   and the sharp single-stage overflow bound `0 <= x0 + c * x1 < (c + 1) * B`
   whenever `0 <= x0, x1 < B` and `1 <= c`.
2. `ECDLP.R350.two_stage_fold_congruence_and_bound`: two-stage base-`B` folding
   produces `z = y0 + c * y1` congruent to `x0 + x1 * B` modulo `B - c` with
   `0 <= z < B + c^2`, and under `c^2 + 2 * c < B` requires at most one conditional
   subtraction of `p = B - c` to land in `[0, p)`.
3. `ECDLP.R350.three_limb_two_stage_bound`: 3-limb first-stage fold for 512-bit inputs
   under `B = 2^255` (`0 <= x2 < 4`) followed by a second base-`B` fold.
4. `ECDLP.R350.curve25519_secp256k1_fold_params`: concrete verification of `c^2 + 2 * c < B`
   and `1 <= c` for Curve25519 (`B = 2^255, c = 19`) and secp256k1 (`B = 2^256, c = 4294968273`).
-/

namespace ECDLP.R350

/-- **T-8099 target theorem `ECDLP.R350.H3`**:
For a pseudo-Mersenne modulus `p = B - c`:
1. 2-limb folding identity: `(x0 + x1 * B) - (x0 + c * x1) = (B - c) * x1`.
2. 3-limb folding identity:
   `(x0 + x1 * B + x2 * B^2) - (x0 + c * x1 + c^2 * x2) = (B - c) * (x1 + x2 * (B + c))`.
3. Single-stage overflow bound: whenever `0 ≤ x0 < B`, `0 ≤ x1 < B`, and `1 ≤ c`,
   `0 ≤ x0 + c * x1 < (c + 1) * B`. -/
theorem H3 (B c x0 x1 x2 : ℤ) :
    (x0 + x1 * B) - (x0 + c * x1) = (B - c) * x1 ∧
    (x0 + x1 * B + x2 * B ^ 2) - (x0 + c * x1 + c ^ 2 * x2) =
      (B - c) * (x1 + x2 * (B + c)) ∧
    (0 ≤ x0 → x0 < B → 0 ≤ x1 → x1 < B → 1 ≤ c →
      0 ≤ x0 + c * x1 ∧ x0 + c * x1 < (c + 1) * B) := by
  refine ⟨by ring, by ring, ?_⟩
  intro hx0_nonneg hx0_lt hx1_nonneg hx1_lt hc
  constructor
  · nlinarith
  · nlinarith

/-- Two-stage base-`B` folding congruence and single conditional subtraction bound:
if stage 1 yields `y = x0 + c * x1 = y0 + y1 * B` with `0 ≤ y0 < B` and `0 ≤ y1 ≤ c`,
then stage 2 `z = y0 + c * y1` satisfies:
- exact congruence `(x0 + x1 * B) - z = (B - c) * (x1 + y1)`,
- strict bound `0 ≤ z < B + c^2`,
- and whenever `c^2 + 2 * c < B`, at most one conditional subtraction of `p = B - c`
  maps `z` into `[0, p)` while preserving its residue modulo `p`. -/
theorem two_stage_fold_congruence_and_bound
    (B c x0 x1 y0 y1 : ℤ)
    (hc : 1 ≤ c)
    (hsplit : x0 + c * x1 = y0 + y1 * B)
    (hy0_nonneg : 0 ≤ y0) (hy0_lt : y0 < B)
    (hy1_nonneg : 0 ≤ y1) (hy1_le : y1 ≤ c)
    (hsmall : c ^ 2 + 2 * c < B) :
    let p : ℤ := B - c
    let z : ℤ := y0 + c * y1
    let r : ℤ := if z ≥ p then z - p else z
    (x0 + x1 * B) - z = p * (x1 + y1) ∧
    (0 ≤ z ∧ z < B + c ^ 2) ∧
    (0 ≤ r ∧ r < p) ∧
    (x0 + x1 * B) ≡ r [ZMOD p] := by
  intro p z r
  have hz_eq : (x0 + x1 * B) - z = p * (x1 + y1) := by
    dsimp only [p, z]
    linarith
  have hz_nonneg : 0 ≤ z := by
    dsimp only [z]
    nlinarith
  have hz_lt : z < B + c ^ 2 := by
    dsimp only [z]
    nlinarith
  have hz_lt_2p : z < 2 * p := by
    dsimp only [p]
    linarith
  have hr_bounds : 0 ≤ r ∧ r < p := by
    by_cases hge : z ≥ p
    · simp only [r, hge, ↓reduceIte]
      constructor <;> linarith
    · simp only [r, hge, ↓reduceIte]
      constructor <;> linarith
  have hmod : (x0 + x1 * B) ≡ r [ZMOD p] := by
    rw [Int.modEq_iff_dvd]
    by_cases hge : z ≥ p
    · simp only [r, hge, ↓reduceIte]
      refine ⟨-(x1 + y1 + 1), ?_⟩
      linarith [hz_eq]
    · simp only [r, hge, ↓reduceIte]
      refine ⟨-(x1 + y1), ?_⟩
      linarith [hz_eq]
  exact ⟨hz_eq, ⟨hz_nonneg, hz_lt⟩, hr_bounds, hmod⟩

/-- 3-limb stage-1 fold followed by base-`B` stage-2 fold (covering 512-bit inputs
over Curve25519 with `B = 2^255`, `0 ≤ x2 < M` where `M = 4`):
if `x0 + c * x1 + c^2 * x2 = y0 + y1 * B` with `0 ≤ y0 < B`, `0 ≤ y1 ≤ c + 1`,
and `c * (c + 1) + 2 * c < B`, then `z = y0 + c * y1 < 2 * (B - c)` and
`(x0 + x1 * B + x2 * B^2) - z = (B - c) * (x1 + x2 * (B + c) + y1)`. -/
theorem three_limb_two_stage_bound
    (B c x0 x1 x2 y0 y1 : ℤ)
    (hc : 1 ≤ c)
    (hsplit : x0 + c * x1 + c ^ 2 * x2 = y0 + y1 * B)
    (hy0_nonneg : 0 ≤ y0) (hy0_lt : y0 < B)
    (hy1_nonneg : 0 ≤ y1) (hy1_le : y1 ≤ c + 1)
    (hsmall : c * (c + 1) + 2 * c < B) :
    let p : ℤ := B - c
    let z : ℤ := y0 + c * y1
    let r : ℤ := if z ≥ p then z - p else z
    (x0 + x1 * B + x2 * B ^ 2) - z = p * (x1 + x2 * (B + c) + y1) ∧
    (0 ≤ z ∧ z < 2 * p) ∧
    (0 ≤ r ∧ r < p) ∧
    (x0 + x1 * B + x2 * B ^ 2) ≡ r [ZMOD p] := by
  intro p z r
  have hz_eq : (x0 + x1 * B + x2 * B ^ 2) - z = p * (x1 + x2 * (B + c) + y1) := by
    dsimp only [p, z]
    linear_combination hsplit
  have hz_nonneg : 0 ≤ z := by
    dsimp only [z]
    nlinarith
  have hz_lt_2p : z < 2 * p := by
    dsimp only [p, z]
    nlinarith
  have hr_bounds : 0 ≤ r ∧ r < p := by
    by_cases hge : z ≥ p
    · simp only [r, hge, ↓reduceIte]
      constructor <;> linarith
    · simp only [r, hge, ↓reduceIte]
      constructor <;> linarith
  have hmod : (x0 + x1 * B + x2 * B ^ 2) ≡ r [ZMOD p] := by
    rw [Int.modEq_iff_dvd]
    by_cases hge : z ≥ p
    · simp only [r, hge, ↓reduceIte]
      refine ⟨-(x1 + x2 * (B + c) + y1 + 1), ?_⟩
      linarith [hz_eq]
    · simp only [r, hge, ↓reduceIte]
      refine ⟨-(x1 + x2 * (B + c) + y1), ?_⟩
      linarith [hz_eq]
  exact ⟨hz_eq, ⟨hz_nonneg, hz_lt_2p⟩, hr_bounds, hmod⟩

/-- Concrete parameter check for Curve25519 (`B = 2^255`, `c = 19`) and
secp256k1 (`B = 2^256`, `c = 2^32 + 977 = 4294968273`): both satisfy `1 ≤ c`,
`c^2 + 2 * c < B`, and `c * (c + 1) + 2 * c < B`. -/
theorem curve25519_secp256k1_fold_params :
    let pow128 : ℤ := 2 ^ 128
    let pow127 : ℤ := 2 ^ 127
    let B_25519 : ℤ := pow128 * pow127
    let c_25519 : ℤ := 19
    let B_secp : ℤ := pow128 * pow128
    let c_secp : ℤ := 4294968273
    (1 ≤ c_25519 ∧ c_25519 ^ 2 + 2 * c_25519 < B_25519 ∧
      c_25519 * (c_25519 + 1) + 2 * c_25519 < B_25519) ∧
    (1 ≤ c_secp ∧ c_secp ^ 2 + 2 * c_secp < B_secp ∧
      c_secp * (c_secp + 1) + 2 * c_secp < B_secp) := by
  decide

end ECDLP.R350
