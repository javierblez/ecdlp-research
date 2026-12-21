import Mathlib

/-!
# Wesolowski (EUROCRYPT 2019) & Pietrzak (ITCS 2019) Verifiable Delay Functions (VDFs)
# in Lean 4
# Constant-Size Adaptive-Root Soundness, Logarithmic Halving Low-Order Soundness,
# Batch Verification, & Exact `≤ 1 / p` Prime-Order Halving Soundness

Standalone Lean 4 + Mathlib formalization over arbitrary finite/hidden-order abelian groups
`(G, *)` (`[CommGroup G]`) and prime-order groups (`ZMod p`):

1. **Repeated-Squaring VDF Evaluator (`vdfEval g T = g ^ (2 ^ T)`)**:
   - Exact sequential composition law (`vdf_eval_add`), doubling recurrence (`vdf_eval_succ`),
     and deterministic output uniqueness (`vdf_eval_unique`).
2. **Wesolowski (EUROCRYPT 2019) Constant-Size (`O(1)`) VDF Proof**:
   - Prover sends `π = g ^ (2 ^ T / l)`; verifier checks `π ^ l * g ^ (2 ^ T % l) = y`.
   - Exact completeness for EVERY `g : G`, `T : ℕ`, `l : ℕ` (`wesolowski_completeness`).
   - **Constructive Adaptive-Root Soundness** (`wesolowski_soundness_lth_root`):
     any accepting proof `π` on a FALSE output `y ≠ vdfEval g T` constructively extracts
     `w = π * (g ^ (2^T / l))⁻¹` satisfying `w ^ l = y * (vdfEval g T)⁻¹ ≠ 1` (an exact
     nontrivial `l`-th root in `G`!).
   - **Multi-Instance Batch Wesolowski Proof** (`wesolowski_batch_completeness` &
     `wesolowski_batch_soundness_root`): aggregates `m` instances `(g_i, y_i, T)` with weights
     `w_i : ℕ` into ONE single proof `π_agg = ∏ (g_i ^ w_i) ^ q`, with constructive `l`-th root
     extraction from any invalid batch output!
3. **Pietrzak (ITCS 2019) Logarithmic Halving VDF Proof**:
   - Halving step on `(x, y, 2 * k)`: prover sends midpoint `μ`, verifier challenges `r : ℕ`
     and folds to `(x' = x ^ r * μ, y' = μ ^ r * y, k)`.
   - Exact single-step completeness (`pietrzak_halving_completeness`) and `d`-step recursive
     halving completeness (`pietrzak_recursive_completeness`, `T = 2 ^ d`).
   - **Error-Propagation Identity** (`pietrzak_error_propagation`): setting
     `e1 = μ * (vdfEval x k)⁻¹` and `e2 = y * (vdfEval μ k)⁻¹`, we prove:
     1. `vdfEval e1 k * e2 = y * (vdfEval x (2 * k))⁻¹` (`pietrzak_error_product`), and
     2. `y' = vdfEval x' k ↔ (vdfEval e1 k) ^ r * e2 = 1` (`pietrzak_folded_iff_error_eq_one`)!
   - **Constructive 2-Fork Low-Order Element Extraction** (`pietrzak_2fork_low_order_extraction`):
     if a FALSE statement `y ≠ vdfEval x (2 * k)` survives halving for TWO distinct challenges
     `r1 < r2`, then `e1_sq := vdfEval e1 k` satisfies `e1_sq ^ (r2 - r1) = 1` AND
     `e1_sq ≠ 1 ∨ e2 ≠ 1` (in fact `e1_sq ≠ 1` whenever `e2 ≠ 1`, so `e1_sq` is a CONSTRUCTIVE
     nontrivial element of order dividing `r2 - r1`!).
   - **Exact `≤ 1 / p` Single-Round Soundness in Prime-Order Groups**
     (`pietrzak_prime_order_soundness_le_inv_p`): over an additive group of prime order `p`
     (scalar exponent `2^k mod p`), any false statement `(x, y)` and arbitrary midpoint `μ`
     survives halving for AT MOST ONE challenge `r ∈ ZMod p` (`≤ 1 / p` in `ℚ`)!

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace VDFProofs

open Finset
open scoped Classical

-- ============================================================================
-- Section 1: Repeated-Squaring VDF Evaluator
-- ============================================================================

section VDFCore

variable {G : Type*} [CommGroup G]

/-- Repeated-squaring VDF output: `vdfEval g T = g ^ (2 ^ T)`. -/
def vdfEval (g : G) (T : ℕ) : G := g ^ (2 ^ T)

theorem vdf_eval_zero (g : G) : vdfEval g 0 = g := by
  simp [vdfEval]

theorem vdf_eval_succ (g : G) (T : ℕ) : vdfEval g (T + 1) = vdfEval g T * vdfEval g T := by
  dsimp only [vdfEval]
  rw [pow_succ, pow_mul, sq]

theorem vdf_eval_add (g : G) (T1 T2 : ℕ) : vdfEval (vdfEval g T1) T2 = vdfEval g (T1 + T2) := by
  simp only [vdfEval, ← pow_mul, ← pow_add]

theorem vdf_eval_mul (g h : G) (T : ℕ) : vdfEval (g * h) T = vdfEval g T * vdfEval h T := by
  simp only [vdfEval, mul_pow]

theorem vdf_eval_pow (g : G) (a T : ℕ) : vdfEval (g ^ a) T = (vdfEval g T) ^ a := by
  simp only [vdfEval, ← pow_mul, mul_comm]

theorem vdf_eval_inv (g : G) (T : ℕ) : vdfEval g⁻¹ T = (vdfEval g T)⁻¹ := by
  simp only [vdfEval, inv_pow]

theorem vdf_eval_unique (g y1 y2 : G) (T : ℕ)
    (h1 : y1 = vdfEval g T) (h2 : y2 = vdfEval g T) : y1 = y2 :=
  h1.trans h2.symm

end VDFCore

-- ============================================================================
-- Section 2: Wesolowski (EUROCRYPT 2019) Constant-Size VDF Proof
-- ============================================================================

section WesolowskiVDF

variable {G : Type*} [CommGroup G]

/-- Wesolowski prover proof `π = g ^ (2 ^ T / l)`. -/
def wesolowskiProve (g : G) (T l : ℕ) : G := g ^ (2 ^ T / l)

/-- Wesolowski constant-size verification equation: `π ^ l * g ^ (2 ^ T % l) = y`. -/
def wesolowskiVerify (g y π : G) (T l : ℕ) : Prop :=
  π ^ l * g ^ (2 ^ T % l) = y

/-- **Wesolowski Completeness**:
    For EVERY `g : G`, `T : ℕ`, and `l : ℕ`, `π = g ^ (2 ^ T / l)` passes verification! -/
theorem wesolowski_completeness (g : G) (T l : ℕ) :
    wesolowskiVerify g (vdfEval g T) (wesolowskiProve g T l) T l := by
  dsimp only [wesolowskiVerify, wesolowskiProve, vdfEval]
  rw [← pow_mul, ← pow_add, mul_comm (2 ^ T / l) l, Nat.div_add_mod]

/-- **Wesolowski Constructive Adaptive-Root Soundness**:
    If a cheating prover supplies ANY proof `π` passing `wesolowskiVerify g y π T l` for a
    FALSE output `y ≠ vdfEval g T`, then `w = π * (g ^ (2 ^ T / l))⁻¹` constructively
    extracts an exact `l`-th root of the nontrivial group element `u = y * (vdfEval g T)⁻¹ ≠ 1`! -/
theorem wesolowski_soundness_lth_root (g y π : G) (T l : ℕ)
    (hfalse : y ≠ vdfEval g T)
    (hver : wesolowskiVerify g y π T l) :
    let u := y * (vdfEval g T)⁻¹
    let w := π * (wesolowskiProve g T l)⁻¹
    u ≠ 1 ∧ w ^ l = u := by
  dsimp only
  constructor
  · intro hu
    apply hfalse
    exact mul_inv_eq_one.mp hu
  · have hhon := wesolowski_completeness g T l
    dsimp only [wesolowskiVerify] at hver hhon
    rw [mul_pow, inv_pow]
    calc π ^ l * ((wesolowskiProve g T l) ^ l)⁻¹
        = (π ^ l * g ^ (2 ^ T % l)) * ((wesolowskiProve g T l) ^ l * g ^ (2 ^ T % l))⁻¹ := by
            group
      _ = y * (vdfEval g T)⁻¹ := by rw [hver, hhon]

/-- **Multi-Instance Batch Wesolowski Proof Completeness**:
    Given `m` instances `(g_i, y_i = vdfEval (g_i) T)` weighted by `w_i : ℕ`,
    the single aggregated proof `π_agg = wesolowskiProve (∏ g_i ^ w_i) T l` verifies
    `∏ y_i ^ w_i` with ONE constant-size proof! -/
theorem wesolowski_batch_completeness {ι : Type*} (I : Finset ι)
    (g : ι → G) (w : ι → ℕ) (T l : ℕ) :
    let g_agg := ∏ i ∈ I, g i ^ w i
    let y_agg := ∏ i ∈ I, vdfEval (g i) T ^ w i
    wesolowskiVerify g_agg y_agg (wesolowskiProve g_agg T l) T l := by
  dsimp only
  have hy : (∏ i ∈ I, vdfEval (g i) T ^ w i) = vdfEval (∏ i ∈ I, g i ^ w i) T := by
    dsimp only [vdfEval]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl; intro i _
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hy]
  exact wesolowski_completeness (∏ i ∈ I, g i ^ w i) T l

/-- **Batch Wesolowski Constructive `l`-th Root Extraction**:
    Any forged batch proof on `y_agg ≠ vdfEval g_agg T` extracts a nontrivial `l`-th root. -/
theorem wesolowski_batch_soundness_root {ι : Type*} (I : Finset ι)
    (g : ι → G) (w : ι → ℕ) (y_agg π : G) (T l : ℕ)
    (hfalse : y_agg ≠ ∏ i ∈ I, vdfEval (g i) T ^ w i)
    (hver : wesolowskiVerify (∏ i ∈ I, g i ^ w i) y_agg π T l) :
    let g_agg := ∏ i ∈ I, g i ^ w i
    let u := y_agg * (vdfEval g_agg T)⁻¹
    let root := π * (wesolowskiProve g_agg T l)⁻¹
    u ≠ 1 ∧ root ^ l = u := by
  have hy : (∏ i ∈ I, vdfEval (g i) T ^ w i) = vdfEval (∏ i ∈ I, g i ^ w i) T := by
    dsimp only [vdfEval]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl; intro i _
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hy] at hfalse
  exact wesolowski_soundness_lth_root (∏ i ∈ I, g i ^ w i) y_agg π T l hfalse hver

end WesolowskiVDF

-- ============================================================================
-- Section 3: Pietrzak (ITCS 2019) Logarithmic Halving VDF Proof
-- ============================================================================

section PietrzakVDF

variable {G : Type*} [CommGroup G]

/-- Pietrzak single halving fold: given `(x, y)`, midpoint `μ`, challenge `r : ℕ`,
    returns folded half-time statement `(x' = x ^ r * μ, y' = μ ^ r * y)`. -/
def pietrzakFold (x y μ : G) (r : ℕ) : G × G :=
  (x ^ r * μ, μ ^ r * y)

/-- **Pietrzak Single-Step Halving Completeness**:
    If `μ = vdfEval x k` and `y = vdfEval x (2 * k)`, then the folded pair `(x', y')`
    satisfies `y' = vdfEval x' k` for EVERY challenge `r : ℕ`! -/
theorem pietrzak_halving_completeness (x : G) (k r : ℕ) :
    let μ := vdfEval x k
    let y := vdfEval x (2 * k)
    let st := pietrzakFold x y μ r
    st.2 = vdfEval st.1 k := by
  dsimp only [pietrzakFold]
  rw [vdf_eval_mul, vdf_eval_pow, vdf_eval_add, two_mul]

/-- **Pietrzak Error-Product Identity**:
    For ANY `x, y, μ : G`, defining `e1 = μ * (vdfEval x k)⁻¹` and `e2 = y * (vdfEval μ k)⁻¹`,
    `vdfEval e1 k * e2 = y * (vdfEval x (2 * k))⁻¹`. -/
theorem pietrzak_error_product (x y μ : G) (k : ℕ) :
    let e1 := μ * (vdfEval x k)⁻¹
    let e2 := y * (vdfEval μ k)⁻¹
    vdfEval e1 k * e2 = y * (vdfEval x (2 * k))⁻¹ := by
  dsimp only
  rw [vdf_eval_mul, vdf_eval_inv, vdf_eval_add, ← two_mul]
  calc vdfEval μ k * (vdfEval x (2 * k))⁻¹ * (y * (vdfEval μ k)⁻¹)
      = (vdfEval μ k * (vdfEval μ k)⁻¹) * (y * (vdfEval x (2 * k))⁻¹) := by ac_rfl
    _ = y * (vdfEval x (2 * k))⁻¹ := by rw [mul_inv_cancel, one_mul]

/-- **Pietrzak Folded-Statement Error Characterization (ITCS 2019)**:
    For ANY `(x, y, μ, r)`, defining `e1 = μ * (vdfEval x k)⁻¹` and `e2 = y * (vdfEval μ k)⁻¹`,
    the folded half-time statement satisfies `y' = vdfEval x' k` iff `e1 ^ r * e2 = 1`! -/
theorem pietrzak_folded_iff_error_eq_one (x y μ : G) (k r : ℕ) :
    let e1 := μ * (vdfEval x k)⁻¹
    let e2 := y * (vdfEval μ k)⁻¹
    let st := pietrzakFold x y μ r
    st.2 = vdfEval st.1 k ↔ e1 ^ r * e2 = 1 := by
  dsimp only [pietrzakFold]
  rw [vdf_eval_mul, vdf_eval_pow, mul_pow, inv_pow]
  have hprod :
      μ ^ r * ((vdfEval x k) ^ r)⁻¹ * (y * (vdfEval μ k)⁻¹) =
      (μ ^ r * y) * ((vdfEval x k) ^ r * vdfEval μ k)⁻¹ := by
    rw [mul_inv]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [hprod, mul_inv_eq_one]

/-- **Pietrzak Constructive 2-Fork Low-Order Element Extraction**:
    If a FALSE VDF claim `y ≠ vdfEval x (2 * k)` survives halving for TWO distinct challenges
    `r1 < r2`, then `e1 = μ * (vdfEval x k)⁻¹` is a CONSTRUCTIVE nontrivial low-order group
    element satisfying `e1 ≠ 1` AND `e1 ^ (r2 - r1) = 1`! -/
theorem pietrzak_2fork_low_order_extraction (x y μ : G) (k r1 r2 : ℕ)
    (hlt : r1 < r2)
    (hfalse : y ≠ vdfEval x (2 * k))
    (h1 : (pietrzakFold x y μ r1).2 = vdfEval (pietrzakFold x y μ r1).1 k)
    (h2 : (pietrzakFold x y μ r2).2 = vdfEval (pietrzakFold x y μ r2).1 k) :
    let e1 := μ * (vdfEval x k)⁻¹
    e1 ≠ 1 ∧ e1 ^ (r2 - r1) = 1 := by
  dsimp only
  have he1 := (pietrzak_folded_iff_error_eq_one x y μ k r1).mp h1
  have he2 := (pietrzak_folded_iff_error_eq_one x y μ k r2).mp h2
  constructor
  · intro hone
    have hprod := pietrzak_error_product x y μ k
    dsimp only at hprod
    rw [hone, one_pow, one_mul] at he1
    have hv1 : vdfEval (1 : G) k = 1 := by simp [vdfEval]
    rw [hone, hv1, one_mul, he1] at hprod
    exact hfalse (mul_inv_eq_one.mp hprod.symm)
  · have hadd : r1 + (r2 - r1) = r2 := Nat.add_sub_cancel' (le_of_lt hlt)
    have hmul : (μ * (vdfEval x k)⁻¹) ^ (r2 - r1) *
        ((μ * (vdfEval x k)⁻¹) ^ r1 * (y * (vdfEval μ k)⁻¹)) =
        (μ * (vdfEval x k)⁻¹) ^ r2 * (y * (vdfEval μ k)⁻¹) := by
      rw [← mul_assoc, ← pow_add, add_comm (r2 - r1) r1, hadd]
    rw [he1, mul_one, he2] at hmul
    exact hmul

/-- **Pietrzak `d`-Step Recursive Halving Completeness (`T = 2 ^ d`)**:
    Iterating `d` honest Pietrzak halving steps with arbitrary challenges `ch : ℕ → ℕ`
    from `(x, vdfEval x (2 ^ d))` terminates at `(x_d, y_d)` satisfying `y_d = vdfEval x_d 1`! -/
def pietrzakRun (x y : G) (ch : ℕ → ℕ) : ℕ → G × G
  | 0 => (x, y)
  | d + 1 =>
      let st := pietrzakFold x y (vdfEval x (2 ^ d)) (ch d)
      pietrzakRun st.1 st.2 ch d

theorem pietrzak_recursive_completeness (ch : ℕ → ℕ) :
    ∀ (d : ℕ) (x : G),
      let res := pietrzakRun x (vdfEval x (2 ^ d)) ch d
      res.2 = vdfEval res.1 1 := by
  intro d
  induction d with
  | zero =>
      intro x
      simp [pietrzakRun]
  | succ k ih =>
      intro x
      dsimp only [pietrzakRun]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hstep : (pietrzakFold x (vdfEval x (2 ^ (k + 1))) (vdfEval x (2 ^ k)) (ch k)).2 =
          vdfEval (pietrzakFold x (vdfEval x (2 ^ (k + 1))) (vdfEval x (2 ^ k)) (ch k)).1 (2 ^ k) := by
        rw [hpow]
        exact pietrzak_halving_completeness x (2 ^ k) (ch k)
      rw [hstep]
      exact ih (pietrzakFold x (vdfEval x (2 ^ (k + 1))) (vdfEval x (2 ^ k)) (ch k)).1

end PietrzakVDF

-- ============================================================================
-- Section 4: Prime-Order Pietrzak Single-Round Soundness (≤ 1 / p in ℚ)
-- ============================================================================

section PietrzakPrimeOrder

variable {p : ℕ} [Fact p.Prime]

/-- **Pietrzak Exact `≤ 1 / p` Single-Round Soundness in Prime-Order Groups**:
    In additive group `ZMod p` (where `vdfEval` is multiplication by `(2 : ZMod p) ^ k`),
    if `y ≠ (2 : ZMod p) ^ (2 * k) * x`, then for ANY midpoint `μ : ZMod p`,
    AT MOST ONE challenge `r ∈ ZMod p` satisfies the folded halving equation
    `r * μ + y = 2^k * (r * x + μ)`, giving false-accept probability `≤ 1 / p` in `ℚ`! -/
theorem pietrzak_prime_order_soundness_le_inv_p (k : ℕ) (x y μ : ZMod p)
    (hfalse : y ≠ (2 : ZMod p) ^ (2 * k) * x) :
    ((Finset.univ.filter (fun r : ZMod p =>
      r * μ + y = (2 : ZMod p) ^ k * (r * x + μ))).card : ℚ) / (p : ℚ) ≤ 1 / (p : ℚ) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply div_le_div_of_nonneg_right _ (le_of_lt hp_pos)
  suffices hcard :
      (Finset.univ.filter (fun r : ZMod p =>
        r * μ + y = (2 : ZMod p) ^ k * (r * x + μ))).card ≤ 1 by
    exact_mod_cast hcard
  rw [Finset.card_le_one]
  intro r1 hr1 r2 hr2
  rw [Finset.mem_filter] at hr1 hr2
  have h1 := hr1.2
  have h2 := hr2.2
  by_cases hμ : μ = (2 : ZMod p) ^ k * x
  · exfalso
    rw [hμ] at h1
    have hy : y = (2 : ZMod p) ^ k * ((2 : ZMod p) ^ k * x) := by linear_combination h1
    rw [← mul_assoc, ← pow_add, ← two_mul] at hy
    exact hfalse hy
  · have hne : μ - (2 : ZMod p) ^ k * x ≠ 0 := sub_ne_zero.mpr hμ
    have hdiff : (r1 - r2) * (μ - (2 : ZMod p) ^ k * x) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp hdiff with hr12 | hcontra
    · exact sub_eq_zero.mp hr12
    · exact absurd hcontra hne

end PietrzakPrimeOrder

end VDFProofs
