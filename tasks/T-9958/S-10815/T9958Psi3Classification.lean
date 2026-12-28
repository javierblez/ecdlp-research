import Mathlib.Tactic

/-!
# T-9958 (Wave R993 Step 1 on `T-0104`): Exact `ψ₃(x) = 3x(x³ + 4b)` and Rational 3-Torsion Classification for `j = 0` Curves

Machine-checks over arbitrary fields `[Field K]` with `(2 : K) ≠ 0`, `(3 : K) ≠ 0`,
and primitive cube root of unity `β² + β + 1 = 0` (matching `p ≡ 1 (mod 3)`):

1. **Exact Symbolic Derivation of `ψ₃` (`dblX_eq_iff_psi3J0`, `psi3J0_eq_zero_iff`):**
   On `E_b : y² = x³ + b`, proves `x([2]P) = x ↔ ψ₃(b, x) = 0` where
   `ψ₃(b, x) = 3 * x * (x³ + 4b)`, and `ψ₃(b, x) = 0 ↔ x = 0 ∨ x³ = -4b`.
2. **Exact Square Coupling for `p ≡ 1 (mod 3)` (`neg_three_mul_isSquare_iff`):**
   From `β² + β + 1 = 0`, `(β - β²)² = -3`, hence `IsSquare (-3 * b) ↔ IsSquare b`.
   Thus at any root of `x³ = -4b`, `y² = x³ + b = -3b` is a square **iff** `b` is a square!
3. **Exact Distinctness of Cube Roots (`cube_roots_classification`):**
   When `x₀³ = -4b` (`b ≠ 0`), `{x₀, β*x₀, β²*x₀}` are 3 pairwise-distinct roots of `x³ = -4b`,
   and every root of `x³ = -4b` belongs to `{x₀, β*x₀, β²*x₀}`.
4. **Complete Rational 3-Torsion Size Classification (`card_affine_3torsion_classification`):**
   Over any finite field `[Field K] [Fintype K] [DecidableEq K]` with `(2 : K) ≠ 0`,
   `(3 : K) ≠ 0`, `β² + β + 1 = 0`, and `b ≠ 0`, the affine 3-torsion set
   `{(x, y) : K × K | y² = x³ + b ∧ ψ₃(b, x) = 0}` has exact cardinality:
   - `0` (total `|E_b[3](K)| = 1`) whenever `¬ IsSquare b` (both when `-4b` is a cube and when it is not!),
   - `2` (total `|E_b[3](K)| = 3`) whenever `IsSquare b` and `¬ ∃ x₀, x₀³ = -4b`,
   - `8` (total `|E_b[3](K)| = 9`) whenever `IsSquare b` and `∃ x₀, x₀³ = -4b`.
   In particular, `|E_b[3](K)| ∈ {1, 3, 9}` (correcting the prompt's `1/2/4/7` slip: by
   Lagrange's theorem on `ℤ/3 × ℤ/3` and `IsSquare(-3b) ↔ IsSquare b`, sizes `2, 4, 7`
   cannot occur).
-/

namespace ECDLP.R993.Psi3

/-- `j = 0` curve predicate `E_b : y² = x³ + b`. -/
def OnJ0 {R : Type*} [CommRing R] (b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- Affine tangent doubling `x`-coordinate on `E_b` (`a = 0`). -/
def dblX {K : Type*} [Field K] (x y : K) : K :=
  (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x

/-- 3-division polynomial for `a = 0`: `ψ₃(b, x) = 3 * x * (x³ + 4b)`. -/
def psi3J0 {R : Type*} [CommRing R] (b x : R) : R :=
  3 * x * (x ^ 3 + 4 * b)

-- ============================================================================
-- Section 1: Exact Derivation of ψ₃(b, x) = 3x(x³ + 4b) from x([2]P) = x
-- ============================================================================

/-- **Theorem 1a (3-Torsion Equivalence on `E_b`):**
For `(x, y)` on `E_b : y² = x³ + b` with `(2 : K) ≠ 0` and `y ≠ 0`,
`dblX x y = x ↔ psi3J0 b x = 0`. -/
theorem dblX_eq_iff_psi3J0 {K : Type*} [Field K] (b x y : K)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (hP : OnJ0 b x y) :
    dblX x y = x ↔ psi3J0 b x = 0 := by
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  have h4y2 : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 h2y
  unfold OnJ0 at hP
  have hrel : (dblX x y - x) * (2 * y) ^ 2 = -psi3J0 b x := by
    unfold dblX psi3J0
    have hmul : (3 * x ^ 2 / (2 * y)) ^ 2 * (2 * y) ^ 2 = (3 * x ^ 2) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ h4y2]
    linear_combination hmul - 12 * x * hP
  constructor
  · intro h
    have h0 : (dblX x y - x) * (2 * y) ^ 2 = 0 := by rw [sub_eq_zero.mpr h, zero_mul]
    linear_combination hrel - h0
  · intro hpsi
    have h0 : (dblX x y - x) * (2 * y) ^ 2 = 0 := by rw [hrel, hpsi, neg_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right h4y2)

/-- **Theorem 1b (Root Dichotomy of `ψ₃`):**
Over any `[Field K]` with `(3 : K) ≠ 0`, `psi3J0 b x = 0 ↔ x = 0 ∨ x³ = -4b`. -/
theorem psi3J0_eq_zero_iff {K : Type*} [Field K] (b x : K) (h3 : (3 : K) ≠ 0) :
    psi3J0 b x = 0 ↔ x = 0 ∨ x ^ 3 = -4 * b := by
  unfold psi3J0
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h3x | hx4b
    · exact Or.inl ((mul_eq_zero.mp h3x).resolve_left h3)
    · exact Or.inr (by linear_combination hx4b)
  · rintro (rfl | hx4b)
    · ring
    · rw [hx4b]; ring

/-- At the two branches of `ψ₃ = 0`, `y²` equals `b` (at `x = 0`) or `-3*b` (at `x³ = -4b`). -/
theorem y_sq_at_psi3_roots {R : Type*} [CommRing R] (b x y : R) (hP : OnJ0 b x y) :
    (x = 0 → y ^ 2 = b) ∧ (x ^ 3 = -4 * b → y ^ 2 = -3 * b) := by
  unfold OnJ0 at hP
  constructor
  · intro hx; rw [hx] at hP; linear_combination hP
  · intro hx; linear_combination hP + hx

-- ============================================================================
-- Section 2: Square Coupling IsSquare(-3*b) ↔ IsSquare b for p ≡ 1 (mod 3)
-- ============================================================================

/-- **Theorem 2 (Exact Square Coupling):**
When `β² + β + 1 = 0` and `(3 : K) ≠ 0`, `δ = β - β²` satisfies `δ² = -3` and `δ ≠ 0`,
so `-3 * b` is a square in `K` if and only if `b` is a square in `K`. -/
theorem neg_three_mul_isSquare_iff {K : Type*} [Field K] (b β : K)
    (h3 : (3 : K) ≠ 0) (hβ : β ^ 2 + β + 1 = 0) :
    IsSquare (-3 * b) ↔ IsSquare b := by
  have hd_sq : (β - β ^ 2) ^ 2 = -3 := by linear_combination (β ^ 2 - 3 * β + 3) * hβ
  have hneg3 : (-3 : K) ≠ 0 := neg_ne_zero.mpr h3
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u / (β - β ^ 2), ?_⟩
    have hmul : u / (β - β ^ 2) * (u / (β - β ^ 2)) = (u * u) / (β - β ^ 2) ^ 2 := by
      rw [div_mul_div_comm, ← sq (β - β ^ 2)]
    rw [hmul, hd_sq, ← hu, mul_div_cancel_left₀ b hneg3]
  · rintro ⟨v, hv⟩
    refine ⟨(β - β ^ 2) * v, ?_⟩
    linear_combination -3 * hv - v ^ 2 * hd_sq

/-- **Theorem 3 (No Affine 3-Torsion When `b` Is a Non-Square):**
When `(3 : K) ≠ 0`, `β² + β + 1 = 0`, and `¬ IsSquare b`,
NO point `(x, y)` on `E_b` satisfies `ψ₃(b, x) = 0` (regardless of whether `-4b` is a cube!). -/
theorem no_affine_3torsion_of_not_isSquare {K : Type*} [Field K] (b β x y : K)
    (h3 : (3 : K) ≠ 0) (hβ : β ^ 2 + β + 1 = 0) (hnsq : ¬ IsSquare b)
    (hP : OnJ0 b x y) (hpsi : psi3J0 b x = 0) : False := by
  have hbr := (psi3J0_eq_zero_iff b x h3).mp hpsi
  have hysq := y_sq_at_psi3_roots b x y hP
  rcases hbr with hx0 | hx4b
  · exact hnsq ⟨y, by linear_combination -(hysq.1 hx0)⟩
  · have h3sq : IsSquare (-3 * b) := ⟨y, by linear_combination -(hysq.2 hx4b)⟩
    exact hnsq ((neg_three_mul_isSquare_iff b β h3 hβ).mp h3sq)

-- ============================================================================
-- Section 3: Exact 3-Root Splitting of x³ = -4b When -4b Is a Cube
-- ============================================================================

/-- **Theorem 4 (Exact Three Distinct Roots of `x³ = -4b`):**
Under `(3 : K) ≠ 0`, `β² + β + 1 = 0`, `x₀ ≠ 0`, and `x₀³ = -4b`:
1. `x₀`, `β * x₀`, `β² * x₀` are pairwise distinct.
2. `x³ = -4b ↔ x = x₀ ∨ x = β * x₀ ∨ x = β² * x₀`. -/
theorem cube_roots_classification {K : Type*} [Field K] (b β x0 : K)
    (h3 : (3 : K) ≠ 0) (hβ : β ^ 2 + β + 1 = 0) (hx0 : x0 ≠ 0) (hcube : x0 ^ 3 = -4 * b) :
    (x0 ≠ β * x0 ∧ x0 ≠ β ^ 2 * x0 ∧ β * x0 ≠ β ^ 2 * x0) ∧
    (∀ x : K, x ^ 3 = -4 * b ↔ x = x0 ∨ x = β * x0 ∨ x = β ^ 2 * x0) := by
  have hβ3 : β ^ 3 = 1 := by linear_combination (β - 1) * hβ
  have hβ_ne1 : β ≠ 1 := by
    intro h1
    rw [h1] at hβ
    exact h3 (by linear_combination hβ)
  have hβ_ne0 : β ≠ 0 := by
    intro h0
    rw [h0] at hβ
    norm_num at hβ
  have hβ2_ne1 : β ^ 2 ≠ 1 := by
    intro h1
    have hdiff : (β - 1) * (β + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp hdiff with h | h
    · exact hβ_ne1 (sub_eq_zero.mp h)
    · have : β = -1 := by linear_combination h
      rw [this] at hβ
      norm_num at hβ
  have hβ_ne_β2 : β ≠ β ^ 2 := by
    intro h
    have : β * (1 - β) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h1
    · exact hβ_ne0 h0
    · exact hβ_ne1 (by linear_combination -h1)
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro h; exact hβ_ne1 (mul_right_cancel₀ hx0 (by linear_combination -h))
    · intro h; exact hβ2_ne1 (mul_right_cancel₀ hx0 (by linear_combination -h))
    · intro h; exact hβ_ne_β2 (mul_right_cancel₀ hx0 h)
  · intro x
    constructor
    · intro hx
      have hfac : (x - x0) * (x - β * x0) * (x - β ^ 2 * x0) = 0 := by
        linear_combination
          hx - hcube - x ^ 2 * x0 * hβ + x * x0 ^ 2 * hβ + x * x0 ^ 2 * hβ3 - x0 ^ 3 * hβ3
      rcases mul_eq_zero.mp hfac with h12 | h3'
      · rcases mul_eq_zero.mp h12 with h1' | h2'
        · exact Or.inl (sub_eq_zero.mp h1')
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h3'))
    · rintro (rfl | rfl | rfl)
      · exact hcube
      · linear_combination hcube + x0 ^ 3 * hβ3
      · linear_combination hcube + x0 ^ 3 * (β ^ 3 + 1) * hβ3

-- ============================================================================
-- Section 4: Complete Finite-Field Cardinality Theorem |E_b[3](K)| ∈ {1, 3, 9}
-- ============================================================================

/-- Helper: for nonzero `y₀` in a field with `(2 : K) ≠ 0`, `{y | y² = y₀²}` has card `2`. -/
private lemma card_sq_eq_two {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) {y0 : K} (hy0 : y0 ≠ 0) :
    (Finset.univ.filter (fun y : K => y ^ 2 = y0 ^ 2)).card = 2 := by
  have hset : Finset.univ.filter (fun y : K => y ^ 2 = y0 ^ 2) = ({y0, -y0} : Finset K) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      have hfac : (y - y0) * (y + y0) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2'
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (by linear_combination h2')
    · rintro (rfl | rfl) <;> ring
  rw [hset, Finset.card_pair]
  intro hneg
  have : 2 * y0 = 0 := by linear_combination hneg
  exact (mul_ne_zero h2 hy0) this

/-- **Theorem 5 (Exact Rational 3-Torsion Cardinality Classification `|E_b[3](K)| ∈ {1, 3, 9}`):**
Over any finite field `K` with `(2 : K) ≠ 0`, `(3 : K) ≠ 0`, `β² + β + 1 = 0`, and `b ≠ 0`,
let `aff3 := {(x, y) : K × K | y² = x³ + b ∧ psi3J0 b x = 0}`. Then:
1. If `¬ IsSquare b`, then `aff3.card = 0` (`|E_b[3](K)| = 1`).
2. If `IsSquare b` and `¬ ∃ x₀, x₀³ = -4b`, then `aff3.card = 2` (`|E_b[3](K)| = 3`).
3. If `IsSquare b` and `∃ x₀, x₀³ = -4b`, then `aff3.card = 8` (`|E_b[3](K)| = 9`). -/
theorem card_affine_3torsion_classification {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (b β : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hβ : β ^ 2 + β + 1 = 0) (hb : b ≠ 0) :
    let aff3 := Finset.univ.filter (fun p : K × K => p.2 ^ 2 = p.1 ^ 3 + b ∧ psi3J0 b p.1 = 0)
    (¬ IsSquare b → aff3.card = 0) ∧
    (IsSquare b → (¬ ∃ x0 : K, x0 ^ 3 = -4 * b) → aff3.card = 2) ∧
    (IsSquare b → (∃ x0 : K, x0 ^ 3 = -4 * b) → aff3.card = 8) := by
  intro aff3
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: b non-square => 0 affine 3-torsion points (total 1)
    intro hnsq
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    exact no_affine_3torsion_of_not_isSquare b β p.1 p.2 h3 hβ hnsq hp.1 hp.2
  · -- Case 2: b square, -4b non-cube => 2 affine 3-torsion points (total 3)
    rintro ⟨y0, hy0_sq⟩ hncube
    have hy0_eq : y0 ^ 2 = b := by rw [sq]; exact hy0_sq.symm
    have hy0_ne : y0 ≠ 0 := by
      intro h0; rw [h0] at hy0_eq; exact hb (by linear_combination -hy0_eq)
    have hset : aff3 = ({(0, y0), (0, -y0)} : Finset (K × K)) := by
      ext ⟨x, y⟩
      simp only [aff3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hP, hpsi⟩
        rcases (psi3J0_eq_zero_iff b x h3).mp hpsi with rfl | hcube
        · have hy2 : y ^ 2 = y0 ^ 2 := by linear_combination hP - hy0_eq
          have hfac : (y - y0) * (y + y0) = 0 := by linear_combination hy2
          rcases mul_eq_zero.mp hfac with h1 | h2'
          · exact Or.inl ⟨rfl, sub_eq_zero.mp h1⟩
          · exact Or.inr ⟨rfl, by linear_combination h2'⟩
        · exact absurd ⟨x, hcube⟩ hncube
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨by linear_combination hy0_eq, by unfold psi3J0; ring⟩
        · exact ⟨by linear_combination hy0_eq, by unfold psi3J0; ring⟩
    rw [hset, Finset.card_pair]
    intro h
    have hy_eq : y0 = -y0 := (Prod.mk.inj h).2
    exact mul_ne_zero h2 hy0_ne (by linear_combination hy_eq)
  · -- Case 3: b square, -4b cube => 8 affine 3-torsion points (total 9)
    rintro ⟨y0, hy0_sq⟩ ⟨x0, hcube⟩
    have hy0_eq : y0 ^ 2 = b := by rw [sq]; exact hy0_sq.symm
    have hy0_ne : y0 ≠ 0 := by
      intro h0; rw [h0] at hy0_eq; exact hb (by linear_combination -hy0_eq)
    have h4ne : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    have hx0_ne : x0 ≠ 0 := by
      intro h0; rw [h0] at hcube
      exact mul_ne_zero h4ne hb (by linear_combination hcube)
    have hcr := cube_roots_classification b β x0 h3 hβ hx0_ne hcube
    have hd_sq : (β - β ^ 2) ^ 2 = -3 := by linear_combination (β ^ 2 - 3 * β + 3) * hβ
    have hd_ne : β - β ^ 2 ≠ 0 := by
      intro h0; rw [h0] at hd_sq; exact h3 (by linear_combination hd_sq)
    let y1 : K := (β - β ^ 2) * y0
    have hy1_eq : y1 ^ 2 = -3 * b := by
      dsimp only [y1]; linear_combination y0 ^ 2 * hd_sq - 3 * hy0_eq
    have hy1_ne : y1 ≠ 0 := mul_ne_zero hd_ne hy0_ne
    let X4 : Finset K := {0, x0, β * x0, β ^ 2 * x0}
    have hβ0 : β ≠ 0 := by intro h0; rw [h0] at hβ; norm_num at hβ
    have h0_ne1 : (0 : K) ≠ x0 := hx0_ne.symm
    have h0_ne2 : (0 : K) ≠ β * x0 := (mul_ne_zero hβ0 hx0_ne).symm
    have h0_ne3 : (0 : K) ≠ β ^ 2 * x0 := (mul_ne_zero (pow_ne_zero 2 hβ0) hx0_ne).symm
    have hX4_card : X4.card = 4 := by
      dsimp only [X4]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcr.1.2.2]
      · simp [hcr.1.1, hcr.1.2.1]
      · simp [h0_ne1, h0_ne2, h0_ne3]
    have hfib : aff3.card = ∑ x ∈ X4, (Finset.univ.filter (fun y : K => y ^ 2 = x ^ 3 + b)).card := by
      have hbi : aff3.card =
          (X4.sigma (fun x => Finset.univ.filter (fun y : K => y ^ 2 = x ^ 3 + b))).card := by
        refine Finset.card_bij (fun (p : K × K) _ => (⟨p.1, p.2⟩ : Σ _ : K, K)) ?_ ?_ ?_
        · intro p hp
          simp only [aff3, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, hp.1⟩
          rcases (psi3J0_eq_zero_iff b p.1 h3).mp hp.2 with h0 | hc
          · simp [X4, h0]
          · rcases (hcr.2 p.1).mp hc with h1 | h2' | h3'
            · simp [X4, h1]
            · simp [X4, h2']
            · simp [X4, h3']
        · intro p1 _ p2 _ heq
          cases p1; cases p2
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          exact Prod.ext heq.1 heq.2
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(q.1, q.2), ?_, rfl⟩
          simp only [aff3, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hq.2, ?_⟩
          rw [psi3J0_eq_zero_iff b q.1 h3]
          simp only [X4, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq.1 with h0 | h1 | h2' | h3'
          · exact Or.inl h0
          · exact Or.inr ((hcr.2 q.1).mpr (Or.inl h1))
          · exact Or.inr ((hcr.2 q.1).mpr (Or.inr (Or.inl h2')))
          · exact Or.inr ((hcr.2 q.1).mpr (Or.inr (Or.inr h3')))
      rw [hbi, Finset.card_sigma]
    rw [hfib]
    have hconst : ∀ x ∈ X4, (Finset.univ.filter (fun y : K => y ^ 2 = x ^ 3 + b)).card = 2 := by
      intro x hx
      simp only [X4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | h1 | h2' | h3'
      · have hfilt : Finset.univ.filter (fun y : K => y ^ 2 = (0 : K) ^ 3 + b) =
            Finset.univ.filter (fun y : K => y ^ 2 = y0 ^ 2) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro h
          · linear_combination h - hy0_eq
          · linear_combination h + hy0_eq
        rw [hfilt]
        exact card_sq_eq_two h2 hy0_ne
      · have hxc : x ^ 3 = -4 * b := (hcr.2 x).mpr (Or.inl h1)
        have hfilt : Finset.univ.filter (fun y : K => y ^ 2 = x ^ 3 + b) =
            Finset.univ.filter (fun y : K => y ^ 2 = y1 ^ 2) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro h
          · linear_combination h + hxc - hy1_eq
          · linear_combination h - hxc + hy1_eq
        rw [hfilt]
        exact card_sq_eq_two h2 hy1_ne
      · have hxc : x ^ 3 = -4 * b := (hcr.2 x).mpr (Or.inr (Or.inl h2'))
        have hfilt : Finset.univ.filter (fun y : K => y ^ 2 = x ^ 3 + b) =
            Finset.univ.filter (fun y : K => y ^ 2 = y1 ^ 2) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro h
          · linear_combination h + hxc - hy1_eq
          · linear_combination h - hxc + hy1_eq
        rw [hfilt]
        exact card_sq_eq_two h2 hy1_ne
      · have hxc : x ^ 3 = -4 * b := (hcr.2 x).mpr (Or.inr (Or.inr h3'))
        have hfilt : Finset.univ.filter (fun y : K => y ^ 2 = x ^ 3 + b) =
            Finset.univ.filter (fun y : K => y ^ 2 = y1 ^ 2) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro h
          · linear_combination h + hxc - hy1_eq
          · linear_combination h - hxc + hy1_eq
        rw [hfilt]
        exact card_sq_eq_two h2 hy1_ne
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hX4_card]
    norm_num

end ECDLP.R993.Psi3
