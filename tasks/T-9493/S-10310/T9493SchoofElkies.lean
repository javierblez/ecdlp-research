import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# T-9493: Algebraic Foundations of the Schoof–Elkies–Atkin (SEA) Point-Counting Algorithm

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.SchoofElkies`
(zero `sorry`, zero warnings, standard axioms only):
1. **Discriminant & Elkies/Atkin splitting**: over any `[Field F]` with `(2 : F) ≠ 0` (and
   explicitly over `ZMod ℓ` for any odd prime `ℓ`), `lam^2 - t*lam + p = 0 ↔ (2*lam - t)^2 = t^2 - 4*p`,
   characterizing Elkies primes (square discriminant, root existence) vs. Atkin primes (non-square
   discriminant, zero roots in `F_ℓ`).
2. **Elkies `1`-dimensional kernel trace recovery**: for `p ≠ 0` (in `F` or `ZMod ℓ` with `¬ (ℓ ∣ p)`),
   any Frobenius eigenvalue `lam` satisfies `lam ≠ 0`, `t = lam + p * lam⁻¹`, and the complementary
   eigenvalue `μ = p * lam⁻¹` satisfies `μ^2 - t*μ + p = 0`, `lam + μ = t`, `lam * μ = p`,
   Vieta factorization, and trace-recovery symmetry `μ + p * μ⁻¹ = lam + p * lam⁻¹`.
3. **Exact `(ℓ + 1)`-fold degree reduction**: for every odd `ℓ : ℕ`,
   `(ℓ^2 - 1) / 2 = (ℓ + 1) * ((ℓ - 1) / 2)` and `((ℓ - 1) / 2) ∣ ((ℓ^2 - 1) / 2)`.
4. **Hasse-bound CRT uniqueness**: both linear (`|t₁|, |t₂| ≤ B`, `2*B < M`, `M ∣ (t₁ - t₂) → t₁ = t₂`)
   and square-root-free integer Hasse-bound (`t₁^2 ≤ 4*p`, `t₂^2 ≤ 4*p`, `16*p < M^2`) forms, plus
   exact group-order uniqueness `#E(F_p) = p + 1 - t`.
-/

namespace ECDLP.SchoofElkies

/-! ## Section 1: Discriminant Equivalence and Elkies / Atkin Splitting -/

/-- Over any `[Field F]` with `(2 : F) ≠ 0`, the Frobenius characteristic equation
`lam^2 - t*lam + p = 0` is equivalent to `(2*lam - t)^2 = t^2 - 4*p`. -/
theorem char_poly_iff_disc_sq {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (t p lam : F) :
    lam ^ 2 - t * lam + p = 0 ↔ (2 * lam - t) ^ 2 = t ^ 2 - 4 * p := by
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  constructor
  · intro h
    linear_combination 4 * h
  · intro h
    have h4mul : 4 * (lam ^ 2 - t * lam + p) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h4mul).resolve_left h4

/-- Elkies splitting criterion over any `[Field F]` with `(2 : F) ≠ 0`:
`X^2 - t*X + p` has a root in `F` if and only if `t^2 - 4*p` is a square in `F`. -/
theorem elkies_splitting_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (t p : F) :
    (∃ lam : F, lam ^ 2 - t * lam + p = 0) ↔ ∃ s : F, s ^ 2 = t ^ 2 - 4 * p := by
  constructor
  · rintro ⟨lam, hlam⟩
    exact ⟨2 * lam - t, (char_poly_iff_disc_sq h2 t p lam).mp hlam⟩
  · rintro ⟨s, hs⟩
    refine ⟨(t + s) / 2, (char_poly_iff_disc_sq h2 t p ((t + s) / 2)).mpr ?_⟩
    have hsub : 2 * ((t + s) / 2) - t = s := by
      field_simp [h2]
      ring
    rw [hsub]
    exact hs

/-- Atkin non-splitting obstruction: if `t^2 - 4*p` is not a square in `F` (`2 ≠ 0`),
then `X^2 - t*X + p` has zero roots in `F`. -/
theorem atkin_no_roots {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {t p : F}
    (hnsq : ¬ ∃ s : F, s ^ 2 = t ^ 2 - 4 * p) :
    ∀ lam : F, lam ^ 2 - t * lam + p ≠ 0 := by
  intro lam hlam
  exact hnsq ((elkies_splitting_iff h2 t p).mp ⟨lam, hlam⟩)

/-- For every odd prime `ℓ`, `(2 : ZMod ℓ) ≠ 0`. -/
theorem zmod_odd_prime_two_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    (2 : ZMod ℓ) ≠ 0 := by
  intro h0
  have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
  have hle : ℓ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  exact hℓ2 (le_antisymm hle hge)

/-- Elkies splitting criterion instantiated over `ZMod ℓ` for any odd prime `ℓ`. -/
theorem elkies_splitting_zmod {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (t p : ZMod ℓ) :
    (∃ lam : ZMod ℓ, lam ^ 2 - t * lam + p = 0) ↔ ∃ s : ZMod ℓ, s ^ 2 = t ^ 2 - 4 * p :=
  elkies_splitting_iff (zmod_odd_prime_two_ne_zero hℓ2) t p

/-- Atkin non-splitting obstruction instantiated over `ZMod ℓ` for any odd prime `ℓ`. -/
theorem atkin_no_roots_zmod {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {t p : ZMod ℓ}
    (hnsq : ¬ ∃ s : ZMod ℓ, s ^ 2 = t ^ 2 - 4 * p) :
    ∀ lam : ZMod ℓ, lam ^ 2 - t * lam + p ≠ 0 :=
  atkin_no_roots (zmod_odd_prime_two_ne_zero hℓ2) hnsq

/-! ## Section 2: Elkies 1D-Kernel Eigenvalue Trace Recovery -/

/-- Any Frobenius eigenvalue `lam` over a `[Field F]` with `p ≠ 0` is necessarily nonzero. -/
theorem elkies_eigenvalue_ne_zero {F : Type*} [Field F] {t p lam : F}
    (hp : p ≠ 0) (hlam : lam ^ 2 - t * lam + p = 0) : lam ≠ 0 := by
  intro h0
  rw [h0] at hlam
  have : p = 0 := by simpa using hlam
  exact hp this

/-- Elkies trace recovery over any `[Field F]`: if `p ≠ 0` and `lam^2 - t*lam + p = 0`,
then `lam ≠ 0` and `t = lam + p * lam⁻¹`. -/
theorem elkies_trace_recovery {F : Type*} [Field F] {t p lam : F}
    (hp : p ≠ 0) (hlam : lam ^ 2 - t * lam + p = 0) :
    lam ≠ 0 ∧ t = lam + p * lam⁻¹ := by
  have hne : lam ≠ 0 := elkies_eigenvalue_ne_zero hp hlam
  refine ⟨hne, ?_⟩
  apply mul_right_cancel₀ hne
  have hmul : (lam + p * lam⁻¹) * lam = lam ^ 2 + p := by
    field_simp [hne]
  rw [hmul]
  linear_combination -hlam

/-- Second Frobenius eigenvalue & Vieta relations: `μ = p * lam⁻¹` satisfies the same
characteristic equation, `lam + μ = t`, `lam * μ = p`, and `(X - lam)(X - μ) = X^2 - t*X + p`. -/
theorem elkies_second_eigenvalue {F : Type*} [Field F] {t p lam : F}
    (hp : p ≠ 0) (hlam : lam ^ 2 - t * lam + p = 0) :
    let μ := p * lam⁻¹
    μ ≠ 0 ∧ μ ^ 2 - t * μ + p = 0 ∧ lam + μ = t ∧ lam * μ = p ∧
    (∀ X : F, (X - lam) * (X - μ) = X ^ 2 - t * X + p) := by
  obtain ⟨hne, ht⟩ := elkies_trace_recovery hp hlam
  dsimp only
  have hμ_ne : p * lam⁻¹ ≠ 0 := mul_ne_zero hp (inv_ne_zero hne)
  have hprod : lam * (p * lam⁻¹) = p := by field_simp [hne]
  have hsum : lam + p * lam⁻¹ = t := ht.symm
  refine ⟨hμ_ne, ?_, hsum, hprod, ?_⟩
  · rw [ht]
    field_simp [hne]
    ring
  · intro X
    rw [ht]
    field_simp [hne]
    ring

/-- Trace-recovery symmetry under swapping the two eigenspaces `lam ↔ p * lam⁻¹`. -/
theorem elkies_trace_symm {F : Type*} [Field F] {p lam : F} (hp : p ≠ 0) (hne : lam ≠ 0) :
    let μ := p * lam⁻¹
    μ + p * μ⁻¹ = lam + p * lam⁻¹ := by
  dsimp only
  field_simp [hp, hne]
  ring

/-- Elkies trace recovery explicitly over `ZMod ℓ` for any prime `ℓ` not dividing `p`. -/
theorem elkies_trace_recovery_zmod {ℓ p : ℕ} [Fact ℓ.Prime] (hndvd : ¬ (ℓ ∣ p))
    {t lam : ZMod ℓ} (hlam : lam ^ 2 - t * lam + (p : ZMod ℓ) = 0) :
    lam ≠ 0 ∧ t = lam + (p : ZMod ℓ) * lam⁻¹ := by
  have hp : (p : ZMod ℓ) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff p ℓ).mp h0)
  exact elkies_trace_recovery hp hlam

/-! ## Section 3: Exact `(ℓ + 1)`-Fold Elkies Kernel Polynomial Degree Reduction -/

/-- For every odd natural number `ℓ`, the full `ℓ`-division polynomial degree `(ℓ^2 - 1) / 2`
equals `(ℓ + 1) * ((ℓ - 1) / 2)` (exact `(ℓ + 1)`-fold degree reduction to the Elkies kernel factor). -/
theorem elkies_degree_reduction {ℓ : ℕ} (hodd : Odd ℓ) :
    (ℓ ^ 2 - 1) / 2 = (ℓ + 1) * ((ℓ - 1) / 2) := by
  rcases hodd with ⟨k, rfl⟩
  have h1 : ((2 * k + 1) ^ 2 - 1) = 2 * ((2 * k + 2) * k) := by
    have : (2 * k + 1) ^ 2 = 2 * ((2 * k + 2) * k) + 1 := by ring
    omega
  have h2 : (2 * k + 1 - 1) / 2 = k := by omega
  rw [h1, h2, Nat.mul_div_right _ (by decide)]

/-- Divisibility form: `((ℓ - 1) / 2) ∣ ((ℓ^2 - 1) / 2)` for every odd `ℓ`. -/
theorem elkies_degree_dvd {ℓ : ℕ} (hodd : Odd ℓ) :
    ((ℓ - 1) / 2) ∣ ((ℓ ^ 2 - 1) / 2) := by
  rw [elkies_degree_reduction hodd]
  exact dvd_mul_left _ _

/-! ## Section 4: Hasse-Bound CRT Uniqueness and Exact Group-Order Determination -/

/-- Hasse-interval CRT uniqueness over `ℤ`: if `|t₁| ≤ B`, `|t₂| ≤ B`, `2 * B < M`,
and `M ∣ (t₁ - t₂)`, then `t₁ = t₂` uniquely. -/
theorem hasse_crt_unique {t₁ t₂ B M : ℤ}
    (ht₁ : |t₁| ≤ B) (ht₂ : |t₂| ≤ B) (hM : 2 * B < M) (hdvd : M ∣ (t₁ - t₂)) :
    t₁ = t₂ := by
  rcases hdvd with ⟨k, hk⟩
  have h1 := abs_le.mp ht₁
  have h2 := abs_le.mp ht₂
  have hdiff_lo : -(2 * B) ≤ t₁ - t₂ := by linarith
  have hdiff_hi : t₁ - t₂ ≤ 2 * B := by linarith
  have hMpos : 0 < M := by linarith
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_le : k ≤ -1 := by omega
      have : M * k ≤ -M := by nlinarith
      linarith
    · have hk_ge : 1 ≤ k := by omega
      have : M ≤ M * k := by nlinarith
      linarith
  subst hk0
  linarith

/-- `Int.ModEq` form of Hasse-interval CRT uniqueness. -/
theorem hasse_crt_modeq_unique {t₁ t₂ B M : ℤ}
    (ht₁ : |t₁| ≤ B) (ht₂ : |t₂| ≤ B) (hM : 2 * B < M) (hmod : t₁ ≡ t₂ [ZMOD M]) :
    t₁ = t₂ :=
  hasse_crt_unique ht₁ ht₂ hM (dvd_sub_comm.mp (Int.modEq_iff_dvd.mp hmod))

/-- Exact curve group-order uniqueness `#E(F_p) = p + 1 - t` from Hasse-interval CRT congruence. -/
theorem hasse_order_unique {p t₁ t₂ B M : ℤ}
    (ht₁ : |t₁| ≤ B) (ht₂ : |t₂| ≤ B) (hM : 2 * B < M)
    (hN : (p + 1 - t₁) ≡ (p + 1 - t₂) [ZMOD M]) :
    p + 1 - t₁ = p + 1 - t₂ := by
  have hdvd : M ∣ (t₁ - t₂) := by
    have h := Int.modEq_iff_dvd.mp hN
    have heq : (p + 1 - t₂) - (p + 1 - t₁) = t₁ - t₂ := by ring
    rwa [heq] at h
  have ht : t₁ = t₂ := hasse_crt_unique ht₁ ht₂ hM hdvd
  rw [ht]

/-- Square-root-free integer Hasse-bound CRT uniqueness: if `t₁^2 ≤ 4*p`, `t₂^2 ≤ 4*p`,
`16 * p < M^2`, and `M ∣ (t₁ - t₂)` in `ℤ`, then `t₁ = t₂` uniquely. -/
theorem hasse_crt_unique_sq {t₁ t₂ p M : ℤ}
    (ht₁ : t₁ ^ 2 ≤ 4 * p) (ht₂ : t₂ ^ 2 ≤ 4 * p)
    (hM : 16 * p < M ^ 2) (hdvd : M ∣ (t₁ - t₂)) :
    t₁ = t₂ := by
  rcases hdvd with ⟨k, hk⟩
  have hsq : (t₁ - t₂) ^ 2 ≤ 16 * p := by
    have : 0 ≤ (t₁ + t₂) ^ 2 := sq_nonneg (t₁ + t₂)
    nlinarith
  have hmk : M ^ 2 * k ^ 2 < M ^ 2 := by
    have heq : (t₁ - t₂) ^ 2 = M ^ 2 * k ^ 2 := by rw [hk]; ring
    linarith
  have hk0 : k = 0 := by
    by_contra hne
    have hk2 : 1 ≤ k ^ 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : k ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ k := by omega
        nlinarith
    have hM2_pos : 0 < M ^ 2 := by
      have hp0 : 0 ≤ 4 * p := le_trans (sq_nonneg t₁) ht₁
      linarith
    nlinarith
  subst hk0
  linarith

end ECDLP.SchoofElkies
