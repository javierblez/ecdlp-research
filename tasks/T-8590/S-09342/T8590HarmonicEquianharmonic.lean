import Mathlib.Tactic

/-!
# T-8590 (`ECDLP.R376.H3`): harmonic and equianharmonic Legendre fibers

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R376`.  Defines `A(λ) = -27(λ^2 - λ + 1)`,
`B(λ) = -27(2λ^3 - 3λ^2 - 3λ + 2)` and proves over any commutative ring:
- `B(λ) = -27(λ+1)(λ-2)(2λ-1)`;
- `B(-1) = B(2) = 0` (and `B(1/2) = 0` over a field with `2 ≠ 0`);
- `λ^2 - λ + 1 = 0` forces `A(λ) = 0` and `λ^2(λ-1)^2 = 1`;
and over fields derives `j = 1728` at the harmonic fibers (`B = 0`, `A ≠ 0`)
and `j = 0` at the equianharmonic fibers (`A = 0`, `B ≠ 0`).
-/

namespace ECDLP.R376

/-- Coefficient `A(λ) = -27(λ^2 - λ + 1)`. -/
def harmonicA {R : Type*} [CommRing R] (lam : R) : R :=
  -27 * (lam ^ 2 - lam + 1)

/-- Coefficient `B(λ) = -27(2λ^3 - 3λ^2 - 3λ + 2)`. -/
def harmonicB {R : Type*} [CommRing R] (lam : R) : R :=
  -27 * (2 * lam ^ 3 - 3 * lam ^ 2 - 3 * lam + 2)

/-- Harmonic factorization `B(λ) = -27(λ+1)(λ-2)(2λ-1)`. -/
theorem B_factor {R : Type*} [CommRing R] (lam : R) :
    harmonicB lam = -27 * ((lam + 1) * (lam - 2) * (2 * lam - 1)) := by
  dsimp only [harmonicB]
  ring

/-- `λ = -1` is harmonic: `B(-1) = 0`. -/
theorem B_zero_neg_one {R : Type*} [CommRing R] :
    harmonicB (-1 : R) = 0 := by
  dsimp only [harmonicB]
  ring

/-- `λ = 2` is harmonic: `B(2) = 0`. -/
theorem B_zero_two {R : Type*} [CommRing R] :
    harmonicB (2 : R) = 0 := by
  dsimp only [harmonicB]
  ring

/-- `λ = 1/2` is harmonic over a field of characteristic `!= 2`. -/
theorem B_zero_half {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    harmonicB ((1 : K) / 2) = 0 := by
  dsimp only [harmonicB]
  field_simp [h2]
  ring

/-- Equianharmonic locus: `λ^2 - λ + 1 = 0` forces `A(λ) = 0`. -/
theorem A_zero_of_root {K : Type*} [Field K] (lam : K)
    (h : lam ^ 2 - lam + 1 = 0) :
    harmonicA lam = 0 := by
  dsimp only [harmonicA]
  rw [h]
  ring

/-- Equianharmonic locus: `λ^2 - λ + 1 = 0` forces `λ^2(λ-1)^2 = 1`. -/
theorem Q_one_of_root {K : Type*} [Field K] (lam : K)
    (h : lam ^ 2 - lam + 1 = 0) :
    lam ^ 2 * (lam - 1) ^ 2 = 1 := by
  linear_combination (lam ^ 2 - lam - 1) * h

/-- On the equianharmonic locus, `B(λ) = 81(2λ - 1)`. -/
theorem B_of_root {K : Type*} [Field K] (lam : K)
    (h : lam ^ 2 - lam + 1 = 0) :
    harmonicB lam = 81 * (2 * lam - 1) := by
  dsimp only [harmonicB]
  linear_combination (27 - 54 * lam) * h

/-- A harmonic fiber (`B = 0`, `A != 0`, `2 != 0`) has `j = 1728`. -/
theorem j_eq_1728_of_B_zero {K : Type*} [Field K] (lam : K)
    (h2 : (2 : K) ≠ 0) (hA : harmonicA lam ≠ 0)
    (hB : harmonicB lam = 0) :
    1728 * (4 * (harmonicA lam) ^ 3) /
        (4 * (harmonicA lam) ^ 3 + 27 * (harmonicB lam) ^ 2) = 1728 := by
  have h4 : (4 : K) ≠ 0 := by
    have h : (4 : K) = 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero h2 h2
  have hD : 4 * (harmonicA lam) ^ 3 + 27 * (harmonicB lam) ^ 2 ≠ 0 := by
    rw [hB]
    simpa using mul_ne_zero h4 (pow_ne_zero 3 hA)
  rw [hB]
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  have hD' : 4 * (harmonicA lam) ^ 3 ≠ 0 :=
    mul_ne_zero h4 (pow_ne_zero 3 hA)
  exact mul_div_cancel_right₀ 1728 hD'

/-- An equianharmonic fiber (`A = 0`, `B != 0`, `3 != 0`) has `j = 0`. -/
theorem j_eq_zero_of_A_zero {K : Type*} [Field K] (lam : K)
    (h3 : (3 : K) ≠ 0) (hA : harmonicA lam = 0)
    (hB : harmonicB lam ≠ 0) :
    1728 * (4 * (harmonicA lam) ^ 3) /
        (4 * (harmonicA lam) ^ 3 + 27 * (harmonicB lam) ^ 2) = 0 := by
  have h27 : (27 : K) ≠ 0 := by
    have h : (27 : K) = 3 ^ 3 := by norm_num
    rw [h]
    exact pow_ne_zero 3 h3
  have hD : 27 * (harmonicB lam) ^ 2 ≠ 0 :=
    mul_ne_zero h27 (pow_ne_zero 2 hB)
  rw [hA]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_add]
  rw [zero_div]

/-- `λ = -1` has `A(-1) = -81` and `B(-1) = 0`; over a field with
`2, 3 != 0`, its `j`-invariant is `1728`. -/
theorem harmonic_neg_one {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    harmonicA (-1 : K) = -81 ∧ harmonicB (-1 : K) = 0 ∧
    1728 * (4 * (harmonicA (-1 : K)) ^ 3) /
        (4 * (harmonicA (-1 : K)) ^ 3 + 27 * (harmonicB (-1 : K)) ^ 2) = 1728 := by
  have hAeq : harmonicA (-1 : K) = -81 := by
    dsimp only [harmonicA]
    ring
  have hAne : harmonicA (-1 : K) ≠ 0 := by
    rw [hAeq]
    have h81 : (81 : K) ≠ 0 := by
      have h : (81 : K) = 3 ^ 4 := by norm_num
      rw [h]
      exact pow_ne_zero 4 h3
    exact neg_ne_zero.mpr h81
  have hB0 : harmonicB (-1 : K) = 0 := B_zero_neg_one (R := K)
  refine ⟨hAeq, hB0, ?_⟩
  exact j_eq_1728_of_B_zero (-1) h2 hAne hB0

/-- `λ = 2` has `A(2) = -81` and `B(2) = 0`; over a field with `2, 3 != 0`,
its `j`-invariant is `1728`. -/
theorem harmonic_two {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    harmonicA (2 : K) = -81 ∧ harmonicB (2 : K) = 0 ∧
    1728 * (4 * (harmonicA (2 : K)) ^ 3) /
        (4 * (harmonicA (2 : K)) ^ 3 + 27 * (harmonicB (2 : K)) ^ 2) = 1728 := by
  have hAeq : harmonicA (2 : K) = -81 := by
    dsimp only [harmonicA]
    ring
  have hAne : harmonicA (2 : K) ≠ 0 := by
    rw [hAeq]
    have h81 : (81 : K) ≠ 0 := by
      have h : (81 : K) = 3 ^ 4 := by norm_num
      rw [h]
      exact pow_ne_zero 4 h3
    exact neg_ne_zero.mpr h81
  have hB0 : harmonicB (2 : K) = 0 := B_zero_two (R := K)
  refine ⟨hAeq, hB0, ?_⟩
  exact j_eq_1728_of_B_zero 2 h2 hAne hB0

/-- An equianharmonic root `λ^2 - λ + 1 = 0` has `A(λ) = 0`,
`λ^2(λ-1)^2 = 1`, and (over a field with `2, 3 != 0`) its `j`-invariant is
`0`. -/
theorem equianharmonic {K : Type*} [Field K] (lam : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h : lam ^ 2 - lam + 1 = 0) :
    harmonicA lam = 0 ∧ lam ^ 2 * (lam - 1) ^ 2 = 1 ∧
    1728 * (4 * (harmonicA lam) ^ 3) /
        (4 * (harmonicA lam) ^ 3 + 27 * (harmonicB lam) ^ 2) = 0 := by
  have hA := A_zero_of_root lam h
  have hQ := Q_one_of_root lam h
  have hBeq := B_of_root lam h
  have h81 : (81 : K) ≠ 0 := by
    have h : (81 : K) = 3 ^ 4 := by norm_num
    rw [h]
    exact pow_ne_zero 4 h3
  have hBne : harmonicB lam ≠ 0 := by
    intro hB0
    have h2l : 2 * lam - 1 = 0 := by
      have hm := mul_eq_zero.mp (by rw [← hBeq]; exact hB0)
      exact hm.resolve_left h81
    have hlam : lam = (1 : K) / 2 := by
      field_simp [h2]
      linear_combination h2l
    have hsq : (2 * lam - 1) ^ 2 + 3 = 0 := by
      linear_combination 4 * h
    rw [h2l] at hsq
    norm_num at hsq
    exact h3 hsq
  refine ⟨hA, hQ, ?_⟩
  exact j_eq_zero_of_A_zero lam h3 hA hBne

/-- **T-8590 target theorem `ECDLP.R376.H3`**: packaged harmonic and
equianharmonic Legendre fiber statements. -/
theorem H3 {R : Type*} [CommRing R] (lam : R) :
    (harmonicB lam = -27 * ((lam + 1) * (lam - 2) * (2 * lam - 1))) ∧
    (harmonicB (-1 : R) = 0 ∧ harmonicB (2 : R) = 0) ∧
    (lam ^ 2 - lam + 1 = 0 → harmonicA lam = 0 ∧
      lam ^ 2 * (lam - 1) ^ 2 = 1) := by
  refine ⟨B_factor lam, ⟨B_zero_neg_one (R := R), B_zero_two (R := R)⟩, ?_⟩
  intro h
  -- polynomial identities valid over any commutative ring
  have hA : harmonicA lam = 0 := by
    dsimp only [harmonicA]
    rw [h]
    ring
  have hQ : lam ^ 2 * (lam - 1) ^ 2 = 1 := by
    linear_combination (lam ^ 2 - lam - 1) * h
  exact ⟨hA, hQ⟩

end ECDLP.R376
