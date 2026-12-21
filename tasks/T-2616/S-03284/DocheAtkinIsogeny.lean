import Mathlib

/-!
# Doche-Icart-Kohel (PKC 2006) `2`- & `3`-Isogeny Factorizations (`φ̂ ∘ φ = [2], [3]`) on
# `j = 0` Curves & Atkin-Elkies (`SEA`) Frobenius Eigenvalue Splitting Theorem

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **`j = 0` (`y^2 = x^3 + b`) Exact `3`-Isogeny, Dual `3`-Isogeny, & `[3]P` Factorization**:
   - Vélu `3`-isogeny `iso3 : E_b → E_{-27b}` (`(x, y) ↦ ((x^3 + 4*b)/x^2, y*(x^3 - 8*b)/x^3)`),
     proved to map every affine point `(x, y)` (`x ≠ 0`) onto `Y^2 = X^3 - 27*b` (`j0_iso3_on_codomain`).
   - Dual `3`-isogeny `dualIso3 : E_{-27b} → E_b` (`(X, Y) ↦ ((X^3 - 108*b)/(9*X^2), Y*(X^3 + 216*b)/(27*X^3))`),
     proved to map `E_{-27b}` back onto `E_b` (`j0_dualIso3_on_curve`).
   - **Exact Endomorphism Factorization `dualIso3 ∘ iso3 = [3]` (`j0_dualIso3_comp_iso3_eq_triple_x`)**:
     proves that composing `iso3` with `dualIso3` yields the exact `[3]P` tripling rational
     coordinate `x - ψ_2 * ψ_4 / ψ_3^2` with `ψ_3(x) = 3*x*(x^3 + 4*b)`!
2. **Doche-Icart-Kohel (PKC 2006) `2`-Isogeny Curves `y^2 = x^3 + a*x^2 + c*x` (`c = 16*a`)**:
   - Exact `2`-isogeny `iso2 : E_{a,c} → E_{-2a, a^2 - 4c}` (`(x, y) ↦ (x + a + c/x, y*(1 - c/x^2))`),
     proved on codomain (`dik_iso2_on_codomain`) — specializing to `c = 16*a` (`E_{-2a, a*(a-64)}`).
   - Exact dual `2`-isogeny `dualIso2 : E_{-2a, a^2 - 4c} → E_{a,c}` (`dik_dualIso2_on_curve`).
   - **Exact Endomorphism Factorization `dualIso2 ∘ iso2 = [2]` (`dik_dualIso2_comp_iso2_eq_double_x`)**:
     proves `dualIso2(iso2(x, y)).1 = λ^2 - a - 2*x = (x^2 - c)^2 / (4*y^2)` (exact affine doubling)!
3. **Atkin-Elkies (`SEA` Point-Counting) Frobenius Characteristic-Polynomial Splitting**:
   - Over any field `F` of characteristic `≠ 2`, `X^2 - t*X + p` splits into linear factors
     `(X - λ1)*(X - λ2)` (Elkies prime: rational `ℓ`-isogeny exists) IF AND ONLY IF the
     discriminant `t^2 - 4*p` is a square in `F` (`atkin_elkies_splitting_iff_disc_isSquare`).
   - **Elkies Exact Trace-Mod-`ℓ` Recovery (`elkies_trace_recovery_exact`)**: given ANY nonzero
     eigenvalue `λ` (`λ^2 - t*λ + p = 0`), the Frobenius trace mod `ℓ` is uniquely recovered
     as `t = λ + p * λ⁻¹`!
-/

namespace DocheAtkinIsogeny

/-! ## Section 1: j = 0 Curve 3-Isogeny, Dual 3-Isogeny, & phi_hat o phi = [3] -/

/-- `j = 0` Vélu `3`-isogeny `φ : y^2 = x^3 + b → Y^2 = X^3 - 27*b`. -/
def j0Iso3 {F : Type*} [Field F] (b x y : F) : F × F :=
  ((x ^ 3 + 4 * b) / x ^ 2, y * (x ^ 3 - 8 * b) / x ^ 3)

/-- Dual `3`-isogeny `φ̂ : Y^2 = X^3 - 27*b → y^2 = x^3 + b`. -/
def j0DualIso3 {F : Type*} [Field F] (b X Y : F) : F × F :=
  ((X ^ 3 - 108 * b) / (9 * X ^ 2), Y * (X ^ 3 + 216 * b) / (27 * X ^ 3))

/-- **`j = 0` `3`-Isogeny Codomain Theorem**:
    every affine point `(x, y)` on `y^2 = x^3 + b` with `x ≠ 0` maps via `j0Iso3` onto
    the `3`-isogenous `j = 0` curve `Y^2 = X^3 - 27*b`. -/
theorem j0_iso3_on_codomain {F : Type*} [Field F] (b x y : F)
    (hx : x ≠ 0) (hE : y ^ 2 = x ^ 3 + b) :
    let q := j0Iso3 b x y
    q.2 ^ 2 = q.1 ^ 3 - 27 * b := by
  intro q
  dsimp only [q]
  unfold j0Iso3
  dsimp only
  have hx6 : x ^ 6 ≠ 0 := pow_ne_zero 6 hx
  have hL : (y * (x ^ 3 - 8 * b) / x ^ 3) ^ 2 =
      ((x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2) / x ^ 6 := by
    field_simp [hx]
    linear_combination (x ^ 3 - 8 * b) ^ 2 * hE
  have hR : ((x ^ 3 + 4 * b) / x ^ 2) ^ 3 - 27 * b =
      ((x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6) / x ^ 6 := by
    field_simp [hx]
  rw [hL, hR]
  congr 1
  ring

/-- **`j = 0` Dual `3`-Isogeny Codomain Theorem**:
    for `char F ≠ 3` (`(3 : F) ≠ 0`), every point `(X, Y)` on `Y^2 = X^3 - 27*b` with `X ≠ 0`
    maps via `j0DualIso3` back onto the original curve `y^2 = x^3 + b`! -/
theorem j0_dualIso3_on_curve {F : Type*} [Field F] (b X Y : F)
    (h3 : (3 : F) ≠ 0) (hX : X ≠ 0) (hE' : Y ^ 2 = X ^ 3 - 27 * b) :
    let p := j0DualIso3 b X Y
    p.2 ^ 2 = p.1 ^ 3 + b := by
  intro p
  dsimp only [p]
  unfold j0DualIso3
  dsimp only
  have h9 : (9 : F) ≠ 0 := by
    have : (9 : F) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 * 9 := by norm_num
    rw [this]; exact mul_ne_zero h3 h9
  have h729 : (729 : F) ≠ 0 := by
    have : (729 : F) = 27 * 27 := by norm_num
    rw [this]; exact mul_ne_zero h27 h27
  have hL : (Y * (X ^ 3 + 216 * b) / (27 * X ^ 3)) ^ 2 =
      ((X ^ 3 - 27 * b) * (X ^ 3 + 216 * b) ^ 2) / (729 * X ^ 6) := by
    rw [div_pow, mul_pow, mul_pow, hE']
    have h27sq : (27 : F) ^ 2 = 729 := by norm_num
    have hX6 : (X ^ 3) ^ 2 = X ^ 6 := by ring
    rw [h27sq, hX6]
  have hR : ((X ^ 3 - 108 * b) / (9 * X ^ 2)) ^ 3 + b =
      ((X ^ 3 - 108 * b) ^ 3 + 729 * b * X ^ 6) / (729 * X ^ 6) := by
    field_simp [h9, h729, hX]
    ring
  rw [hL, hR]
  congr 1
  ring

/-- **Exact `j = 0` Endomorphism Factorization `φ̂ ∘ φ = [3]` (Tripling Rational Map)**:
    composing `j0Iso3` with `j0DualIso3` produces the EXACT `[3]P` tripling `x`-coordinate
    `x - ψ_2 * ψ_4 / ψ_3^2 = x - 8*(x^3 + b)*(x^6 + 20*b*x^3 - 8*b^2) / (9*x^2*(x^3 + 4*b)^2)`
    for every point outside `E[3]` (`x ≠ 0`, `x^3 + 4*b ≠ 0`, `3 ≠ 0`)! -/
theorem j0_dualIso3_comp_iso3_eq_triple_x {F : Type*} [Field F] (b x y : F)
    (h3 : (3 : F) ≠ 0) (hx : x ≠ 0) (hker : x ^ 3 + 4 * b ≠ 0) :
    let q := j0Iso3 b x y
    let p3 := j0DualIso3 b q.1 q.2
    p3.1 = x - (8 * (x ^ 3 + b) * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2)) /
      (9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2) := by
  intro q p3
  dsimp only [p3, q]
  unfold j0DualIso3 j0Iso3
  dsimp only
  have h9 : (9 : F) ≠ 0 := by
    have : (9 : F) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  field_simp [h9, hx, hker]
  ring

/-! ## Section 2: Doche-Icart-Kohel (PKC 2006) 2-Isogeny Curves & phi_hat o phi = [2] -/

/-- Doche-Icart-Kohel `2`-isogeny `φ_2 : y^2 = x^3 + a*x^2 + c*x → Y^2 = X^3 - 2*a*X^2 + (a^2 - 4*c)*X`
    (with kernel `{(0, 0), ∞}`; setting `c = 16*a` gives the PKC 2006 `2`-isogeny family `E_{2,a}`). -/
def dikIso2 {F : Type*} [Field F] (a c x y : F) : F × F :=
  ((x ^ 2 + a * x + c) / x, y * (x ^ 2 - c) / x ^ 2)

/-- Dual `2`-isogeny `φ̂_2 : Y^2 = X^3 - 2*a*X^2 + (a^2 - 4*c)*X → y^2 = x^3 + a*x^2 + c*x`. -/
def dikDualIso2 {F : Type*} [Field F] (a c X Y : F) : F × F :=
  ((X ^ 2 - 2 * a * X + (a ^ 2 - 4 * c)) / (4 * X),
   Y * (X ^ 2 - (a ^ 2 - 4 * c)) / (8 * X ^ 2))

/-- **Doche-Icart-Kohel `2`-Isogeny Codomain Theorem**:
    every affine point `(x, y)` on `y^2 = x^3 + a*x^2 + c*x` (`x ≠ 0`) maps via `dikIso2`
    onto `Y^2 = X^3 - 2*a*X^2 + (a^2 - 4*c)*X`! -/
theorem dik_iso2_on_codomain {F : Type*} [Field F] (a c x y : F)
    (hx : x ≠ 0) (hE : y ^ 2 = x ^ 3 + a * x ^ 2 + c * x) :
    let q := dikIso2 a c x y
    q.2 ^ 2 = q.1 ^ 3 - 2 * a * q.1 ^ 2 + (a ^ 2 - 4 * c) * q.1 := by
  intro q
  dsimp only [q]
  unfold dikIso2
  dsimp only
  have hL : (y * (x ^ 2 - c) / x ^ 2) ^ 2 =
      ((x ^ 3 + a * x ^ 2 + c * x) * (x ^ 2 - c) ^ 2) / x ^ 4 := by
    field_simp [hx]
    linear_combination (x ^ 2 - c) ^ 2 * hE
  have hR : ((x ^ 2 + a * x + c) / x) ^ 3 - 2 * a * ((x ^ 2 + a * x + c) / x) ^ 2 +
        (a ^ 2 - 4 * c) * ((x ^ 2 + a * x + c) / x) =
      ((x ^ 2 + a * x + c) * ((x ^ 2 + a * x + c) ^ 2 - 2 * a * x * (x ^ 2 + a * x + c) +
        (a ^ 2 - 4 * c) * x ^ 2)) / x ^ 3 := by
    field_simp [hx]
  rw [hL, hR]
  field_simp [hx]
  ring

/-- **Doche-Icart-Kohel Dual `2`-Isogeny Codomain Theorem**:
    for `char F ≠ 2` (`(2 : F) ≠ 0`), every point `(X, Y)` on `Y^2 = X^3 - 2*a*X^2 + (a^2 - 4*c)*X`
    (`X ≠ 0`) maps via `dikDualIso2` back onto `y^2 = x^3 + a*x^2 + c*x`! -/
theorem dik_dualIso2_on_curve {F : Type*} [Field F] (a c X Y : F)
    (h2 : (2 : F) ≠ 0) (hX : X ≠ 0)
    (hE' : Y ^ 2 = X ^ 3 - 2 * a * X ^ 2 + (a ^ 2 - 4 * c) * X) :
    let p := dikDualIso2 a c X Y
    p.2 ^ 2 = p.1 ^ 3 + a * p.1 ^ 2 + c * p.1 := by
  intro p
  dsimp only [p]
  unfold dikDualIso2
  dsimp only
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 * 4 := by norm_num
    rw [this]; exact mul_ne_zero h2 h4
  have h64 : (64 : F) ≠ 0 := by
    have : (64 : F) = 8 * 8 := by norm_num
    rw [this]; exact mul_ne_zero h8 h8
  have hL : (Y * (X ^ 2 - (a ^ 2 - 4 * c)) / (8 * X ^ 2)) ^ 2 =
      ((X ^ 3 - 2 * a * X ^ 2 + (a ^ 2 - 4 * c) * X) * (X ^ 2 - (a ^ 2 - 4 * c)) ^ 2) /
        (64 * X ^ 4) := by
    rw [div_pow, mul_pow, mul_pow, hE']
    have h8sq : (8 : F) ^ 2 = 64 := by norm_num
    have hX4 : (X ^ 2) ^ 2 = X ^ 4 := by ring
    rw [h8sq, hX4]
  rw [hL]
  field_simp [h4, h64, hX]
  ring

/-- **Doche-Icart-Kohel Exact Doubling Factorization `φ̂_2 ∘ φ_2 = [2]`**:
    for any point `(x, y)` on `y^2 = x^3 + a*x^2 + c*x` with `2 ≠ 0`, `x ≠ 0`, `y ≠ 0`,
    composing `dikIso2` with `dikDualIso2` produces BOTH the closed form `(x^2 - c)^2 / (4*y^2)`
    AND the exact affine tangent-doubling coordinate `λ^2 - a - 2*x` (`λ = (3*x^2 + 2*a*x + c)/(2*y)`)! -/
theorem dik_dualIso2_comp_iso2_eq_double_x {F : Type*} [Field F] (a c x y : F)
    (h2 : (2 : F) ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hE : y ^ 2 = x ^ 3 + a * x ^ 2 + c * x) :
    let q := dikIso2 a c x y
    let p2 := dikDualIso2 a c q.1 q.2
    let lam := (3 * x ^ 2 + 2 * a * x + c) / (2 * y)
    p2.1 = (x ^ 2 - c) ^ 2 / (4 * y ^ 2) ∧
    p2.1 = lam ^ 2 - a - 2 * x := by
  intro q p2 lam
  dsimp only [p2, q, lam]
  unfold dikDualIso2 dikIso2
  dsimp only
  have h1 : ((x ^ 2 + a * x + c) / x) ^ 2 - 2 * a * ((x ^ 2 + a * x + c) / x) + (a ^ 2 - 4 * c) =
      (x ^ 2 - c) ^ 2 / x ^ 2 := by
    field_simp [hx]
    ring
  have hden : 4 * ((x ^ 2 + a * x + c) / x) = (4 * y ^ 2) / x ^ 2 := by
    field_simp [hx]
    linear_combination -4 * hE
  have h2eq : (((x ^ 2 + a * x + c) / x) ^ 2 - 2 * a * ((x ^ 2 + a * x + c) / x) + (a ^ 2 - 4 * c)) /
      (4 * ((x ^ 2 + a * x + c) / x)) = (x ^ 2 - c) ^ 2 / (4 * y ^ 2) := by
    rw [h1, hden, div_div_div_cancel_right₀ (pow_ne_zero 2 hx)]
  refine ⟨h2eq, ?_⟩
  rw [h2eq]
  have h4eq : (4 : F) * y ^ 2 = (2 * y) ^ 2 := by ring
  rw [h4eq]
  field_simp [h2, hy]
  linear_combination 4 * (a + 2 * x) * hE

/-! ## Section 3: Atkin-Elkies (SEA Point-Counting) Frobenius Splitting Theorem -/

/-- **Atkin-Elkies (`SEA`) Frobenius Eigenvalue Splitting Dichotomy**:
    over ANY field `F` of characteristic `≠ 2` (in particular `ZMod ℓ` for any odd prime `ℓ`),
    the Frobenius characteristic equation `λ^2 - t*λ + p = 0` has a root in `F` (i.e., `ℓ` is
    an **Elkies prime** admitting a rational `ℓ`-isogeny, versus an **Atkin prime** when no root
    exists) IF AND ONLY IF the discriminant `t^2 - 4*p` is a square in `F`! -/
theorem atkin_elkies_splitting_iff_disc_isSquare {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (t p : F) :
    (∃ lam : F, lam ^ 2 - t * lam + p = 0) ↔ IsSquare (t ^ 2 - 4 * p) := by
  constructor
  · rintro ⟨lam, hlam⟩
    refine ⟨2 * lam - t, ?_⟩
    linear_combination -4 * hlam
  · rintro ⟨s, hs⟩
    refine ⟨(t + s) / 2, ?_⟩
    field_simp [h2]
    linear_combination -hs

/-- **Elkies Exact Frobenius Trace-Mod-`ℓ` Recovery (`t = λ + p * λ⁻¹`)**:
    for ANY nonzero Frobenius eigenvalue `λ` satisfying `λ^2 - t*λ + p = 0` in a field `F`,
    the trace `t` is uniquely determined by `t = λ + p * λ⁻¹`, and the dual eigenvalue
    `μ = p * λ⁻¹` satisfies `λ + μ = t`, `λ * μ = p`, and `(X - λ)(X - μ) = X^2 - t*X + p`! -/
theorem elkies_trace_recovery_exact {F : Type*} [Field F] (t p lam : F)
    (hlam_ne : lam ≠ 0) (heig : lam ^ 2 - t * lam + p = 0) :
    let mu := p * lam⁻¹
    t = lam + mu ∧ lam * mu = p ∧ ∀ x : F, (x - lam) * (x - mu) = x ^ 2 - t * x + p := by
  intro mu
  have hmul : lam * mu = p := by
    dsimp only [mu]
    calc lam * (p * lam⁻¹) = p * (lam * lam⁻¹) := by ring
      _ = p * 1 := by rw [mul_inv_cancel₀ hlam_ne]
      _ = p := mul_one p
  have ht : t = lam + mu := by
    apply mul_right_cancel₀ hlam_ne
    calc t * lam = lam ^ 2 + p := by linear_combination -heig
      _ = lam ^ 2 + lam * mu := by rw [hmul]
      _ = (lam + mu) * lam := by ring
  refine ⟨ht, hmul, ?_⟩
  intro x
  rw [ht]
  linear_combination hmul

end DocheAtkinIsogeny
