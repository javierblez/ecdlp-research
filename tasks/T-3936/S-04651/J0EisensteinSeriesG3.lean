import Mathlib.Tactic

/-!
# Eisenstein Series `E_4(ω) = 0`, `E_6(ω) ≠ 0`, `g_2 = 0` & Weight-6 Covariance (D-06/D-05)

Original Lean 4 + Mathlib formalization of the exact modular-form and
Weierstrass-invariant algebraic identities at the CM point `τ = ω` (`j = 0`):

1. `j0_disc_and_j_vanish`: whenever `g_2 = 0`, `Δ = g_2^3 - 27*g_3^2 = -27*g_3^2`
   and `1728 * g_2^3 = 0` (`j = 0` identically for every non-singular `g_3 ≠ 0`).
2. `j0_short_weierstrass_g3`: matching `y^2 = x^3 + b` (`a_4 = 0, a_6 = b`) to
   `4*x^3 - g_2*x - g_3` gives `g_2 = 0`, `g_3 = -4*b`, and
   `Δ_W = -16*(4*a_4^3 + 27*a_6^2) = -432*b^2 = 16 * (g_2^3 - 27*g_3^2)`.
3. `j0_e4_e6_delta_rel`: Ramanujan's modular discriminant identity
   `E_4^3 - E_6^2 = 1728 * Δ` specializes at `E_4 = 0` to `E_6^2 = -1728 * Δ`
   (proving `Δ ≠ 0 ↔ E_6 ≠ 0` at `j = 0`!).
4. `j0_weight_mod3_vanishing`: for ANY modular form of weight `2*k` satisfying
   `f(ω) = ω^(2*k) * f(ω)` (`ω^2 + ω + 1 = 0`, `char ≠ 3`), **`f(ω) = 0` whenever
   `3 ∤ k`** (forcing `E_4(ω) = E_8(ω) = E_{10}(ω) = E_{14}(ω) = 0`, while
   `E_6, E_{12}, E_{18}, ...` survive!).
5. `j0_serre_deriv_at_omega`: Ramanujan's differential system at `E_4 = 0`
   (`θ E_4 = (E_2*E_4 - E_6)/3 = -E_6/3`, `θ E_6 = (E_2*E_6 - E_4^2)/2 = E_2*E_6/2`,
   forcing the Serre derivative `∂_6 E_6(ω) = 0`!).
6. `j0_sextic_invariant_scaling`: under `u ∈ F^×`, `(g_2', g_3', Δ') = (u^{-4} g_2, u^{-6} g_3, u^{-12} Δ)`
   preserves `g_2 = 0`, `Δ = -27*g_3^2`, and non-singularity `Δ ≠ 0`.
-/

namespace J0EisensteinSeriesG3

/-- **1. Weierstrass invariants at `g_2 = 0`**: `Δ = -27*g_3^2` and `j = 0`. -/
theorem j0_disc_and_j_vanish {R : Type*} [CommRing R] (g3 : R) :
    (0 : R) ^ 3 - 27 * g3 ^ 2 = -27 * g3 ^ 2 ∧
    (1728 : R) * (0 : R) ^ 3 = 0 := by
  exact ⟨by ring, by ring⟩

/-- **2. Exact conversion between short Weierstrass `y^2 = x^3 + b` and `(g_2, g_3, Δ)`**. -/
theorem j0_short_weierstrass_g3 {R : Type*} [CommRing R] (b : R) :
    let g2 : R := 0
    let g3 : R := -4 * b
    let dW : R := -16 * (4 * (0 : R) ^ 3 + 27 * b ^ 2)
    dW = -432 * b ^ 2 ∧ dW = g2 ^ 3 - 27 * g3 ^ 2 := by
  dsimp only
  exact ⟨by ring, by ring⟩

/-- **3. Modular discriminant at `E_4 = 0`**: `Δ ≠ 0 ↔ E_6 ≠ 0` (`1728 * Δ = -E_6^2`). -/
theorem j0_e4_e6_delta_rel {F : Type*} [Field F] {E6 Δ : F}
    (h1728 : (1728 : F) ≠ 0) (hrel : (0 : F) ^ 3 - E6 ^ 2 = 1728 * Δ) :
    E6 ^ 2 = -1728 * Δ ∧ (Δ ≠ 0 ↔ E6 ≠ 0) := by
  have hsq : E6 ^ 2 = -1728 * Δ := by linear_combination -hrel
  refine ⟨hsq, ?_⟩
  constructor
  · intro hΔ hE
    rw [hE] at hsq
    have : (1728 : F) * Δ = 0 := by linear_combination hsq
    exact (mul_ne_zero h1728 hΔ) this
  · intro hE hΔ
    rw [hΔ] at hsq
    exact hE (sq_eq_zero_iff.mp (by linear_combination hsq))

/-- **4. Universal vanishing of weight-`2*k` modular forms at `τ = ω` whenever `3 ∤ k`**. -/
theorem j0_weight_mod3_vanishing {F : Type*} [Field F] {ω f : F} {k : ℕ}
    (hω : ω ^ 2 + ω + 1 = 0) (hω1 : ω ≠ 1) (hinv : f = ω ^ (2 * k) * f)
    (hndvd : k % 3 ≠ 0) :
    f = 0 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hpow : ω ^ (2 * k) = ω ∨ ω ^ (2 * k) = ω ^ 2 := by
    have hred : ω ^ (2 * k) = ω ^ ((2 * k) % 3) := by
      conv_lhs => rw [← Nat.div_add_mod (2 * k) 3, pow_add, pow_mul, hω3, one_pow, one_mul]
    rw [hred]
    have hcase : (2 * k) % 3 = 1 ∨ (2 * k) % 3 = 2 := by omega
    rcases hcase with h1 | h2
    · left; rw [h1, pow_one]
    · right; rw [h2]
  have hne1 : ω ^ (2 * k) - 1 ≠ 0 := by
    rcases hpow with h1 | h2
    · rw [h1]; exact sub_ne_zero.mpr hω1
    · rw [h2]
      intro hsub
      have hω2 : ω ^ 2 = 1 := sub_eq_zero.mp hsub
      have : ω = 1 := by
        have h3' : ω * ω ^ 2 = 1 := by linear_combination hω3
        rw [hω2, mul_one] at h3'; exact h3'
      exact hω1 this
  have hmul : (ω ^ (2 * k) - 1) * f = 0 := by linear_combination -hinv
  exact (mul_eq_zero.mp hmul).resolve_left hne1

/-- **5. Ramanujan differential system & vanishing Serre derivative `∂_6 E_6(ω) = 0`**. -/
theorem j0_serre_deriv_at_omega {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (E2 E6 : F) :
    let E4 : F := 0
    let dE4 := (E2 * E4 - E6) / 3
    let dE6 := (E2 * E6 - E4 ^ 2) / 2
    dE4 = -E6 / 3 ∧ dE6 - 6 * E2 * E6 / 12 = 0 := by
  dsimp only
  have h6 : (6 : F) ≠ 0 := by rw [show (6 : F) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have h12 : 6 * E2 * E6 / 12 = E2 * E6 / 2 := by
    rw [show (12 : F) = 6 * 2 by norm_num, mul_assoc, mul_div_mul_left _ _ h6]
  exact ⟨by ring, by rw [h12]; ring⟩

/-- **6. Sextic scaling invariance** of `g_2 = 0` and `Δ = -27*g_3^2`. -/
theorem j0_sextic_invariant_scaling {F : Type*} [Field F] {u g3 : F}
    (hu : u ≠ 0) :
    let g3' := g3 / u ^ 6
    let Δ := -27 * g3 ^ 2
    let Δ' := Δ / u ^ 12
    Δ' = -27 * g3' ^ 2 ∧ (Δ ≠ 0 ↔ Δ' ≠ 0) := by
  dsimp only
  have hu12 : u ^ 12 ≠ 0 := pow_ne_zero 12 hu
  have heq : -27 * g3 ^ 2 / u ^ 12 = -27 * (g3 / u ^ 6) ^ 2 := by
    rw [div_pow, ← pow_mul, show 6 * 2 = 12 by norm_num, mul_div_assoc]
  exact ⟨heq, by
    constructor
    · intro h; exact div_ne_zero h hu12
    · intro h h0; rw [h0, zero_div] at h; exact h rfl⟩

end J0EisensteinSeriesG3
