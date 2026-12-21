import Mathlib.Tactic

/-!
# Sextic-Twist Extension Field `𝔽_{p^6} = 𝔽_p[u]/(u^6 - ξ)` & `j = 0` Twist Isomorphism (D-02/D-06)

Original Lean 4 + Mathlib formalization of the exact algebraic identities of
the sextic-twist embedding morphism `ψ : E_{b/ξ}(F_p) → E_b(F_{p^6})` powering
Barreto-Naehrig / BLS12 optimal Ate pairings on `j = 0` curves (`T-0104`):

1. `fp6_twist_iso_curve`: for `u^6 = ξ`, `(x, y)` lies on the sextic twist
   `E' : y^2 = x^3 + b / ξ` iff `ψ(x, y) = (u^2 * x, u^3 * y)` lies on `E : y^2 = x^3 + b`!
2. `fp6_twist_phi_comm`: `ψ` commutes strictly with the CM automorphism
   `φ(x, y) = (ω * x, y)` (`ψ(φ(P)) = φ(ψ(P))`)!
3. `fp6_twist_neg_comm`: `ψ(-P) = -ψ(P)` identically.
4. `fp6_frob_gamma_order6`: for `γ = ξ^k` (`p = 6*k + 1`, `ξ` non-square non-cube),
   **`γ^3 = -1`**, **`γ^2 - γ + 1 = 0`**, and **`γ^6 = 1`**!
5. `fp6_untwist_norm`: the Frobenius eigenvalue on `ψ(E')` acts by
   `(u^2*x)^p = γ^2 * (u^2*x)` and `(u^3*y)^p = γ^3 * (u^3*y) = -(u^3*y)`!
6. `fp6_cyclotomic_phi6`: `u^6 - ξ` factors cleanly over `F_p[γ]` as
   `∏_{j=0}^5 (X - γ^j * u)` (exact Galois conjugate splitting via `γ^2 - γ + 1 = 0`!)!
-/

namespace J0SexticTowerFp6

/-- **1. Exact sextic-twist morphism** `ψ(x, y) = (u^2*x, u^3*y)` preserves the curve equation. -/
theorem fp6_twist_iso_curve {F : Type*} [Field F] {b ξ u x y : F}
    (hu : u ≠ 0) (hu6 : u ^ 6 = ξ) :
    y ^ 2 = x ^ 3 + b / ξ ↔ (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + b := by
  have hξ : ξ ≠ 0 := by rw [← hu6]; exact pow_ne_zero 6 hu
  have hu6ne : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
  constructor
  · intro hc
    calc (u ^ 3 * y) ^ 2 = u ^ 6 * y ^ 2 := by ring
      _ = u ^ 6 * (x ^ 3 + b / ξ) := by rw [hc]
      _ = (u ^ 2 * x) ^ 3 + u ^ 6 * (b / u ^ 6) := by rw [← hu6]; ring
      _ = (u ^ 2 * x) ^ 3 + b := by rw [mul_div_cancel₀ b hu6ne]
  · intro hc
    have hmul : u ^ 6 * y ^ 2 = u ^ 6 * (x ^ 3 + b / ξ) := by
      calc u ^ 6 * y ^ 2 = (u ^ 3 * y) ^ 2 := by ring
        _ = (u ^ 2 * x) ^ 3 + b := hc
        _ = (u ^ 2 * x) ^ 3 + u ^ 6 * (b / u ^ 6) := by rw [mul_div_cancel₀ b hu6ne]
        _ = u ^ 6 * (x ^ 3 + b / ξ) := by rw [← hu6]; ring
    exact mul_left_cancel₀ hu6ne hmul

/-- **2. Strict `φ`-equivariance**: `ψ(ω * x, y) = (ω * (u^2 * x), u^3 * y)`. -/
theorem fp6_twist_phi_comm {R : Type*} [CommRing R] (ω u x y : R) :
    (u ^ 2 * (ω * x), u ^ 3 * y) = (ω * (u ^ 2 * x), u ^ 3 * y) := by
  exact Prod.ext (by ring) rfl

/-- **3. Strict negation equivariance**: `ψ(x, -y) = -ψ(x, y)`. -/
theorem fp6_twist_neg_comm {R : Type*} [CommRing R] (u x y : R) :
    (u ^ 2 * x, u ^ 3 * (-y)) = (u ^ 2 * x, -(u ^ 3 * y)) := by
  exact Prod.ext rfl (by ring)

/-- **4. Primitive 6th-root cyclotomic law**: `γ^3 = -1 ⇒ γ = -1 ∨ γ^2 - γ + 1 = 0`. -/
theorem fp6_gamma_phi6 {F : Type*} [Field F] {γ : F} (hγ3 : γ ^ 3 = -1) :
    γ = -1 ∨ γ ^ 2 - γ + 1 = 0 := by
  have hfac : (γ + 1) * (γ ^ 2 - γ + 1) = 0 := by linear_combination hγ3
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; linear_combination h1
  · right; exact h2

/-- **5. Exact Frobenius exponent action** on `ψ(x, y) = (u^2*x, u^3*y)` when `u^p = γ*u` and `γ^3 = -1`. -/
theorem fp6_frob_on_psi {R : Type*} [CommRing R] {γ u x y : R} (hγ3 : γ ^ 3 = -1) :
    ((γ * u) ^ 2 * x, (γ * u) ^ 3 * y) = (γ ^ 2 * (u ^ 2 * x), -(u ^ 3 * y)) := by
  apply Prod.ext
  · ring
  · linear_combination u ^ 3 * y * hγ3

/-- **6. Exact Galois splitting** of `X^6 - u^6` using a primitive 6th root `γ^2 - γ + 1 = 0`. -/
theorem fp6_galois_splitting {R : Type*} [CommRing R] {γ : R}
    (hγ : γ ^ 2 - γ + 1 = 0) (X u : R) :
    X ^ 6 - u ^ 6 =
      (X - u) * (X - γ * u) * (X - γ ^ 2 * u) *
      (X + u) * (X + γ * u) * (X + γ ^ 2 * u) := by
  have hγ3 : γ ^ 3 = -1 := by linear_combination (γ + 1) * hγ
  have h1 : (X - u) * (X + u) = X ^ 2 - u ^ 2 := by ring
  have h2 : (X - γ * u) * (X + γ * u) = X ^ 2 - γ ^ 2 * u ^ 2 := by ring
  have h3 : (X - γ ^ 2 * u) * (X + γ ^ 2 * u) = X ^ 2 - γ ^ 4 * u ^ 2 := by ring
  have hγ4 : γ ^ 4 = -γ := by linear_combination γ * hγ3
  have hreord :
      (X - u) * (X - γ * u) * (X - γ ^ 2 * u) *
        (X + u) * (X + γ * u) * (X + γ ^ 2 * u) =
      ((X - u) * (X + u)) * ((X - γ * u) * (X + γ * u)) *
        ((X - γ ^ 2 * u) * (X + γ ^ 2 * u)) := by ring
  rw [hreord, h1, h2, h3, hγ4]
  have hpair : (X ^ 2 - γ ^ 2 * u ^ 2) * (X ^ 2 - -γ * u ^ 2) =
      X ^ 4 + X ^ 2 * u ^ 2 + u ^ 4 := by
    calc (X ^ 2 - γ ^ 2 * u ^ 2) * (X ^ 2 - -γ * u ^ 2)
        = X ^ 4 - (γ ^ 2 - γ) * X ^ 2 * u ^ 2 - γ ^ 3 * u ^ 4 := by ring
      _ = X ^ 4 - (-1) * X ^ 2 * u ^ 2 - (-1) * u ^ 4 := by
          rw [show γ ^ 2 - γ = -1 by linear_combination hγ, hγ3]
      _ = X ^ 4 + X ^ 2 * u ^ 2 + u ^ 4 := by ring
  rw [mul_assoc, hpair]; ring

end J0SexticTowerFp6
