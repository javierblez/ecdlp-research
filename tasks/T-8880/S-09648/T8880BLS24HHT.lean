import Mathlib.Tactic

/-!
# T-8880 (`ECDLP.R414J0.H1`): BLS24 HHT Hard-Part Factorization

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R414J0`.

For the BLS24 pairing-friendly family (`r(u) = u^8 - u^4 + 1`,
`3 * p = (u - 1)^2 * r(u) + 3 * u`, `Phi_24(x) = x^8 - x^4 + 1`), proves
over any commutative ring `R`:
1. `phi24_sub_r`: `Phi_24(p) - r(u) = (p - u) * (p + u) * (p^2 + u^2) * (p^4 + u^4 - 1)`.
2. `H1`: under `3 * p = (u - 1)^2 * bls24_r u + 3 * u`,
   `3 * (p ^ 8 - p ^ 4 + 1) = bls24_r u * ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4 - 1) + 3)`.
3. `H1_named` and `H1_expanded`: equivalent named and fully unfolded forms.
4. `hht_base_p_expansion`: explicit degree-7 base-`p` Frobenius expansion of
   `(p + u) * (p^2 + u^2) * (p^4 + u^4 - 1)`.
5. `bls24_cm_norm_scaled`: `4 * (3 * p) - 3 * (u + 1)^2 = ((u - 1) * (2 * u^4 - 1))^2`.
6. Over `Int` for `u = 3 * k + 1` and `p = 3 * k^2 * r(u) + u`: exact unscaled
   integer quotient `Phi_24(p) = r(u) * (3 * k^2 * (p + u) * (p^2 + u^2) * (p^4 + u^4 - 1) + 1)`,
   divisibility `bls24_r u ∣ phi24 p`, and `3 ∣ hht_factor p u`.
-/

namespace ECDLP.R414J0

/-- BLS24 subgroup-order polynomial `r(u) = u^8 - u^4 + 1`. -/
def bls24_r {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 8 - u ^ 4 + 1

/-- 24th cyclotomic polynomial `Phi_24(x) = x^8 - x^4 + 1`. -/
def phi24 {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 8 - x ^ 4 + 1

/-- Triple of the BLS24 base-field polynomial `3 * p(u) = (u - 1)^2 * r(u) + 3 * u`. -/
def bls24_p3 {R : Type*} [CommRing R] (u : R) : R :=
  (u - 1) ^ 2 * bls24_r u + 3 * u

/-- Cleared-denominator HHT hard-part cofactor numerator
`(u - 1)^2 * (p + u) * (p^2 + u^2) * (p^4 + u^4 - 1) + 3`. -/
def hht_factor {R : Type*} [CommRing R] (p u : R) : R :=
  (u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4 - 1) + 3

/-- Exact polynomial difference identity `Phi_24(p) - r(u)` over any commutative ring. -/
theorem phi24_sub_r {R : Type*} [CommRing R] (p u : R) :
    phi24 p - bls24_r u =
      (p - u) * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4 - 1) := by
  unfold phi24 bls24_r
  ring

/-- **T-8880 target theorem `ECDLP.R414J0.H1`**: Hayashida-Hayasaka-Teruya cleared-denominator
hard-part factorization for BLS24 over any commutative ring `R`. -/
theorem H1 {R : Type*} [CommRing R] (p u : R)
    (hp : 3 * p = (u - 1) ^ 2 * bls24_r u + 3 * u) :
    3 * (p ^ 8 - p ^ 4 + 1) =
      bls24_r u * ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4 - 1) + 3) := by
  unfold bls24_r at hp ⊢
  linear_combination ((p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4 - 1)) * hp

/-- Equivalent form of `H1` written with `phi24`, `bls24_p3`, and `hht_factor`. -/
theorem H1_named {R : Type*} [CommRing R] (p u : R)
    (hp : 3 * p = bls24_p3 u) :
    3 * phi24 p = bls24_r u * hht_factor p u := by
  unfold phi24 hht_factor
  exact H1 p u hp

/-- Fully expanded form of `H1` with `bls24_r u` written out as `u^8 - u^4 + 1`. -/
theorem H1_expanded {R : Type*} [CommRing R] (p u : R)
    (hp : 3 * p = (u - 1) ^ 2 * (u ^ 8 - u ^ 4 + 1) + 3 * u) :
    3 * (p ^ 8 - p ^ 4 + 1) =
      (u ^ 8 - u ^ 4 + 1) *
        ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4 - 1) + 3) :=
  H1 p u hp

/-- Explicit base-`p` Frobenius expansion of the BLS24 HHT cofactor product
`(p + u) * (p^2 + u^2) * (p^4 + u^4 - 1)`. -/
theorem hht_base_p_expansion {R : Type*} [CommRing R] (p u : R) :
    (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4 - 1) =
      p ^ 7 + u * p ^ 6 + u ^ 2 * p ^ 5 + u ^ 3 * p ^ 4 +
        (u ^ 4 - 1) * p ^ 3 + u * (u ^ 4 - 1) * p ^ 2 +
        u ^ 2 * (u ^ 4 - 1) * p + u ^ 3 * (u ^ 4 - 1) := by
  ring

/-- Scaled `D = -3` CM norm identity for BLS24 over any commutative ring `R`. -/
theorem bls24_cm_norm_scaled {R : Type*} [CommRing R] (p u : R)
    (hp : 3 * p = bls24_p3 u) :
    4 * (3 * p) - 3 * (u + 1) ^ 2 = ((u - 1) * (2 * u ^ 4 - 1)) ^ 2 := by
  unfold bls24_p3 bls24_r at hp
  linear_combination 4 * hp

/-- Over `Int`, for any seed `u = 3 * k + 1` and exact BLS24 field parameter
`p = 3 * k^2 * r(u) + u`, the unscaled integer hard-part factorization holds directly
without the factor of `3`. -/
theorem bls24_int_exact_quotient (k : Int) :
    let u : Int := 3 * k + 1
    let p : Int := 3 * k ^ 2 * bls24_r u + u
    phi24 p =
      bls24_r u * (3 * k ^ 2 * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4 - 1) + 1) := by
  dsimp only
  have hp : 3 * (3 * k ^ 2 * bls24_r (3 * k + 1) + (3 * k + 1)) =
      (3 * k + 1 - 1) ^ 2 * bls24_r (3 * k + 1) + 3 * (3 * k + 1) := by
    ring
  have h3 := H1 (3 * k ^ 2 * bls24_r (3 * k + 1) + (3 * k + 1)) (3 * k + 1) hp
  have hmul :
      3 * phi24 (3 * k ^ 2 * bls24_r (3 * k + 1) + (3 * k + 1)) =
        3 * (bls24_r (3 * k + 1) *
          (3 * k ^ 2 *
            (3 * k ^ 2 * bls24_r (3 * k + 1) + (3 * k + 1) + (3 * k + 1)) *
            ((3 * k ^ 2 * bls24_r (3 * k + 1) + (3 * k + 1)) ^ 2 + (3 * k + 1) ^ 2) *
            ((3 * k ^ 2 * bls24_r (3 * k + 1) + (3 * k + 1)) ^ 4 + (3 * k + 1) ^ 4 - 1) + 1)) := by
    unfold phi24
    linear_combination h3
  exact mul_left_cancel₀ (by norm_num : (3 : Int) ≠ 0) hmul

/-- Over `Int`, for `u = 3 * k + 1`, `bls24_r u` divides `phi24 p` and `3` divides `hht_factor p u`. -/
theorem bls24_int_divisibility (k : Int) :
    let u : Int := 3 * k + 1
    let p : Int := 3 * k ^ 2 * bls24_r u + u
    bls24_r u ∣ phi24 p ∧ (3 : Int) ∣ hht_factor p u := by
  dsimp only
  refine ⟨⟨_, bls24_int_exact_quotient k⟩, ?_⟩
  refine ⟨3 * k ^ 2 * (3 * k ^ 2 * bls24_r (3 * k + 1) + (3 * k + 1) + (3 * k + 1)) *
      ((3 * k ^ 2 * bls24_r (3 * k + 1) + (3 * k + 1)) ^ 2 + (3 * k + 1) ^ 2) *
      ((3 * k ^ 2 * bls24_r (3 * k + 1) + (3 * k + 1)) ^ 4 + (3 * k + 1) ^ 4 - 1) + 1, ?_⟩
  unfold hht_factor
  ring

end ECDLP.R414J0
