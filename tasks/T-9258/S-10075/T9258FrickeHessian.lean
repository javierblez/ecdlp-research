import Mathlib.Tactic

/-!
# T-9258 (`ECDLP.R401.H3`): X_0(3) Fricke involution and Hessian specialization

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.

For the X_0(3) Fricke coordinates
`j1(tau) = (tau+27)*(tau+3)^3/tau` and
`j2(tau) = (tau+27)*(tau+243)^3/tau^3`, we prove the homogeneous Fricke
swap identities for `tau -> 729/tau`, the field-level swap
`j1(729/tau)=j2(tau), j2(729/tau)=j1(tau)`, and the Hessian specialization
`tau = 27/(d^3 - 1)` giving
`j1(tau) = 27*d^3*(d^3+8)^3/(d^3-1)^3 = j(H_d)`.
-/

namespace ECDLP.R401

/-- First `X_0(3)` Fricke j-coordinate `j1(tau) = (tau+27)*(tau+3)^3/tau`. -/
def frickeJ1 {K : Type*} [Field K] (tau : K) : K :=
  (tau + 27) * (tau + 3) ^ 3 / tau

/-- Second `X_0(3)` Fricke j-coordinate
`j2(tau) = (tau+27)*(tau+243)^3/tau^3`. -/
def frickeJ2 {K : Type*} [Field K] (tau : K) : K :=
  (tau + 27) * (tau + 243) ^ 3 / tau ^ 3

/-- Hessian j-invariant `j(H_d) = 27*d^3*(d^3+8)^3/(d^3-1)^3`. -/
def hessianJ {K : Type*} [Field K] (d : K) : K :=
  27 * d ^ 3 * (d ^ 3 + 8) ^ 3 / (d ^ 3 - 1) ^ 3

/-- **`ECDLP.R401.H3`**: over any commutative ring:
1. homogeneous Fricke swap identity
   `(729 v + 27 u)*(729 v + 3 u)^3 = 729*(u+27 v)*(u+243 v)^3`;
2. homogeneous Fricke swap identity
   `(729 v + 27 u)*(729 v + 243 u)^3 = 729^3*(u+27 v)*(u+3 v)^3`;
3. cleared-denominator Hessian specialization: for any `d, tau` with
   `(d^3 - 1)*tau = 27`,
   `(d^3 - 1)^3 * ((tau+27)*(tau+3)^3) = tau * (27*d^3*(d^3+8)^3)`. -/
theorem H3 {R : Type*} [CommRing R] :
    (∀ u v : R,
      (729 * v + 27 * u) * (729 * v + 3 * u) ^ 3 =
        729 * (u + 27 * v) * (u + 243 * v) ^ 3) ∧
    (∀ u v : R,
      (729 * v + 27 * u) * (729 * v + 243 * u) ^ 3 =
        729 ^ 3 * (u + 27 * v) * (u + 3 * v) ^ 3) ∧
    (∀ d tau : R,
      (d ^ 3 - 1) * tau = 27 →
        (d ^ 3 - 1) ^ 3 * ((tau + 27) * (tau + 3) ^ 3) =
          tau * (27 * d ^ 3 * (d ^ 3 + 8) ^ 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    ring
  · intro u v
    ring
  · intro d tau h
    let s : R := d ^ 3 - 1
    have hd0 : d ^ 3 - 1 = s := by dsimp [s]
    have hd1 : d ^ 3 = s + 1 := by dsimp [s]; ring
    have hd9 : s + 1 + 8 = s + 9 := by ring
    have hs : s * tau - 27 = 0 := by
      have h' : (d ^ 3 - 1) * tau - 27 = 0 := sub_eq_zero.mpr h
      rw [hd0] at h'
      exact h'
    rw [hd0, hd1, hd9]
    linear_combination
      (-(27 * s ^ 3 - s ^ 2 * tau ^ 3 - 36 * s ^ 2 * tau ^ 2 -
        270 * s ^ 2 * tau - 27 * s * tau ^ 2 - 972 * s * tau -
        729 * tau)) * hs

/-- Field-level Fricke swap: under `tau -> 729/tau` (over a `CharZero`
field, `tau != 0`), the two `X_0(3)` j-coordinates swap. -/
theorem H3_fricke_swap {K : Type*} [Field K] [CharZero K]
    (tau : K) (htau : tau ≠ 0) :
    frickeJ1 (729 / tau) = frickeJ2 tau ∧
    frickeJ2 (729 / tau) = frickeJ1 tau := by
  have h729 : (729 : K) ≠ 0 := by norm_num
  constructor
  · unfold frickeJ1 frickeJ2
    field_simp [htau, h729]
    ring
  · unfold frickeJ1 frickeJ2
    field_simp [htau, h729]
    ring

/-- Field-level Hessian specialization: with `tau = 27/(d^3 - 1)` and
`d^3 != 1`, `j1(tau) = 27*d^3*(d^3+8)^3/(d^3-1)^3 = j(H_d)`. -/
theorem H3_hessian_specialization {K : Type*} [Field K] (d : K)
    (hd : d ^ 3 - 1 ≠ 0) :
    frickeJ1 (27 / (d ^ 3 - 1)) = hessianJ d := by
  unfold frickeJ1 hessianJ
  by_cases h27 : (27 : K) = 0
  · simp [h27]
  · have htau : (27 / (d ^ 3 - 1)) ≠ 0 := div_ne_zero h27 hd
    field_simp [hd, h27, htau]
    ring

end ECDLP.R401
