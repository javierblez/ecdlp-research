import Mathlib.Tactic

/-!
# Frobenius Characteristic Polynomial & Power Tower in `ℤ[π]` for `j = 0` Curves (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact quotient-ring algebra
`ℤ[π] / (π^2 - t*π + p)` representing the Frobenius endomorphism of an
ordinary elliptic curve over `F_p` (`T-0104`):

1. `frob_char_norm_orders`: for `f(X) = X^2 - t*X + p`, `f(1) = p + 1 - t` (`#E(F_p)`)
   and `f(-1) = p + 1 + t` (`#E'(F_p)`).
2. `frob_char_sq_reduce`: `π^2 = t*π - p` yields exact `π^3 = (t^2 - p)*π - t*p`
   and `π^4 = (t^3 - 2*t*p)*π - (t^2 - p)*p` modulo `π^2 - t*π + p`.
3. `frob_char_trace_norm_pair`: conjugate `π_bar = t - π` satisfies
   `π + π_bar = t` and `π * π_bar = p` modulo `π^2 - t*π + p`.
4. `frob_char_elem_norm`: norm of `u + v*π` equals `u^2 + t*u*v + p*v^2`,
   specializing at `(u, v) = (-1, 1)` to `1 - t + p = #E(F_p)`.
5. `frob_char_cm_d3_split`: under the `j = 0` CM equation `4*p - t^2 = 3*v^2`,
   the shifted element `(2*π - t)` satisfies `(2*π - t)^2 = -3*v^2` (explicit
   embedding of `√(-3)` into `End(E)`!).
6. `frob_char_order_div_frob_minus_one`: `p + 1 - t` equals `-(π - 1)*(π_bar - 1)`
   identically (Wait: `(1 - π)*(1 - π_bar) = p + 1 - t`!).
-/

namespace J0FrobeniusCharPoly

/-- Characteristic polynomial `X^2 - t*X + p`. -/
def charP {R : Type*} [CommRing R] (p t X : R) : R :=
  X ^ 2 - t * X + p

/-- **1. Evaluation at `±1` gives exact curve and twist cardinalities**. -/
theorem frob_char_norm_orders {R : Type*} [CommRing R] (p t : R) :
    charP p t 1 = p + 1 - t ∧ charP p t (-1) = p + 1 + t := by
  unfold charP
  constructor <;> ring

/-- **2. Exact Frobenius power reduction** for `π^3` and `π^4` from `π^2 = t*π - p`. -/
theorem frob_char_sq_reduce {R : Type*} [CommRing R] {p t π : R}
    (hπ : charP p t π = 0) :
    π ^ 3 = (t ^ 2 - p) * π - t * p ∧
      π ^ 4 = (t ^ 3 - 2 * t * p) * π - (t ^ 2 - p) * p := by
  unfold charP at hπ
  constructor
  · linear_combination (π + t) * hπ
  · linear_combination (π ^ 2 + t * π + (t ^ 2 - p)) * hπ

/-- **3. Conjugate Frobenius `π_bar = t - π`** obeys exact trace and norm laws. -/
theorem frob_char_trace_norm_pair {R : Type*} [CommRing R] {p t π : R}
    (hπ : charP p t π = 0) :
    π + (t - π) = t ∧ π * (t - π) = p := by
  unfold charP at hπ
  constructor
  · ring
  · linear_combination -hπ

/-- **4. Norm form on `ℤ[π]`**: `N(u + v*π) = u^2 + t*u*v + p*v^2`, giving `#E(F_p)` at `(-1, 1)`. -/
theorem frob_char_elem_norm {R : Type*} [CommRing R] {p t π : R}
    (hπ : charP p t π = 0) (u v : R) :
    (u + v * π) * (u + v * (t - π)) = u ^ 2 + t * u * v + p * v ^ 2 ∧
      (-1 : R) ^ 2 + t * (-1) * 1 + p * 1 ^ 2 = p + 1 - t := by
  unfold charP at hπ
  constructor
  · linear_combination -(v ^ 2) * hπ
  · ring

/-- **5. Explicit `√(-3)` embedding into `End(E)`** under `j = 0` CM equation `4*p - t^2 = 3*v^2`. -/
theorem frob_char_cm_d3_split {R : Type*} [CommRing R] {p t v π : R}
    (hπ : charP p t π = 0) (hcm : 4 * p - t ^ 2 = 3 * v ^ 2) :
    (2 * π - t) ^ 2 = -3 * v ^ 2 := by
  unfold charP at hπ
  linear_combination 4 * hπ - hcm

/-- **6. Factorization of `#E(F_p)` in `ℤ[π]`**: `(1 - π)*(1 - (t - π)) = p + 1 - t`. -/
theorem frob_char_order_div_frob_minus_one {R : Type*} [CommRing R] {p t π : R}
    (hπ : charP p t π = 0) :
    (1 - π) * (1 - (t - π)) = p + 1 - t := by
  unfold charP at hπ
  linear_combination -hπ

end J0FrobeniusCharPoly