import Mathlib.Tactic

/-!
# T-8092: Negation-Map (`2`-Orbit) & `j = 0` CM (`6`-Orbit) Pollard's Rho Search-Space Reduction Bounds

Standalone Lean 4 formalization in namespace `ECDLP.R349` (zero `sorry`,
standard axioms only, no `native_decide`, `#` commands, or custom syntax):

1. `ECDLP.R349.H3`:
   - for odd order `r = 2 * n + 1`, negation-map quotienting satisfies
     `2 * d ^ 2 ≥ r - 1 ↔ d ^ 2 ≥ n`, and
   - for `r = 6 * m + 1` (`j = 0` CM curves), `6`-orbit quotienting satisfies
     `6 * d ^ 2 ≥ r - 1 ↔ d ^ 2 ≥ m`.
2. `ECDLP.R349.orbit_k_reduction_general`: general `k`-orbit quotient bound
   `k * d ^ 2 ≥ r - 1 ↔ d ^ 2 ≥ q` for any `k ≥ 1` and `r = k * q + 1`.
3. `ECDLP.R349.j0_six_orbit_generator`: over any `CommRing R` with
   `lam ^ 2 + lam + 1 = 0`, the `j = 0` automorphism scalar `ζ = -lam`
   satisfies `ζ ^ 6 = 1` and `ζ ^ 3 = -1` (generating the `6`-element orbit
   `{±1, ±lam, ±lam^2}`).
4. `ECDLP.R349.fruitless_two_cycle_algebra`: in any `AddCommGroup E`,
   `-(X + M) + M = -X`, establishing the algebraic mechanism of fruitless
   `2`-cycles in negation-map Pollard's rho walks.
5. `ECDLP.R349.curve_18bit_j0_params`: concrete certification of `y^2 = x^3 + 7`
   over `p = 261451` with `r = 261523 = 2 * 130761 + 1 = 6 * 43587 + 1`.
-/

namespace ECDLP.R349

/-- **`ECDLP.R349.H3`**: Negation-map (`2`-orbit) and `j = 0` CM (`6`-orbit)
search-space reduction bounds:
- if `r = 2 * n + 1`, then `2 * d ^ 2 ≥ r - 1 ↔ d ^ 2 ≥ n`;
- if `r = 6 * m + 1`, then `6 * d ^ 2 ≥ r - 1 ↔ d ^ 2 ≥ m`. -/
theorem H3 (r n m d : ℕ) :
    (r = 2 * n + 1 → (2 * d ^ 2 ≥ r - 1 ↔ d ^ 2 ≥ n)) ∧
    (r = 6 * m + 1 → (6 * d ^ 2 ≥ r - 1 ↔ d ^ 2 ≥ m)) := by
  constructor
  · intro hr
    omega
  · intro hr
    omega

/-- **General `k`-orbit quotient reduction bound**:
for any orbit size `k ≥ 1` and `r = k * q + 1`,
`k * d ^ 2 ≥ r - 1 ↔ d ^ 2 ≥ q`. -/
theorem orbit_k_reduction_general (k q r d : ℕ) (hk : 1 ≤ k)
    (hr : r = k * q + 1) :
    k * d ^ 2 ≥ r - 1 ↔ d ^ 2 ≥ q := by
  have hsub : r - 1 = k * q := by omega
  rw [hsub]
  constructor
  · intro h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  · intro h
    exact Nat.mul_le_mul_left k h

/-- **`j = 0` CM `6`-orbit automorphism generator**:
if `lam ^ 2 + lam + 1 = 0` in a commutative ring `R`, then `(-lam) ^ 3 = -1`
and `(-lam) ^ 6 = 1`, generating the `6`-orbit `{±1, ±lam, ±lam^2}`. -/
theorem j0_six_orbit_generator {R : Type*} [CommRing R] (lam : R)
    (hlam : lam ^ 2 + lam + 1 = 0) :
    (-lam) ^ 3 = -1 ∧ (-lam) ^ 6 = 1 := by
  have h3 : lam ^ 3 = 1 := by
    linear_combination (lam - 1) * hlam
  constructor
  · calc
      (-lam) ^ 3 = -(lam ^ 3) := by ring
      _ = -1 := by rw [h3]
  · calc
      (-lam) ^ 6 = (lam ^ 3) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [h3]
      _ = 1 := by ring

/-- **Algebraic mechanism of fruitless `2`-cycles under negation-map walks**:
if `Y = -(X + M)` and the next step adds the same branch `M`, then
`Y + M = -X`, which canonicalizes back to `X`. -/
theorem fruitless_two_cycle_algebra {E : Type*} [AddCommGroup E] (X M : E) :
    -(X + M) + M = -X := by
  abel

/-- Concrete certification of the 18-bit `j = 0` prime-order curve used in
`verify_t8092.py`: `p = 261451`, `r = 261523 = 2 * 130761 + 1 = 6 * 43587 + 1`,
Cornacchia `4 * p = (-71)^2 + 3 * 589^2`, and `G = (5, 249525)` on `y^2 = x^3 + 7`. -/
theorem curve_18bit_j0_params :
    let p : ℤ := 261451
    let r : ℤ := 261523
    let t : ℤ := -71
    let v : ℤ := 589
    r = 2 * 130761 + 1 ∧
    r = 6 * 43587 + 1 ∧
    p + 1 - t = r ∧
    4 * p = t ^ 2 + 3 * v ^ 2 ∧
    (249525 ^ 2 - (5 ^ 3 + 7)) % p = 0 := by
  decide

end ECDLP.R349
