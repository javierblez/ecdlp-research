import Mathlib.Tactic

/-!
# T-8793 (`ECDLP.R413J0.H1`): BLS12 Hayashida-Hayasaka-Teruya hard-part factorization

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R413J0`.

Proves over any commutative ring `R`:
1. The cyclotomic difference identity
   `(p^4 - p^2 + 1) - (u^4 - u^2 + 1) = (p - u) * (p + u) * (p^2 + u^2 - 1)`.
2. Target theorem `ECDLP.R413J0.H1`: whenever `3 * p = (u - 1)^2 * (u^4 - u^2 + 1) + 3 * u`,
   `3 * (p^4 - p^2 + 1) = (u^4 - u^2 + 1) * ((u - 1)^2 * (p + u) * (p^2 + u^2 - 1) + 3)`.
3. Expanded base-`p` polynomial form of the HHT hard-part numerator.
4. Cleared-denominator BLS12 `D = 3` CM norm equation
   `3 * (4 * (3 * p) - 3 * (u + 1)^2) = (u - 1)^2 * (2 * u^2 - 1)^2`.
5. Over `Int` for `u = 3 * k + 1` (`u ≡ 1 (mod 3)`), exact divisibility by `3`
   of the BLS12 prime numerator and HHT hard-part numerator, and exact integer
   divisibility `bls12R u ∣ phi12 p`.
-/

namespace ECDLP.R413J0

/-- BLS12 subgroup-order polynomial `r(u) = u^4 - u^2 + 1`. -/
def bls12R {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 4 - u ^ 2 + 1

/-- Twelfth cyclotomic polynomial `Phi_12(x) = x^4 - x^2 + 1`. -/
def phi12 {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 4 - x ^ 2 + 1

/-- Cleared-denominator Hayashida-Hayasaka-Teruya hard-part numerator
`(u - 1)^2 (p + u) (p^2 + u^2 - 1) + 3`. -/
def hhtHardNum {R : Type*} [CommRing R] (u p : R) : R :=
  (u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2 - 1) + 3

/-- Difference of twelfth cyclotomic values factors cleanly over any `CommRing R`. -/
theorem phi12_diff_factor {R : Type*} [CommRing R] (u p : R) :
    phi12 p - bls12R u = (p - u) * (p + u) * (p ^ 2 + u ^ 2 - 1) := by
  unfold phi12 bls12R
  ring

/-- **T-8793 target theorem `ECDLP.R413J0.H1`**:
Over any commutative ring `R` satisfying `3 * p = (u - 1)^2 * (u^4 - u^2 + 1) + 3 * u`,
the cleared-denominator HHT hard-part factorization holds identically:
`3 * (p^4 - p^2 + 1) = (u^4 - u^2 + 1) * ((u - 1)^2 * (p + u) * (p^2 + u^2 - 1) + 3)`. -/
theorem H1 {R : Type*} [CommRing R] (u p : R)
    (hp : 3 * p = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u) :
    3 * (p ^ 4 - p ^ 2 + 1) =
      (u ^ 4 - u ^ 2 + 1) * ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2 - 1) + 3) := by
  linear_combination (p + u) * (p ^ 2 + u ^ 2 - 1) * hp

/-- Named-definition wrapper for `H1` using `phi12`, `bls12R`, and `hhtHardNum`. -/
theorem hht_hard_part_factorization {R : Type*} [CommRing R] (u p : R)
    (hp : 3 * p = (u - 1) ^ 2 * bls12R u + 3 * u) :
    3 * phi12 p = bls12R u * hhtHardNum u p := by
  unfold phi12 bls12R hhtHardNum
  unfold bls12R at hp
  exact H1 u p hp

/-- Base-`p` polynomial expansion of `hhtHardNum u p`. -/
theorem hht_base_p_expansion {R : Type*} [CommRing R] (u p : R) :
    hhtHardNum u p =
      (u - 1) ^ 2 * (p ^ 3 + u * p ^ 2 + (u ^ 2 - 1) * p + u * (u ^ 2 - 1)) + 3 := by
  unfold hhtHardNum
  ring

/-- Cleared-denominator BLS12 `D = 3` CM norm identity over any `CommRing R`:
`4 * (3 * p) - 3 * (u + 1)^2 = (u - 1)^2 * (2 * u^2 - 1)^2`. -/
theorem bls12_cm_norm_cleared {R : Type*} [CommRing R] (u p : R)
    (hp : 3 * p = (u - 1) ^ 2 * bls12R u + 3 * u) :
    4 * (3 * p) - 3 * (u + 1) ^ 2 = (u - 1) ^ 2 * (2 * u ^ 2 - 1) ^ 2 := by
  unfold bls12R at hp
  linear_combination 4 * hp

/-- Over `Int`, when `u = 3 * k + 1` (`u ≡ 1 (mod 3)`), `p(u)` is an exact integer
with `3 * p = (u - 1)^2 * r(u) + 3 * u`, the HHT numerator is divisible by `3`,
and `Phi_12(p) = r(u) * (hhtHardNum u p / 3)`. -/
theorem bls12_int_exact_division (k : ℤ) :
    let u : ℤ := 3 * k + 1
    let r : ℤ := bls12R u
    let p : ℤ := 3 * k ^ 2 * r + u
    let e : ℤ := 3 * k ^ 2 * (p + u) * (p ^ 2 + u ^ 2 - 1) + 1
    3 * p = (u - 1) ^ 2 * r + 3 * u ∧
      hhtHardNum u p = 3 * e ∧
      phi12 p = r * e := by
  intro u r p e
  have hp : 3 * p = (u - 1) ^ 2 * r + 3 * u := by
    dsimp only [p, u]
    ring
  have he : hhtHardNum u p = 3 * e := by
    dsimp only [hhtHardNum, e, u]
    ring
  have hmul : 3 * phi12 p = 3 * (r * e) := by
    calc
      3 * phi12 p = r * hhtHardNum u p := hht_hard_part_factorization u p hp
      _ = r * (3 * e) := by rw [he]
      _ = 3 * (r * e) := by ring
  have hdiv : phi12 p = r * e := mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) hmul
  exact ⟨hp, he, hdiv⟩

end ECDLP.R413J0
