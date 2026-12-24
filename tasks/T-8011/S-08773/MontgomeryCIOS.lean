import Mathlib

/-!
# T-8011 companion: CIOS Montgomery REDC and conditional-subtraction algebra

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the integer-level
CIOS Montgomery multiplier facts used by the multi-limb secp256k1 / P-256 /
BLS12-381 verifier:

1. `cios_redc_div_radix`: exact CIOS division `R * montRedc p R t m = t + m p`;
2. `cios_redc_congruence`: `montRedc p R t m * R ≡ t (mod p)`;
3. `cios_pre_sub_range`: pre-subtraction output `u` satisfies `0 ≤ u < 2 p`
   when `0 ≤ t < p R` and `0 ≤ m < R`;
4. `cios_conditional_sub_range`: conditional subtraction `u - p` maps the
   upper half `[p, 2p)` into `[0, p)`;
5. `cios_conditional_sub_congruence`: conditional subtraction preserves the
   residue modulo `p`;
6. `cios_schoolbook_product`: exact two-limb convolution expansion
   `(a0 + a1 B)(b0 + b1 B) = a0 b0 + (a0 b1 + a1 b0) B + a1 b1 B^2`.
-/

namespace MontgomeryCIOS

/-- Integer quotient computed by CIOS after the n limb reduction rounds. -/
def montRedc (p R t m : ℤ) : ℤ :=
  (t + m * p) / R

/-- Conditional subtraction of `p` from a pre-subtraction accumulator in
`[0, 2p)`. -/
def condSub (p u : ℤ) : ℤ :=
  if u < p then u else u - p

/-- **Exact CIOS division**: if `R ∣ t + m p`, the accumulator quotient is
exact. -/
theorem cios_redc_div_radix (p R t m : ℤ) (hdiv : R ∣ t + m * p) :
    R * montRedc p R t m = t + m * p := by
  dsimp only [montRedc]
  exact Int.mul_ediv_cancel' hdiv

/-- **CIOS congruence**: the pre-subtraction quotient `u` satisfies
`u * R ≡ t (mod p)`. -/
theorem cios_redc_congruence (p R t m : ℤ) (hdiv : R ∣ t + m * p) :
    montRedc p R t m * R ≡ t [ZMOD p] := by
  rw [Int.modEq_iff_dvd]
  have h := cios_redc_div_radix p R t m hdiv
  have hsub : t - montRedc p R t m * R = -(m * p) := by
    rw [show montRedc p R t m * R = R * montRedc p R t m by ring]
    rw [h]
    ring
  rw [hsub]
  exact ⟨-m, by ring⟩

/-- **CIOS pre-subtraction range**: for `0 ≤ p`, `0 < R`, `0 ≤ t < p R`,
`0 ≤ m < R`, and `R ∣ t + m p`, the accumulator output satisfies
`0 ≤ u < 2 p`. -/
theorem cios_pre_sub_range (p R t m : ℤ) (hp : 0 ≤ p) (hR : 0 < R)
    (hdiv : R ∣ t + m * p) (ht0 : 0 ≤ t) (ht : t < p * R)
    (hm0 : 0 ≤ m) (hm : m < R) :
    0 ≤ montRedc p R t m ∧ montRedc p R t m < 2 * p := by
  have huR : R * montRedc p R t m = t + m * p :=
    cios_redc_div_radix p R t m hdiv
  have hp_pos : 0 < p := by
    by_contra hnonpos
    have hnonpos' : p ≤ 0 := le_of_not_gt hnonpos
    have hz : p * R ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnonpos' (le_of_lt hR)
    linarith
  have hmp_nonneg : 0 ≤ m * p := mul_nonneg hm0 hp
  have hlow : 0 ≤ R * montRedc p R t m := by
    rw [huR]
    linarith
  have hlow_u : 0 ≤ montRedc p R t m := by
    by_contra hneg
    have hneg' : montRedc p R t m < 0 := lt_of_not_ge hneg
    have : R * montRedc p R t m < 0 := mul_neg_of_pos_of_neg hR hneg'
    linarith
  have hmp_lt : m * p < R * p := mul_lt_mul_of_pos_right hm hp_pos
  have hupperR : R * montRedc p R t m < R * (2 * p) := by
    rw [huR]
    nlinarith
  have hupper : montRedc p R t m < 2 * p := by
    by_contra hge
    have hle : 2 * p ≤ montRedc p R t m := le_of_not_gt hge
    have : R * (2 * p) ≤ R * montRedc p R t m :=
      mul_le_mul_of_nonneg_left hle (le_of_lt hR)
    linarith
  exact ⟨hlow_u, hupper⟩

/-- **Conditional subtraction range**: if `0 ≤ p` and `p ≤ u < 2p`, then
`0 ≤ condSub p u < p`. -/
theorem cios_conditional_sub_range (p u : ℤ)
    (hu0 : p ≤ u) (hu1 : u < 2 * p) :
    0 ≤ condSub p u ∧ condSub p u < p := by
  dsimp only [condSub]
  split_ifs with h
  · linarith
  · exact ⟨by linarith, by linarith⟩

/-- **Conditional subtraction congruence**: `condSub p u ≡ u (mod p)` for
every `u` and `p`. -/
theorem cios_conditional_sub_congruence (p u : ℤ) :
    condSub p u ≡ u [ZMOD p] := by
  dsimp only [condSub]
  split_ifs with h
  · exact Int.ModEq.refl u
  · rw [Int.modEq_iff_dvd]
    exact ⟨1, by ring⟩

/-- **Two-limb schoolbook convolution**: expanding two base-`B` limbs gives
`(a0 + a1 B)(b0 + b1 B) = a0 b0 + (a0 b1 + a1 b0) B + a1 b1 B^2`. -/
theorem cios_schoolbook_product (a0 a1 b0 b1 B : ℤ) :
    (a0 + a1 * B) * (b0 + b1 * B) =
      a0 * b0 + (a0 * b1 + a1 * b0) * B + a1 * b1 * B ^ 2 := by
  ring

end MontgomeryCIOS
