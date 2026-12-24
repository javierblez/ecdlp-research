import Mathlib

/-!
# T-8010 companion: Montgomery REDC divisibility, range, domain multiplication, and exit round-trip

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the integer-level
algebra of Montgomery REDC:

Given modulus `p`, Montgomery radix `R`, input `t`, and quotient `m`,
`montRedc p R t m = (t + m * p) / R` is exact whenever `R ∣ t + m * p`.

1. `mont_redc_div_R`: exact division `R * montRedc p R t m = t + m * p`;
2. `mont_redc_mod_p`: `montRedc p R t m * R ≡ t (mod p)`;
3. `mont_redc_range`: if `0 ≤ t < p R` and `0 ≤ m < R`, then
   `0 ≤ montRedc p R t m < 2 p`;
4. `mont_domain_mul_correct`: Montgomery-domain multiplication preserves the
   Montgomery form: if `t = aBar bBar`, `aBar ≡ a R`, `bBar ≡ b R`, and
   `R RInv ≡ 1 (mod p)`, then `montRedc p R t m ≡ a b R (mod p)`;
5. `mont_exit_roundtrip`: exact conversion out of Montgomery form,
   `p ∣ (aBar - a R) -> p ∣ (u R - aBar) -> p ∣ (R RInv - 1) -> p ∣ (u - a)`.
-/

namespace MontgomeryREDC

/-- Integer Montgomery REDC: divide `t + m * p` by the radix `R`. -/
def montRedc (p R t m : ℤ) : ℤ :=
  (t + m * p) / R

/-- Cancellation lemma: if `p ∣ R * x` and `R * RInv ≡ 1 (mod p)`, then
`p ∣ x`. -/
theorem dvd_of_dvd_mul_of_Rinv {p R RInv x : ℤ}
    (hRx : p ∣ R * x) (hRinv : p ∣ R * RInv - 1) : p ∣ x := by
  rcases hRx with ⟨k, hk⟩
  rcases hRinv with ⟨l, hl⟩
  refine ⟨RInv * k - l * x, ?_⟩
  have hRinvEq : R * RInv = 1 + l * p := by linear_combination hl
  have hEq : x + l * p * x = p * (RInv * k) := by
    calc
      x + l * p * x = (1 + l * p) * x := by ring
      _ = (R * RInv) * x := by rw [hRinvEq]
      _ = RInv * (R * x) := by ring
      _ = RInv * (p * k) := by rw [hk]
      _ = p * (RInv * k) := by ring
  linear_combination hEq

/-- **Exact REDC division**: when `R ∣ t + m p`, `R * montRedc p R t m = t + m p`. -/
theorem mont_redc_div_R (p R t m : ℤ) (hdiv : R ∣ t + m * p) :
    R * montRedc p R t m = t + m * p := by
  dsimp only [montRedc]
  exact Int.mul_ediv_cancel' hdiv

/-- **REDC congruence modulo `p`**: `R * montRedc p R t m ≡ t (mod p)`. -/
theorem mont_redc_mod_p (p R t m : ℤ) (hdiv : R ∣ t + m * p) :
    montRedc p R t m * R ≡ t [ZMOD p] := by
  rw [Int.modEq_iff_dvd]
  have h := mont_redc_div_R p R t m hdiv
  have hsub : t - montRedc p R t m * R = -(m * p) := by
    rw [show montRedc p R t m * R = R * montRedc p R t m by ring]
    rw [h]
    ring
  rw [hsub]
  exact ⟨-m, by ring⟩

/-- **REDC range bound**: if `0 ≤ p`, `0 < R`, `0 ≤ t < p R`, `0 ≤ m < R`, and
`R ∣ t + m p`, then `0 ≤ montRedc p R t m < 2 p`. -/
theorem mont_redc_range (p R t m : ℤ) (hp : 0 ≤ p) (hR : 0 < R)
    (hdiv : R ∣ t + m * p) (ht0 : 0 ≤ t) (ht : t < p * R)
    (hm0 : 0 ≤ m) (hm : m < R) :
    0 ≤ montRedc p R t m ∧ montRedc p R t m < 2 * p := by
  have huR : R * montRedc p R t m = t + m * p :=
    mont_redc_div_R p R t m hdiv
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

/-- **Montgomery-domain multiplication correctness**: if `t = aBar * bBar`,
`aBar ≡ a R`, `bBar ≡ b R`, and `R * RInv ≡ 1 (mod p)`, then
`montRedc p R t m ≡ a * b * R (mod p)`. -/
theorem mont_domain_mul_correct (p R RInv t m aBar bBar a b : ℤ)
    (hdiv : R ∣ t + m * p)
    (ht : t = aBar * bBar)
    (ha : p ∣ (aBar - a * R))
    (hb : p ∣ (bBar - b * R))
    (hRinv : p ∣ (R * RInv - 1)) :
    p ∣ (montRedc p R t m - a * b * R) := by
  have huR : R * montRedc p R t m = t + m * p :=
    mont_redc_div_R p R t m hdiv
  have hlin :
      R * (montRedc p R t m - a * b * R) =
        m * p + (aBar - a * R) * bBar + (a * R) * (bBar - b * R) := by
    rw [mul_sub, huR, ht]
    ring
  have hd1 : p ∣ m * p := ⟨m, by ring⟩
  have hd2 : p ∣ (aBar - a * R) * bBar :=
    dvd_mul_of_dvd_left ha bBar
  have hd3 : p ∣ (a * R) * (bBar - b * R) :=
    dvd_mul_of_dvd_right hb (a * R)
  have hsum : p ∣ R * (montRedc p R t m - a * b * R) := by
    rw [hlin]
    exact Int.dvd_add (Int.dvd_add hd1 hd2) hd3
  exact dvd_of_dvd_mul_of_Rinv hsum hRinv

/-- **Exact exit from Montgomery form**: if `aBar ≡ a R`, `u R ≡ aBar`, and
`R RInv ≡ 1 (mod p)`, then `u ≡ a (mod p)`. -/
theorem mont_exit_roundtrip (p R RInv a aBar u : ℤ)
    (ha : p ∣ (aBar - a * R))
    (hu : p ∣ (u * R - aBar))
    (hRinv : p ∣ (R * RInv - 1)) :
    p ∣ (u - a) := by
  have hsum : p ∣ (aBar - a * R) + (u * R - aBar) :=
    Int.dvd_add ha hu
  have hRprod : p ∣ R * (u - a) := by
    have hEq : (aBar - a * R) + (u * R - aBar) = R * (u - a) := by ring
    rwa [hEq] at hsum
  exact dvd_of_dvd_mul_of_Rinv hRprod hRinv

/-- Exit-roundtrip for `REDC(aBar * 1)` specifically: if `u = montRedc p R aBar m`
is exact (`R ∣ aBar + m p`) and `aBar ≡ a R`, then `u ≡ a (mod p)`. -/
theorem mont_exit_redc_mul_one (p R RInv a aBar m : ℤ)
    (hdiv : R ∣ aBar + m * p)
    (ha : p ∣ (aBar - a * R))
    (hRinv : p ∣ (R * RInv - 1)) :
    p ∣ (montRedc p R aBar m - a) := by
  have hexit := mont_exit_roundtrip p R RInv a aBar (montRedc p R aBar m) ha
  have hu : p ∣ (montRedc p R aBar m * R - aBar) := by
    have h := mont_redc_div_R p R aBar m hdiv
    refine ⟨m, ?_⟩
    rw [show montRedc p R aBar m * R = R * montRedc p R aBar m by ring]
    rw [h]
    ring
  exact hexit hu hRinv

end MontgomeryREDC
