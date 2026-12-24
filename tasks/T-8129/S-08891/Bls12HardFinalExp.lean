import Mathlib.Tactic

/-!
# T-8129: BLS12 hard-part final exponentiation divisibility and `r(z) ≡ 1 (mod 3)`

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R385J0` proving:
1. `ECDLP.R385J0.H1`: for `r = z^4 - z^2 + 1` and `p = z + q * r`,
   - exact hard-part factorization:
     `p^4 - p^2 + 1 = r * (1 + q * (4 * z^3 - 2 * z + (6 * z^2 - 1) * q * r + 4 * z * q^2 * r^2 + q^3 * r^3))`,
   - universal divisibility `3 ∣ (z^4 - z^2)` for all `z : ℤ`,
   - universal congruence `r ≡ 1 [ZMOD 3]`.
2. `ECDLP.R385J0.bls12_r_dvd_p12_sub_one`: `r ∣ (p^4 - p^2 + 1)` and `r ∣ (p^12 - 1)`.
3. `ECDLP.R385J0.bls12_hht_hard_part_identity`: the Hayashida–Hayasaka–Teruya (2020)
   polynomial identity `3 * (p^4 - p^2 + 1) = r * ((z - 1)^2 * (z + p) * (z^2 + p^2 - 1) + 3)`
   whenever `3 * p = (z - 1)^2 * r + 3 * z`.
4. `ECDLP.R385J0.bls12_hard_quotient_coprime_to_r`: shows the hard-part quotient `Q` satisfies
   `Q ≡ 1 + q * (4 * z^3 - 2 * z) [ZMOD r]`.
5. `ECDLP.R385J0.bls12_381_377_seed_mod3`: concrete axiom-free check for BLS12-381
   (`z = -0xd201000000010000`) and BLS12-377 (`z = 9586122913090633729`).
-/

namespace ECDLP.R385J0

/-- **T-8129 target theorem `ECDLP.R385J0.H1`**:
For `r = z^4 - z^2 + 1` and `p = z + q * r`:
1. `p^4 - p^2 + 1 = r * (1 + q * (4 * z^3 - 2 * z + (6 * z^2 - 1) * q * r + 4 * z * q^2 * r^2 + q^3 * r^3))`,
2. `3 ∣ (z^4 - z^2)` for all `z : ℤ`,
3. `r ≡ 1 [ZMOD 3]`. -/
theorem H1 (z q : ℤ) :
    let r : ℤ := z ^ 4 - z ^ 2 + 1
    let p : ℤ := z + q * r
    let Q : ℤ := 1 + q * (4 * z ^ 3 - 2 * z + (6 * z ^ 2 - 1) * q * r +
      4 * z * q ^ 2 * r ^ 2 + q ^ 3 * r ^ 3)
    p ^ 4 - p ^ 2 + 1 = r * Q ∧
    3 ∣ (z ^ 4 - z ^ 2) ∧
    r ≡ 1 [ZMOD 3] := by
  intro r p Q
  have hfact : p ^ 4 - p ^ 2 + 1 = r * Q := by
    dsimp only [r, p, Q]
    ring
  have hdvd3 : 3 ∣ (z ^ 4 - z ^ 2) := by
    have hcases : ∃ k : ℤ, z = 3 * k ∨ z = 3 * k + 1 ∨ z = 3 * k + 2 := ⟨z / 3, by omega⟩
    rcases hcases with ⟨k, rfl | rfl | rfl⟩
    · exact ⟨27 * k ^ 4 - 3 * k ^ 2, by ring⟩
    · exact ⟨27 * k ^ 4 + 36 * k ^ 3 + 15 * k ^ 2 + 2 * k, by ring⟩
    · exact ⟨27 * k ^ 4 + 72 * k ^ 3 + 69 * k ^ 2 + 28 * k + 4, by ring⟩
  have hmod3 : r ≡ 1 [ZMOD 3] := by
    rw [Int.modEq_iff_dvd]
    have hsub : (1 : ℤ) - r = -(z ^ 4 - z ^ 2) := by dsimp only [r]; ring
    rw [hsub]
    exact dvd_neg.mpr hdvd3
  exact ⟨hfact, hdvd3, hmod3⟩

/-- Cyclotomic divisibility `r ∣ (p^4 - p^2 + 1)` and `r ∣ (p^12 - 1)` for BLS12 curves. -/
theorem bls12_r_dvd_p12_sub_one (z q : ℤ) :
    let r : ℤ := z ^ 4 - z ^ 2 + 1
    let p : ℤ := z + q * r
    r ∣ (p ^ 4 - p ^ 2 + 1) ∧ r ∣ (p ^ 12 - 1) := by
  intro r p
  have hH1 := H1 z q
  have hr_phi : r ∣ (p ^ 4 - p ^ 2 + 1) := ⟨_, hH1.1⟩
  have hcyc : p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) := by ring
  refine ⟨hr_phi, ?_⟩
  rw [hcyc]
  exact dvd_mul_of_dvd_right hr_phi _

/-- Hayashida–Hayasaka–Teruya (2020) fast BLS12 hard-part identity:
whenever `3 * p = (z - 1)^2 * r + 3 * z` (with `r = z^4 - z^2 + 1`),
`3 * (p^4 - p^2 + 1) = r * ((z - 1)^2 * (z + p) * (z^2 + p^2 - 1) + 3)`. -/
theorem bls12_hht_hard_part_identity (z p : ℤ)
    (hp : 3 * p = (z - 1) ^ 2 * (z ^ 4 - z ^ 2 + 1) + 3 * z) :
    let r : ℤ := z ^ 4 - z ^ 2 + 1
    3 * (p ^ 4 - p ^ 2 + 1) = r * ((z - 1) ^ 2 * (z + p) * (z ^ 2 + p ^ 2 - 1) + 3) := by
  dsimp only
  linear_combination (p + z) * (p ^ 2 + z ^ 2 - 1) * hp

/-- Residue of the hard-part quotient modulo `r`:
`Q ≡ 1 + q * (4 * z^3 - 2 * z) [ZMOD r]`. -/
theorem bls12_hard_quotient_mod_r (z q : ℤ) :
    let r : ℤ := z ^ 4 - z ^ 2 + 1
    let Q : ℤ := 1 + q * (4 * z ^ 3 - 2 * z + (6 * z ^ 2 - 1) * q * r +
      4 * z * q ^ 2 * r ^ 2 + q ^ 3 * r ^ 3)
    Q ≡ 1 + q * (4 * z ^ 3 - 2 * z) [ZMOD r] := by
  intro r Q
  rw [Int.modEq_iff_dvd]
  refine ⟨-(q ^ 2 * ((6 * z ^ 2 - 1) + 4 * z * q * r + q ^ 2 * r ^ 2)), ?_⟩
  dsimp only [Q]
  ring

/-- Concrete axiom-free seed verification for BLS12-381 (`z = -0xd201000000010000`)
and BLS12-377 (`z = 9586122913090633729`): both satisfy `z % 3 = 1`, `3 ∣ (z - 1)^2`,
and `(z^4 - z^2 + 1) % 3 = 1`. -/
theorem bls12_381_377_seed_mod3 :
    let z381 : ℤ := -15132376222941642752
    let z377 : ℤ := 9586122913090633729
    z381 % 3 = 1 ∧ (z381 - 1) ^ 2 % 3 = 0 ∧ (z381 ^ 4 - z381 ^ 2 + 1) % 3 = 1 ∧
    z377 % 3 = 1 ∧ (z377 - 1) ^ 2 % 3 = 0 ∧ (z377 ^ 4 - z377 ^ 2 + 1) % 3 = 1 := by
  decide

end ECDLP.R385J0
