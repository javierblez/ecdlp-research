import Mathlib.Tactic

/-!
# T-8087: Easy-Part Final Exponentiation Factorization & `p^6`-Frobenius Inversion on `j = 0`, `k = 12` Curves

Standalone Lean 4 formalization in namespace `ECDLP.R382J0` (zero `sorry`,
standard axioms only, no `native_decide`, `#` commands, or custom syntax):

1. `ECDLP.R382J0.H1`: for all `p : ℤ`,
   - `p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1)`,
   - `p ^ 6 + 1 = (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1)`, and
   - `(p ^ 4 - p ^ 2 + 1) ∣ (p ^ 6 + 1)`.
2. `ECDLP.R382J0.frobenius_p6_acts_as_inversion`: in any `CommGroup G`
   (e.g. `F_{p^12}ˣ`), if `g ^ (p ^ 4 - p ^ 2 + 1) = 1` (i.e. `g ∈ G_{Φ₁₂}`),
   then `g ^ (p ^ 6) = g⁻¹` (`p^6`-Frobenius conjugation is inversion).
3. `ECDLP.R382J0.easy_part_lands_in_cyclotomic`: if `f ^ (p ^ 12 - 1) = 1`, then
   after the easy part `g = f ^ ((p ^ 6 - 1) * (p ^ 2 + 1))`, we have both
   `g ^ (p ^ 4 - p ^ 2 + 1) = 1` and `g ^ (p ^ 6) = g⁻¹`.
4. `ECDLP.R382J0.bn_phi12_div`: universal BN-family proof that for all `u : ℤ`,
   `r(u) = 36u^4 + 36u^3 + 18u^2 + 6u + 1` divides `Φ₁₂(p(u)) = p(u)^4 - p(u)^2 + 1`.
5. `ECDLP.R382J0.bls12_phi12_div_scaled`: universal BLS12-family proof that for
   all `z : ℤ`, `r(z) = z^4 - z^2 + 1` divides `(3p)^4 - 9(3p)^2 + 81 = 81 Φ₁₂(p)`.
-/

namespace ECDLP.R382J0

/-- **`ECDLP.R382J0.H1`**: Easy-part final exponentiation factorization and
cyclotomic divisibility for all `p : ℤ`:
`p^12 - 1 = (p^6 - 1)(p^2 + 1)(p^4 - p^2 + 1)`,
`p^6 + 1 = (p^2 + 1)(p^4 - p^2 + 1)`, and
`Φ₁₂(p) = (p^4 - p^2 + 1) ∣ (p^6 + 1)`. -/
theorem H1 (p : ℤ) :
    p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) ∧
    p ^ 6 + 1 = (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) ∧
    (p ^ 4 - p ^ 2 + 1) ∣ (p ^ 6 + 1) := by
  refine ⟨by ring, by ring, ?_⟩
  exact ⟨p ^ 2 + 1, by ring⟩

/-- **`p^6`-Frobenius acts as inversion on `G_{Φ₁₂}`**:
in any commutative group `G` (modeling `𝔽_{p^{12}}ˣ`), any element `g`
annihilated by `Φ₁₂(p) = p^4 - p^2 + 1` satisfies `g ^ (p ^ 6) = g⁻¹`. -/
theorem frobenius_p6_acts_as_inversion {G : Type*} [CommGroup G]
    (p : ℤ) (g : G) (hcyc : g ^ (p ^ 4 - p ^ 2 + 1) = 1) :
    g ^ (p ^ 6) = g⁻¹ := by
  have hfac : p ^ 6 + 1 = (p ^ 4 - p ^ 2 + 1) * (p ^ 2 + 1) := by ring
  have h1 : g ^ (p ^ 6 + 1) = 1 := by
    rw [hfac, zpow_mul, hcyc, one_zpow]
  rw [zpow_add, zpow_one] at h1
  exact eq_inv_of_mul_eq_one_left h1

/-- **Easy-part final exponentiation lands in `G_{Φ₁₂}`**:
for any `f : G` with `f ^ (p ^ 12 - 1) = 1` (e.g. any element of `𝔽_{p^{12}}ˣ`),
`g = f ^ ((p ^ 6 - 1) * (p ^ 2 + 1))` satisfies `g ^ (p ^ 4 - p ^ 2 + 1) = 1`
and `g ^ (p ^ 6) = g⁻¹`. -/
theorem easy_part_lands_in_cyclotomic {G : Type*} [CommGroup G]
    (p : ℤ) (f : G) (hf : f ^ (p ^ 12 - 1) = 1) :
    let g : G := f ^ ((p ^ 6 - 1) * (p ^ 2 + 1))
    g ^ (p ^ 4 - p ^ 2 + 1) = 1 ∧ g ^ (p ^ 6) = g⁻¹ := by
  intro g
  have hcyc : g ^ (p ^ 4 - p ^ 2 + 1) = 1 := by
    dsimp only [g]
    rw [← zpow_mul, ← (H1 p).1, hf]
  exact ⟨hcyc, frobenius_p6_acts_as_inversion p g hcyc⟩

/-- **Universal BN-family `r(u) ∣ Φ₁₂(p(u))` theorem**:
for `p(u) = 36u^4 + 36u^3 + 24u^2 + 6u + 1` and `r(u) = 36u^4 + 36u^3 + 18u^2 + 6u + 1`,
`r(u) ∣ (p(u)^4 - p(u)^2 + 1)` for all `u : ℤ`. -/
theorem bn_phi12_div (u : ℤ) :
    let r : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1
    let p : ℤ := r + 6 * u ^ 2
    r ∣ (p ^ 4 - p ^ 2 + 1) := by
  intro r p
  have hbase : (6 * u ^ 2) ^ 4 - (6 * u ^ 2) ^ 2 + 1 =
      r * (36 * u ^ 4 - 36 * u ^ 3 + 18 * u ^ 2 - 6 * u + 1) := by
    dsimp only [r]
    ring
  have hdiff : (p ^ 4 - p ^ 2 + 1) - ((6 * u ^ 2) ^ 4 - (6 * u ^ 2) ^ 2 + 1) =
      r * (r ^ 3 + 24 * u ^ 2 * r ^ 2 + 216 * u ^ 4 * r + 864 * u ^ 6 - r - 12 * u ^ 2) := by
    dsimp only [p]
    ring
  refine ⟨(r ^ 3 + 24 * u ^ 2 * r ^ 2 + 216 * u ^ 4 * r + 864 * u ^ 6 - r - 12 * u ^ 2) +
      (36 * u ^ 4 - 36 * u ^ 3 + 18 * u ^ 2 - 6 * u + 1), ?_⟩
  linear_combination hdiff + hbase

/-- **Universal BLS12-family `r(z) ∣ 81 * Φ₁₂(p(z))` theorem**:
for `r(z) = z^4 - z^2 + 1` and `p3(z) = 3*z + (z - 1)^2 * r(z)` (`= 3*p(z)`),
`r(z) ∣ (p3(z)^4 - 9 * p3(z)^2 + 81)` for all `z : ℤ`. -/
theorem bls12_phi12_div_scaled (z : ℤ) :
    let r : ℤ := z ^ 4 - z ^ 2 + 1
    let c : ℤ := (z - 1) ^ 2
    let p3 : ℤ := 3 * z + c * r
    r ∣ (p3 ^ 4 - 9 * p3 ^ 2 + 81) := by
  intro r c p3
  have hbase : (3 * z) ^ 4 - 9 * (3 * z) ^ 2 + 81 = r * 81 := by
    dsimp only [r]
    ring
  have hdiff : (p3 ^ 4 - 9 * p3 ^ 2 + 81) - ((3 * z) ^ 4 - 9 * (3 * z) ^ 2 + 81) =
      r * (c ^ 4 * r ^ 3 + 12 * z * c ^ 3 * r ^ 2 + 54 * z ^ 2 * c ^ 2 * r +
        108 * z ^ 3 * c - 9 * c ^ 2 * r - 54 * z * c) := by
    dsimp only [p3]
    ring
  refine ⟨(c ^ 4 * r ^ 3 + 12 * z * c ^ 3 * r ^ 2 + 54 * z ^ 2 * c ^ 2 * r +
      108 * z ^ 3 * c - 9 * c ^ 2 * r - 54 * z * c) + 81, ?_⟩
  linear_combination hdiff + hbase

end ECDLP.R382J0
