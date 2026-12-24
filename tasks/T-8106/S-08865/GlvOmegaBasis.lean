import Mathlib.Tactic

/-!
# T-8106: `ω`-rotated 2D GLV kernel basis determinant, equal norm, and congruence on `j = 0` curves

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R383J0` proving:
1. `ECDLP.R383J0.H3`: for any `(a, b) : ℤ × ℤ`, the `ω`-rotated vector `(-b, a - b)` satisfies
   - equal Eisenstein norm: `N(-b, a - b) = N(a, b)`,
   - basis determinant equals norm: `a * (a - b) - b * (-b) = N(a, b)`,
   - kernel congruence preservation: whenever `r ∣ (a + b * lam)` and `r ∣ (lam^2 + lam + 1)`,
     `r ∣ (-b + (a - b) * lam)`.
2. `ECDLP.R383J0.glv_babai_decomposition`: for any scalar `k : ℤ` and integer Babai
   coefficients `c1 c2 : ℤ`, `k1 = k - c1 * a + c2 * b` and `k2 = -(c1 * b + c2 * (a - b))`
   satisfy `k ≡ k1 + k2 * lam [ZMOD r]`, and whenever `0 ≤ b ≤ a` and the rounding residuals
   satisfy `|2*(k*(a-b) - c1*r)| ≤ r` and `|2*(-k*b - c2*r)| ≤ r` (with `r = N(a, b) > 0`),
   `-(a + b) ≤ 2 * k1 ≤ a + b` and `-a ≤ 2 * k2 ≤ a`.
3. `ECDLP.R383J0.secp256k1_glv_basis_128bit_bound`: concrete verification for secp256k1's
   Eisenstein kernel basis `v1 = (a, b), v2 = (-b, a - b)` that `det = N(a, b) = r`,
   both vectors lie in the kernel modulo `r`, and `a + b < 2 * 2^128`, guaranteeing
   `|k1|, |k2| < 2^128` for every scalar `k : ℤ`.
-/

namespace ECDLP.R383J0

/-- **T-8106 target theorem `ECDLP.R383J0.H3`**:
For any `a b r lam : ℤ` and Eisenstein norm `N(x, y) = x^2 - x*y + y^2`:
1. `N(-b, a - b) = N(a, b)`,
2. `det [[a, b], [-b, a - b]] = a * (a - b) - b * (-b) = N(a, b)`,
3. If `r ∣ (a + b * lam)` and `r ∣ (lam^2 + lam + 1)`, then `r ∣ (-b + (a - b) * lam)`. -/
theorem H3 (a b r lam : ℤ) :
    let N : ℤ → ℤ → ℤ := fun x y => x ^ 2 - x * y + y ^ 2
    N (-b) (a - b) = N a b ∧
    a * (a - b) - b * (-b) = N a b ∧
    (r ∣ (a + b * lam) → r ∣ (lam ^ 2 + lam + 1) → r ∣ (-b + (a - b) * lam)) := by
  dsimp only
  refine ⟨by ring, by ring, ?_⟩
  intro h1 h2
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨v, hv⟩
  refine ⟨lam * u - b * v, ?_⟩
  linear_combination lam * hu - b * hv

/-- 2D GLV Babai decomposition congruence and explicit component bounds using the
`ω`-rotated Eisenstein basis `v1 = (a, b)`, `v2 = (-b, a - b)` with `r = N(a, b) > 0`. -/
theorem glv_babai_decomposition
    (a b lam k c1 c2 : ℤ)
    (hb_nonneg : 0 ≤ b) (hba : b ≤ a) (ha_pos : 0 < a)
    (h1 : (a ^ 2 - a * b + b ^ 2) ∣ (a + b * lam))
    (hlam : (a ^ 2 - a * b + b ^ 2) ∣ (lam ^ 2 + lam + 1))
    (he1_lo : -(a ^ 2 - a * b + b ^ 2) ≤ 2 * (k * (a - b) - c1 * (a ^ 2 - a * b + b ^ 2)))
    (he1_hi : 2 * (k * (a - b) - c1 * (a ^ 2 - a * b + b ^ 2)) ≤ (a ^ 2 - a * b + b ^ 2))
    (he2_lo : -(a ^ 2 - a * b + b ^ 2) ≤ 2 * (-k * b - c2 * (a ^ 2 - a * b + b ^ 2)))
    (he2_hi : 2 * (-k * b - c2 * (a ^ 2 - a * b + b ^ 2)) ≤ (a ^ 2 - a * b + b ^ 2)) :
    let r : ℤ := a ^ 2 - a * b + b ^ 2
    let k1 : ℤ := k - c1 * a + c2 * b
    let k2 : ℤ := -(c1 * b + c2 * (a - b))
    k ≡ k1 + k2 * lam [ZMOD r] ∧
    -(a + b) ≤ 2 * k1 ∧ 2 * k1 ≤ a + b ∧
    -a ≤ 2 * k2 ∧ 2 * k2 ≤ a := by
  intro r k1 k2
  have hH3 := H3 a b r lam
  have h2 : r ∣ (-b + (a - b) * lam) := hH3.2.2 h1 hlam
  have hmod : k ≡ k1 + k2 * lam [ZMOD r] := by
    rw [Int.modEq_iff_dvd]
    rcases h1 with ⟨u, hu⟩
    rcases h2 with ⟨v, hv⟩
    refine ⟨-(c1 * u + c2 * v), ?_⟩
    dsimp only [k1, k2]
    linear_combination -(c1 * hu + c2 * hv)
  have hr_pos : 0 < r := by
    dsimp only [r]
    have h4 : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
    nlinarith [sq_pos_of_pos ha_pos, sq_nonneg b]
  set e1 : ℤ := k * (a - b) - c1 * r
  set e2 : ℤ := -k * b - c2 * r
  have hk1_id : 2 * r * k1 = (2 * e1) * a - (2 * e2) * b := by
    dsimp only [r, k1, e1, e2]
    ring
  have hk2_id : 2 * r * k2 = (2 * e1) * b + (2 * e2) * (a - b) := by
    dsimp only [r, k2, e1, e2]
    ring
  have hk1_lo : -(a + b) ≤ 2 * k1 := by
    have : -r * (a + b) ≤ 2 * r * k1 := by nlinarith
    nlinarith
  have hk1_hi : 2 * k1 ≤ a + b := by
    have : 2 * r * k1 ≤ r * (a + b) := by nlinarith
    nlinarith
  have hk2_lo : -a ≤ 2 * k2 := by
    have : -r * a ≤ 2 * r * k2 := by nlinarith
    nlinarith
  have hk2_hi : 2 * k2 ≤ a := by
    have : 2 * r * k2 ≤ r * a := by nlinarith
    nlinarith
  exact ⟨hmod, hk1_lo, hk1_hi, hk2_lo, hk2_hi⟩

/-- Concrete secp256k1 Eisenstein GLV basis theorem:
`v1 = (a, b)` and `v2 = (-b, a - b)` satisfy `0 ≤ b ≤ a`, `det = N(a, b) = N(-b, a - b) = r`,
both vectors vanish under `(x, y) ↦ x + y * λ (mod r)`, and `a + b < 2 * 2^128`,
which combined with `glv_babai_decomposition` guarantees `|k1| < 2^128` and `|k2| < 2^128`
for every scalar `k : ℤ`. -/
theorem secp256k1_glv_basis_128bit_bound :
    let r : ℤ := 115792089237316195423570985008687907852837564279074904382605163141518161494337
    let lam : ℤ := 37718080363155996902926221483475020450927657555482586988616620542887997980018
    let a : ℤ := 367917413016453100223835821029139468248
    let b : ℤ := 64502973549206556628585045361533709077
    0 < b ∧ b ≤ a ∧
    a ^ 2 - a * b + b ^ 2 = r ∧
    (-b) ^ 2 - (-b) * (a - b) + (a - b) ^ 2 = r ∧
    a * (a - b) - b * (-b) = r ∧
    (lam ^ 2 + lam + 1) % r = 0 ∧
    (a + b * lam) % r = 0 ∧
    (-b + (a - b) * lam) % r = 0 ∧
    a + b < 2 * (2 ^ 128 : ℤ) := by
  decide

end ECDLP.R383J0
