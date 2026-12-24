import Mathlib.Tactic

/-!
# T-8104: Eisenstein norm multiplicativity and positive-definiteness in `ℤ[ω]`

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R383J0` proving:
1. `ECDLP.R383J0.H1`: for the Eisenstein norm `N(a, b) = a^2 - a*b + b^2` on `ℤ[ω]`
   (`ω^2 + ω + 1 = 0`),
   - norm multiplicativity: `N(a*c - b*d, a*d + b*c - b*d) = N(a, b) * N(c, d)`,
   - quadratic-form identity: `4 * N(a, b) = (2*a - b)^2 + 3 * b^2`,
   - non-negativity: `0 ≤ N(a, b)`.
2. `ECDLP.R383J0.eisenstein_norm_eq_zero_iff`: strict positive-definiteness
   `a^2 - a*b + b^2 = 0 ↔ a = 0 ∧ b = 0`.
3. `ECDLP.R383J0.eisenstein_unit_classification`: complete classification of all 6 units
   `a^2 - a*b + b^2 = 1 ↔ (a, b) ∈ {(1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1)}`.
4. `ECDLP.R383J0.secp256k1_order_eisenstein_norm`: concrete norm factorization
   `r = N(a, b)` for secp256k1's prime subgroup order `r`.
-/

namespace ECDLP.R383J0

/-- **T-8104 target theorem `ECDLP.R383J0.H1`**:
For `N(a, b) = a^2 - a*b + b^2`, proves norm multiplicativity under `ℤ[ω]`
multiplication `(a + b ω)(c + d ω) = (a*c - b*d) + (a*d + b*c - b*d) ω`,
the exact identity `4 * N(a, b) = (2*a - b)^2 + 3 * b^2`, and `0 ≤ N(a, b)`. -/
theorem H1 (a b c d : ℤ) :
    let N : ℤ → ℤ → ℤ := fun x y => x ^ 2 - x * y + y ^ 2
    N (a * c - b * d) (a * d + b * c - b * d) = N a b * N c d ∧
    4 * N a b = (2 * a - b) ^ 2 + 3 * b ^ 2 ∧
    0 ≤ N a b := by
  dsimp only
  refine ⟨by ring, by ring, ?_⟩
  have hsq : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

/-- Strict positive-definiteness of the Eisenstein norm on `ℤ[ω]`:
`a^2 - a*b + b^2 = 0 ↔ a = 0 ∧ b = 0`. -/
theorem eisenstein_norm_eq_zero_iff (a b : ℤ) :
    a ^ 2 - a * b + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hsq : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by nlinarith
    have hb2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    have hb : b = 0 := by nlinarith
    have ha : a = 0 := by nlinarith [sq_nonneg (2 * a - b)]
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Complete classification of the 6 units of `ℤ[ω]` (`N(a, b) = 1`):
`(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)`. -/
theorem eisenstein_unit_classification (a b : ℤ) :
    a ^ 2 - a * b + b ^ 2 = 1 ↔
      (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨
      (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  constructor
  · intro h
    have hsq : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 := by nlinarith
    have hb_lo : -1 ≤ b := by nlinarith [sq_nonneg (2 * a - b)]
    have hb_hi : b ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
    interval_cases b
    · have ha_lo : -1 ≤ a := by nlinarith
      have ha_hi : a ≤ 0 := by nlinarith
      interval_cases a <;> omega
    · have ha_lo : -1 ≤ a := by nlinarith
      have ha_hi : a ≤ 1 := by nlinarith
      interval_cases a <;> omega
    · have ha_lo : 0 ≤ a := by nlinarith
      have ha_hi : a ≤ 1 := by nlinarith
      interval_cases a <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      norm_num

/-- Concrete Eisenstein norm factorization of secp256k1's prime subgroup order `r`:
`r = a^2 - a*b + b^2` with `a + b * λ ≡ 0 (mod r)` where `λ^2 + λ + 1 ≡ 0 (mod r)`. -/
theorem secp256k1_order_eisenstein_norm :
    let r : ℤ := 115792089237316195423570985008687907852837564279074904382605163141518161494337
    let a : ℤ := 367917413016453100223835821029139468248
    let b : ℤ := 64502973549206556628585045361533709077
    let lam : ℤ := 37718080363155996902926221483475020450927657555482586988616620542887997980018
    a ^ 2 - a * b + b ^ 2 = r ∧
    (lam ^ 2 + lam + 1) % r = 0 ∧
    (a + b * lam) % r = 0 := by
  decide

end ECDLP.R383J0
