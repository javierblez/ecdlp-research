import Mathlib.Tactic

/-!
# T-8399 companion: secp256k1 residue mod 12 and universal CM criterion mod 3

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R404J0`
proving `ECDLP.R404J0.H3`: `p_secp mod 12 = 7`,
`p_secp ∣ (2^260 - 16*c_secp)`, and for all `k : ℕ` and `c : ℤ`,
`3 ∣ (2^(2k) - 1)` and `3 ∣ c ↔ 3 ∣ (2^(2k) - c - 1)`.
-/

namespace ECDLP.R404J0

/-- secp256k1 prime `p = 2^256 - (2^32 + 977)`. -/
def secpP : ℤ := (2 : ℤ) ^ 256 - ((2 : ℤ) ^ 32 + 977)

/-- secp256k1 pseudo-Mersenne constant `c = 2^32 + 977`. -/
def secpC : ℤ := (2 : ℤ) ^ 32 + 977

/-- **Universal mod-3 CM criterion** for pseudo-Mersenne primes
`2^(2k) - c`: `3 | (2^(2k) - 1)` for all `k` and
`3 | c ↔ 3 | (2^(2k) - c - 1)`. -/
theorem cm_criterion (k : ℕ) (c : ℤ) :
    3 ∣ ((2 : ℤ) ^ (2 * k) - 1) ∧
    (3 ∣ c ↔ 3 ∣ ((2 : ℤ) ^ (2 * k) - c - 1)) := by
  have hpow : (2 : ℤ) ^ (2 * k) = (4 : ℤ) ^ k := by
    rw [show 2 * k = 2 * k by rfl, pow_mul]
    norm_num
  have h4 : ∀ m : ℕ, 3 ∣ ((4 : ℤ) ^ m - 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rcases ih with ⟨q, hq⟩
      refine ⟨4 * q + 1, ?_⟩
      rw [pow_succ]
      linear_combination 4 * hq
  have hdiv : 3 ∣ ((2 : ℤ) ^ (2 * k) - 1) := by
    rw [hpow]
    exact h4 k
  refine ⟨hdiv, ?_⟩
  have hA : 3 ∣ ((2 : ℤ) ^ (2 * k) - 1) := hdiv
  have heq : (2 : ℤ) ^ (2 * k) - c - 1 =
      ((2 : ℤ) ^ (2 * k) - 1) - c := by ring
  rw [heq]
  constructor
  · intro hc
    exact dvd_sub hA hc
  · intro hAc
    have hsub : 3 ∣ ((2 : ℤ) ^ (2 * k) - 1) -
        (((2 : ℤ) ^ (2 * k) - 1) - c) := dvd_sub hA hAc
    have hceq : ((2 : ℤ) ^ (2 * k) - 1) -
        (((2 : ℤ) ^ (2 * k) - 1) - c) = c := by ring
    rwa [hceq] at hsub

/-- **T-8399 target theorem `ECDLP.R404J0.H3`**: secp256k1 mod-12 residue,
folding divisibility, and universal CM criterion mod 3. -/
theorem H3 (k : ℕ) :
    secpP % 12 = 7 ∧
    secpP ∣ ((2 : ℤ) ^ 260 - 16 * secpC) ∧
    3 ∣ ((2 : ℤ) ^ (2 * k) - 1) ∧
    (3 ∣ secpC ↔ 3 ∣ ((2 : ℤ) ^ (2 * k) - secpC - 1)) := by
  have hp12 : secpP % 12 = 7 := by
    norm_num [secpP, secpC]
  have hfold : secpP ∣ ((2 : ℤ) ^ 260 - 16 * secpC) := by
    refine ⟨16, ?_⟩
    dsimp only [secpP, secpC]
    rw [show (260 : ℕ) = 256 + 4 by norm_num, pow_add]
    ring
  have hcrit := cm_criterion k secpC
  exact ⟨hp12, hfold, hcrit.1, hcrit.2⟩

end ECDLP.R404J0
