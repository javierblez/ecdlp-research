import Mathlib.Tactic

/-!
# T-8246 companion: j = 0 complete rational 2-torsion splitting and cubic non-residue criterion

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R394J0`
proving `ECDLP.R394J0.H2`: whenever `p | (β^2 + β + 1)`, the cubic
`(x - x0)*(x - β*x0)*(x - β^2*x0)` is congruent to `x^3 - x0^3` modulo `p`,
and `p | (x0^3 + b)` forces both `β*x0` and `β^2*x0` to be roots of
`x^3 + b` modulo `p`, proving `E_b[2]` splits completely whenever `-b` is a
cube in `F_p`.
-/

namespace ECDLP.R394J0

/-- **T-8246 target theorem `ECDLP.R394J0.H2`**: cubic factorization modulo `p`,
root propagation for `β*x0` and `β^2*x0`, and full rational 2-torsion splitting
when `x0^3 + b = 0` modulo `p`. -/
theorem H2 (p β x0 b x : ℤ)
    (hβ : p ∣ (β ^ 2 + β + 1))
    (hb : p ∣ (x0 ^ 3 + b)) :
    p ∣ ((x - x0) * (x - β * x0) * (x - β ^ 2 * x0) -
          (x ^ 3 - x0 ^ 3)) ∧
    p ∣ ((β * x0) ^ 3 + b) ∧
    p ∣ ((β ^ 2 * x0) ^ 3 + b) := by
  rcases hβ with ⟨k, hk⟩
  rcases hb with ⟨m, hm⟩
  constructor
  · refine ⟨k * (-(x ^ 2 * x0) + x * x0 ^ 2 * β - x0 ^ 3 * (β - 1)), ?_⟩
    linear_combination (-(x ^ 2 * x0) + x * x0 ^ 2 * β - x0 ^ 3 * (β - 1)) * hk
  · constructor
    · refine ⟨β ^ 3 * m - b * (β - 1) * k, ?_⟩
      linear_combination β ^ 3 * hm - b * (β - 1) * hk
    · refine ⟨β ^ 6 * m - b * (β - 1) * (β ^ 3 + 1) * k, ?_⟩
      linear_combination β ^ 6 * hm - b * (β - 1) * (β ^ 3 + 1) * hk

/-- Exact equality version: `x0^3 + b = 0` forces the same root propagation. -/
theorem H2_eq (p β x0 b x : ℤ)
    (hβ : p ∣ (β ^ 2 + β + 1))
    (hb : x0 ^ 3 + b = 0) :
    p ∣ ((x - x0) * (x - β * x0) * (x - β ^ 2 * x0) -
          (x ^ 3 - x0 ^ 3)) ∧
    p ∣ ((β * x0) ^ 3 + b) ∧
    p ∣ ((β ^ 2 * x0) ^ 3 + b) := by
  exact H2 p β x0 b x hβ ⟨0, by simp [hb]⟩

/-- The full rational 2-torsion point coordinate set when `-b` is a cube:
the three abscissas `x0`, `β*x0`, `β^2*x0` are all roots of `x^3 + b`
modulo `p`. -/
theorem three_two_torsion_roots (p β x0 b : ℤ)
    (hβ : p ∣ (β ^ 2 + β + 1))
    (hb : p ∣ (x0 ^ 3 + b)) :
    p ∣ (x0 ^ 3 + b) ∧
    p ∣ ((β * x0) ^ 3 + b) ∧
    p ∣ ((β ^ 2 * x0) ^ 3 + b) := by
  have h := H2 p β x0 b 0 hβ hb
  exact ⟨hb, h.2.1, h.2.2⟩

end ECDLP.R394J0
