import Mathlib.Tactic

/-!
# T-8247 companion: Pasta/Halo2 j = 0 2-cycle 2-adicity constraint

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R394J0`
proving `ECDLP.R394J0.H3`: for an amicable `j = 0` 2-cycle with `2 | D`,
`D | (p - 1)`, `D | (q - 1)`, `q = p + 1 - t1`, `t1 + t2 = 2`, and
`4*p - t1^2 = 3*y1^2`, one has `D | (t1 - 1)`, `D | (t2 - 1)`, and
`(2*D) | 3*(y1^2 - 1)`.
-/

namespace ECDLP.R394J0

/-- **T-8247 target theorem `ECDLP.R394J0.H3`**: 2-cycle congruence and
`2*D` divisibility of `3*(y1^2 - 1)`. -/
theorem H3 (p q t1 t2 y1 D : ℤ)
    (hD2 : (2 : ℤ) ∣ D)
    (hDp : D ∣ (p - 1))
    (hDq : D ∣ (q - 1))
    (hq : q = p + 1 - t1)
    (ht : t1 + t2 = 2)
    (hC : 4 * p - t1 ^ 2 = 3 * y1 ^ 2) :
    D ∣ (t1 - 1) ∧ D ∣ (t2 - 1) ∧ (2 * D) ∣ 3 * (y1 ^ 2 - 1) := by
  rcases hD2 with ⟨D', hD'⟩
  rcases hDp with ⟨a, ha⟩
  rcases hDq with ⟨c, hc⟩
  have ht1eq : t1 - 1 = D * (a - c) := by
    linear_combination ha - hc + hq
  have ht2eq : t2 - 1 = D * (-(a - c)) := by
    linear_combination -ht1eq + ht
  refine ⟨⟨a - c, ht1eq⟩, ⟨-(a - c), ht2eq⟩, ?_⟩
  have hp : p = 1 + D * a := by linarith
  have ht1 : t1 = 1 + D * (a - c) := by linarith
  have h3 : 3 * (y1 ^ 2 - 1) = 4 * p - t1 ^ 2 - 3 := by linarith
  have hw : 3 * (y1 ^ 2 - 1) = 2 * D * (a + c - D' * (a - c) ^ 2) := by
    rw [h3, hp, ht1, hD']
    ring
  exact ⟨a + c - D' * (a - c) ^ 2, hw⟩

/-- Divisibility `D | (t1 - 1)` and `D | (t2 - 1)` extracted separately. -/
theorem two_cycle_congruences (p q t1 t2 y1 D : ℤ)
    (hD2 : (2 : ℤ) ∣ D) (hDp : D ∣ (p - 1)) (hDq : D ∣ (q - 1))
    (hq : q = p + 1 - t1) (ht : t1 + t2 = 2)
    (hC : 4 * p - t1 ^ 2 = 3 * y1 ^ 2) :
    D ∣ (t1 - 1) ∧ D ∣ (t2 - 1) := by
  have h := H3 p q t1 t2 y1 D hD2 hDp hDq hq ht hC
  exact ⟨h.1, h.2.1⟩

end ECDLP.R394J0
