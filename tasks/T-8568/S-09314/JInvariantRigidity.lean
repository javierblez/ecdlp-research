import Mathlib.Tactic

/-!
# T-8568 (ECDLP.R374.H3): j-invariant rigidity and twist cross-product law

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R374`.  Over `ℤ`, proves
- `1728 * (4 * a^3) = 0 ↔ a = 0`;
- `1728 * (4 * a^3) = 1728 * (4 * a^3 + 27 * b^2) ↔ b = 0`;
- equal cleared `j`-invariants imply `a^3 * b'^2 = a'^3 * b^2`.
-/

namespace ECDLP.R374

/-- Numerator `1728 * 4 * a^3` of the short-Weierstrass `j`-invariant. -/
def jNum (a : ℤ) : ℤ := 1728 * (4 * a ^ 3)

/-- Denominator `4 * a^3 + 27 * b^2` of the short-Weierstrass `j`-invariant. -/
def jDen (a b : ℤ) : ℤ := 4 * a ^ 3 + 27 * b ^ 2

/-- **j = 0 rigidity over `ℤ`**: `1728*(4*a^3) = 0 ↔ a = 0`. -/
theorem jNum_zero_iff (a : ℤ) :
    1728 * (4 * a ^ 3) = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h4 : 4 * a ^ 3 = 0 :=
      (mul_eq_zero.mp h).resolve_left (by norm_num)
    have ha3 : a ^ 3 = 0 :=
      (mul_eq_zero.mp h4).resolve_left (by norm_num)
    exact (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp ha3
  · intro ha
    rw [ha]
    ring

/-- **j = 1728 rigidity over `ℤ`**:
`1728*(4*a^3) = 1728*(4*a^3 + 27*b^2) ↔ b = 0`. -/
theorem jDen_equal_iff (a b : ℤ) :
    1728 * (4 * a ^ 3) = 1728 * (4 * a ^ 3 + 27 * b ^ 2) ↔ b = 0 := by
  constructor
  · intro h
    have hdiff : 1728 * (27 * b ^ 2) = 0 := by linarith
    have h27 : 27 * b ^ 2 = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (by norm_num)
    have hb2 : b ^ 2 = 0 :=
      (mul_eq_zero.mp h27).resolve_left (by norm_num)
    exact sq_eq_zero_iff.mp hb2
  · intro hb
    rw [hb]
    ring

/-- **Equal `j`-invariant cross-product law over `ℤ`**: cleared equality of
`j = 1728*(4a^3)/(4a^3+27b^2)` for `(a,b)` and `(a',b')` implies
`a^3 * b'^2 = a'^3 * b^2`. -/
theorem equal_j_cross {a b a' b' : ℤ}
    (h : 1728 * (4 * a ^ 3) * (4 * a' ^ 3 + 27 * b' ^ 2) =
      1728 * (4 * a' ^ 3) * (4 * a ^ 3 + 27 * b ^ 2)) :
    a ^ 3 * b' ^ 2 = a' ^ 3 * b ^ 2 := by
  have hdiff : 1728 * 4 * 27 * (a ^ 3 * b' ^ 2 - a' ^ 3 * b ^ 2) = 0 := by
    linear_combination h
  have hcoef : (1728 * 4 * 27 : ℤ) ≠ 0 := by norm_num
  have hzero : a ^ 3 * b' ^ 2 - a' ^ 3 * b ^ 2 = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left hcoef
  exact sub_eq_zero.mp hzero

/-- **T-8568 target theorem `ECDLP.R374.H3`**: packaged `j`-invariant
rigidity and twist cross-product theorem over `ℤ`. -/
theorem H3 :
    (∀ a : ℤ, 1728 * (4 * a ^ 3) = 0 ↔ a = 0) ∧
    (∀ a b : ℤ,
      1728 * (4 * a ^ 3) = 1728 * (4 * a ^ 3 + 27 * b ^ 2) ↔ b = 0) ∧
    (∀ a b a' b' : ℤ,
      1728 * (4 * a ^ 3) * (4 * a' ^ 3 + 27 * b' ^ 2) =
        1728 * (4 * a' ^ 3) * (4 * a ^ 3 + 27 * b ^ 2) →
      a ^ 3 * b' ^ 2 = a' ^ 3 * b ^ 2) :=
  ⟨jNum_zero_iff, jDen_equal_iff, fun _ _ _ _ h => equal_j_cross h⟩

end ECDLP.R374
