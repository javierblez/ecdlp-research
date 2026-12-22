import Mathlib.Tactic

namespace ECDLP.R258

/-- Shoup Generic Group Model (GGM) linear-polynomial closure:
    addition and subtraction of generic oracle encodings `(a + b*x) • P`
    stay within the degree-1 linear polynomial space `(a1 +- a2) + (b1 +- b2)*x`. -/
theorem shoup_ggm_linear_closure {G : Type*} [AddCommGroup G]
    (P : G) (a1 b1 a2 b2 x : ℤ) :
    ((a1 + b1 * x) • P + (a2 + b2 * x) • P = ((a1 + a2) + (b1 + b2) * x) • P) ∧
    ((a1 + b1 * x) • P - (a2 + b2 * x) • P = ((a1 - a2) + (b1 - b2) * x) • P) := by
  refine ⟨?_, ?_⟩
  · rw [← add_zsmul]
    congr 1
    ring
  · rw [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]
    congr 1
    ring

end ECDLP.R258
