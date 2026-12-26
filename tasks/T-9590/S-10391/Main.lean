import Mathlib.Tactic

namespace ECDLP.R1077

/- Homogeneous projective short-Weierstrass predicate over any field K:
   OnProj(a, b, X, Y, Z) :⇔ Y²·Z = X³ + a·X·Z² + b·Z³. -/

def OnProj {K : Type} [Field K] (a b X Y Z : K) : Prop :=
  Y ^ 2 * Z = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3

theorem H1_scaling {K : Type} [Field K] {a b X Y Z t : K} (h : OnProj a b X Y Z) :
    OnProj a b (t * X) (t * Y) (t * Z) := by
  have h₁ : (t * Y) ^ 2 * (t * Z) = (t * X) ^ 3 + a * (t * X) * (t * Z) ^ 2 + b * (t * Z) ^ 3 := by
    calc
      (t * Y) ^ 2 * (t * Z) = t ^ 3 * (Y ^ 2 * Z) := by ring
      _ = t ^ 3 * (X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3) := by rw [h]
      _ = (t * X) ^ 3 + a * (t * X) * (t * Z) ^ 2 + b * (t * Z) ^ 3 := by ring
  exact h₁

theorem H1_negation {K : Type} [Field K] {a b X Y Z : K} (h : OnProj a b X Y Z) :
    OnProj a b X (-Y) Z := by
  have h₁ : (-Y) ^ 2 * Z = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3 := by
    calc
      (-Y) ^ 2 * Z = Y ^ 2 * Z := by ring
      _ = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3 := by rw [h]
  exact h₁

theorem H1 {K : Type} [Field K] {a b X Y Z t : K} (h : OnProj a b X Y Z) :
    OnProj a b (t * X) (t * Y) (t * Z) ∧ OnProj a b X (-Y) Z := by
  exact ⟨H1_scaling h, H1_negation h⟩

end ECDLP.R1077
