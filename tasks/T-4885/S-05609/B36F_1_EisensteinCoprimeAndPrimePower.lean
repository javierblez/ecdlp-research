import Mathlib.Tactic.Ring

namespace B36F_1

def eAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def ePow (x : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => eMul x (ePow x n)
def eDvd (a b : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, b = eMul a q
def ePrime (π : ℤ × ℤ) : Prop :=
  ¬ eDvd π (1, 0) ∧ ∀ x y : ℤ × ℤ, eDvd π (eMul x y) → eDvd π x ∨ eDvd π y

private lemma eMul_one (x : ℤ × ℤ) : eMul x (1, 0) = x := by
  rcases x with ⟨a, b⟩; unfold eMul; dsimp only; apply Prod.ext <;> ring

/-- Eisenstein `ℤ[ω]` Generalized Gauss-Euclid Lemma, Coprime-Divisor Product Law & Prime-Power
    Divisibility Descent Theorem. -/
theorem eisenstein_coprime_product_and_prime_power :
    (∀ u v α β γ : ℤ × ℤ,
      eAdd (eMul u α) (eMul v β) = (1, 0) → eDvd α (eMul β γ) → eDvd α γ) ∧
    (∀ u v α β γ : ℤ × ℤ,
      eAdd (eMul u α) (eMul v β) = (1, 0) → eDvd α γ → eDvd β γ → eDvd (eMul α β) γ) ∧
    (∀ (π α : ℤ × ℤ) (n : ℕ), ePrime π → eDvd π (ePow α n) → eDvd π α) := by
  have hgauss : ∀ u v α β γ : ℤ × ℤ,
      eAdd (eMul u α) (eMul v β) = (1, 0) → eDvd α (eMul β γ) → eDvd α γ := by
    rintro u v α β γ hcop ⟨k, hk⟩
    refine ⟨eAdd (eMul u γ) (eMul v k), ?_⟩
    calc γ = eMul γ (1, 0) := (eMul_one γ).symm
      _ = eMul γ (eAdd (eMul u α) (eMul v β)) := by rw [hcop]
      _ = eAdd (eMul α (eMul u γ)) (eMul v (eMul β γ)) := by
            rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases α with ⟨a1, a2⟩
            rcases β with ⟨b1, b2⟩; rcases γ with ⟨g1, g2⟩
            unfold eAdd eMul; dsimp only; apply Prod.ext <;> ring
      _ = eAdd (eMul α (eMul u γ)) (eMul v (eMul α k)) := by rw [hk]
      _ = eMul α (eAdd (eMul u γ) (eMul v k)) := by
            rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases α with ⟨a1, a2⟩
            rcases k with ⟨k1, k2⟩; rcases γ with ⟨g1, g2⟩
            unfold eAdd eMul; dsimp only; apply Prod.ext <;> ring
  refine ⟨hgauss, ?_, ?_⟩
  · rintro u v α β γ hcop ⟨qa, hqa⟩ ⟨qb, hqb⟩
    refine ⟨eAdd (eMul u qb) (eMul v qa), ?_⟩
    calc γ = eMul γ (1, 0) := (eMul_one γ).symm
      _ = eMul γ (eAdd (eMul u α) (eMul v β)) := by rw [hcop]
      _ = eAdd (eMul (eMul u α) γ) (eMul (eMul v β) γ) := by
            rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases α with ⟨a1, a2⟩
            rcases β with ⟨b1, b2⟩; rcases γ with ⟨g1, g2⟩
            unfold eAdd eMul; dsimp only; apply Prod.ext <;> ring
      _ = eAdd (eMul (eMul u α) (eMul β qb)) (eMul (eMul v β) (eMul α qa)) := by
            have hL : eMul (eMul u α) γ = eMul (eMul u α) (eMul β qb) := by rw [hqb]
            have hR : eMul (eMul v β) γ = eMul (eMul v β) (eMul α qa) := by rw [hqa]
            rw [hL, hR]
      _ = eMul (eMul α β) (eAdd (eMul u qb) (eMul v qa)) := by
            rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases α with ⟨a1, a2⟩
            rcases β with ⟨b1, b2⟩; rcases qa with ⟨x1, x2⟩; rcases qb with ⟨y1, y2⟩
            unfold eAdd eMul; dsimp only; apply Prod.ext <;> ring
  · intro π α n hpr
    induction n with
    | zero =>
      intro h0; exact absurd h0 hpr.1
    | succ k ih =>
      intro hd
      rcases hpr.2 α (ePow α k) hd with h1 | h2
      · exact h1
      · exact ih h2

end B36F_1
