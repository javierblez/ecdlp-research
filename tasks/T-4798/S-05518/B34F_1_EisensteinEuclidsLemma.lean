import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B34F_1

def eAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eConj (x : ℤ × ℤ) : ℤ × ℤ := (x.1 - x.2, -x.2)
def eNorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2
def eDvd (a b : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, b = eMul a q
def eIrred (π : ℤ × ℤ) : Prop :=
  1 < eNorm π ∧ ∀ d : ℤ × ℤ, eDvd d π → eNorm d = 1 ∨ eNorm d = eNorm π

private lemma eNorm_mul (x y : ℤ × ℤ) : eNorm (eMul x y) = eNorm x * eNorm y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; unfold eNorm eMul; dsimp only; ring

private lemma eMul_conj (x : ℤ × ℤ) : eMul x (eConj x) = (eNorm x, 0) := by
  rcases x with ⟨a, b⟩; unfold eMul eConj eNorm; dsimp only; apply Prod.ext <;> ring

private lemma eMul_one (x : ℤ × ℤ) : eMul x (1, 0) = x := by
  rcases x with ⟨a, b⟩; unfold eMul; dsimp only; apply Prod.ext <;> ring

private lemma eDvd_trans {a b c : ℤ × ℤ} (h1 : eDvd a b) (h2 : eDvd b c) : eDvd a c := by
  rcases h1 with ⟨q1, rfl⟩; rcases h2 with ⟨q2, rfl⟩
  refine ⟨eMul q1 q2, ?_⟩
  rcases a with ⟨a1, a2⟩; rcases q1 with ⟨x1, x2⟩; rcases q2 with ⟨y1, y2⟩
  unfold eMul; dsimp only; apply Prod.ext <;> ring

/-- Eisenstein `ℤ[ω]` Euclid's Lemma (`Irreducible ⇒ Prime`) & Unit-Associate Dichotomy Theorem. -/
theorem eisenstein_euclids_lemma_irred_implies_prime (π α β g u v : ℤ × ℤ)
    (hirr : eIrred π)
    (hbez : eAdd (eMul u π) (eMul v α) = g)
    (hgπ : eDvd g π) (hgα : eDvd g α) :
    (∀ x : ℤ × ℤ, eNorm x = 1 → eMul x (eConj x) = (1, 0)) ∧
    (eDvd π α ∨ ∃ u' v' : ℤ × ℤ, eAdd (eMul u' π) (eMul v' α) = (1, 0)) ∧
    (eDvd π (eMul α β) → eDvd π α ∨ eDvd π β) := by
  have hunit : ∀ x : ℤ × ℤ, eNorm x = 1 → eMul x (eConj x) = (1, 0) := fun x hx => by
    rw [eMul_conj, hx]
  have hdich : eDvd π α ∨ ∃ u' v' : ℤ × ℤ, eAdd (eMul u' π) (eMul v' α) = (1, 0) := by
    rcases hirr.2 g hgπ with hg1 | hgeq
    · right
      refine ⟨eMul (eConj g) u, eMul (eConj g) v, ?_⟩
      have hg_inv : eMul (eConj g) g = (1, 0) := by
        have h1 := hunit g hg1
        rcases g with ⟨g1, g2⟩; unfold eMul eConj at h1 ⊢; dsimp only at h1 ⊢
        calc ((g1 - g2) * g1 - -g2 * g2, (g1 - g2) * g2 + -g2 * g1 - -g2 * g2)
            = (g1 * (g1 - g2) - g2 * -g2, g1 * -g2 + g2 * (g1 - g2) - g2 * -g2) := by
                apply Prod.ext <;> ring
          _ = (1, 0) := h1
      calc eAdd (eMul (eMul (eConj g) u) π) (eMul (eMul (eConj g) v) α)
          = eMul (eConj g) (eAdd (eMul u π) (eMul v α)) := by
              rcases g with ⟨g1, g2⟩; rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
              rcases π with ⟨p1, p2⟩; rcases α with ⟨a1, a2⟩
              unfold eAdd eMul eConj; dsimp only; apply Prod.ext <;> ring
        _ = eMul (eConj g) g := by rw [hbez]
        _ = (1, 0) := hg_inv
    · left
      rcases hgπ with ⟨q, hq⟩
      have hnq : eNorm q = 1 := by
        have hnm : eNorm π = eNorm g * eNorm q := by rw [hq, eNorm_mul]
        have hpos : 0 < eNorm π := by linarith [hirr.1]
        nlinarith
      have hπg : eDvd π g := by
        refine ⟨eConj q, ?_⟩
        rw [hq]
        have hq1 := hunit q hnq
        calc g = eMul g (1, 0) := (eMul_one g).symm
          _ = eMul g (eMul q (eConj q)) := by rw [hq1]
          _ = eMul (eMul g q) (eConj q) := by
                rcases g with ⟨g1, g2⟩; rcases q with ⟨q1, q2⟩
                unfold eMul eConj; dsimp only; apply Prod.ext <;> ring
      exact eDvd_trans hπg hgα
  refine ⟨hunit, hdich, ?_⟩
  intro hdvd
  rcases hdich with hπα | ⟨u', v', hcop⟩
  · exact Or.inl hπα
  · right
    rcases hdvd with ⟨k, hk⟩
    refine ⟨eAdd (eMul u' β) (eMul v' k), ?_⟩
    calc β = eMul β (1, 0) := (eMul_one β).symm
      _ = eMul β (eAdd (eMul u' π) (eMul v' α)) := by rw [hcop]
      _ = eAdd (eMul (eMul u' β) π) (eMul v' (eMul α β)) := by
            rcases β with ⟨b1, b2⟩; rcases u' with ⟨u1, u2⟩; rcases v' with ⟨v1, v2⟩
            rcases π with ⟨p1, p2⟩; rcases α with ⟨a1, a2⟩
            unfold eAdd eMul; dsimp only; apply Prod.ext <;> ring
      _ = eAdd (eMul (eMul u' β) π) (eMul v' (eMul π k)) := by rw [hk]
      _ = eMul π (eAdd (eMul u' β) (eMul v' k)) := by
            rcases β with ⟨b1, b2⟩; rcases u' with ⟨u1, u2⟩; rcases v' with ⟨v1, v2⟩
            rcases π with ⟨p1, p2⟩; rcases k with ⟨k1, k2⟩
            unfold eAdd eMul; dsimp only; apply Prod.ext <;> ring

end B34F_1
