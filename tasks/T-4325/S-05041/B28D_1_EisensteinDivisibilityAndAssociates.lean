import Mathlib.Tactic.Ring

namespace B28D_1

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eConj (x : ℤ × ℤ) : ℤ × ℤ := (x.1 - x.2, -x.2)

def eNorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def isUnit (u : ℤ × ℤ) : Prop := eNorm u = 1

def Assoc (α β : ℤ × ℤ) : Prop := ∃ u : ℤ × ℤ, isUnit u ∧ α = eMul u β

private lemma eMul_assoc (x y z : ℤ × ℤ) : eMul (eMul x y) z = eMul x (eMul y z) := by
  unfold eMul; apply Prod.ext <;> ring

private lemma eMul_comm (x y : ℤ × ℤ) : eMul x y = eMul y x := by
  unfold eMul; apply Prod.ext <;> ring

private lemma eNorm_mul (x y : ℤ × ℤ) : eNorm (eMul x y) = eNorm x * eNorm y := by
  unfold eNorm eMul; ring

private lemma eMul_conj (x : ℤ × ℤ) : eMul x (eConj x) = (eNorm x, 0) := by
  unfold eMul eConj eNorm; apply Prod.ext <;> ring

/-- Exact Computable Eisenstein Divisibility Criterion & Associate Equivalence Relation Theorem in `ℤ[ω]`. -/
theorem eisenstein_divisibility_and_associates :
    (∀ α β : ℤ × ℤ, eNorm β ≠ 0 →
      ((∃ q : ℤ × ℤ, α = eMul β q) ↔
        (eNorm β ∣ (eMul α (eConj β)).1 ∧ eNorm β ∣ (eMul α (eConj β)).2))) ∧
    (∀ α : ℤ × ℤ, Assoc α α) ∧
    (∀ α β : ℤ × ℤ, Assoc α β → Assoc β α) ∧
    (∀ α β γ : ℤ × ℤ, Assoc α β → Assoc β γ → Assoc α γ) ∧
    (∀ α β : ℤ × ℤ, Assoc α β → eNorm α = eNorm β) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α β hnb
    constructor
    · rintro ⟨q, rfl⟩
      have h : eMul (eMul β q) (eConj β) = (eNorm β * q.1, eNorm β * q.2) := by
        rcases β with ⟨c, d⟩; rcases q with ⟨q1, q2⟩
        unfold eMul eConj eNorm; dsimp only; apply Prod.ext <;> ring
      rw [h]; exact ⟨⟨q.1, rfl⟩, ⟨q.2, rfl⟩⟩
    · rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
      refine ⟨(q1, q2), ?_⟩
      have hmul : eMul (eMul α (eConj β)) β = (eNorm β * α.1, eNorm β * α.2) := by
        rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
        unfold eMul eConj eNorm; dsimp only; apply Prod.ext <;> ring
      have hmul2 : eMul (eMul α (eConj β)) β =
          (eNorm β * (eMul β (q1, q2)).1, eNorm β * (eMul β (q1, q2)).2) := by
        have hp : eMul α (eConj β) = (eNorm β * q1, eNorm β * q2) := Prod.ext hq1 hq2
        rw [hp]
        rcases β with ⟨c, d⟩; unfold eMul; dsimp only; apply Prod.ext <;> ring
      have heq := hmul.symm.trans hmul2
      exact Prod.ext (mul_left_cancel₀ hnb (congrArg Prod.fst heq))
        (mul_left_cancel₀ hnb (congrArg Prod.snd heq))
  · intro α; exact ⟨(1, 0), by unfold isUnit eNorm; ring, by unfold eMul; apply Prod.ext <;> ring⟩
  · rintro α β ⟨u, hu, rfl⟩
    refine ⟨eConj u, ?_, ?_⟩
    · unfold isUnit eNorm eConj at *; calc (u.1 - u.2) ^ 2 - (u.1 - u.2) * (-u.2) + (-u.2) ^ 2
        = u.1 ^ 2 - u.1 * u.2 + u.2 ^ 2 := by ring
        _ = 1 := hu
    · rw [← eMul_assoc, eMul_comm (eConj u) u, eMul_conj, hu]
      unfold eMul; apply Prod.ext <;> ring
  · rintro α β γ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨eMul u v, ?_, (eMul_assoc u v γ).symm⟩
    unfold isUnit at *; rw [eNorm_mul, hu, hv]; ring
  · rintro α β ⟨u, hu, rfl⟩; unfold isUnit at hu; rw [eNorm_mul, hu, one_mul]

end B28D_1
