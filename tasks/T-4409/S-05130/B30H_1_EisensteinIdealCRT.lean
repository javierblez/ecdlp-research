import Mathlib.Tactic.Ring

namespace B30H_1

def eAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
def eSub (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.1, x.2 - y.2)
def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eConj (x : ℤ × ℤ) : ℤ × ℤ := (x.1 - x.2, -x.2)
def eNorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2
def eDvd (a b : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, b = eMul a q

/-- Eisenstein `ℤ[ω]` Norm-Coprime Bezout Ideal Generation, Product Divisibility & Abstract Chinese
    Remainder Theorem. -/
theorem eisenstein_norm_coprime_bezout_and_crt (α β : ℤ × ℤ) (u v : ℤ)
    (hcop : u * eNorm α + v * eNorm β = 1) :
    let γ := eMul (u, 0) (eConj α)
    let δ := eMul (v, 0) (eConj β)
    (eAdd (eMul γ α) (eMul δ β) = (1, 0)) ∧
    (∀ x : ℤ × ℤ, eDvd α x → eDvd β x → eDvd (eMul α β) x) ∧
    (∀ r1 r2 : ℤ × ℤ,
      let x := eAdd (eMul (eMul r2 γ) α) (eMul (eMul r1 δ) β)
      eDvd α (eSub x r1) ∧ eDvd β (eSub x r2)) := by
  dsimp only
  set γ := eMul (u, 0) (eConj α)
  set δ := eMul (v, 0) (eConj β)
  have hbez : eAdd (eMul γ α) (eMul δ β) = (1, 0) := by
    rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
    unfold γ δ eAdd eMul eConj; dsimp only
    unfold eNorm at hcop; dsimp only at hcop
    apply Prod.ext
    · calc (u * (a - b) - 0 * -b) * a - (u * -b + 0 * (a - b) - 0 * -b) * b +
            ((v * (c - d) - 0 * -d) * c - (v * -d + 0 * (c - d) - 0 * -d) * d)
          = u * (a ^ 2 - a * b + b ^ 2) + v * (c ^ 2 - c * d + d ^ 2) := by ring
        _ = 1 := hcop
    · ring
  have hmul_one : ∀ z : ℤ × ℤ, eMul z (1, 0) = z := fun ⟨z1, z2⟩ => by
    unfold eMul; apply Prod.ext <;> ring
  have hmul_add : ∀ x y z : ℤ × ℤ, eMul x (eAdd y z) = eAdd (eMul x y) (eMul x z) :=
    fun ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ => by unfold eMul eAdd; apply Prod.ext <;> ring
  have hmul_assoc : ∀ x y z : ℤ × ℤ, eMul (eMul x y) z = eMul x (eMul y z) :=
    fun ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ => by unfold eMul; apply Prod.ext <;> ring
  have hmul_comm : ∀ x y : ℤ × ℤ, eMul x y = eMul y x :=
    fun ⟨x1, x2⟩ ⟨y1, y2⟩ => by unfold eMul; apply Prod.ext <;> ring
  refine ⟨hbez, ?_, ?_⟩
  · rintro x ⟨q1, hq1⟩ ⟨q2, hq2⟩
    refine ⟨eAdd (eMul q2 γ) (eMul q1 δ), ?_⟩
    calc x = eMul x (1, 0) := (hmul_one x).symm
      _ = eMul x (eAdd (eMul γ α) (eMul δ β)) := by rw [← hbez]
      _ = eAdd (eMul x (eMul γ α)) (eMul x (eMul δ β)) := hmul_add _ _ _
      _ = eAdd (eMul (eMul β q2) (eMul γ α)) (eMul (eMul α q1) (eMul δ β)) := by
            exact congrArg₂ eAdd (congrArg (fun t => eMul t (eMul γ α)) hq2)
                                 (congrArg (fun t => eMul t (eMul δ β)) hq1)
      _ = eMul (eMul α β) (eAdd (eMul q2 γ) (eMul q1 δ)) := by
            rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩; rcases γ with ⟨g1, g2⟩; rcases δ with ⟨d1, d2⟩
            rcases q1 with ⟨p1, p2⟩; rcases q2 with ⟨r1, r2⟩
            unfold eMul eAdd; dsimp only; apply Prod.ext <;> ring
  · intro r1 r2
    constructor
    · refine ⟨eSub (eMul r2 γ) (eMul r1 γ), ?_⟩
      have h1 : r1 = eAdd (eMul (eMul r1 γ) α) (eMul (eMul r1 δ) β) := by
        calc r1 = eMul r1 (1, 0) := (hmul_one r1).symm
          _ = eMul r1 (eAdd (eMul γ α) (eMul δ β)) := by rw [← hbez]
          _ = eAdd (eMul r1 (eMul γ α)) (eMul r1 (eMul δ β)) := hmul_add _ _ _
          _ = eAdd (eMul (eMul r1 γ) α) (eMul (eMul r1 δ) β) :=
                congrArg₂ eAdd (hmul_assoc r1 γ α).symm (hmul_assoc r1 δ β).symm
      calc eSub (eAdd (eMul (eMul r2 γ) α) (eMul (eMul r1 δ) β)) r1
          = eSub (eAdd (eMul (eMul r2 γ) α) (eMul (eMul r1 δ) β))
                 (eAdd (eMul (eMul r1 γ) α) (eMul (eMul r1 δ) β)) := congrArg (eSub _) h1
        _ = eMul α (eSub (eMul r2 γ) (eMul r1 γ)) := by
              rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩; rcases γ with ⟨g1, g2⟩; rcases δ with ⟨d1, d2⟩
              rcases r1 with ⟨s1, s2⟩; rcases r2 with ⟨t1, t2⟩
              unfold eSub eAdd eMul; dsimp only; apply Prod.ext <;> ring
    · refine ⟨eSub (eMul r1 δ) (eMul r2 δ), ?_⟩
      have h2 : r2 = eAdd (eMul (eMul r2 γ) α) (eMul (eMul r2 δ) β) := by
        calc r2 = eMul r2 (1, 0) := (hmul_one r2).symm
          _ = eMul r2 (eAdd (eMul γ α) (eMul δ β)) := by rw [← hbez]
          _ = eAdd (eMul r2 (eMul γ α)) (eMul r2 (eMul δ β)) := hmul_add _ _ _
          _ = eAdd (eMul (eMul r2 γ) α) (eMul (eMul r2 δ) β) :=
                congrArg₂ eAdd (hmul_assoc r2 γ α).symm (hmul_assoc r2 δ β).symm
      calc eSub (eAdd (eMul (eMul r2 γ) α) (eMul (eMul r1 δ) β)) r2
          = eSub (eAdd (eMul (eMul r2 γ) α) (eMul (eMul r1 δ) β))
                 (eAdd (eMul (eMul r2 γ) α) (eMul (eMul r2 δ) β)) := congrArg (eSub _) h2
        _ = eMul β (eSub (eMul r1 δ) (eMul r2 δ)) := by
              rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩; rcases γ with ⟨g1, g2⟩; rcases δ with ⟨d1, d2⟩
              rcases r1 with ⟨s1, s2⟩; rcases r2 with ⟨t1, t2⟩
              unfold eSub eAdd eMul; dsimp only; apply Prod.ext <;> ring

end B30H_1
