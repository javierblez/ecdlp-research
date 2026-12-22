import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B51G_2

def vecDot {F : Type*} [Field F] : (d : ℕ) → ((Fin d → Bool) → F) → ((Fin d → Bool) → F) → F
  | 0, a, b => a Fin.elim0 * b Fin.elim0
  | d + 1, a, b =>
      vecDot d (fun t => a (Fin.cons false t)) (fun t => b (Fin.cons false t)) +
      vecDot d (fun t => a (Fin.cons true t)) (fun t => b (Fin.cons true t))

def ipaCommit {F : Type*} [Field F] (d : ℕ) (a b g h : (Fin d → Bool) → F) (U : F) : F :=
  vecDot d a g + vecDot d b h + vecDot d a b * U

def ipaL {F : Type*} [Field F] {d : ℕ} (a b g h : (Fin (d + 1) → Bool) → F) (U : F) : F :=
  vecDot d (fun t => a (Fin.cons false t)) (fun t => g (Fin.cons true t)) +
  vecDot d (fun t => b (Fin.cons true t)) (fun t => h (Fin.cons false t)) +
  vecDot d (fun t => a (Fin.cons false t)) (fun t => b (Fin.cons true t)) * U

def ipaR {F : Type*} [Field F] {d : ℕ} (a b g h : (Fin (d + 1) → Bool) → F) (U : F) : F :=
  vecDot d (fun t => a (Fin.cons true t)) (fun t => g (Fin.cons false t)) +
  vecDot d (fun t => b (Fin.cons false t)) (fun t => h (Fin.cons true t)) +
  vecDot d (fun t => a (Fin.cons true t)) (fun t => b (Fin.cons false t)) * U

private theorem vecDot_bilinear {F : Type*} [Field F] :
    ∀ (d : ℕ) (c1 c2 d1 d2 : F) (x1 x2 y1 y2 : (Fin d → Bool) → F),
      vecDot d (fun t => c1 * x1 t + c2 * x2 t) (fun t => d1 * y1 t + d2 * y2 t) =
        c1 * d1 * vecDot d x1 y1 + c1 * d2 * vecDot d x1 y2 +
        c2 * d1 * vecDot d x2 y1 + c2 * d2 * vecDot d x2 y2 := by
  intro d
  induction d with
  | zero => intro c1 c2 d1 d2 x1 x2 y1 y2; simp only [vecDot]; ring
  | succ d ih =>
    intro c1 c2 d1 d2 x1 x2 y1 y2
    simp only [vecDot]
    rw [ih c1 c2 d1 d2 (fun t => x1 (Fin.cons false t)) (fun t => x2 (Fin.cons false t))
          (fun t => y1 (Fin.cons false t)) (fun t => y2 (Fin.cons false t)),
        ih c1 c2 d1 d2 (fun t => x1 (Fin.cons true t)) (fun t => x2 (Fin.cons true t))
          (fun t => y1 (Fin.cons true t)) (fun t => y2 (Fin.cons true t))]
    ring

def ipaFoldedCommit {F : Type*} [Field F] :
    (d : ℕ) → ((Fin d → Bool) → F) → ((Fin d → Bool) → F) →
    ((Fin d → Bool) → F) → ((Fin d → Bool) → F) → F → (Fin d → F) → F
  | 0, a, b, g, h, U, _ => ipaCommit 0 a b g h U
  | d + 1, a, b, g, h, U, u =>
      let u0 := u 0
      let a' : (Fin d → Bool) → F := fun t => u0 * a (Fin.cons false t) + u0⁻¹ * a (Fin.cons true t)
      let b' : (Fin d → Bool) → F := fun t => u0⁻¹ * b (Fin.cons false t) + u0 * b (Fin.cons true t)
      let g' : (Fin d → Bool) → F := fun t => u0⁻¹ * g (Fin.cons false t) + u0 * g (Fin.cons true t)
      let h' : (Fin d → Bool) → F := fun t => u0 * h (Fin.cons false t) + u0⁻¹ * h (Fin.cons true t)
      ipaFoldedCommit d a' b' g' h' U (Fin.tail u)

def ipaAccumulatedP {F : Type*} [Field F] :
    (d : ℕ) → ((Fin d → Bool) → F) → ((Fin d → Bool) → F) →
    ((Fin d → Bool) → F) → ((Fin d → Bool) → F) → F → (Fin d → F) → F → F
  | 0, _, _, _, _, _, _, P => P
  | d + 1, a, b, g, h, U, u, P =>
      let u0 := u 0
      let P' := u0 ^ 2 * ipaL a b g h U + P + (u0 ^ 2)⁻¹ * ipaR a b g h U
      let a' : (Fin d → Bool) → F := fun t => u0 * a (Fin.cons false t) + u0⁻¹ * a (Fin.cons true t)
      let b' : (Fin d → Bool) → F := fun t => u0⁻¹ * b (Fin.cons false t) + u0 * b (Fin.cons true t)
      let g' : (Fin d → Bool) → F := fun t => u0⁻¹ * g (Fin.cons false t) + u0 * g (Fin.cons true t)
      let h' : (Fin d → Bool) → F := fun t => u0 * h (Fin.cons false t) + u0⁻¹ * h (Fin.cons true t)
      ipaAccumulatedP d a' b' g' h' U (Fin.tail u) P'

/-- Recursive `d`-Round Bulletproofs Inner-Product Argument (`IPA`) Vector & Generator Folding
    Completeness over ANY `Field F` and Arbitrary Depth `d : ℕ`. -/
theorem recursive_dround_bulletproofs_ipa
    {F : Type*} [Field F] :
    (∀ (d : ℕ) (a b g h : (Fin (d + 1) → Bool) → F) (U u0 : F), u0 ≠ 0 →
      let a' : (Fin d → Bool) → F := fun t => u0 * a (Fin.cons false t) + u0⁻¹ * a (Fin.cons true t)
      let b' : (Fin d → Bool) → F := fun t => u0⁻¹ * b (Fin.cons false t) + u0 * b (Fin.cons true t)
      let g' : (Fin d → Bool) → F := fun t => u0⁻¹ * g (Fin.cons false t) + u0 * g (Fin.cons true t)
      let h' : (Fin d → Bool) → F := fun t => u0 * h (Fin.cons false t) + u0⁻¹ * h (Fin.cons true t)
      ipaCommit d a' b' g' h' U = u0 ^ 2 * ipaL a b g h U + ipaCommit (d + 1) a b g h U + (u0 ^ 2)⁻¹ * ipaR a b g h U) ∧
    (∀ (d : ℕ) (a b g h : (Fin d → Bool) → F) (U : F) (u : Fin d → F),
      (∀ i : Fin d, u i ≠ 0) →
      ipaAccumulatedP d a b g h U u (ipaCommit d a b g h U) = ipaFoldedCommit d a b g h U u) := by
  have hstep : ∀ (d : ℕ) (a b g h : (Fin (d + 1) → Bool) → F) (U u0 : F), u0 ≠ 0 →
      ipaCommit d
        (fun t => u0 * a (Fin.cons false t) + u0⁻¹ * a (Fin.cons true t))
        (fun t => u0⁻¹ * b (Fin.cons false t) + u0 * b (Fin.cons true t))
        (fun t => u0⁻¹ * g (Fin.cons false t) + u0 * g (Fin.cons true t))
        (fun t => u0 * h (Fin.cons false t) + u0⁻¹ * h (Fin.cons true t)) U =
      u0 ^ 2 * ipaL a b g h U + ipaCommit (d + 1) a b g h U + (u0 ^ 2)⁻¹ * ipaR a b g h U := by
    intro d a b g h U u0 hu0
    unfold ipaCommit ipaL ipaR
    rw [vecDot_bilinear, vecDot_bilinear, vecDot_bilinear]
    simp only [vecDot]
    field_simp [hu0]; ring
  refine ⟨hstep, ?_⟩
  intro d
  induction d with
  | zero => intro a b g h U u _; rfl
  | succ d ih =>
    intro a b g h U u hu
    simp only [ipaAccumulatedP, ipaFoldedCommit]
    rw [← hstep d a b g h U (u 0) (hu 0)]
    exact ih _ _ _ _ U (Fin.tail u) (fun i => hu i.succ)

end B51G_2
