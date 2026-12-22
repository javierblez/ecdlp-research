import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

namespace B37D_2

def psiFrob {F : Type*} [Field F] (σ : F →+* F) (cx cy : F) (P : F × F) : F × F :=
  (cx * σ P.1, cy * σ P.2)

def psiIter {F : Type*} [Field F] (σ : F →+* F) (cx cy : F) : ℕ → F × F → F × F
  | 0, P => P
  | k + 1, P => psiFrob σ cx cy (psiIter σ cx cy k P)

/-- `j = 0` Sextic-Twist `G_2(F_{p^2})` Iterated Frobenius Order-12 Cycle Theorem (`ψ^2 = (ω*x, -y)`,
    `ψ^6 = -id`, `ψ^12 = id`) over ANY `Field F` with quadratic Frobenius involution `σ`. -/
theorem j0_g2_frobenius_order12_cycle {F : Type*} [Field F]
    (σ : F →+* F) (cx cy ω : F)
    (hσ2 : ∀ a : F, σ (σ a) = a)
    (hcx : cx * σ cx = ω) (hcy : cy * σ cy = -1)
    (hω : ω ^ 2 + ω + 1 = 0) :
    ∀ x y : F,
      psiIter σ cx cy 2 (x, y) = (ω * x, -y) ∧
      psiIter σ cx cy 4 (x, y) = (ω ^ 2 * x, y) ∧
      psiIter σ cx cy 6 (x, y) = (x, -y) ∧
      psiIter σ cx cy 12 (x, y) = (x, y) := by
  have hω3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
      _ = (ω - 1) * 0 + 1 := by rw [hω]
      _ = 1 := by ring
  have h2 : ∀ a b : F, psiIter σ cx cy 2 (a, b) = (ω * a, -b) := fun a b => by
    simp only [psiIter, psiFrob, map_mul, hσ2]
    apply Prod.ext
    · calc cx * (σ cx * a) = (cx * σ cx) * a := by ring
        _ = ω * a := by rw [hcx]
    · calc cy * (σ cy * b) = (cy * σ cy) * b := by ring
        _ = (-1) * b := by rw [hcy]
        _ = -b := by ring
  have hadd : ∀ m n P, psiIter σ cx cy (m + n) P = psiIter σ cx cy m (psiIter σ cx cy n P) := by
    intro m
    induction m with
    | zero => intro n P; simp [psiIter]
    | succ k ih =>
      intro n P
      have : k + 1 + n = (k + n) + 1 := by omega
      rw [this]; unfold psiIter; rw [ih n P]
  have h4 : ∀ a b : F, psiIter σ cx cy 4 (a, b) = (ω ^ 2 * a, b) := fun a b => by
    rw [show (4 : ℕ) = 2 + 2 from rfl, hadd 2 2, h2 a b, h2]
    apply Prod.ext <;> ring
  have h6 : ∀ a b : F, psiIter σ cx cy 6 (a, b) = (a, -b) := fun a b => by
    rw [show (6 : ℕ) = 2 + 4 from rfl, hadd 2 4, h4 a b, h2]
    apply Prod.ext
    · calc ω * (ω ^ 2 * a) = ω ^ 3 * a := by ring
        _ = 1 * a := by rw [hω3]
        _ = a := one_mul a
    · ring
  intro x y
  have p12 : psiIter σ cx cy 12 (x, y) = (x, y) := by
    rw [show (12 : ℕ) = 6 + 6 from rfl, hadd 6 6, h6 x y, h6 x (-y)]
    apply Prod.ext <;> ring
  exact ⟨h2 x y, h4 x y, h6 x y, p12⟩

end B37D_2
