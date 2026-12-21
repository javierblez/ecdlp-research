import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B15G_2

/-- Single step of Teske's (1998/2001) mixed `r`-adding + doubling Pollard-rho walk:
    `some i` adds jump `M i = u i • P + v i • Q`; `none` doubles `(X + X, 2*α, 2*β)`. -/
def teskeStep {ι G : Type*} [AddCommGroup G]
    (M : ι → G) (u v : ι → ℤ) (st : G × ℤ × ℤ) : Option ι → G × ℤ × ℤ
  | some i => (st.1 + M i, st.2.1 + u i, st.2.2 + v i)
  | none => (st.1 + st.1, 2 * st.2.1, 2 * st.2.2)

/-- Run a Teske mixed walk along an arbitrary trace `steps : List (Option ι)`. -/
def teskeRun {ι G : Type*} [AddCommGroup G]
    (M : ι → G) (u v : ι → ℤ) (st : G × ℤ × ℤ) : List (Option ι) → G × ℤ × ℤ
  | [] => st
  | s :: ss => teskeRun M u v (teskeStep M u v st s) ss

/-- Exact inductive scalar-tracking invariant for Teske's mixed `r`-adding + doubling walk
    over ANY `AddCommGroup G` and arbitrary jump table `M i = u i • P + v i • Q`. -/
theorem teskeRun_invariant {ι G : Type*} [AddCommGroup G]
    (P Q : G) (M : ι → G) (u v : ι → ℤ)
    (hM : ∀ i : ι, M i = u i • P + v i • Q) :
    ∀ (steps : List (Option ι)) (st : G × ℤ × ℤ),
      st.1 = st.2.1 • P + st.2.2 • Q →
      let res := teskeRun M u v st steps
      res.1 = res.2.1 • P + res.2.2 • Q
  | [], st, h => h
  | s :: ss, ⟨X, a, b⟩, h => by
    dsimp only at h
    cases s with
    | some i =>
      dsimp only [teskeRun, teskeStep]
      apply teskeRun_invariant P Q M u v hM ss (X + M i, a + u i, b + v i)
      dsimp only
      rw [h, hM i, add_zsmul, add_zsmul]
      abel
    | none =>
      dsimp only [teskeRun, teskeStep]
      apply teskeRun_invariant P Q M u v hM ss (X + X, 2 * a, 2 * b)
      dsimp only
      rw [h, mul_zsmul, mul_zsmul, two_zsmul, two_zsmul]
      abel

/-- Any collision `X1 = X2` between two Teske walk states yields `(a1 - a2)•P = (b2 - b1)•Q`. -/
theorem teske_collision_extract {G : Type*} [AddCommGroup G]
    (P Q X1 X2 : G) (a1 b1 a2 b2 : ℤ)
    (h1 : X1 = a1 • P + b1 • Q) (h2 : X2 = a2 • P + b2 • Q) (hcol : X1 = X2) :
    (a1 - a2) • P = (b2 - b1) • Q := by
  have heq : a1 • P + b1 • Q = a2 • P + b2 • Q := h1.symm.trans (hcol.trans h2)
  have hsub : (a1 - a2) • P - (b2 - b1) • Q = 0 := by
    calc (a1 - a2) • P - (b2 - b1) • Q
        = (a1 • P - a2 • P) - (b2 • Q - b1 • Q) := by rw [sub_zsmul, sub_zsmul]; abel
      _ = (a1 • P + b1 • Q) - (a2 • P + b2 • Q) := by abel
      _ = 0 := by rw [heq, sub_self]
  exact sub_eq_zero.mp hsub

end B15G_2
