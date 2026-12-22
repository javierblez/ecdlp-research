import Mathlib.Tactic.Ring

namespace B121G_1

def circleMul {F : Type*} [CommRing F] (P Q : F × F) : F × F :=
  (P.1 * Q.1 - P.2 * Q.2, P.1 * Q.2 + P.2 * Q.1)

def circleJ {F : Type*} [CommRing F] (P : F × F) : F × F :=
  (P.1, -P.2)

def circlePi {F : Type*} [CommRing F] (P : F × F) : F × F :=
  (2 * P.1 ^ 2 - 1, 2 * P.1 * P.2)

def circlePiIter {F : Type*} [CommRing F] : ℕ → F × F → F × F
  | 0, P => P
  | k + 1, P => circlePi (circlePiIter k P)

/-- `Circle STARKs` (Haböck-Levit-Papini, ePrint 2024): Circle Group Law, Squaring Map `π`,
    Twin-Coset Circle-FFT `y`/`x`-Layer Folding & `d`-Round Iterated Squaring Closure Theorem. -/
theorem circle_starks_group_and_fft_folding {F : Type*} [CommRing F] :
    (∀ P Q R : F × F,
      (P.1 ^ 2 + P.2 ^ 2 = 1 → Q.1 ^ 2 + Q.2 ^ 2 = 1 →
        (circleMul P Q).1 ^ 2 + (circleMul P Q).2 ^ 2 = 1) ∧
      circleMul P Q = circleMul Q P ∧
      circleMul (circleMul P Q) R = circleMul P (circleMul Q R) ∧
      (P.1 ^ 2 + P.2 ^ 2 = 1 → circleMul P (circleJ P) = (1, 0)) ∧
      (P.1 ^ 2 + P.2 ^ 2 = 1 → circlePi P = circleMul P P) ∧
      circlePi (circleJ P) = circleJ (circlePi P)) ∧
    (∀ (x y f0 f1 g0 g1 α : F),
      let fp := f0 + y * f1
      let fm := f0 + (-y) * f1
      let gp := g0 + x * g1
      let gm := g0 + (-x) * g1
      y * (fp + fm) + α * (fp - fm) = 2 * y * (f0 + α * f1) ∧
      x * (gp + gm) + α * (gp - gm) = 2 * x * (g0 + α * g1) ∧
      2 * (-x) ^ 2 - 1 = 2 * x ^ 2 - 1) ∧
    (∀ (k : ℕ) (P : F × F), P.1 ^ 2 + P.2 ^ 2 = 1 →
      (circlePiIter k P).1 ^ 2 + (circlePiIter k P).2 ^ 2 = 1 ∧
      circlePiIter k (circleJ P) = circleJ (circlePiIter k P)) := by
  have hpi_on : ∀ P : F × F, P.1 ^ 2 + P.2 ^ 2 = 1 →
      (circlePi P).1 ^ 2 + (circlePi P).2 ^ 2 = 1 := by
    intro P hP
    dsimp only [circlePi]
    calc (2 * P.1 ^ 2 - 1) ^ 2 + (2 * P.1 * P.2) ^ 2
        = 4 * P.1 ^ 2 * (P.1 ^ 2 + P.2 ^ 2) - 4 * P.1 ^ 2 + 1 := by ring
      _ = 4 * P.1 ^ 2 * 1 - 4 * P.1 ^ 2 + 1 := by rw [hP]
      _ = 1 := by ring
  have hpi_J : ∀ P : F × F, circlePi (circleJ P) = circleJ (circlePi P) := by
    intro P; apply Prod.ext <;> dsimp only [circlePi, circleJ] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · intro P Q R
    refine ⟨?_, ?_, ?_, ?_, ?_, hpi_J P⟩
    · intro hP hQ
      dsimp only [circleMul]
      calc (P.1 * Q.1 - P.2 * Q.2) ^ 2 + (P.1 * Q.2 + P.2 * Q.1) ^ 2
          = (P.1 ^ 2 + P.2 ^ 2) * (Q.1 ^ 2 + Q.2 ^ 2) := by ring
        _ = 1 * 1 := by rw [hP, hQ]
        _ = 1 := by ring
    · apply Prod.ext <;> dsimp only [circleMul] <;> ring
    · apply Prod.ext <;> dsimp only [circleMul] <;> ring
    · intro hP
      apply Prod.ext <;> dsimp only [circleMul, circleJ]
      · calc P.1 * P.1 - P.2 * -P.2 = P.1 ^ 2 + P.2 ^ 2 := by ring
          _ = 1 := hP
      · ring
    · intro hP
      apply Prod.ext <;> dsimp only [circlePi, circleMul]
      · calc 2 * P.1 ^ 2 - 1 = 2 * P.1 ^ 2 - (P.1 ^ 2 + P.2 ^ 2) := by rw [hP]
          _ = P.1 * P.1 - P.2 * P.2 := by ring
      · ring
  · intro x y f0 f1 g0 g1 α fp fm gp gm
    dsimp only [fp, fm, gp, gm]
    refine ⟨by ring, by ring, by ring⟩
  · intro k P hP
    induction k with
    | zero => exact ⟨hP, rfl⟩
    | succ n ih =>
      refine ⟨hpi_on _ ih.1, ?_⟩
      dsimp only [circlePiIter]
      rw [ih.2, hpi_J]

end B121G_1
