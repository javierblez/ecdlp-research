import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B26G_2

def hilbertH48 {R : Type*} [CommRing R] (X : R) : R :=
  X ^ 2 - 2835810000 * X + 6549518250000

/-- Exact `D = -48` (`h(-48) = 2`) CM `j`-Invariants & Classical Hilbert Class Polynomial `H_{-48}(X)`
    Theorem over ANY `CommRing R` containing `s` with `s^2 = 3`. -/
theorem cm_d48_j_invariants_and_hilbert_poly {R : Type*} [CommRing R] (s c X : R)
    (hs : s ^ 2 = 3) :
    let A2 := c ^ 2 * (-135 + 60 * s)
    let B2 := c ^ 3 * (694 - 420 * s)
    let A2' := c ^ 2 * (-135 - 60 * s)
    let B2' := c ^ 3 * (694 + 420 * s)
    let j1 := 1417905000 - 818626500 * s
    let j2 := 1417905000 + 818626500 * s
    (1728 * 4 * A2 ^ 3 = j1 * (4 * A2 ^ 3 + 27 * B2 ^ 2)) ∧
    (1728 * 4 * A2' ^ 3 = j2 * (4 * A2' ^ 3 + 27 * B2' ^ 2)) ∧
    (hilbertH48 X = (X - j1) * (X - j2)) ∧
    (hilbertH48 j1 = 0 ∧ hilbertH48 j2 = 0) := by
  dsimp only [hilbertH48]
  have hs3 : s ^ 3 = 3 * s := by calc s ^ 3 = s ^ 2 * s := by ring
    _ = 3 * s := by rw [hs]
  have hs4 : s ^ 4 = 9 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = 3 ^ 2 := by rw [hs]
    _ = 9 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ring_nf; simp only [hs, hs3, hs4]; ring
  · ring_nf; simp only [hs, hs3, hs4]; ring
  · ring_nf; simp only [hs]; ring
  · ring_nf; simp only [hs]; ring
  · ring_nf; simp only [hs]; ring

end B26G_2
