import Mathlib.Tactic.Ring

namespace B10B_2

def qMul {R : Type*} [CommRing R] (v : R) (a b : R × R) : R × R :=
  (a.1 * b.1 + v * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def qConj {R : Type*} [CommRing R] (a : R × R) : R × R := (a.1, -a.2)

def qNorm {R : Type*} [CommRing R] (v : R) (a : R × R) : R := a.1 ^ 2 - v * a.2 ^ 2

/-- Unitary cyclotomic inversion in `F_{p^12} / F_{p^6}`: after the easy final-exponentiation
    step `(p^6 - 1)`, every element has `N_{12/6}(a) = 1`, so `a^(-1) = conj(a)` with ZERO field inversions. -/
theorem cyclotomic_unitary_inv {R : Type*} [CommRing R] (v : R) (a : R × R)
    (hunit : qNorm v a = 1) :
    qMul v a (qConj a) = (1, 0) ∧ qMul v (qConj a) a = (1, 0) := by
  rcases a with ⟨a0, a1⟩
  unfold qMul qConj qNorm at *
  constructor
  · refine Prod.ext ?_ (by ring)
    calc a0 * a0 + v * a1 * -a1 = a0 ^ 2 - v * a1 ^ 2 := by ring
      _ = 1 := hunit
  · refine Prod.ext ?_ (by ring)
    calc a0 * a0 + v * -a1 * a1 = a0 ^ 2 - v * a1 ^ 2 := by ring
      _ = 1 := hunit

/-- Fast cyclotomic unitary squaring and subgroup closure: when `a0^2 - v*a1^2 = 1`,
    `a^2 = (2*a0^2 - 1, 2*a0*a1)` (eliminating `a1^2` completely), and unitary elements
    are closed under multiplication and conjugation. -/
theorem cyclotomic_unitary_sq_and_closure {R : Type*} [CommRing R] (v : R) (a b : R × R)
    (ha : qNorm v a = 1) (hb : qNorm v b = 1) :
    qMul v a a = (2 * a.1 ^ 2 - 1, 2 * a.1 * a.2) ∧
    qNorm v (qMul v a b) = 1 ∧
    qNorm v (qConj a) = 1 := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  unfold qMul qConj qNorm at *
  have hv : v * a1 ^ 2 = a0 ^ 2 - 1 := by
    have h1 := congrArg (a0 ^ 2 - ·) ha
    calc v * a1 ^ 2 = a0 ^ 2 - (a0 ^ 2 - v * a1 ^ 2) := by ring
      _ = a0 ^ 2 - 1 := h1
  refine ⟨Prod.ext ?_ (by ring), ?_, ?_⟩
  · calc a0 * a0 + v * a1 * a1 = a0 ^ 2 + v * a1 ^ 2 := by ring
      _ = a0 ^ 2 + (a0 ^ 2 - 1) := by rw [hv]
      _ = 2 * a0 ^ 2 - 1 := by ring
  · calc (a0 * b0 + v * a1 * b1) ^ 2 - v * (a0 * b1 + a1 * b0) ^ 2
        = (a0 ^ 2 - v * a1 ^ 2) * (b0 ^ 2 - v * b1 ^ 2) := by ring
      _ = 1 * 1 := by rw [ha, hb]
      _ = 1 := by ring
  · calc a0 ^ 2 - v * (-a1) ^ 2 = a0 ^ 2 - v * a1 ^ 2 := by ring
      _ = 1 := ha

end B10B_2
