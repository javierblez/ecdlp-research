import Mathlib.Tactic

namespace ECDLP.R405J0

/-- Wahby--Boneh codomain coefficient A' for the rational 3-torsion root x0. -/
def Acoef (x0 : ℤ) : ℤ := -30 * x0 ^ 2

/-- Wahby--Boneh codomain coefficient B' as a function of b. -/
def Bcoef (b : ℤ) : ℤ := 253 * b

/-- Discriminant factor D' = 4 A'^3 + 27 B'^2 of the codomain curve. -/
def Dcoef (b x0 : ℤ) : ℤ := 4 * (Acoef x0) ^ 3 + 27 * (Bcoef b) ^ 2

/-- The sixth-power consequence of x0^3 = -4b. -/
lemma x0_sixth_pow (b x0 : ℤ) (h : x0 ^ 3 = -4 * b) : x0 ^ 6 = 16 * b ^ 2 := by
  calc
    x0 ^ 6 = (x0 ^ 3) ^ 2 := by ring
    _ = (-4 * b) ^ 2 := by rw [h]
    _ = 16 * b ^ 2 := by ring

/-- The codomain discriminant equals 243 b^2 for every rational 3-torsion root. -/
lemma Dcoef_eq (b x0 : ℤ) (h : x0 ^ 3 = -4 * b) : Dcoef b x0 = 243 * b ^ 2 := by
  have h6 : x0 ^ 6 = 16 * b ^ 2 := x0_sixth_pow b x0 h
  have h3sq : (x0 ^ 2) ^ 3 = 16 * b ^ 2 := by
    rw [show (x0 ^ 2) ^ 3 = x0 ^ 6 by ring, h6]
  unfold Dcoef Acoef Bcoef
  calc
    4 * (-30 * x0 ^ 2) ^ 3 + 27 * (253 * b) ^ 2
        = -108000 * (x0 ^ 2) ^ 3 + 1728243 * b ^ 2 := by ring
    _ = -108000 * (16 * b ^ 2) + 1728243 * b ^ 2 := by rw [h3sq]
    _ = 243 * b ^ 2 := by ring

/-- The Hilbert CM invariant relation establishing j(E') = -12288000. -/
lemma j_rel (b x0 : ℤ) (h : x0 ^ 3 = -4 * b) :
    1728 * (4 * (Acoef x0) ^ 3) = -12288000 * Dcoef b x0 := by
  have h6 : x0 ^ 6 = 16 * b ^ 2 := x0_sixth_pow b x0 h
  have h3sq : (x0 ^ 2) ^ 3 = 16 * b ^ 2 := by
    rw [show (x0 ^ 2) ^ 3 = x0 ^ 6 by ring, h6]
  unfold Dcoef Acoef Bcoef
  calc
    1728 * (4 * (-30 * x0 ^ 2) ^ 3)
        = -186624000 * (x0 ^ 2) ^ 3 := by ring
    _ = -186624000 * (16 * b ^ 2) := by rw [h3sq]
    _ = -12288000 * (4 * (-30 * x0 ^ 2) ^ 3 + 27 * (253 * b) ^ 2) := by
      have hA : (-30 * x0 ^ 2) ^ 3 = -27000 * (16 * b ^ 2) := by
        rw [show (-30 * x0 ^ 2) ^ 3 = -27000 * (x0 ^ 2) ^ 3 by ring, h3sq]
      rw [hA]
      ring

/-- ECDLP.R405J0.H1: exact codomain discriminant and Hilbert CM invariant for the
Wahby--Boneh 3-isogeny whenever x0^3 = -4b. -/
theorem H1 (b x0 : ℤ) (h : x0 ^ 3 = -4 * b) :
    Dcoef b x0 = 243 * b ^ 2 ∧
      1728 * (4 * (Acoef x0) ^ 3) = -12288000 * Dcoef b x0 := by
  exact ⟨Dcoef_eq b x0 h, j_rel b x0 h⟩

end ECDLP.R405J0
