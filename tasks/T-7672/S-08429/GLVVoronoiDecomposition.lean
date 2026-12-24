import Mathlib

namespace GLVVoronoiDecomposition

/-- Eisenstein norm `x² - x y + y²`. -/
def eNorm (x y : Int) : Int := x ^ 2 - x * y + y ^ 2

/-- Eisenstein multiplication in `Z[omega]`, `omega² + omega + 1 = 0`. -/
def eMul (a b c d : Int) : Int × Int :=
  (a * c - b * d, a * d + b * c - b * d)

/-- Sharp hexagonal Voronoi 1/3 division statement (ECDLP.R898J0.H1). -/
def SharpVoronoiDivision : Prop :=
  ∀ a b c d : Int, 0 < eNorm c d →
    ∃ q1 q2 : Int,
      let p := eMul q1 q2 c d
      3 * eNorm (a - p.1) (b - p.2) ≤ eNorm c d

/-- ECDLP.R898J0.H2: assuming sharp 1/3 Voronoi division, every scalar has a
GLV decomposition with sharp norm bound. -/
theorem glv_decomposition_of_sharp_voronoi
    (hV : SharpVoronoiDivision)
    {c d r lam : Int}
    (hr : 0 < eNorm c d) (hN : eNorm c d = r)
    (hcd : r ∣ c + d * lam)
    (hlam : r ∣ lam ^ 2 + lam + 1)
    (k : Int) :
    ∃ k1 k2 : Int,
      r ∣ (k - (k1 + k2 * lam)) ∧ 3 * eNorm k1 k2 ≤ r := by
  obtain ⟨q1, q2, hbound⟩ := hV k 0 c d hr
  let p := eMul q1 q2 c d
  let k1 : Int := k - p.1
  let k2 : Int := -p.2
  refine ⟨k1, k2, ?_, ?_⟩
  · have hlinear : p.1 + p.2 * lam =
        q1 * (c + d * lam) + q2 * ((c + d * lam) * lam - d * (lam ^ 2 + lam + 1)) := by
      dsimp [p]
      simp only [eMul]
      ring
    have hdiv : r ∣ p.1 + p.2 * lam := by
      rw [hlinear]
      exact dvd_add (dvd_mul_of_dvd_right hcd q1)
        (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left hcd lam)
          (dvd_mul_of_dvd_right hlam d)) q2)
    have heq : k - (k1 + k2 * lam) = p.1 + p.2 * lam := by
      dsimp [k1, k2]
      ring
    rw [heq]
    exact hdiv
  · have hb : 3 * eNorm (k - p.1) (0 - p.2) ≤ eNorm c d := by
      simpa [p] using hbound
    rw [hN] at hb
    simpa [k1, k2] using hb

end GLVVoronoiDecomposition
