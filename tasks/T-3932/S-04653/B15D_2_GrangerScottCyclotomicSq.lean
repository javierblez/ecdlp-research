import Mathlib.Tactic.Ring

namespace B15D_2

/-- Cubic tower multiplication in `R[y]/(y^3 - v)` (modeling `F_{p^12} / F_{p^4}` over `R = F_{p^4}`). -/
def cMul {R : Type*} [CommRing R] (v : R) (x y : R × R × R) : R × R × R :=
  (x.1 * y.1 + v * (x.2.1 * y.2.2 + x.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + v * x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

/-- Cubic adjugate `cAdj v (g0, g1, g2) = g^(p^4) * g^(p^8)` (equals `g^(-1)` when `N_{12/4}(g) = 1`). -/
def cAdj {R : Type*} [CommRing R] (v : R) (g : R × R × R) : R × R × R :=
  (g.1 ^ 2 - v * g.2.1 * g.2.2,
   v * g.2.2 ^ 2 - g.1 * g.2.1,
   g.2.1 ^ 2 - g.1 * g.2.2)

/-- Granger-Scott (PKC 2010) Cyclotomic Squaring Theorem over ANY `CommRing R`:
    for every `g = (g0, g1, g2) ∈ G_{Φ_6}` satisfying `cAdj v g = (bar g0, -bar g1, bar g2)`
    (i.e. `g^(-1) = conj_{12/6}(g)`), squaring `g` eliminates ALL cross multiplications and equals
    `(3 * g0^2 - 2 * bar g0, 3 * v * g2^2 + 2 * bar g1, 3 * g1^2 - 2 * bar g2)` (only 3 squarings!). -/
theorem granger_scott_cyclotomic_squaring {R : Type*} [CommRing R]
    (v : R) (bar : R → R) (g0 g1 g2 : R)
    (hcyc : cAdj v (g0, g1, g2) = (bar g0, -bar g1, bar g2)) :
    cMul v (g0, g1, g2) (g0, g1, g2) =
      (3 * g0 ^ 2 - 2 * bar g0, 3 * v * g2 ^ 2 + 2 * bar g1, 3 * g1 ^ 2 - 2 * bar g2) := by
  unfold cAdj at hcyc
  have h0 : g0 ^ 2 - v * g1 * g2 = bar g0 := congrArg Prod.fst hcyc
  have h1 : v * g2 ^ 2 - g0 * g1 = -bar g1 := congrArg (fun p => p.2.1) hcyc
  have h2 : g1 ^ 2 - g0 * g2 = bar g2 := congrArg (fun p => p.2.2) hcyc
  unfold cMul
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · calc g0 * g0 + v * (g1 * g2 + g2 * g1)
        = 3 * g0 ^ 2 - 2 * (g0 ^ 2 - v * g1 * g2) := by ring
      _ = 3 * g0 ^ 2 - 2 * bar g0 := by rw [h0]
  · calc g0 * g1 + g1 * g0 + v * g2 * g2
        = 3 * v * g2 ^ 2 - 2 * (v * g2 ^ 2 - g0 * g1) := by ring
      _ = 3 * v * g2 ^ 2 - 2 * (-bar g1) := by rw [h1]
      _ = 3 * v * g2 ^ 2 + 2 * bar g1 := by ring
  · calc g0 * g2 + g1 * g1 + g2 * g0
        = 3 * g1 ^ 2 - 2 * (g1 ^ 2 - g0 * g2) := by ring
      _ = 3 * g1 ^ 2 - 2 * bar g2 := by rw [h2]

end B15D_2
