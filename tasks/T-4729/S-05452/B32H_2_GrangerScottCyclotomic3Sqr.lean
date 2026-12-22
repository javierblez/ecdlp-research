import Mathlib.Tactic.Ring

namespace B32H_2

def fp4Mul {R : Type*} [CommRing R] (xi : R) (a b : R × R) : R × R :=
  (a.1 * b.1 + xi * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def fp4Sq {R : Type*} [CommRing R] (xi : R) (a : R × R) : R × R :=
  (a.1 ^ 2 + xi * a.2 ^ 2, 2 * a.1 * a.2)

def fp4T {R : Type*} [CommRing R] (xi : R) (a : R × R) : R × R :=
  (xi * a.2, a.1)

def fp6Mul {R : Type*} [CommRing R] (xi : R) (a b : R × R × R) : R × R × R :=
  let (a0, a1, a2) := a
  let (b0, b1, b2) := b
  (a0 * b0 + xi * (a1 * b2 + a2 * b1),
   a0 * b1 + a1 * b0 + xi * (a2 * b2),
   a0 * b2 + a1 * b1 + a2 * b0)

def fp12Mul {R : Type*} [CommRing R] (xi : R)
    (x y : (R × R × R) × (R × R × R)) : (R × R × R) × (R × R × R) :=
  let (g0, g1, g2) := fp6Mul xi x.1 y.1
  let (u0, u1, u2) := fp6Mul xi x.2 y.2
  let (v0, v1, v2) := fp6Mul xi x.1 y.2
  let (w0, w1, w2) := fp6Mul xi x.2 y.1
  ((g0 + xi * u2, g1 + u0, g2 + u1), (v0 + w0, v1 + w1, v2 + w2))

/-- Granger-Scott (PKC 2010) / Aranha et al. (EUROCRYPT 2011) `3`-`F_{p^4}`-Squaring formula
    in the cyclotomic subgroup `G_{Φ_6}(F_{p^{12}})`. -/
def grangerScottSqr {R : Type*} [CommRing R] (xi : R)
    (f : (R × R × R) × (R × R × R)) : (R × R × R) × (R × R × R) :=
  let ((g0, g1, g2), (h0, h1, h2)) := f
  let A2 := fp4Sq xi (g0, h1)
  let B2 := fp4Sq xi (h0, g2)
  let tC2 := fp4T xi (fp4Sq xi (g1, h2))
  let Ap := (3 * A2.1 - 2 * g0, 3 * A2.2 + 2 * h1)
  let Bp := (3 * tC2.1 + 2 * h0, 3 * tC2.2 - 2 * g2)
  let Cp := (3 * B2.1 - 2 * g1, 3 * B2.2 + 2 * h2)
  ((Ap.1, Cp.1, Bp.2), (Bp.1, Ap.2, Cp.2))

/-- Granger-Scott (PKC 2010) / Aranha (2011) Cyclotomic `G_{Φ_6}` `3`-Squaring Theorem & Cubic
    Galois Norm Product Identity over ANY `CommRing R`. -/
theorem granger_scott_cyclotomic_3sqr {R : Type*} [CommRing R]
    (xi ω g0 g1 g2 h0 h1 h2 : R)
    (hω : ω ^ 2 + ω + 1 = 0)
    -- Cyclotomic G_{Φ_6} defining equation `f^{p^4} * f^{p^8} = conj(f)` in F_{p^4} basis:
    (hA : fp4Sq xi (g0, h1) =
      let bc := fp4T xi (fp4Mul xi (h0, g2) (g1, h2))
      (bc.1 + g0, bc.2 - h1))
    (hB : fp4T xi (fp4Sq xi (g1, h2)) =
      let ab := fp4Mul xi (g0, h1) (h0, g2)
      (ab.1 - h0, ab.2 + g2))
    (hC : fp4Sq xi (h0, g2) =
      let ac := fp4Mul xi (g0, h1) (g1, h2)
      (ac.1 + g1, ac.2 - h2)) :
    (∀ (A B C t : R),
      ((A * A + t * (ω * B * (ω * C) + ω ^ 2 * C * (ω ^ 2 * B))) = A ^ 2 - t * B * C) ∧
      ((A * (ω ^ 2 * B) + ω * B * A + t * (ω ^ 2 * C * (ω * C))) = t * C ^ 2 - A * B) ∧
      ((A * (ω * C) + ω * B * (ω ^ 2 * B) + ω ^ 2 * C * A) = B ^ 2 - A * C)) ∧
    (grangerScottSqr xi ((g0, g1, g2), (h0, h1, h2)) =
      fp12Mul xi ((g0, g1, g2), (h0, h1, h2)) ((g0, g1, g2), (h0, h1, h2))) := by
  have hω3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
      _ = (ω - 1) * 0 + 1 := by rw [hω]
      _ = 1 := by ring
  have hω4 : ω ^ 4 = ω := by calc ω ^ 4 = ω ^ 3 * ω := by ring
    _ = 1 * ω := by rw [hω3]
    _ = ω := by ring
  constructor
  · intro A B C t
    refine ⟨?_, ?_, ?_⟩
    · calc A * A + t * (ω * B * (ω * C) + ω ^ 2 * C * (ω ^ 2 * B))
          = A ^ 2 - t * B * C + t * B * C * (ω ^ 2 + ω ^ 4 + 1) := by ring
        _ = A ^ 2 - t * B * C + t * B * C * (ω ^ 2 + ω + 1) := by rw [hω4]
        _ = A ^ 2 - t * B * C + t * B * C * 0 := by rw [hω]
        _ = A ^ 2 - t * B * C := by ring
    · calc A * (ω ^ 2 * B) + ω * B * A + t * (ω ^ 2 * C * (ω * C))
          = t * C ^ 2 * ω ^ 3 - A * B + A * B * (ω ^ 2 + ω + 1) := by ring
        _ = t * C ^ 2 * 1 - A * B + A * B * 0 := by rw [hω3, hω]
        _ = t * C ^ 2 - A * B := by ring
    · calc A * (ω * C) + ω * B * (ω ^ 2 * B) + ω ^ 2 * C * A
          = B ^ 2 * ω ^ 3 - A * C + A * C * (ω ^ 2 + ω + 1) := by ring
        _ = B ^ 2 * 1 - A * C + A * C * 0 := by rw [hω3, hω]
        _ = B ^ 2 - A * C := by ring
  · have hA1 := congrArg Prod.fst hA; have hA2 := congrArg Prod.snd hA
    have hB1 := congrArg Prod.fst hB; have hB2 := congrArg Prod.snd hB
    have hC1 := congrArg Prod.fst hC; have hC2 := congrArg Prod.snd hC
    unfold fp4Sq fp4Mul at hA1 hA2 hB1 hB2 hC1 hC2
    unfold fp4T at hA1 hA2 hB1 hB2
    dsimp only at hA1 hA2 hB1 hB2 hC1 hC2
    unfold grangerScottSqr fp12Mul fp6Mul fp4Sq fp4T; dsimp only
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · calc 3 * (g0 ^ 2 + xi * h1 ^ 2) - 2 * g0
          = (g0 ^ 2 + xi * h1 ^ 2) + 2 * (g0 ^ 2 + xi * h1 ^ 2) - 2 * g0 := by ring
        _ = (g0 ^ 2 + xi * h1 ^ 2) + 2 * (xi * (h0 * h2 + g2 * g1) + g0) - 2 * g0 := by rw [hA1]
        _ = g0 * g0 + xi * (g1 * g2 + g2 * g1) + xi * (h0 * h2 + h1 * h1 + h2 * h0) := by ring
    · calc 3 * (h0 ^ 2 + xi * g2 ^ 2) - 2 * g1
          = (h0 ^ 2 + xi * g2 ^ 2) + 2 * (h0 ^ 2 + xi * g2 ^ 2) - 2 * g1 := by ring
        _ = (h0 ^ 2 + xi * g2 ^ 2) + 2 * (g0 * g1 + xi * h1 * h2 + g1) - 2 * g1 := by rw [hC1]
        _ = g0 * g1 + g1 * g0 + xi * (g2 * g2) + (h0 * h0 + xi * (h1 * h2 + h2 * h1)) := by ring
    · calc 3 * (g1 ^ 2 + xi * h2 ^ 2) - 2 * g2
          = (g1 ^ 2 + xi * h2 ^ 2) + 2 * (g1 ^ 2 + xi * h2 ^ 2) - 2 * g2 := by ring
        _ = (g1 ^ 2 + xi * h2 ^ 2) + 2 * (g0 * g2 + h1 * h0 + g2) - 2 * g2 := by rw [hB2]
        _ = g0 * g2 + g1 * g1 + g2 * g0 + (h0 * h1 + h1 * h0 + xi * (h2 * h2)) := by ring
    · calc 3 * (xi * (2 * g1 * h2)) + 2 * h0
          = xi * (2 * g1 * h2) + 2 * (xi * (2 * g1 * h2)) + 2 * h0 := by ring
        _ = xi * (2 * g1 * h2) + 2 * (g0 * h0 + xi * h1 * g2 - h0) + 2 * h0 := by rw [hB1]
        _ = g0 * h0 + xi * (g1 * h2 + g2 * h1) + (h0 * g0 + xi * (h1 * g2 + h2 * g1)) := by ring
    · calc 3 * (2 * g0 * h1) + 2 * h1
          = 2 * g0 * h1 + 2 * (2 * g0 * h1) + 2 * h1 := by ring
        _ = 2 * g0 * h1 + 2 * (h0 * g1 + xi * g2 * h2 - h1) + 2 * h1 := by rw [hA2]
        _ = g0 * h1 + g1 * h0 + xi * (g2 * h2) + (h0 * g1 + h1 * g0 + xi * (h2 * g2)) := by ring
    · calc 3 * (2 * h0 * g2) + 2 * h2
          = 2 * h0 * g2 + 2 * (2 * h0 * g2) + 2 * h2 := by ring
        _ = 2 * h0 * g2 + 2 * (g0 * h2 + h1 * g1 - h2) + 2 * h2 := by rw [hC2]
        _ = g0 * h2 + g1 * h1 + g2 * h0 + (h0 * g2 + h1 * g1 + h2 * g0) := by ring

end B32H_2
