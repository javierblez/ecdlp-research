import Mathlib.Tactic.Ring

namespace B16D_1

/-- Sextic tower element `g = (g0 + g3*s) + (g1 + g4*s)*w + (g2 + g5*s)*w^2` (`w^3 = s`, `s^2 = xi`). -/
abbrev Tower6 (R : Type*) := R × R × R × R × R × R

def t6Mul {R : Type*} [CommRing R] (xi : R) (a b : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  let (b0, b1, b2, b3, b4, b5) := b
  (a0 * b0 + xi * (a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1),
   a0 * b1 + a1 * b0 + xi * (a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2),
   a0 * b2 + a1 * b1 + a2 * b0 + xi * (a3 * b5 + a4 * b4 + a5 * b3),
   a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + xi * (a4 * b5 + a5 * b4),
   a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 + xi * (a5 * b5),
   a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0)

def t6Conj {R : Type*} [CommRing R] (a : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  (a0, -a1, a2, -a3, a4, -a5)

/-- Karabina (2013) compressed cyclotomic squaring step updating ONLY `(g1, g4, g2, g5)`
    (completely independent of `A = (g0, g3)`!). -/
def karabinaCompSq {R : Type*} [CommRing R] (xi g1 g4 g2 g5 : R) : R × R × R × R :=
  (6 * xi * g2 * g5 + 2 * g1,
   3 * (g2 ^ 2 + xi * g5 ^ 2) - 2 * g4,
   3 * (g1 ^ 2 + xi * g4 ^ 2) - 2 * g2,
   6 * g1 * g4 + 2 * g5)

/-- Karabina (2013) Theorem 3.2 exact cleared-denominator 2x2 Cramer decompression over ANY `CommRing R`:
    under the unitary norm condition `g * conj(g) = 1` (`N_{12/6}(g) = 1`), the dropped coordinate
    pair `A = (g0, g3)` is determined by `(g1, g4, g2, g5)` via
    `D * g0 = g1 * (g1^2 - xi*g4^2) - xi*g5 * (xi*g5^2 - g2^2)` and
    `D * g3 = g4 * (g1^2 - xi*g4^2) - g2 * (xi*g5^2 - g2^2)` with `D = 2*(g1*g2 - xi*g4*g5)`. -/
theorem karabina_cramer_decompression {R : Type*} [CommRing R]
    (xi g0 g1 g2 g3 g4 g5 : R)
    (hcyc : t6Mul xi (g0, g1, g2, g3, g4, g5) (t6Conj (g0, g1, g2, g3, g4, g5)) = (1, 0, 0, 0, 0, 0)) :
    let D := 2 * (g1 * g2 - xi * g4 * g5)
    let rhs1 := xi * g5 ^ 2 - g2 ^ 2
    let rhs2 := g1 ^ 2 - xi * g4 ^ 2
    D * g0 = g1 * rhs2 - xi * g5 * rhs1 ∧
    D * g3 = g4 * rhs2 - g2 * rhs1 := by
  unfold t6Mul t6Conj at hcyc
  simp only [Prod.mk.injEq] at hcyc
  rcases hcyc with ⟨_, _, he2, _, he4, _⟩
  dsimp only
  constructor
  · calc 2 * (g1 * g2 - xi * g4 * g5) * g0
        = g1 * (g0 * g2 + g1 * -g1 + g2 * g0 + xi * (g3 * -g5 + g4 * g4 + g5 * -g3)) -
          xi * g5 * (g0 * g4 + g1 * -g3 + g2 * g2 + g3 * -g1 + g4 * g0 + xi * (g5 * -g5)) +
          (g1 * (g1 ^ 2 - xi * g4 ^ 2) - xi * g5 * (xi * g5 ^ 2 - g2 ^ 2)) := by ring
      _ = g1 * (g1 ^ 2 - xi * g4 ^ 2) - xi * g5 * (xi * g5 ^ 2 - g2 ^ 2) := by
          rw [he2, he4]; ring
  · calc 2 * (g1 * g2 - xi * g4 * g5) * g3
        = g4 * (g0 * g2 + g1 * -g1 + g2 * g0 + xi * (g3 * -g5 + g4 * g4 + g5 * -g3)) -
          g2 * (g0 * g4 + g1 * -g3 + g2 * g2 + g3 * -g1 + g4 * g0 + xi * (g5 * -g5)) +
          (g4 * (g1 ^ 2 - xi * g4 ^ 2) - g2 * (xi * g5 ^ 2 - g2 ^ 2)) := by ring
      _ = g4 * (g1 ^ 2 - xi * g4 ^ 2) - g2 * (xi * g5 ^ 2 - g2 ^ 2) := by
          rw [he2, he4]; ring

/-- Karabina (2013) compressed cyclotomic squaring step over ANY `CommRing R`:
    under the `G_{Φ_6}` cubic-adjugate relations `s*C^2 - A*B = -bar(B)` and `B^2 - A*C = bar(C)`
    (i.e. `g^(p^2 + p^4) = conj_6(g)`), the `(g1', g4', g2', g5')` outputs of full `F_{p^{12}}`
    squaring `g^2` equal `karabinaCompSq xi g1 g4 g2 g5`, completely independent of `(g0, g3)`. -/
theorem karabina_compressed_sq_exact {R : Type*} [CommRing R]
    (xi g0 g1 g2 g3 g4 g5 : R)
    (hB0 : xi * (2 * g2 * g5) - (g0 * g1 + xi * g3 * g4) = -g1)
    (hB1 : (g2 ^ 2 + xi * g5 ^ 2) - (g0 * g4 + g3 * g1) = g4)
    (hC0 : (g1 ^ 2 + xi * g4 ^ 2) - (g0 * g2 + xi * g3 * g5) = g2)
    (hC1 : 2 * g1 * g4 - (g0 * g5 + g3 * g2) = -g5) :
    let sq := t6Mul xi (g0, g1, g2, g3, g4, g5) (g0, g1, g2, g3, g4, g5)
    let ks := karabinaCompSq xi g1 g4 g2 g5
    sq.2.1 = ks.1 ∧ sq.2.2.2.2.1 = ks.2.1 ∧ sq.2.2.1 = ks.2.2.1 ∧ sq.2.2.2.2.2 = ks.2.2.2 := by
  unfold t6Mul karabinaCompSq
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc g0 * g1 + g1 * g0 + xi * (g2 * g5 + g3 * g4 + g4 * g3 + g5 * g2)
        = 6 * xi * g2 * g5 - 2 * (xi * (2 * g2 * g5) - (g0 * g1 + xi * g3 * g4)) := by ring
      _ = 6 * xi * g2 * g5 + 2 * g1 := by rw [hB0]; ring
  · calc g0 * g4 + g1 * g3 + g2 * g2 + g3 * g1 + g4 * g0 + xi * (g5 * g5)
        = 3 * (g2 ^ 2 + xi * g5 ^ 2) - 2 * ((g2 ^ 2 + xi * g5 ^ 2) - (g0 * g4 + g3 * g1)) := by ring
      _ = 3 * (g2 ^ 2 + xi * g5 ^ 2) - 2 * g4 := by rw [hB1]
  · calc g0 * g2 + g1 * g1 + g2 * g0 + xi * (g3 * g5 + g4 * g4 + g5 * g3)
        = 3 * (g1 ^ 2 + xi * g4 ^ 2) - 2 * ((g1 ^ 2 + xi * g4 ^ 2) - (g0 * g2 + xi * g3 * g5)) := by ring
      _ = 3 * (g1 ^ 2 + xi * g4 ^ 2) - 2 * g2 := by rw [hC0]
  · calc g0 * g5 + g1 * g4 + g2 * g3 + g3 * g2 + g4 * g1 + g5 * g0
        = 6 * g1 * g4 - 2 * (2 * g1 * g4 - (g0 * g5 + g3 * g2)) := by ring
      _ = 6 * g1 * g4 + 2 * g5 := by rw [hC1]; ring

end B16D_1
