import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B09F_2

def eNorm (a0 a1 : ℤ) : ℤ := a0 ^ 2 - a0 * a1 + a1 ^ 2
def eMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1 - a.2 * b.2)
def eConj (b : ℤ × ℤ) : ℤ × ℤ := (b.1 - b.2, -b.2)

/-- Core `A_2` hexagonal Voronoi lemma: if `|A| ≤ D`, `|B| ≤ D`, and `|A + B| ≤ D`, then
    `A^2 + B^2 + (A + B)^2 ≤ 2 * D^2` (tight at the hexagonal vertices `(D, 0)`, `(0, D)`, `(D, -D)`). -/
theorem hex_voronoi_quad_bound (A B D : ℤ)
    (hA1 : -D ≤ A) (hA2 : A ≤ D)
    (hB1 : -D ≤ B) (hB2 : B ≤ D)
    (hS1 : -D ≤ A + B) (hS2 : A + B ≤ D) :
    A ^ 2 + B ^ 2 + (A + B) ^ 2 ≤ 2 * D ^ 2 := by
  by_cases hAB : 0 ≤ A * B
  · nlinarith
  · by_cases hA0 : 0 ≤ A
    · have hB0 : B ≤ 0 := by nlinarith
      by_cases hsum : 0 ≤ A + B
      · nlinarith
      · nlinarith
    · have hB0 : 0 ≤ B := by nlinarith
      by_cases hsum : 0 ≤ A + B
      · nlinarith
      · nlinarith

/-- Sharp `A_2` hexagonal Voronoi Euclidean bound in `Z[ω]`: under the 6 hexagonal half-space
    inequalities `|2*e0 - e1| ≤ N(b)`, `|2*e1 - e0| ≤ N(b)`, `|e0 + e1| ≤ N(b)`, the remainder
    `r = a - b*q` satisfies the exact covering-radius bound `3 * N(r) ≤ N(b)` (`1/3` factor). -/
theorem eisenstein_hex_voronoi_one_third (a b q : ℤ × ℤ)
    (hb : 0 < eNorm b.1 b.2)
    (h1 : -(eNorm b.1 b.2) ≤ 2 * ((eMul a (eConj b)).1 - eNorm b.1 b.2 * q.1) -
            ((eMul a (eConj b)).2 - eNorm b.1 b.2 * q.2) ∧
          2 * ((eMul a (eConj b)).1 - eNorm b.1 b.2 * q.1) -
            ((eMul a (eConj b)).2 - eNorm b.1 b.2 * q.2) ≤ eNorm b.1 b.2)
    (h2 : -(eNorm b.1 b.2) ≤ 2 * ((eMul a (eConj b)).2 - eNorm b.1 b.2 * q.2) -
            ((eMul a (eConj b)).1 - eNorm b.1 b.2 * q.1) ∧
          2 * ((eMul a (eConj b)).2 - eNorm b.1 b.2 * q.2) -
            ((eMul a (eConj b)).1 - eNorm b.1 b.2 * q.1) ≤ eNorm b.1 b.2)
    (h3 : -(eNorm b.1 b.2) ≤ ((eMul a (eConj b)).1 - eNorm b.1 b.2 * q.1) +
            ((eMul a (eConj b)).2 - eNorm b.1 b.2 * q.2) ∧
          ((eMul a (eConj b)).1 - eNorm b.1 b.2 * q.1) +
            ((eMul a (eConj b)).2 - eNorm b.1 b.2 * q.2) ≤ eNorm b.1 b.2) :
    let bq := eMul b q
    3 * eNorm (a.1 - bq.1) (a.2 - bq.2) ≤ eNorm b.1 b.2 := by
  dsimp only
  set nb : ℤ := eNorm b.1 b.2
  set e0 : ℤ := (eMul a (eConj b)).1 - nb * q.1
  set e1 : ℤ := (eMul a (eConj b)).2 - nb * q.2
  have hfac : eNorm e0 e1 = nb * eNorm (a.1 - (eMul b q).1) (a.2 - (eMul b q).2) := by
    dsimp only [e0, e1, nb]
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases q with ⟨q0, q1⟩
    unfold eNorm eMul eConj; dsimp only; ring
  have hhex := hex_voronoi_quad_bound (2 * e0 - e1) (2 * e1 - e0) nb h1.1 h1.2 h2.1 h2.2
    (by linarith [h3.1]) (by linarith [h3.2])
  have h6 : 6 * eNorm e0 e1 = (2 * e0 - e1) ^ 2 + (2 * e1 - e0) ^ 2 + ((2 * e0 - e1) + (2 * e1 - e0)) ^ 2 := by
    unfold eNorm; ring
  have h3e : 3 * eNorm e0 e1 ≤ nb ^ 2 := by linarith
  have hmul : nb * (3 * eNorm (a.1 - (eMul b q).1) (a.2 - (eMul b q).2)) ≤ nb * nb := by
    linarith
  nlinarith

end B09F_2
