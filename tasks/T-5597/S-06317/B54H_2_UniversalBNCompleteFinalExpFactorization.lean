import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B54H_2

def pBN {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1

def rBN {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

def rBNNeg {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 - 36 * u ^ 3 + 18 * u ^ 2 - 6 * u + 1

/-- Universal Barreto-Naehrig (`BN`, `k = 12, j = 0`) Complete Division-Free Easy+Hard
    Final-Exponentiation `(p^12 - 1) / r` Factorization & Scott `p`-Adic Expansion over ANY `CommRing R`. -/
theorem universal_bn_complete_final_exp_factorization {R : Type*} [CommRing R] (u : R) :
    let p := pBN u
    let r := rBN u
    let rm := rBNNeg u
    let hard := (p + 6 * u ^ 2) * (p ^ 2 + 36 * u ^ 4 - 1) + rm
    (p - 6 * u ^ 2 = r) ∧
    ((6 * u ^ 2) ^ 4 - (6 * u ^ 2) ^ 2 + 1 = r * rm) ∧
    (hard = p ^ 3 + (6 * u ^ 2) * p ^ 2 + (36 * u ^ 4 - 1) * p +
      (216 * u ^ 6 + 36 * u ^ 4 - 36 * u ^ 3 + 12 * u ^ 2 - 6 * u + 1)) ∧
    (p ^ 4 - p ^ 2 + 1 = r * hard) ∧
    (p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1)) ∧
    (p ^ 12 - 1 = r * ((p ^ 6 - 1) * (p ^ 2 + 1) * hard)) := by
  dsimp only
  set p := pBN u; set r := rBN u; set rm := rBNNeg u
  have hpr : p - 6 * u ^ 2 = r := by dsimp only [p, r, pBN, rBN]; ring
  have hcyc : (6 * u ^ 2) ^ 4 - (6 * u ^ 2) ^ 2 + 1 = r * rm := by dsimp only [r, rm, rBN, rBNNeg]; ring
  have hscott : (p + 6 * u ^ 2) * (p ^ 2 + 36 * u ^ 4 - 1) + rm =
      p ^ 3 + (6 * u ^ 2) * p ^ 2 + (36 * u ^ 4 - 1) * p +
        (216 * u ^ 6 + 36 * u ^ 4 - 36 * u ^ 3 + 12 * u ^ 2 - 6 * u + 1) := by
    dsimp only [rm, rBNNeg]; ring
  have hhard : p ^ 4 - p ^ 2 + 1 = r * ((p + 6 * u ^ 2) * (p ^ 2 + 36 * u ^ 4 - 1) + rm) := by
    calc p ^ 4 - p ^ 2 + 1
        = (p - 6 * u ^ 2) * ((p + 6 * u ^ 2) * (p ^ 2 + 36 * u ^ 4 - 1)) +
            ((6 * u ^ 2) ^ 4 - (6 * u ^ 2) ^ 2 + 1) := by ring
      _ = r * ((p + 6 * u ^ 2) * (p ^ 2 + 36 * u ^ 4 - 1)) + r * rm := by rw [hpr, hcyc]
      _ = r * ((p + 6 * u ^ 2) * (p ^ 2 + 36 * u ^ 4 - 1) + rm) := by ring
  have heasy : p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) := by ring
  refine ⟨hpr, hcyc, hscott, hhard, heasy, ?_⟩
  calc p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) := heasy
    _ = (p ^ 6 - 1) * (p ^ 2 + 1) * (r * ((p + 6 * u ^ 2) * (p ^ 2 + 36 * u ^ 4 - 1) + rm)) := by rw [hhard]
    _ = r * ((p ^ 6 - 1) * (p ^ 2 + 1) * ((p + 6 * u ^ 2) * (p ^ 2 + 36 * u ^ 4 - 1) + rm)) := by ring

end B54H_2
