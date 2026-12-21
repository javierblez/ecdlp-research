import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B30C_2

def pFr {R : Type*} [CommRing R] (x : R) : R :=
  25 * x ^ 4 + 25 * x ^ 3 + 25 * x ^ 2 + 10 * x + 3

def tFr {R : Type*} [CommRing R] (x : R) : R :=
  10 * x ^ 2 + 5 * x + 3

def rFr {R : Type*} [CommRing R] (x : R) : R :=
  25 * x ^ 4 + 25 * x ^ 3 + 15 * x ^ 2 + 5 * x + 1

/-- Universal Freeman (ANTS 2006) `k = 10` Prime-Order (`ρ = 1`) Pairing-Friendly Family Theorem
    over ANY `CommRing R`:
    proves `p + 1 - t = r`, degree-4→2 Pell cancellation `4*p - t^2 = 15*x^2 + 10*x + 3`,
    exact `Φ_10(t - 1)` quotient, and full `r ∣ Φ_10(p)` & `r ∣ (p^10 - 1)`! -/
theorem universal_freeman_k10_family {R : Type*} [CommRing R] (x : R) :
    let p := pFr x
    let t := tFr x
    let r := rFr x
    let a := t - 1
    (p + 1 - t = r) ∧
    (4 * p - t ^ 2 = 15 * x ^ 2 + 10 * x + 3) ∧
    (a ^ 4 - a ^ 3 + a ^ 2 - a + 1 = (400 * x ^ 4 + 400 * x ^ 3 + 240 * x ^ 2 + 60 * x + 11) * r) ∧
    (r ∣ (p ^ 4 - p ^ 3 + p ^ 2 - p + 1)) ∧
    (r ∣ (p ^ 10 - 1)) := by
  dsimp only
  set p := pFr x
  set t := tFr x
  set r := rFr x
  set a := t - 1
  have hpr : p = r + a := by dsimp only [p, pFr, r, rFr, a, t, tFr]; ring
  have hphi_a : a ^ 4 - a ^ 3 + a ^ 2 - a + 1 =
      (400 * x ^ 4 + 400 * x ^ 3 + 240 * x ^ 2 + 60 * x + 11) * r := by
    dsimp only [a, t, tFr, r, rFr]; ring
  have hphi_p : r ∣ (p ^ 4 - p ^ 3 + p ^ 2 - p + 1) := by
    refine ⟨r ^ 3 + 4 * r ^ 2 * a + 6 * r * a ^ 2 + 4 * a ^ 3 - r ^ 2 - 3 * r * a - 3 * a ^ 2 +
        r + 2 * a - 1 + (400 * x ^ 4 + 400 * x ^ 3 + 240 * x ^ 2 + 60 * x + 11), ?_⟩
    calc p ^ 4 - p ^ 3 + p ^ 2 - p + 1
        = (r + a) ^ 4 - (r + a) ^ 3 + (r + a) ^ 2 - (r + a) + 1 := by rw [hpr]
      _ = r * (r ^ 3 + 4 * r ^ 2 * a + 6 * r * a ^ 2 + 4 * a ^ 3 - r ^ 2 - 3 * r * a - 3 * a ^ 2 +
            r + 2 * a - 1) + (a ^ 4 - a ^ 3 + a ^ 2 - a + 1) := by ring
      _ = r * (r ^ 3 + 4 * r ^ 2 * a + 6 * r * a ^ 2 + 4 * a ^ 3 - r ^ 2 - 3 * r * a - 3 * a ^ 2 +
            r + 2 * a - 1) + (400 * x ^ 4 + 400 * x ^ 3 + 240 * x ^ 2 + 60 * x + 11) * r := by rw [hphi_a]
      _ = _ := by ring
  refine ⟨by dsimp only [p, pFr, t, tFr, r, rFr]; ring,
          by dsimp only [p, pFr, t, tFr]; ring,
          hphi_a, hphi_p, ?_⟩
  rcases hphi_p with ⟨q, hq⟩
  refine ⟨(p ^ 5 - 1) * (p + 1) * q, ?_⟩
  calc p ^ 10 - 1 = (p ^ 5 - 1) * (p + 1) * (p ^ 4 - p ^ 3 + p ^ 2 - p + 1) := by ring
    _ = (p ^ 5 - 1) * (p + 1) * (r * q) := by rw [hq]
    _ = r * ((p ^ 5 - 1) * (p + 1) * q) := by ring

end B30C_2
