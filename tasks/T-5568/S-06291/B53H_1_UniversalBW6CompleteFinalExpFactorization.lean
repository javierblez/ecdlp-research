import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B53H_1

def t0BW6 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 3

def phiBW6 {R : Type*} [CommRing R] (u : R) : R :=
  (u - 1) ^ 4 + (u - 1) ^ 2 + 1

/-- Universal `BW6` (`k = 6, j = 0`, covering `BW6-761, BW6-753, BW6-633, ...` for ALL `(h_t, h_y)`)
    Exact `G_1` Cofactor & Complete Easy+Hard Final-Exponentiation `(p^6 - 1) / r` Factorization. -/
theorem universal_bw6_complete_final_exp_factorization {R : Type*} [CommRing R]
    (u r p ht hy : R)
    (hr3 : 3 * r = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u)
    (hp12 : 12 * p = 3 * (t0BW6 u + ht * r) ^ 2 + (t0BW6 u + 3 * hy * r) ^ 2) :
    let t0 := t0BW6 u
    let t := t0 + ht * r
    let Φ := phiBW6 u
    let Qp := 12 * Φ + 6 * (ht + hy) * t0 + (3 * ht ^ 2 + 9 * hy ^ 2) * r
    (12 * (p + 1 - t) = r * (Qp - 12 * ht)) ∧
    (12 * (p - (t0 - 1)) = r * Qp) ∧
    (p ^ 6 - 1 = (p ^ 3 - 1) * (p + 1) * (p ^ 2 - p + 1)) ∧
    (12 * (p ^ 6 - 1) = r * ((p ^ 3 - 1) * (p + 1) * (Qp * (p + t0 - 2) + 36 * Φ))) := by
  dsimp only
  set t0 := t0BW6 u
  set Φ := phiBW6 u
  set Qp := 12 * Φ + 6 * (ht + hy) * t0 + (3 * ht ^ 2 + 9 * hy ^ 2) * r
  have hcyc : (t0 - 1) ^ 2 - (t0 - 1) + 1 = 3 * Φ * r := by
    have hpoly : (t0 - 1) ^ 2 - (t0 - 1) + 1 = Φ * ((u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u) := by
      dsimp only [t0, Φ, t0BW6, phiBW6]; ring
    rw [hpoly, ← hr3]; ring
  have h12ord : 12 * (p + 1 - (t0 + ht * r)) = r * (Qp - 12 * ht) := by
    calc 12 * (p + 1 - (t0 + ht * r))
        = (12 * p) + 12 - 12 * (t0 + ht * r) := by ring
      _ = 3 * (t0 + ht * r) ^ 2 + (t0 + 3 * hy * r) ^ 2 + 12 - 12 * (t0 + ht * r) := by rw [hp12]
      _ = 4 * ((t0 - 1) ^ 2 - (t0 - 1) + 1) +
            r * (6 * (ht + hy) * t0 - 12 * ht + (3 * ht ^ 2 + 9 * hy ^ 2) * r) := by ring
      _ = 4 * (3 * Φ * r) +
            r * (6 * (ht + hy) * t0 - 12 * ht + (3 * ht ^ 2 + 9 * hy ^ 2) * r) := by rw [hcyc]
      _ = r * (Qp - 12 * ht) := by dsimp only [Qp]; ring
  have h12pt : 12 * (p - (t0 - 1)) = r * Qp := by
    calc 12 * (p - (t0 - 1)) = 12 * (p + 1 - (t0 + ht * r)) + 12 * ht * r := by ring
      _ = r * (Qp - 12 * ht) + 12 * ht * r := by rw [h12ord]
      _ = r * Qp := by ring
  have heasy : p ^ 6 - 1 = (p ^ 3 - 1) * (p + 1) * (p ^ 2 - p + 1) := by ring
  have hhard : 12 * (p ^ 2 - p + 1) = r * (Qp * (p + t0 - 2) + 36 * Φ) := by
    calc 12 * (p ^ 2 - p + 1)
        = (12 * (p - (t0 - 1))) * (p + t0 - 2) + 12 * ((t0 - 1) ^ 2 - (t0 - 1) + 1) := by ring
      _ = (r * Qp) * (p + t0 - 2) + 12 * (3 * Φ * r) := by rw [h12pt, hcyc]
      _ = r * (Qp * (p + t0 - 2) + 36 * Φ) := by ring
  refine ⟨h12ord, h12pt, heasy, ?_⟩
  calc 12 * (p ^ 6 - 1)
      = (p ^ 3 - 1) * (p + 1) * (12 * (p ^ 2 - p + 1)) := by rw [heasy]; ring
    _ = (p ^ 3 - 1) * (p + 1) * (r * (Qp * (p + t0 - 2) + 36 * Φ)) := by rw [hhard]
    _ = r * ((p ^ 3 - 1) * (p + 1) * (Qp * (p + t0 - 2) + 36 * Φ)) := by ring

end B53H_1
