import Mathlib.Tactic

/-!
# Procrustes, Kabsch, Rodrigues Rotation, SLERP, and Levenberg-Marquardt

Five geometric-alignment, 3D-rotation, and nonlinear-least-squares theorems:
1. Procrustes objective monotonicity in inner product.
2. Kabsch alignment error difference equals twice trace gain.
3. Rodrigues rotation fixes unit axis k.
4. SLERP linear endpoint and midpoint identities.
5. Levenberg-Marquardt damping shrinks step monotonically.
-/

namespace ProcrustesKabschRodriguesSLERPLM

theorem procrustes_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a2 b2 ip1 ip2 : K) (hle : ip1 ≤ ip2) :
    a2 + b2 - 2 * ip2 ≤ a2 + b2 - 2 * ip1 := by
  linarith

theorem kabsch_diff {K : Type*} [CommRing K] (na nb tr1 tr2 : K) :
    (na + nb - 2 * tr1) - (na + nb - 2 * tr2) = 2 * (tr2 - tr1) := by
  ring

theorem rodrigues_axis_fix {K : Type*} [CommRing K]
    (k1 k2 k3 c s : K) (hunit : k1 ^ 2 + k2 ^ 2 + k3 ^ 2 = 1) :
    let dot := k1 * k1 + k2 * k2 + k3 * k3
    (c * k1 + s * (k2 * k3 - k3 * k2) + (1 - c) * dot * k1,
     c * k2 + s * (k3 * k1 - k1 * k3) + (1 - c) * dot * k2,
     c * k3 + s * (k1 * k2 - k2 * k1) + (1 - c) * dot * k3) = (k1, k2, k3) := by
  dsimp only
  rw [show k1 * k1 + k2 * k2 + k3 * k3 = 1 by linear_combination hunit]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem slerp_endpoints {K : Type*} [Field K] [CharZero K] (w0 w1 : K) :
    let interp (t : K) := (1 - t) * w0 + t * w1
    interp 0 = w0 ∧ interp 1 = w1 ∧ interp (1 / 2) = (w0 + w1) / 2 := by
  dsimp only; exact ⟨by ring, by ring, by ring⟩

theorem lm_damping_mono {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (g h l1 l2 : K) (hg : 0 ≤ g) (hh : 0 < h)
    (hl1 : 0 ≤ l1) (hlt : l1 < l2) :
    0 ≤ g / (h + l2) ∧ g / (h + l2) ≤ g / (h + l1) :=
  ⟨div_nonneg hg (by linarith), div_le_div_of_nonneg_left hg (by linarith) (by linarith)⟩

end ProcrustesKabschRodriguesSLERPLM
