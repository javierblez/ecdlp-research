import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B50H_2

/-- Universal `j = 0` GLV (Gallant-Lambert-Vanstone CRYPTO 2001) 2D Babai Nearest-Plane Scalar
    Decomposition: Exact Modular Reconstruction, Group Reconstruction `k•P = k1•P + k2•φ(P)` &
    Sharp Half-Length `L_∞` Bounds `2*|k1| ≤ |a1| + |a2|` and `2*|k2| ≤ |b1| + |b2|`. -/
theorem universal_j0_glv_babai_rounding_bound
    {G : Type*} [AddCommGroup G]
    (r lam a1 b1 a2 b2 k : ℤ) (hr : 0 < r)
    (hv1 : r ∣ (a1 + b1 * lam)) (hv2 : r ∣ (a2 + b2 * lam))
    (hdet : a1 * b2 - a2 * b1 = r) :
    let c1 := (2 * b2 * k + r) / (2 * r)
    let c2 := (2 * (-b1) * k + r) / (2 * r)
    let k1 := k - c1 * a1 - c2 * a2
    let k2 := -c1 * b1 - c2 * b2
    (r ∣ (k1 + k2 * lam - k)) ∧
    (∀ (P φP : G), r • P = 0 → φP = lam • P → k • P = k1 • P + k2 • φP) ∧
    (2 * |k1| ≤ |a1| + |a2| ∧ 2 * |k2| ≤ |b1| + |b2|) := by
  dsimp only
  set c1 := (2 * b2 * k + r) / (2 * r)
  set c2 := (2 * (-b1) * k + r) / (2 * r)
  set k1 := k - c1 * a1 - c2 * a2
  set k2 := -c1 * b1 - c2 * b2
  have hmod : r ∣ (k1 + k2 * lam - k) := by
    rcases hv1 with ⟨q1, hq1⟩; rcases hv2 with ⟨q2, hq2⟩
    refine ⟨-c1 * q1 - c2 * q2, ?_⟩
    calc k1 + k2 * lam - k = -c1 * (a1 + b1 * lam) - c2 * (a2 + b2 * lam) := by dsimp only [k1, k2]; ring
      _ = -c1 * (r * q1) - c2 * (r * q2) := by rw [hq1, hq2]
      _ = r * (-c1 * q1 - c2 * q2) := by ring
  have h2r : 0 < 2 * r := by omega
  have he1 : -r ≤ 2 * (b2 * k - r * c1) ∧ 2 * (b2 * k - r * c1) ≤ r := by
    have hdiv : 2 * b2 * k + r = (2 * r) * c1 + (2 * b2 * k + r) % (2 * r) :=
      (Int.mul_ediv_add_emod (2 * b2 * k + r) (2 * r)).symm
    have h0 : 0 ≤ (2 * b2 * k + r) % (2 * r) := Int.emod_nonneg _ (by omega)
    have h1 : (2 * b2 * k + r) % (2 * r) < 2 * r := Int.emod_lt_of_pos _ h2r
    constructor <;> linarith
  have he2 : -r ≤ 2 * (-b1 * k - r * c2) ∧ 2 * (-b1 * k - r * c2) ≤ r := by
    have hdiv : 2 * (-b1) * k + r = (2 * r) * c2 + (2 * (-b1) * k + r) % (2 * r) :=
      (Int.mul_ediv_add_emod (2 * (-b1) * k + r) (2 * r)).symm
    have h0 : 0 ≤ (2 * (-b1) * k + r) % (2 * r) := Int.emod_nonneg _ (by omega)
    have h1 : (2 * (-b1) * k + r) % (2 * r) < 2 * r := Int.emod_lt_of_pos _ h2r
    constructor <;> linarith
  set e1 := 2 * (b2 * k - r * c1)
  set e2 := 2 * (-b1 * k - r * c2)
  have h2rk1 : 2 * r * k1 = a1 * e1 + a2 * e2 := by
    calc 2 * r * k1 = 2 * (a1 * b2 - a2 * b1) * k - 2 * r * c1 * a1 - 2 * r * c2 * a2 := by
          dsimp only [k1]; rw [hdet]; ring
      _ = a1 * e1 + a2 * e2 := by dsimp only [e1, e2]; ring
  have h2rk2 : 2 * r * k2 = b1 * e1 + b2 * e2 := by
    dsimp only [k2, e1, e2]; ring
  have hmul_abs : ∀ u v : ℤ, -r ≤ v → v ≤ r → u * v ≤ |u| * r ∧ -(|u| * r) ≤ u * v := by
    intro u v hv1' hv2'
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]; constructor <;> nlinarith
    · rw [abs_of_nonpos hu]; constructor <;> nlinarith
  have ha1e := hmul_abs a1 e1 he1.1 he1.2
  have ha2e := hmul_abs a2 e2 he2.1 he2.2
  have hb1e := hmul_abs b1 e1 he1.1 he1.2
  have hb2e := hmul_abs b2 e2 he2.1 he2.2
  refine ⟨hmod, ?_, ?_, ?_⟩
  · intro P φP hrP hφP
    rcases hmod with ⟨m, hm⟩
    have hk_eq : k1 + k2 * lam = k + m * r := by linarith
    calc k • P = (k + m * r) • P := by rw [add_zsmul, mul_zsmul, hrP, zsmul_zero, add_zero]
      _ = (k1 + k2 * lam) • P := by rw [← hk_eq]
      _ = k1 • P + k2 • φP := by rw [add_zsmul, mul_zsmul, hφP]
  · have hpos1 : 2 * r * k1 ≤ r * (|a1| + |a2|) := by linarith [h2rk1, ha1e.1, ha2e.1]
    have hneg1 : -(r * (|a1| + |a2|)) ≤ 2 * r * k1 := by linarith [h2rk1, ha1e.2, ha2e.2]
    have h1 : 2 * k1 ≤ |a1| + |a2| := by nlinarith
    have h2 : -(|a1| + |a2|) ≤ 2 * k1 := by nlinarith
    rcases le_total 0 k1 with hk1 | hk1
    · rw [abs_of_nonneg hk1]; linarith
    · rw [abs_of_nonpos hk1]; linarith
  · have hpos2 : 2 * r * k2 ≤ r * (|b1| + |b2|) := by linarith [h2rk2, hb1e.1, hb2e.1]
    have hneg2 : -(r * (|b1| + |b2|)) ≤ 2 * r * k2 := by linarith [h2rk2, hb1e.2, hb2e.2]
    have h1 : 2 * k2 ≤ |b1| + |b2| := by nlinarith
    have h2 : -(|b1| + |b2|) ≤ 2 * k2 := by nlinarith
    rcases le_total 0 k2 with hk2 | hk2
    · rw [abs_of_nonneg hk2]; linarith
    · rw [abs_of_nonpos hk2]; linarith

end B50H_2
