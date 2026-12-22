import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B38D_1

def lattes2 {F : Type*} [Field F] (b t : F) : F :=
  t * (t - 8 * b) ^ 3 / (64 * (t + b) ^ 3)

def lattes3 {F : Type*} [Field F] (b t : F) : F :=
  (t ^ 3 - 96 * b * t ^ 2 + 48 * b ^ 2 * t + 64 * b ^ 3) ^ 3 / (729 * t ^ 2 * (t + 4 * b) ^ 6)

/-- Exact cubic in `t = x^3` whose 3 roots correspond to the 3 `G_6`-orbits of points of exact
    order 6 on `E_b : y^2 = x^3 + b`. -/
def q6Orbit {F : Type*} [Field F] (b t : F) : F :=
  t ^ 3 + 228 * b * t ^ 2 + 48 * b ^ 2 * t + 64 * b ^ 3

/-- Exact Commutation `L_2(L_3(t)) = L_3(L_2(t))` of Degree-4 and Degree-9 `j = 0` `G_6`-Quotient
    Lattès Maps on `ℙ^1 = E_b / G_6` over ANY `Field F` (`2 ≠ 0, 3 ≠ 0`). -/
theorem j0_lattes_l2_l3_commutation {F : Type*} [Field F]
    (b t : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (ht : t ≠ 0) (htb : t + b ≠ 0) (ht8 : t - 8 * b ≠ 0)
    (ht4 : t + 4 * b ≠ 0) (hq6 : q6Orbit b t ≠ 0) :
    lattes2 b (lattes3 b t) = lattes3 b (lattes2 b t) := by
  have h64 : (64 : F) ≠ 0 := by rw [show (64 : F) = 2 ^ 6 by ring]; exact pow_ne_zero 6 h2
  have h729 : (729 : F) ≠ 0 := by rw [show (729 : F) = 3 ^ 6 by ring]; exact pow_ne_zero 6 h3
  set N2 := t * (t - 8 * b) ^ 3
  set D2 := 64 * (t + b) ^ 3
  set A3 := t ^ 3 - 96 * b * t ^ 2 + 48 * b ^ 2 * t + 64 * b ^ 3
  set N3 := A3 ^ 3
  set D3 := 729 * t ^ 2 * (t + 4 * b) ^ 6
  set Q3 := q6Orbit b t
  have hN2 : N2 ≠ 0 := mul_ne_zero ht (pow_ne_zero 3 ht8)
  have hD2 : D2 ≠ 0 := mul_ne_zero h64 (pow_ne_zero 3 htb)
  have hD3 : D3 ≠ 0 := mul_ne_zero (mul_ne_zero h729 (pow_ne_zero 2 ht)) (pow_ne_zero 6 ht4)
  -- Three exact E[6]-orbit polynomial factorizations:
  have hfac1 : N2 + 4 * b * D2 = (t + 4 * b) * Q3 := by
    dsimp only [N2, D2, Q3, q6Orbit]; ring
  have hfac2 : N3 + b * D3 = (t + b) * ((t - 8 * b) * Q3) ^ 2 := by
    dsimp only [N3, A3, D3, Q3, q6Orbit]; ring
  have hfac3 : N2 ^ 3 - 96 * b * N2 ^ 2 * D2 + 48 * b ^ 2 * N2 * D2 ^ 2 + 64 * b ^ 3 * D2 ^ 3 =
      A3 * (N3 - 8 * b * D3) := by
    dsimp only [N2, D2, N3, A3, D3]; ring
  have hN2_4D2 : N2 + 4 * b * D2 ≠ 0 := by rw [hfac1]; exact mul_ne_zero ht4 hq6
  have hN3_bD3 : N3 + b * D3 ≠ 0 := by
    rw [hfac2]; exact mul_ne_zero htb (pow_ne_zero 2 (mul_ne_zero ht8 hq6))
  -- Rewrite LHS = lattes2 b (N3 / D3):
  have hL : lattes2 b (lattes3 b t) = N3 * (N3 - 8 * b * D3) ^ 3 / (64 * D3 * (N3 + b * D3) ^ 3) := by
    unfold lattes2 lattes3
    change (N3 / D3) * (N3 / D3 - 8 * b) ^ 3 / (64 * (N3 / D3 + b) ^ 3) = _
    have hs1 : N3 / D3 - 8 * b = (N3 - 8 * b * D3) / D3 := by field_simp [hD3]
    have hs2 : N3 / D3 + b = (N3 + b * D3) / D3 := by field_simp [hD3]
    rw [hs1, hs2]
    field_simp [h64, hD3, hN3_bD3]
  -- Rewrite RHS = lattes3 b (N2 / D2):
  have hR : lattes3 b (lattes2 b t) =
      (N2 ^ 3 - 96 * b * N2 ^ 2 * D2 + 48 * b ^ 2 * N2 * D2 ^ 2 + 64 * b ^ 3 * D2 ^ 3) ^ 3 /
      (729 * D2 * N2 ^ 2 * (N2 + 4 * b * D2) ^ 6) := by
    unfold lattes2 lattes3
    change ((N2 / D2) ^ 3 - 96 * b * (N2 / D2) ^ 2 + 48 * b ^ 2 * (N2 / D2) + 64 * b ^ 3) ^ 3 /
      (729 * (N2 / D2) ^ 2 * (N2 / D2 + 4 * b) ^ 6) = _
    have hs1 : (N2 / D2) ^ 3 - 96 * b * (N2 / D2) ^ 2 + 48 * b ^ 2 * (N2 / D2) + 64 * b ^ 3 =
        (N2 ^ 3 - 96 * b * N2 ^ 2 * D2 + 48 * b ^ 2 * N2 * D2 ^ 2 + 64 * b ^ 3 * D2 ^ 3) / D2 ^ 3 := by
      field_simp [hD2]
    have hs2 : N2 / D2 + 4 * b = (N2 + 4 * b * D2) / D2 := by field_simp [hD2]
    rw [hs1, hs2]
    field_simp [h729, hD2, hN2, hN2_4D2]
  rw [hL, hR, hfac3, hfac1, hfac2]
  have hden_eq : 64 * D3 * ((t + b) * ((t - 8 * b) * Q3) ^ 2) ^ 3 =
      729 * D2 * N2 ^ 2 * ((t + 4 * b) * Q3) ^ 6 := by
    dsimp only [D3, D2, N2]; ring
  have hnum_eq : N3 * (N3 - 8 * b * D3) ^ 3 = (A3 * (N3 - 8 * b * D3)) ^ 3 := by
    dsimp only [N3]; ring
  rw [hden_eq, hnum_eq]

end B38D_1
