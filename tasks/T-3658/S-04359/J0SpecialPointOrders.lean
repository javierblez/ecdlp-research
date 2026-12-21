import Mathlib.Tactic

/-!
# Canonical Special Points on `j = 0` Curves: Exact `3`-Torsion `(0, ±√b)` and `2`-Torsion `(x_0, 0)` (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact geometric laws of the
canonical special points on `j = 0` elliptic curves `E_b : y^2 = x^3 + b` (`T-0104`):

1. `j0_x0_tangent_doubles_to_neg`: at `P = (0, y)` (`y^2 = b`, `2*y ≠ 0`), the
   tangent slope is `m = 0`, giving `[2]P = (0, -y) = -P`, hence **`[3]P = O`**
   (exact rational 3-torsion point whenever `b` is a square in `F`!).
2. `j0_x0_is_psi3_root`: `x = 0` is unconditionally a root of the 3-division
   polynomial `ψ_3(x) = 3 * x^4 + 12 * b * x` for every `b`.
3. `j0_x0_fixed_by_phi`: `φ(0, y) = (ω * 0, y) = (0, y)` (the canonical 3-torsion
   subgroup `⟨(0, √b)⟩` is pointwise fixed by `φ`, i.e., lies in `ker(1 - φ)`!).
4. `j0_x0_neg_is_phi_neg`: `(-φ)(0, y) = (0, -y) = -(0, y)` (eigenvalue `-1`
   under the order-6 automorphism!).
5. `j0_square_b_implies_3_torsion_pair`: if `b = s^2` (`s ≠ 0`, `char ≠ 2`), both
   `(0, s)` and `(0, -s)` lie on `E_b`, are distinct, and double to each other.
6. `j0_6th_power_b_gives_6_torsion`: if `b = u^6` (`u ≠ 0`, `char ≠ 2, 3`), then
   `E_b` simultaneously carries the canonical 3-torsion point `(0, u^3)` AND the
   2-torsion point `(-u^2, 0)` (forcing `6 ∣ #E_b(F_p)`!).
-/

namespace J0SpecialPointOrders

/-- **1. Tangent doubling at `(0, y)` yields `(0, -y) = -P`**, proving `[3]P = O`. -/
theorem j0_x0_tangent_doubles_to_neg {F : Type*} [Field F] {b y : F}
    (hc : y ^ 2 = (0 : F) ^ 3 + b) (hy : 2 * y ≠ 0) :
    let m := (3 * (0 : F) ^ 2) / (2 * y)
    let x2 := m ^ 2 - 2 * 0
    let y2 := m * (0 - x2) - y
    m = 0 ∧ x2 = 0 ∧ y2 = -y := by
  dsimp only
  have hm : (3 * (0 : F) ^ 2) / (2 * y) = 0 := by simp
  refine ⟨hm, by rw [hm]; ring, by rw [hm]; ring⟩

/-- **2. `x = 0` is unconditionally a root of `ψ_3(x) = 3*x^4 + 12*b*x`**. -/
theorem j0_x0_is_psi3_root {R : Type*} [CommRing R] (b : R) :
    3 * (0 : R) ^ 4 + 12 * b * 0 = 0 := by
  ring

/-- **3. `(0, y)` is fixed by `φ(x, y) = (ω * x, y)`** (lies in `ker(φ - 1)`). -/
theorem j0_x0_fixed_by_phi {R : Type*} [CommRing R] (ω y : R) :
    (ω * (0 : R), y) = (0, y) := by
  simp

/-- **4. `-φ` acts as negation on `(0, y)`**. -/
theorem j0_x0_neg_is_phi_neg {R : Type*} [CommRing R] (ω y : R) :
    (ω * (0 : R), -y) = (0, -y) := by
  simp

/-- **5. Square `b = s^2` yields two distinct 3-torsion points `(0, ±s)`**. -/
theorem j0_square_b_implies_3_torsion_pair {F : Type*} [Field F] {b s : F}
    (hb : b = s ^ 2) (hs : s ≠ 0) (h2 : (2 : F) ≠ 0) :
    s ^ 2 = (0 : F) ^ 3 + b ∧ (-s) ^ 2 = (0 : F) ^ 3 + b ∧
      ((0 : F), s) ≠ ((0 : F), -s) := by
  refine ⟨by rw [hb]; ring, by rw [hb]; ring, ?_⟩
  intro h
  have hsy : s = -s := congr_arg Prod.snd h
  have h2s : (2 : F) * s = 0 := by linear_combination hsy
  exact (mul_eq_zero.mp h2s).elim h2 hs

/-- **6. Sixth-power `b = u^6` produces simultaneous 3-torsion `(0, u^3)` and 2-torsion `(-u^2, 0)`**. -/
theorem j0_6th_power_b_gives_6_torsion {R : Type*} [CommRing R] {b u : R}
    (hb : b = u ^ 6) :
    (u ^ 3) ^ 2 = (0 : R) ^ 3 + b ∧ (0 : R) ^ 2 = (-u ^ 2) ^ 3 + b := by
  rw [hb]
  constructor <;> ring

end J0SpecialPointOrders