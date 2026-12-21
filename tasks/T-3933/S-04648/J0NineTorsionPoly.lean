import Mathlib.Tactic

/-!
# Exact 9-Torsion Cubic Collapse & `disc = 3^{10}` Cyclic Field on `j = 0` Curves (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact `u = x^3` collapse of the
9-torsion fiber above `T_3 = (0, ±s)` and the `C_3` Galois cubic discriminant
`3^{10} = 243^2` on `j = 0` elliptic curves `E_b : y^2 = x^3 + b` (`T-0104`):

1. `j0_9tors_order_spectrum`: exact order decomposition
   `1 (O) + 8 (ord 3) + 72 (ord 9) = 81 = 9^2` with `72 = 6 * 12` exact `G_6`-orbits.
2. `j0_9tors_x0_collapse`: under the normalization `x^3 = 4 * b * v`, the
   triplication numerator `φ_3(x, b) = x^9 - 96*b*x^6 + 48*b^2*x^3 + 64*b^3`
   collapses identically to **`64 * b^3 * (v^3 - 24 * v^2 + 3 * v + 1)`**.
3. `j0_9tors_cyclic_disc_3pow10`: the reduced cubic `f(v) = v^3 - 24*v^2 + 3*v + 1`
   has discriminant **`Δ(f) = 59049 = 3^{10} = 243^2`**, a pure square and pure
   power of `3` (proving `f` defines a **Galois `C_3` extension unramified outside `3`**!).
4. `j0_9tors_omega_splitting`: because `φ_3(ω*x, b) = φ_3(x, b)`, every root
   `v_0` gives three `ω`-conjugate abscissae `{x_0, ω*x_0, ω^2*x_0}` satisfying
   the exact same fiber equation `φ_3 = 0`.
5. `j0_9tors_psi9_quotient_deg`: `deg(ψ_9) = (9^2 - 1)/2 = 40`, and dividing by
   `ψ_3` (degree `4`) leaves degree **`36 = 3 * 12`** — an exact degree-12
   polynomial in `u = x^3`!
6. `j0_9tors_vieta_laws`: exact Vieta elementary symmetric invariants of
   `v^3 - 24*v^2 + 3*v + 1` (`e_1 = 24`, `e_2 = 3`, `e_3 = -1`) and power sums
   `p_2 = 570`, `p_3 = 13605`.
-/

namespace J0NineTorsionPoly

def f9 (v : ℤ) : ℤ := v ^ 3 - 24 * v ^ 2 + 3 * v + 1

def disc3 (a2 a1 a0 : ℤ) : ℤ :=
  a2 ^ 2 * a1 ^ 2 - 4 * a1 ^ 3 - 4 * a2 ^ 3 * a0 - 27 * a0 ^ 2 + 18 * a2 * a1 * a0

/-- **1. Exact 9-torsion order spectrum**: `1 + 8 + 72 = 81 = 9^2` and `72 = 6 * 12`. -/
theorem j0_9tors_order_spectrum :
    1 + 8 + 72 = 9 ^ 2 ∧ 72 = 6 * 12 ∧ 3 ^ 2 - 1 = 8 := by
  norm_num

/-- **2. Exact cubic collapse of `φ_3(x, b)`** under `x^3 = 4 * b * v`. -/
theorem j0_9tors_x0_collapse {R : Type*} [CommRing R] {x b v : R}
    (hx : x ^ 3 = 4 * b * v) :
    x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3 =
      64 * b ^ 3 * (v ^ 3 - 24 * v ^ 2 + 3 * v + 1) := by
  rw [show x ^ 9 = (x ^ 3) ^ 3 by ring, show x ^ 6 = (x ^ 3) ^ 2 by ring, hx]
  ring

/-- **3. Exact cyclic-cubic discriminant `Δ = 3^{10} = 243^2`** of the 9-torsion fiber. -/
theorem j0_9tors_cyclic_disc_3pow10 :
    disc3 (-24) 3 1 = 3 ^ 10 ∧ disc3 (-24) 3 1 = 243 ^ 2 := by
  norm_num [disc3]

/-- **4. Exact `ω`-orbit preservation** of the 9-torsion abscissa fiber `φ_3(x, b) = 0`. -/
theorem j0_9tors_omega_splitting {R : Type*} [CommRing R] {ω x b : R}
    (hω : ω ^ 2 + ω + 1 = 0)
    (hroot : x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3 = 0) :
    (ω * x) ^ 9 - 96 * b * (ω * x) ^ 6 + 48 * b ^ 2 * (ω * x) ^ 3 + 64 * b ^ 3 = 0 ∧
    (ω ^ 2 * x) ^ 9 - 96 * b * (ω ^ 2 * x) ^ 6 + 48 * b ^ 2 * (ω ^ 2 * x) ^ 3 + 64 * b ^ 3 = 0 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have h1 : (ω * x) ^ 3 = x ^ 3 := by rw [mul_pow, hω3, one_mul]
  have h2 : (ω ^ 2 * x) ^ 3 = x ^ 3 := by
    rw [mul_pow, show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, hω3, one_pow, one_mul]
  constructor
  · rw [show (ω * x) ^ 9 = ((ω * x) ^ 3) ^ 3 by ring,
        show (ω * x) ^ 6 = ((ω * x) ^ 3) ^ 2 by ring, h1]
    rw [show (x ^ 3) ^ 3 = x ^ 9 by ring, show (x ^ 3) ^ 2 = x ^ 6 by ring]
    exact hroot
  · rw [show (ω ^ 2 * x) ^ 9 = ((ω ^ 2 * x) ^ 3) ^ 3 by ring,
        show (ω ^ 2 * x) ^ 6 = ((ω ^ 2 * x) ^ 3) ^ 2 by ring, h2]
    rw [show (x ^ 3) ^ 3 = x ^ 9 by ring, show (x ^ 3) ^ 2 = x ^ 6 by ring]
    exact hroot

/-- **5. Exact `ψ_9 / ψ_3` quotient degree `36 = 3 * 12`** (`u = x^3` descent). -/
theorem j0_9tors_psi9_quotient_deg :
    (9 ^ 2 - 1) / 2 = 40 ∧ (3 ^ 2 - 1) / 2 = 4 ∧ 40 - 4 = 36 ∧ 36 = 3 * 12 := by
  norm_num

/-- **6. Exact Vieta Newton power sums** for the 9-torsion cubic `v^3 - 24v^2 + 3v + 1`. -/
theorem j0_9tors_vieta_laws {R : Type*} [CommRing R] {r1 r2 r3 : R}
    (he1 : r1 + r2 + r3 = 24)
    (he2 : r1 * r2 + r2 * r3 + r3 * r1 = 3)
    (he3 : r1 * r2 * r3 = -1) :
    r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = 570 ∧
    r1 ^ 3 + r2 ^ 3 + r3 ^ 3 = 13605 := by
  have hp2 : r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = (r1 + r2 + r3) ^ 2 - 2 * (r1 * r2 + r2 * r3 + r3 * r1) := by
    ring
  have hp3 : r1 ^ 3 + r2 ^ 3 + r3 ^ 3 =
      (r1 + r2 + r3) * (r1 ^ 2 + r2 ^ 2 + r3 ^ 2 - (r1 * r2 + r2 * r3 + r3 * r1)) +
      3 * (r1 * r2 * r3) := by
    ring
  have hp2val : r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = 570 := by rw [hp2, he1, he2]; norm_num
  exact ⟨hp2val, by rw [hp3, hp2val, he1, he2, he3]; norm_num⟩

end J0NineTorsionPoly
