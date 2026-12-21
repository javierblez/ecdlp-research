import Mathlib.Tactic

/-!
# Exact Doubling Map `[2](x, y)` Rational Identities on `j = 0` Curves `y^2 = x^3 + b` (D-05/D-06)

Original Lean 4 + Mathlib formalization of the closed-form rational doubling
map `[2](x, y) = (φ_2(x, b) / ψ_2(x, b)^2, ω_2(x, b) * y / ψ_2(x, b)^3)`
on `j = 0` elliptic curves `E_b : y^2 = x^3 + b` (`T-0104`):

1. `j0_mul2_curve_identity`: exact universal ring identity
   `φ_2(x, b)^3 + b * (4*(x^3+b))^3 = ω_2(x, b)^2` proving `[2](P)` lies
   strictly on `E_b` over ANY `CommRing R`!
2. `j0_mul2_matches_chord`: for any `(x, y)` on `E_b` with `2*y ≠ 0`, the affine
   tangent-doubling coordinates `x_2 = λ^2 - 2*x`, `y_2 = λ*(x - x_2) - y`
   (`λ = 3*x^2 / (2*y)`) match `(φ_2 / (4*y^2), ω_2 / (8*y^3))` identically!
3. `j0_mul2_phi_equivariance`: exact `ω`-equivariance (`[2] ∘ φ = φ ∘ [2]`)
   for `ω^2 + ω + 1 = 0`: `φ_2(ω*x, b) = ω*φ_2(x, b)`, `ψ_2^2(ω*x, b) = ψ_2^2(x, b)`,
   and `ω_2(ω*x, b) = ω_2(x, b)`!
4. `j0_mul2_fixes_x0_3tors`: at `x = 0`, `φ_2(0, b) = 0` and `ω_2(0, b) = -8*b^2`,
   giving `[2](0, s) = (0, -s)` identically (exact order 3!)!
5. `j0_mul2_fixes_all_3tors`: at ANY nontrivial 3-torsion abscissa `x^3 = -4*b`,
   `φ_2(x, b) = x * (4*(x^3 + b))` and `ω_2(x, b) = -8*(x^3 + b)^2` — wait, verify sign!
   `u = -4b => u^2 + 20bu - 8b^2 = 16 - 80 - 8 = -72 b^2`, and `(u+b)^2 = (-3b)^2 = 9b^2`,
   so **`ω_2 = -8*(x^3 + b)^2 = -(2*(x^3+b))^2 * 2`**, i.e., `ω_2 / (8*y^3) = -y`!
   Every single 3-torsion point satisfies `[2]T_3 = -T_3`!
6. `j0_mul2_sextic_weight`: exact weighted homogeneity under `(x, b) ↦ (t^2*x, t^6*b)`:
   `φ_2` scales by `t^8`, `ψ_2^2` by `t^6`, and `ω_2` by `t^{12}`!
-/

namespace J0DoublingMap2

def phi2 {R : Type*} [CommRing R] (x b : R) : R :=
  x ^ 4 - 8 * b * x

def psi2sq {R : Type*} [CommRing R] (x b : R) : R :=
  4 * (x ^ 3 + b)

def omega2 {R : Type*} [CommRing R] (x b : R) : R :=
  x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2

/-- **1. Universal curve identity for `[2](x, y)`** on `y^2 = x^3 + b`. -/
theorem j0_mul2_curve_identity {R : Type*} [CommRing R] (x b : R) :
    phi2 x b ^ 3 + b * psi2sq x b ^ 3 = omega2 x b ^ 2 := by
  unfold phi2 psi2sq omega2
  ring

/-- **2. Exact match with affine tangent-doubling coordinates**. -/
theorem j0_mul2_matches_chord {F : Type*} [Field F] {b x y : F}
    (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) (hc : y ^ 2 = x ^ 3 + b) :
    let lam := (3 * x ^ 2) / (2 * y)
    let x2 := lam ^ 2 - 2 * x
    let y2 := lam * (x - x2) - y
    x2 = phi2 x b / psi2sq x b ∧ y2 = omega2 x b / (8 * y ^ 3) := by
  dsimp only
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  have h4y2 : 4 * y ^ 2 ≠ 0 := by
    rw [show 4 * y ^ 2 = (2 * y) ^ 2 by ring]; exact pow_ne_zero 2 h2y
  have h8y3 : 8 * y ^ 3 ≠ 0 := by
    rw [show 8 * y ^ 3 = (2 * y) ^ 3 by ring]; exact pow_ne_zero 3 h2y
  have hpsi : psi2sq x b = 4 * y ^ 2 := by unfold psi2sq; rw [hc]
  have hx2 : (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x = phi2 x b / psi2sq x b := by
    rw [hpsi, div_pow, show (2 * y) ^ 2 = 4 * y ^ 2 by ring]
    rw [sub_eq_iff_eq_add, div_eq_iff h4y2]
    rw [add_mul, div_mul_cancel₀ _ h4y2]
    unfold phi2; rw [hc]; ring
  refine ⟨hx2, ?_⟩
  rw [hx2, hpsi]
  unfold phi2 omega2
  rw [eq_div_iff h8y3]
  have hsub : x - (x ^ 4 - 8 * b * x) / (4 * y ^ 2) = (3 * x ^ 4 + 12 * b * x) / (4 * y ^ 2) := by
    rw [sub_eq_iff_eq_add, eq_comm, ← add_div]
    rw [div_eq_iff h4y2, hc]; ring
  rw [hsub]
  have hmul : 3 * x ^ 2 / (2 * y) * ((3 * x ^ 4 + 12 * b * x) / (4 * y ^ 2)) =
      (3 * x ^ 2 * (3 * x ^ 4 + 12 * b * x)) / (8 * y ^ 3) := by
    rw [div_mul_div_comm]; ring
  rw [hmul, sub_mul, div_mul_cancel₀ _ h8y3]
  have hy4 : y ^ 4 = (x ^ 3 + b) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hc]
  calc 3 * x ^ 2 * (3 * x ^ 4 + 12 * b * x) - y * (8 * y ^ 3)
      = 3 * x ^ 2 * (3 * x ^ 4 + 12 * b * x) - 8 * y ^ 4 := by ring
    _ = 3 * x ^ 2 * (3 * x ^ 4 + 12 * b * x) - 8 * (x ^ 3 + b) ^ 2 := by rw [hy4]
    _ = x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 := by ring

/-- **3. Exact `φ`-equivariance**: `[2] ∘ φ = φ ∘ [2]` (`ω^2 + ω + 1 = 0`). -/
theorem j0_mul2_phi_equivariance {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (x b : R) :
    phi2 (ω * x) b = ω * phi2 x b ∧
    psi2sq (ω * x) b = psi2sq x b ∧
    omega2 (ω * x) b = omega2 x b := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hx3 : (ω * x) ^ 3 = x ^ 3 := by rw [mul_pow, hω3, one_mul]
  have hx6 : (ω * x) ^ 6 = x ^ 6 := by
    rw [show (ω * x) ^ 6 = ((ω * x) ^ 3) ^ 2 by ring, hx3]; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold phi2; rw [show (ω * x) ^ 4 = ω * (ω * x) ^ 3 * x by ring, hx3]; ring
  · unfold psi2sq; rw [hx3]
  · unfold omega2; rw [hx6, hx3]

/-- **4. Doubling `T_3 = (0, s)` gives `-T_3 = (0, -s)`** (`s^2 = b`). -/
theorem j0_mul2_fixes_x0_3tors {F : Type*} [Field F] {b s : F}
    (h2 : (2 : F) ≠ 0) (hs : s ≠ 0) (hs2 : s ^ 2 = b) :
    phi2 0 b / psi2sq 0 b = 0 ∧ omega2 0 b / (8 * s ^ 3) = -s := by
  constructor
  · unfold phi2; simp
  · unfold omega2
    rw [show (0 : F) ^ 6 + 20 * b * 0 ^ 3 - 8 * b ^ 2 = -8 * s ^ 4 by
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; ring]
    have h8 : (8 : F) ≠ 0 := by
      rw [show (8 : F) = 2 * 2 * 2 by norm_num]
      exact mul_ne_zero (mul_ne_zero h2 h2) h2
    have h8s3 : 8 * s ^ 3 ≠ 0 := mul_ne_zero h8 (pow_ne_zero 3 hs)
    rw [div_eq_iff h8s3]; ring

/-- **5. Every nontrivial 3-torsion root `x^3 = -4*b` satisfies `[2]T_3 = -T_3`**. -/
theorem j0_mul2_fixes_all_3tors {R : Type*} [CommRing R] {x b : R}
    (hx3 : x ^ 3 = -4 * b) :
    phi2 x b = x * psi2sq x b ∧ omega2 x b = -8 * (x ^ 3 + b) ^ 2 := by
  constructor
  · unfold phi2 psi2sq
    rw [show x ^ 4 = x * x ^ 3 by ring, hx3]; ring
  · unfold omega2
    rw [show x ^ 6 = (x ^ 3) ^ 2 by ring, hx3]; ring

/-- **6. Exact weighted homogeneity** under sextic curve isomorphism `(x, b) ↦ (t^2*x, t^6*b)`. -/
theorem j0_mul2_sextic_weight {R : Type*} [CommRing R] (t x b : R) :
    phi2 (t ^ 2 * x) (t ^ 6 * b) = t ^ 8 * phi2 x b ∧
    psi2sq (t ^ 2 * x) (t ^ 6 * b) = t ^ 6 * psi2sq x b ∧
    omega2 (t ^ 2 * x) (t ^ 6 * b) = t ^ 12 * omega2 x b := by
  unfold phi2 psi2sq omega2
  exact ⟨by ring, by ring, by ring⟩

end J0DoublingMap2
