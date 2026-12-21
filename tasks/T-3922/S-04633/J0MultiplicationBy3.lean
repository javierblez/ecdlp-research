import Mathlib.Tactic

/-!
# Exact Triplication Map `[3](x, y)` on `j = 0` Curves `y^2 = x^3 + b` (D-05/D-06)

Original Lean 4 + Mathlib formalization of the closed-form rational
triplication map `[3](x, y) = (φ_3(x, b) / ψ_3(x, b)^2, ω_3(x, b) * y / ψ_3(x, b)^3)`
on `j = 0` elliptic curves `E_b : y^2 = x^3 + b` (`T-0104`):

1. `j0_mul3_curve_identity`: exact universal ring identity
   `φ_3(x, b)^3 + b * ψ_3(x, b)^6 = ω_3(x, b)^2 * (x^3 + b)` proving `[3](P)` lies
   on `E_b` over ANY `CommRing R`!
2. `j0_mul3_psi3_factor`: exact factorization `ψ_3(x, b) = 3 * x * (x^3 + 4 * b)`
   exposing the 2 finite 3-torsion abscissae `x = 0` and `x^3 = -4 * b`.
3. `j0_mul3_phi_equivariance`: exact `ω`-equivariance of `[3]` with respect to
   `φ(x, y) = (ω * x, y)` (`ω^2 + ω + 1 = 0`): `φ_3(ω*x, b) = φ_3(x, b)`,
   `ψ_3(ω*x, b)^2 = ω^2 * ψ_3(x, b)^2`, `ω_3(ω*x, b) = ω_3(x, b)`, and
   `ψ_3(ω*x, b)^3 = ψ_3(x, b)^3`.
4. `j0_mul3_fixes_2torsion`: whenever `r^3 = -b`, `[3](r, 0)` fixes `r`
   (`φ_3(r, b) = r * ψ_3(r, b)^2` identically!).
5. `j0_mul3_pole_3torsion`: at any 3-torsion root `x^3 = -4 * b`,
   `ψ_3(x, b) = 0` while `φ_3(x, b) = -1728 * b^3` (non-vanishing for `b ≠ 0`, `char ≠ 2, 3`).
6. `j0_mul3_sextic_weight`: exact weighted homogeneity under `(x, b) ↦ (t^2*x, t^6*b)`:
   `φ_3` scales by `t^{18}`, `ψ_3` by `t^8`, and `ω_3` by `t^{24}`.
-/

namespace J0MultiplicationBy3

def psi3 {R : Type*} [CommRing R] (x b : R) : R :=
  3 * x ^ 4 + 12 * b * x

def phi3 {R : Type*} [CommRing R] (x b : R) : R :=
  x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3

def omega3 {R : Type*} [CommRing R] (x b : R) : R :=
  x ^ 12 + 220 * b * x ^ 9 - 1776 * b ^ 2 * x ^ 6 - 320 * b ^ 3 * x ^ 3 - 512 * b ^ 4

/-- **1. Universal curve identity for `[3](x, y)`** on `y^2 = x^3 + b`. -/
theorem j0_mul3_curve_identity {R : Type*} [CommRing R] (x b : R) :
    phi3 x b ^ 3 + b * psi3 x b ^ 6 = omega3 x b ^ 2 * (x ^ 3 + b) := by
  unfold phi3 psi3 omega3
  ring

/-- **2. Exact factorization of `ψ_3`** exposing `x = 0` and `x^3 + 4*b = 0`. -/
theorem j0_mul3_psi3_factor {R : Type*} [CommRing R] (x b : R) :
    psi3 x b = 3 * x * (x ^ 3 + 4 * b) := by
  unfold psi3; ring

/-- **3. Exact `φ`-equivariance of the triplication map** (`[3] ∘ φ = φ ∘ [3]`). -/
theorem j0_mul3_phi_equivariance {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (x b : R) :
    phi3 (ω * x) b = phi3 x b ∧
    psi3 (ω * x) b ^ 2 = ω ^ 2 * psi3 x b ^ 2 ∧
    omega3 (ω * x) b = omega3 x b ∧
    psi3 (ω * x) b ^ 3 = psi3 x b ^ 3 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hx3 : (ω * x) ^ 3 = x ^ 3 := by rw [mul_pow, hω3, one_mul]
  have hx6 : (ω * x) ^ 6 = x ^ 6 := by
    rw [show (ω * x) ^ 6 = ((ω * x) ^ 3) ^ 2 by ring, hx3]; ring
  have hx9 : (ω * x) ^ 9 = x ^ 9 := by
    rw [show (ω * x) ^ 9 = ((ω * x) ^ 3) ^ 3 by ring, hx3]; ring
  have hx12 : (ω * x) ^ 12 = x ^ 12 := by
    rw [show (ω * x) ^ 12 = ((ω * x) ^ 3) ^ 4 by ring, hx3]; ring
  have hpsi : psi3 (ω * x) b = ω * psi3 x b := by
    unfold psi3
    rw [show (ω * x) ^ 4 = ω * (ω * x) ^ 3 * x by ring, hx3]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold phi3; rw [hx9, hx6, hx3]
  · rw [hpsi, mul_pow]
  · unfold omega3; rw [hx12, hx9, hx6, hx3]
  · rw [hpsi, mul_pow, hω3, one_mul]

/-- **4. `[3]` fixes every 2-torsion point `(r, 0)`** (`r^3 = -b`). -/
theorem j0_mul3_fixes_2torsion {R : Type*} [CommRing R] {r b : R}
    (hr3 : r ^ 3 = -b) :
    phi3 r b = r * psi3 r b ^ 2 := by
  have hb : b = -r ^ 3 := by linear_combination hr3
  unfold phi3 psi3
  rw [hb]; ring

/-- **5. Exact pole behavior at `x^3 = -4*b`**: `ψ_3 = 0` and `φ_3 = -1728*b^3`. -/
theorem j0_mul3_pole_3torsion {R : Type*} [CommRing R] {x b : R}
    (hx3 : x ^ 3 = -4 * b) :
    psi3 x b = 0 ∧ phi3 x b = -1728 * b ^ 3 := by
  constructor
  · unfold psi3
    rw [show x ^ 4 = x * x ^ 3 by ring, hx3]; ring
  · unfold phi3
    rw [show x ^ 9 = (x ^ 3) ^ 3 by ring, show x ^ 6 = (x ^ 3) ^ 2 by ring, hx3]; ring

/-- **6. Exact weighted homogeneity** under sextic curve isomorphism `(x, b) ↦ (t^2*x, t^6*b)`. -/
theorem j0_mul3_sextic_weight {R : Type*} [CommRing R] (t x b : R) :
    phi3 (t ^ 2 * x) (t ^ 6 * b) = t ^ 18 * phi3 x b ∧
    psi3 (t ^ 2 * x) (t ^ 6 * b) = t ^ 8 * psi3 x b ∧
    omega3 (t ^ 2 * x) (t ^ 6 * b) = t ^ 24 * omega3 x b := by
  unfold phi3 psi3 omega3
  exact ⟨by ring, by ring, by ring⟩

end J0MultiplicationBy3
