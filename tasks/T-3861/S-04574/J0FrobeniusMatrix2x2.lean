import Mathlib.Tactic

/-!
# Exact `2 × 2` Matrix Representation of `ℤ[ω]` & `j = 0` Frobenius Action (D-06)

Original Lean 4 + Mathlib formalization of the faithful `2 × 2` integer-matrix
representation `ρ(a + b*ω) = [[a, -b], [b, a - b]]` of the CM endomorphism ring
`End(E_b) ≅ ℤ[ω]` (`ω^2 + ω + 1 = 0`, `T-0104`):

1. `mat_rep_mul`: exact multiplicative ring homomorphism `ρ(u * v) = ρ(u) * ρ(v)`.
2. `mat_rep_det_norm`: exact determinant-norm equality **`det(ρ(a, b)) = a^2 - a*b + b^2`**.
3. `mat_rep_trace`: exact trace equality **`tr(ρ(a, b)) = 2*a - b`**.
4. `mat_rep_cayley_hamilton`: exact matrix Cayley-Hamilton equation
   **`M^2 - tr(M)*M + det(M)*I = 0`** over ANY `CommRing R`!
5. `mat_rep_omega_order3`: `ρ(ω) = [[0, -1], [1, -1]]` satisfies
   `ρ(ω)^2 + ρ(ω) + I = 0`, `ρ(ω)^3 = I`, and `det(ρ(ω)) = 1`!
6. `mat_rep_frob_shift`: for `M = ρ(a, b)` with `N = det M = p` and `t = tr M`,
   `det(M - m*I) = p - m*t + m^2` (exact `#E[m]` / Tate-module degree formula!).
-/

namespace J0FrobeniusMatrix2x2

structure M2 (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq

def M2.mul {R : Type*} [CommRing R] (X Y : M2 R) : M2 R :=
  ⟨X.a * Y.a + X.b * Y.c,
   X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c,
   X.c * Y.b + X.d * Y.d⟩

def M2.add {R : Type*} [CommRing R] (X Y : M2 R) : M2 R :=
  ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩

def M2.det {R : Type*} [CommRing R] (X : M2 R) : R := X.a * X.d - X.b * X.c
def M2.tr {R : Type*} [CommRing R] (X : M2 R) : R := X.a + X.d

/-- Faithful matrix representation `ρ(a + b*ω) = [[a, -b], [b, a - b]]`. -/
def rho {R : Type*} [CommRing R] (u : R × R) : M2 R :=
  ⟨u.1, -u.2, u.2, u.1 - u.2⟩

/-- Eisenstein multiplication in `R[ω] / (ω^2 + ω + 1)`. -/
def em {R : Type*} [CommRing R] (u v : R × R) : R × R :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1 - u.2 * v.2)

/-- **1. Multiplicative ring homomorphism**: `ρ(u * v) = ρ(u) * ρ(v)`. -/
theorem mat_rep_mul {R : Type*} [CommRing R] (u v : R × R) :
    rho (em u v) = (rho u).mul (rho v) := by
  simp only [rho, em, M2.mul, M2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- **2. Determinant equals Eisenstein norm**: `det(ρ(a, b)) = a^2 - a*b + b^2`. -/
theorem mat_rep_det_norm {R : Type*} [CommRing R] (a b : R) :
    (rho (a, b)).det = a ^ 2 - a * b + b ^ 2 := by
  unfold rho M2.det; ring

/-- **3. Trace equals Eisenstein trace**: `tr(ρ(a, b)) = 2*a - b`. -/
theorem mat_rep_trace {R : Type*} [CommRing R] (a b : R) :
    (rho (a, b)).tr = 2 * a - b := by
  unfold rho M2.tr; ring

/-- **4. Exact Cayley-Hamilton identity** for every `2 × 2` matrix `ρ(a, b)`. -/
theorem mat_rep_cayley_hamilton {R : Type*} [CommRing R] (a b : R) :
    let M := rho (a, b)
    let M2' := M.mul M
    M2'.a - M.tr * M.a + M.det = 0 ∧
    M2'.b - M.tr * M.b = 0 ∧
    M2'.c - M.tr * M.c = 0 ∧
    M2'.d - M.tr * M.d + M.det = 0 := by
  unfold rho M2.mul M2.tr M2.det; dsimp only
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- **5. Exact order-3 CM automorphism matrix** `ρ(ω) = [[0, -1], [1, -1]]`. -/
theorem mat_rep_omega_order3 {R : Type*} [CommRing R] :
    let W : M2 R := rho (0, 1)
    (W.mul W).add (W.add ⟨1, 0, 0, 1⟩) = ⟨0, 0, 0, 0⟩ ∧
    (W.mul W).mul W = ⟨1, 0, 0, 1⟩ ∧
    W.det = 1 := by
  simp only [rho, M2.mul, M2.add, M2.det, M2.mk.injEq]
  exact ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩, by ring⟩

/-- **6. Exact Frobenius characteristic polynomial** `det(ρ(a, b) - m*I) = N - m*Tr + m^2`. -/
theorem mat_rep_frob_shift {R : Type*} [CommRing R] (a b m : R) :
    let M := rho (a, b)
    (⟨M.a - m, M.b, M.c, M.d - m⟩ : M2 R).det = M.det - m * M.tr + m ^ 2 := by
  unfold rho M2.det M2.tr; dsimp only; ring

end J0FrobeniusMatrix2x2
