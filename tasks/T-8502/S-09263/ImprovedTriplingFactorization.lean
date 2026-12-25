import Mathlib.Tactic

/-!
# T-8502 companion: degree-9 tripling factorization `eta_3 o eta_3 = [-3]`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R408J0`
proving `ECDLP.R408J0.H3` over any commutative ring (and its `Field`/`ℤ`
specializations): with
`D3 = 3*x*(x^3+4*b)`,
`X3 = (x^3+4*b)^3 - 108*b*x^6`,
`Y3 = y*(x^3-8*b)*((x^3+4*b)^3 + 216*b*x^6)`,
whenever `y^2 = x^3 + b`, the exact cleared-denominator tripling identity
`Y3^2 = X3^3 + b * D3^6` holds over any commutative ring.  Over a field with
`beta^2+beta+1=0`, `s=2*beta+1 != 0`, `x != 0`, and `x^3+4*b != 0`,
iterating `eta3(x,y) = ((x^3+4*b)/(s^2*x^2), y*(x^3-8*b)/(s^3*x^3))`
twice equals `(X3/D3^2, -Y3/D3^3) = [-3]P`.
-/

namespace ECDLP.R408J0

/-- Tripling denominator `D3 = 3*x*(x^3+4*b)`. -/
def triplingD3 {R : Type*} [CommRing R] (b x : R) : R :=
  3 * x * (x ^ 3 + 4 * b)

/-- Tripling abscissa numerator `X3 = (x^3+4b)^3 - 108*b*x^6`. -/
def triplingX3 {R : Type*} [CommRing R] (b x : R) : R :=
  (x ^ 3 + 4 * b) ^ 3 - 108 * b * x ^ 6

/-- Tripling ordinate numerator
`Y3 = y*(x^3-8b)*((x^3+4b)^3 + 216*b*x^6)`. -/
def triplingY3 {R : Type*} [CommRing R] (b x y : R) : R :=
  y * (x ^ 3 - 8 * b) * ((x ^ 3 + 4 * b) ^ 3 + 216 * b * x ^ 6)

/-- `eta_3` x-coordinate `(x^3+4b)/(s^2*x^2)`. -/
def eta3X {K : Type*} [Field K] (b s x : K) : K :=
  (x ^ 3 + 4 * b) / (s ^ 2 * x ^ 2)

/-- `eta_3` y-coordinate `y*(x^3-8b)/(s^3*x^3)`. -/
def eta3Y {K : Type*} [Field K] (b s x y : K) : K :=
  y * (x ^ 3 - 8 * b) / (s ^ 3 * x ^ 3)

section CommRing

variable {R : Type*} [CommRing R]

/-- **T-8502 target theorem `ECDLP.R408J0.H3` over a commutative ring**:
exact cleared-denominator tripling identity. -/
theorem H3_ring (b x y : R) (hy : y ^ 2 = x ^ 3 + b) :
    triplingY3 b x y ^ 2 =
      triplingX3 b x ^ 3 + b * triplingD3 b x ^ 6 := by
  calc
    triplingY3 b x y ^ 2 =
        y ^ 2 * (x ^ 3 - 8 * b) ^ 2 *
          ((x ^ 3 + 4 * b) ^ 3 + 216 * b * x ^ 6) ^ 2 := by
      dsimp only [triplingY3]
      ring
    _ = (x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2 *
          ((x ^ 3 + 4 * b) ^ 3 + 216 * b * x ^ 6) ^ 2 := by
      rw [hy]
    _ = triplingX3 b x ^ 3 + b * triplingD3 b x ^ 6 := by
      dsimp only [triplingX3, triplingD3]
      ring

end CommRing

/-- **T-8502 target theorem `ECDLP.R408J0.H3` specialized to `ℤ`**. -/
theorem H3 (b x y : ℤ) (hy : y ^ 2 = x ^ 3 + b) :
    triplingY3 b x y ^ 2 =
      triplingX3 b x ^ 3 + b * triplingD3 b x ^ 6 :=
  H3_ring b x y hy

section Field

variable {K : Type*} [Field K]

/-- **T-8502 field-level `ECDLP.R408J0.H3`**: iterated `eta_3` equals the
rational tripling map `(X3/D3^2, -Y3/D3^3)`. -/
theorem H3_field (b beta x y : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (hs : 2 * beta + 1 ≠ 0)
    (hx : x ≠ 0)
    (hu : x ^ 3 + 4 * b ≠ 0)
    (_hy : y ^ 2 = x ^ 3 + b) :
    let s : K := 2 * beta + 1
    eta3X b s (eta3X b s x) =
        triplingX3 b x / (triplingD3 b x) ^ 2 ∧
      eta3Y b s (eta3X b s x) (eta3Y b s x y) =
        -triplingY3 b x y / (triplingD3 b x) ^ 3 := by
  intro s
  have hs2 : s ^ 2 = -3 := by
    dsimp only [s]
    linear_combination 4 * hbeta
  have hs4 : s ^ 4 = 9 := by
    calc
      s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (-3) ^ 2 := by rw [hs2]
      _ = 9 := by norm_num
  have hs6 : s ^ 6 = -27 := by
    calc
      s ^ 6 = (s ^ 2) ^ 3 := by ring
      _ = (-3) ^ 3 := by rw [hs2]
      _ = -27 := by norm_num
  have h3ne : (3 : K) ≠ 0 := by
    intro h3
    apply hs
    have hsq : s ^ 2 = 0 := by
      rw [hs2]
      rw [h3]
      ring
    have hss : s * s = 0 := by simpa [pow_two] using hsq
    rcases mul_eq_zero.mp hss with h | h
    · exact h
    · exact h
  have h27 : (27 : K) ≠ 0 := by
    have h : (27 : K) = (3 : K) ^ 3 := by norm_num
    rw [h]
    exact pow_ne_zero 3 h3ne
  have h9 : (9 : K) ≠ 0 := by
    have h : (9 : K) = (3 : K) ^ 2 := by norm_num
    rw [h]
    exact pow_ne_zero 2 h3ne
  have hsne : s ≠ 0 := by
    dsimp only [s]
    exact hs
  have hx2ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hx6ne : x ^ 6 ≠ 0 := pow_ne_zero 6 hx
  have hx1_sq : (eta3X b s x) ^ 2 =
      (x ^ 3 + 4 * b) ^ 2 / (9 * x ^ 4) := by
    dsimp only [eta3X]
    rw [div_pow]
    have hden : (s ^ 2 * x ^ 2) ^ 2 = 9 * x ^ 4 := by
      calc
        (s ^ 2 * x ^ 2) ^ 2 = s ^ 4 * x ^ 4 := by ring
        _ = 9 * x ^ 4 := by rw [hs4]
    rw [hden]
  have hx1_cube : (eta3X b s x) ^ 3 =
      -((x ^ 3 + 4 * b) ^ 3) / (27 * x ^ 6) := by
    dsimp only [eta3X]
    rw [div_pow]
    have hden : (s ^ 2 * x ^ 2) ^ 3 = -27 * x ^ 6 := by
      calc
        (s ^ 2 * x ^ 2) ^ 3 = s ^ 6 * x ^ 6 := by ring
        _ = -27 * x ^ 6 := by rw [hs6]
    rw [hden]
    field_simp [hx6ne, h27]
  have hnum1 : (eta3X b s x) ^ 3 + 4 * b =
      -triplingX3 b x / (27 * x ^ 6) := by
    rw [hx1_cube]
    dsimp only [triplingX3]
    field_simp [hx6ne, h27]
    ring
  have hden1 : s ^ 2 * (eta3X b s x) ^ 2 =
      -((x ^ 3 + 4 * b) ^ 2) / (3 * x ^ 4) := by
    rw [hx1_sq, hs2]
    field_simp [hx2ne, h3ne, h9]
    ring
  have hD2 : (triplingD3 b x) ^ 2 = 9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2 := by
    dsimp only [triplingD3]
    ring
  have hx2eq : eta3X b s (eta3X b s x) =
      triplingX3 b x / (triplingD3 b x) ^ 2 := by
    change ((eta3X b s x) ^ 3 + 4 * b) /
        (s ^ 2 * (eta3X b s x) ^ 2) =
      triplingX3 b x / (triplingD3 b x) ^ 2
    rw [hnum1, hden1, hD2]
    field_simp [hx, h3ne, hu, hx6ne]
    ring
  have hnum2 : (eta3X b s x) ^ 3 - 8 * b =
      -((x ^ 3 + 4 * b) ^ 3 + 216 * b * x ^ 6) / (27 * x ^ 6) := by
    rw [hx1_cube]
    field_simp [hx6ne, h27]
    ring
  have hden2 : s ^ 3 * (eta3X b s x) ^ 3 =
      -(s ^ 3 * (x ^ 3 + 4 * b) ^ 3) / (27 * x ^ 6) := by
    rw [hx1_cube]
    field_simp [hx6ne, h27]
  have hy2eq : eta3Y b s (eta3X b s x) (eta3Y b s x y) =
      -triplingY3 b x y / (triplingD3 b x) ^ 3 := by
    change (eta3Y b s x y * ((eta3X b s x) ^ 3 - 8 * b)) /
        (s ^ 3 * (eta3X b s x) ^ 3) =
      -triplingY3 b x y / (triplingD3 b x) ^ 3
    rw [hnum2, hden2]
    dsimp only [triplingY3, triplingD3, eta3Y]
    field_simp [hx, hu, hsne, h3ne, hx6ne]
    rw [hs6]
    ring
  exact ⟨hx2eq, hy2eq⟩

end Field

end ECDLP.R408J0
