import Mathlib.Tactic

namespace ECDLP.R401

section Phi3Modular

variable {R : Type*} [CommRing R]

/-- The classical modular polynomial `Φ_3(X, Y)` parametrizing cyclic `3`-isogenies
between elliptic curves over any commutative ring `R`. -/
def phi3 (X Y : R) : R :=
  X ^ 4 + Y ^ 4 - X ^ 3 * Y ^ 3
    + 2232 * (X ^ 3 * Y ^ 2 + X ^ 2 * Y ^ 3)
    - 1069956 * (X ^ 3 * Y + X * Y ^ 3)
    + 36864000 * (X ^ 3 + Y ^ 3)
    + 2587918086 * X ^ 2 * Y ^ 2
    + 8900222976000 * (X ^ 2 * Y + X * Y ^ 2)
    + 452984832000000 * (X ^ 2 + Y ^ 2)
    - 770845966336000000 * X * Y
    + 1855425871872000000000 * (X + Y)

/-- Exact symmetry `Φ_3(X, Y) = Φ_3(Y, X)` reflecting duality of `3`-isogenies. -/
theorem phi3_symm (X Y : R) : phi3 X Y = phi3 Y X := by
  unfold phi3
  ring

/-- Exact `j = 0` factorization `Φ_3(0, Y) = Y * (Y + 12288000)^3`:
one horizontal ramified `√(-3)` self-isogeny (`Y = 0`) and three descending
`3`-isogenies to the conductor-3 order `D = -27` (`Y = -12288000`). -/
theorem phi3_zero_left (Y : R) :
    phi3 0 Y = Y * (Y + 12288000) ^ 3 := by
  unfold phi3
  ring

/-- Symmetric `j = 0` specialization `Φ_3(X, 0) = X * (X + 12288000)^3`. -/
theorem phi3_zero_right (X : R) :
    phi3 X 0 = X * (X + 12288000) ^ 3 := by
  rw [phi3_symm]
  exact phi3_zero_left X

/-- Exact CM diagonal factorization:
`Φ_3(X, X) = -X * (X - 54000) * (X + 32768)^2 * (X - 8000)^2`,
capturing the CM discriminants `D ∈ {-3, -12, -11, -8}` admitting degree-3 endomorphisms. -/
theorem phi3_diag (X : R) :
    phi3 X X = -X * (X - 54000) * (X + 32768) ^ 2 * (X - 8000) ^ 2 := by
  unfold phi3
  ring

/-- Exact vanishing at the `j = 0` horizontal self-isogeny `(0, 0)`. -/
theorem phi3_zero_zero : phi3 (0 : R) 0 = 0 := by
  rw [phi3_zero_left]
  ring

/-- Exact vanishing at the `j = 0` descending `3`-isogeny `(0, -12288000)`. -/
theorem phi3_zero_neg12288000 : phi3 (0 : R) (-12288000) = 0 := by
  rw [phi3_zero_left]
  ring

/-- Exact vanishing at all four CM diagonal roots `j ∈ {0, 54000, -32768, 8000}`. -/
theorem phi3_cm_diag_roots :
    phi3 (0 : R) 0 = 0 ∧
    phi3 (54000 : R) 54000 = 0 ∧
    phi3 (-32768 : R) (-32768) = 0 ∧
    phi3 (8000 : R) 8000 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [phi3_diag] <;> ring

/-- Bundled `ECDLP.R401.H1` theorem over an arbitrary `[CommRing R]`. -/
theorem ecdlp_r401_h1 (X Y : R) :
    phi3 X Y = phi3 Y X ∧
    phi3 0 Y = Y * (Y + 12288000) ^ 3 ∧
    phi3 X X = -X * (X - 54000) * (X + 32768) ^ 2 * (X - 8000) ^ 2 :=
  ⟨phi3_symm X Y, phi3_zero_left Y, phi3_diag X⟩

end Phi3Modular

end ECDLP.R401
