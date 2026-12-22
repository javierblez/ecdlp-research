import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B33A_1

/-- Montgomery `x`-only projective tripling `xTPL` on `B*y^2 = x^3 + A*x^2 + x`. -/
def xTPL {R : Type*} [CommRing R] (A : R) (P : R × R) : R × R :=
  let (X, Z) := P
  let M := X ^ 4 - 6 * X ^ 2 * Z ^ 2 - 4 * A * X * Z ^ 3 - 3 * Z ^ 4
  let N := 3 * X ^ 4 + 4 * A * X ^ 3 * Z + 6 * X ^ 2 * Z ^ 2 - Z ^ 4
  (X * M ^ 2, Z * N ^ 2)

/-- Exact affine `x([3]P)` on `y^2 = x^3 + A*x^2 + x` computed via `[2]P + P`. -/
def montTripleX {F : Type*} [Field F] (A x y : F) : F :=
  let lam1 := (3 * x ^ 2 + 2 * A * x + 1) / (2 * y)
  let x2 := lam1 ^ 2 - A - 2 * x
  let y2 := lam1 * (x - x2) - y
  let lam2 := (y2 - y) / (x2 - x)
  lam2 ^ 2 - A - x - x2

/-- Montgomery `x`-Only Projective Tripling `xTPL` Affine Equivalence, Degree-9 Homogeneity &
    Exact `2`-Torsion Inversion Duality (`X ↔ Z`) Theorem over ANY `Field F` (`2 ≠ 0`). -/
theorem montgomery_xtpl_affine_and_duality {F : Type*} [Field F]
    (A l X Z y : F) (h2 : (2 : F) ≠ 0) (hZ : Z ≠ 0) (hy : y ≠ 0)
    (hon : y ^ 2 = (X / Z) ^ 3 + A * (X / Z) ^ 2 + (X / Z))
    (hN : 3 * X ^ 4 + 4 * A * X ^ 3 * Z + 6 * X ^ 2 * Z ^ 2 - Z ^ 4 ≠ 0) :
    let (X3, Z3) := xTPL A (X, Z)
    (X3 / Z3 = montTripleX A (X / Z) y) ∧
    (xTPL A (l * X, l * Z) = (l ^ 9 * X3, l ^ 9 * Z3)) ∧
    (xTPL A (Z, X) = (Z3, X3)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · set x := X / Z
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by ring
      rw [this]; exact mul_ne_zero h2 h2
    have hNx : 3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1 ≠ 0 := by
      intro h0; apply hN
      have h1 : 3 * X ^ 4 + 4 * A * X ^ 3 * Z + 6 * X ^ 2 * Z ^ 2 - Z ^ 4 =
          Z ^ 4 * (3 * (X / Z) ^ 4 + 4 * A * (X / Z) ^ 3 + 6 * (X / Z) ^ 2 - 1) := by
        field_simp [hZ]
      rw [h1, h0, mul_zero]
    have hdx_eq : ((3 * x ^ 2 + 2 * A * x + 1) / (2 * y)) ^ 2 - A - 2 * x - x =
        -(3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) / (4 * y ^ 2) := by
      field_simp [h2, h4, hy]
      rw [hon]; ring
    have hproj : (xTPL A (X, Z)).1 / (xTPL A (X, Z)).2 =
        x * (x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3) ^ 2 /
          (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) ^ 2 := by
      unfold xTPL; dsimp only [x]
      set Nv := 3 * X ^ 4 + 4 * A * X ^ 3 * Z + 6 * X ^ 2 * Z ^ 2 - Z ^ 4
      have hNv : Nv ≠ 0 := hN
      have hNv_eq : 3 * (X / Z) ^ 4 + 4 * A * (X / Z) ^ 3 + 6 * (X / Z) ^ 2 - 1 = Nv / Z ^ 4 := by
        dsimp only [Nv]; field_simp [hZ]
      rw [hNv_eq]
      field_simp [hZ, hNv]
    rw [hproj]
    unfold montTripleX; dsimp only
    rw [hdx_eq]
    set q := 3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1
    have hq : q ≠ 0 := hNx
    have hy4 : y ^ 4 = (x ^ 3 + A * x ^ 2 + x) ^ 2 := by
      calc y ^ 4 = (y ^ 2) ^ 2 := by ring
        _ = _ := by rw [hon]
    have hy6 : y ^ 6 = (x ^ 3 + A * x ^ 2 + x) ^ 3 := by
      calc y ^ 6 = (y ^ 2) ^ 3 := by ring
        _ = _ := by rw [hon]
    have hy8 : y ^ 8 = (x ^ 3 + A * x ^ 2 + x) ^ 4 := by
      calc y ^ 8 = (y ^ 2) ^ 4 := by ring
        _ = _ := by rw [hon]
    field_simp [h2, h4, hy, hq]
    ring_nf
    simp only [hon, hy4, hy6, hy8]
    dsimp only [q]; ring
  · unfold xTPL; dsimp only; apply Prod.ext <;> ring
  · unfold xTPL; dsimp only; apply Prod.ext <;> ring

end B33A_1
