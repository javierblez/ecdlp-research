import Mathlib.Tactic.Ring

namespace B25E_2

def fp6Mul {R : Type*} [CommRing R] (xi : R) (a b : R × R × R) : R × R × R :=
  (a.1 * b.1 + xi * (a.2.1 * b.2.2 + a.2.2 * b.2.1),
   a.1 * b.2.1 + a.2.1 * b.1 + xi * a.2.2 * b.2.2,
   a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1)

def fp6Norm {R : Type*} [CommRing R] (xi : R) (a : R × R × R) : R :=
  a.1 ^ 3 + xi * a.2.1 ^ 3 + xi ^ 2 * a.2.2 ^ 3 - 3 * xi * a.1 * a.2.1 * a.2.2

/-- `3M` Karatsuba product of two sparse `(c0, c1, 0)` elements in `R[v]/(v^3 - ξ)`. -/
def fp6Sparse3M {R : Type*} [CommRing R] (c0 c1 d0 d1 : R) : R × R × R :=
  let v0 := c0 * d0
  let v1 := c1 * d1
  (v0, (c0 + c1) * (d0 + d1) - v0 - v1, v1)

/-- Cyclic `v`-shift `a ↦ v * a` in `R[v]/(v^3 - ξ)`. -/
def mulV {R : Type*} [CommRing R] (xi : R) (a : R × R × R) : R × R × R :=
  (xi * a.2.2, a.1, a.2.1)

/-- `F_{p^6}` Sparse-by-Sparse `3M` Karatsuba, Sparse Mul-by-`c1*v`, and Cyclic `v`-Shift Theorem
    over ANY `CommRing R`. -/
theorem fp6_sparse3m_and_vshift_laws {R : Type*} [CommRing R]
    (xi c0 c1 d0 d1 : R) (a : R × R × R) :
    (fp6Sparse3M c0 c1 d0 d1 = fp6Mul xi (c0, c1, 0) (d0, d1, 0)) ∧
    (fp6Mul xi (0, c1, 0) a = (xi * c1 * a.2.2, c1 * a.1, c1 * a.2.1)) ∧
    (mulV xi a = fp6Mul xi (0, 1, 0) a) ∧
    (mulV xi (mulV xi (mulV xi a)) = (xi * a.1, xi * a.2.1, xi * a.2.2)) ∧
    (fp6Norm xi (mulV xi a) = xi * fp6Norm xi a) := by
  refine ⟨?_, ?_, ?_, ?_, by unfold fp6Norm mulV; ring⟩
  · unfold fp6Sparse3M fp6Mul; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold fp6Mul; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold mulV fp6Mul; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold mulV; apply Prod.ext; · rfl
    apply Prod.ext <;> rfl

end B25E_2
