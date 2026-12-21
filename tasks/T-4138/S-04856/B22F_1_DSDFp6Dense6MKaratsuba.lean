import Mathlib.Tactic.Ring

namespace B22F_1

/-- Devegili-Scott-Dahab (2007) 6-multiplication (`6M`) Karatsuba multiplication in `R[v]/(v^3 - ξ)`. -/
def fp6KarMul {R : Type*} [CommRing R] (xi : R) (a b : R × R × R) : R × R × R :=
  let v0 := a.1 * b.1
  let v1 := a.2.1 * b.2.1
  let v2 := a.2.2 * b.2.2
  let t0 := (a.2.1 + a.2.2) * (b.2.1 + b.2.2) - v1 - v2
  let t1 := (a.1 + a.2.1) * (b.1 + b.2.1) - v0 - v1
  let t2 := (a.1 + a.2.2) * (b.1 + b.2.2) - v0 - v2
  (v0 + xi * t0, t1 + xi * v2, t2 + v1)

/-- Schoolbook 9-multiplication (`9M`) formula in `R[v]/(v^3 - ξ)`. -/
def fp6SchoolMul {R : Type*} [CommRing R] (xi : R) (a b : R × R × R) : R × R × R :=
  (a.1 * b.1 + xi * (a.2.1 * b.2.2 + a.2.2 * b.2.1),
   a.1 * b.2.1 + a.2.1 * b.1 + xi * a.2.2 * b.2.2,
   a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1)

/-- Cubic extension norm `N_{6/2}(a0 + a1*v + a2*v^2) = a0^3 + ξ*a1^3 + ξ^2*a2^3 - 3*ξ*a0*a1*a2`. -/
def fp6Norm {R : Type*} [CommRing R] (xi : R) (a : R × R × R) : R :=
  a.1 ^ 3 + xi * a.2.1 ^ 3 + xi ^ 2 * a.2.2 ^ 3 - 3 * xi * a.1 * a.2.1 * a.2.2

/-- Devegili-Scott-Dahab (2007) `F_{p^6}` `6M` Karatsuba Equivalence, Ring Laws, and Cubic Norm
    Multiplicativity over ANY `CommRing R`. -/
theorem dsd_fp6_6m_karatsuba_laws {R : Type*} [CommRing R] (xi : R) (a b c : R × R × R) :
    (fp6KarMul xi a b = fp6SchoolMul xi a b) ∧
    (fp6KarMul xi a b = fp6KarMul xi b a) ∧
    (fp6KarMul xi (fp6KarMul xi a b) c = fp6KarMul xi a (fp6KarMul xi b c)) ∧
    (fp6Norm xi (fp6KarMul xi a b) = fp6Norm xi a * fp6Norm xi b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fp6KarMul fp6SchoolMul; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold fp6KarMul; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold fp6KarMul; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold fp6Norm fp6KarMul; dsimp only; ring

end B22F_1
