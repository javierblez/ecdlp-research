import Mathlib.Tactic

/-!
# T-9201 (`ECDLP.R396.H3`): Hessian-to-short-Weierstrass birational map

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R396

/-- Homogeneous chart coordinate `t = x + y + d`. -/
def hessT {R : Type*} [CommRing R] (d x y : R) : R := x + y + d

/-- Birational coordinate `U = 12(d^3-1) - 9 d^2 t`. -/
def hessU {R : Type*} [CommRing R] (d x y : R) : R :=
  12 * (d ^ 3 - 1) - 9 * d ^ 2 * hessT d x y

/-- Birational coordinate `V = 36(d^3-1)(x-y)`. -/
def hessV {R : Type*} [CommRing R] (d x y : R) : R :=
  36 * (d ^ 3 - 1) * (x - y)

/-- Short Weierstrass coefficient `A_d = -27 d(d^3+8)`. -/
def hessA {R : Type*} [CommRing R] (d : R) : R :=
  -27 * d * (d ^ 3 + 8)

/-- Short Weierstrass coefficient `B_d = 54(d^6-20d^3-8)`. -/
def hessB {R : Type*} [CommRing R] (d : R) : R :=
  54 * (d ^ 6 - 20 * d ^ 3 - 8)

/-- **`ECDLP.R396.H3`**: over any commutative ring:
1. on `x^3+y^3+1 = 3dxy`, the map
   `t=x+y+d`, `U=12(d^3-1)-9d^2 t`, `V=36(d^3-1)(x-y)` satisfies
   `V^2 t = U^3 + A_d U t^2 + B_d t^3`;
2. discriminant `4 A_d^3 + 27 B_d^2 = 5038848 (1-d^3)^3`;
3. cleared `j` identity
   `1728 (4 A_d^3)(d^3-1)^3 = (4 A_d^3+27 B_d^2)(27 d^3(d^3+8)^3)`. -/
theorem H3 {R : Type*} [CommRing R] :
    (∀ d x y : R, x ^ 3 + y ^ 3 + 1 = 3 * d * x * y →
      hessV d x y ^ 2 * hessT d x y =
        hessU d x y ^ 3 + hessA d * hessU d x y * hessT d x y ^ 2 +
          hessB d * hessT d x y ^ 3) ∧
    (∀ d : R,
      4 * hessA d ^ 3 + 27 * hessB d ^ 2 =
        5038848 * (1 - d ^ 3) ^ 3) ∧
    (∀ d : R,
      1728 * (4 * hessA d ^ 3) * (d ^ 3 - 1) ^ 3 =
        (4 * hessA d ^ 3 + 27 * hessB d ^ 2) *
          (27 * d ^ 3 * (d ^ 3 + 8) ^ 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d x y h
    simp only [hessT, hessU, hessV, hessA, hessB]
    linear_combination 1728 * (d ^ 3 - 1) ^ 2 * h
  · intro d
    simp only [hessA, hessB]
    ring
  · intro d
    simp only [hessA, hessB]
    ring

end ECDLP.R396
