import Mathlib.Tactic

/-!
# T-8704 (`ECDLP.R379.H3`): birational map from Huff curve to `v^2 = u(u+a^2)(u+b^2)`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R379`.  For `H_{a,b}: a*x*(y^2-1) = b*y*(x^2-1)` and
`U = a*b`, `Z = x*y`, `V = a*b*y*(b + a*x*y)`, proves in any commutative
ring
  `V^2 = Z * U * (U + a^2*Z) * (U + b^2*Z)`.
Over a field with `x != 0`, `y != 0`, this yields the affine Weierstrass
curve equation `v^2 = u*(u+a^2)*(u+b^2)` for
`u = a*b/(x*y)`, `v = a*b*(b+a*x*y)/(x^2*y)`.
-/

namespace ECDLP.R379

/-- Huff curve equation `a*x*(y^2-1) = b*y*(x^2-1)`. -/
def HuffCurve {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1)

/-- Cleared birational identity over any commutative ring. -/
theorem huff_to_weierstrass_cleared {R : Type*} [CommRing R] (a b x y : R)
    (h : HuffCurve a b x y) :
    let U := a * b
    let Z := x * y
    let V := a * b * y * (b + a * x * y)
    V ^ 2 = Z * U * (U + a ^ 2 * Z) * (U + b ^ 2 * Z) := by
  unfold HuffCurve at h
  dsimp only
  linear_combination (a ^ 2 * b ^ 2 * y * (a * x * y + b)) * h

/-- Affine Weierstrass equation `v^2 = u*(u+a^2)*(u+b^2)` for the
birational map `u = a*b/(x*y)`, `v = a*b*(b+a*x*y)/(x^2*y)`. -/
theorem huff_to_weierstrass_affine {K : Type*} [Field K] (a b x y : K)
    (h : HuffCurve a b x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    let u := a * b / (x * y)
    let v := a * b * (b + a * x * y) / (x ^ 2 * y)
    v ^ 2 = u * (u + a ^ 2) * (u + b ^ 2) := by
  unfold HuffCurve at h
  dsimp only
  field_simp [hx, hy]
  linear_combination (a ^ 2 * b ^ 2 * (a * x * y + b)) * h

/-- **T-8704 target theorem `ECDLP.R379.H3`**: packaged cleared and affine
Huff-to-Weierstrass curve equation identities. -/
theorem H3 {K : Type*} [Field K] (a b x y : K)
    (h : HuffCurve a b x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    (let U := a * b
     let Z := x * y
     let V := a * b * y * (b + a * x * y)
     V ^ 2 = Z * U * (U + a ^ 2 * Z) * (U + b ^ 2 * Z)) ∧
    (let u := a * b / (x * y)
     let v := a * b * (b + a * x * y) / (x ^ 2 * y)
     v ^ 2 = u * (u + a ^ 2) * (u + b ^ 2)) :=
  ⟨huff_to_weierstrass_cleared a b x y h,
   huff_to_weierstrass_affine a b x y h hx hy⟩

end ECDLP.R379
