import Mathlib.Tactic

/-!
# T-8119: Sparse Miller line multiplication modulo `v^3 - xi` in `𝔽_{p^12}`

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R384J0` proving:
1. `ECDLP.R384J0.H3`: over any commutative ring `R`, exact reduction identities
   modulo `v^3 - xi` for:
   - `(a0 + a1 * v + a2 * v^2) * (l0 + l1 * v)` with quotient `a2 * l1`,
   - `(b0 + b1 * v + b2 * v^2) * (l4 * v)` with quotient `b2 * l4`,
   plus the modular corollaries when `v^3 = xi`.
2. `ECDLP.R384J0.sparse_014_fp12_mul`: full sparse `(0, 1, 4)` Miller line
   multiplication `(A(v) + B(v) * w) * ((l0 + l1 * v) + (l4 * v) * w)` in the
   tower `R[v, w] / (v^3 - xi, w^2 - v)` with explicit quotients for both
   `w^2 - v` and `v^3 - xi`.
3. `ECDLP.R384J0.sparse_014_karatsuba_13mul`: proves that Karatsuba recombination
   `(t0 + v * t1) + (t2 - t0 - t1) * w` where `t0 = A*(l0 + l1*v)`, `t1 = B*(l4*v)`,
   and `t2 = (A + B)*(l0 + (l1 + l4)*v)` equals the sparse `(0, 1, 4)` product
   modulo `w^2 - v`, reducing dense 18-mul `𝔽_{p^12}` multiplication to 13 `𝔽_{p^2}` muls.
-/

namespace ECDLP.R384J0

/-- **T-8119 target theorem `ECDLP.R384J0.H3`**:
Exact sparse reduction identities modulo `v^3 - xi` for `(a0 + a1*v + a2*v^2) * (l0 + l1*v)`
and `(b0 + b1*v + b2*v^2) * (l4*v)`, together with their direct `v^3 = xi` reductions. -/
theorem H3 {R : Type*} [CommRing R]
    (a0 a1 a2 b0 b1 b2 l0 l1 l4 v xi : R) :
    let A : R := a0 + a1 * v + a2 * v ^ 2
    let B : R := b0 + b1 * v + b2 * v ^ 2
    let rA : R := (a0 * l0 + xi * a2 * l1) + (a0 * l1 + a1 * l0) * v + (a1 * l1 + a2 * l0) * v ^ 2
    let rB : R := xi * b2 * l4 + b0 * l4 * v + b1 * l4 * v ^ 2
    A * (l0 + l1 * v) = (a2 * l1) * (v ^ 3 - xi) + rA ∧
    B * (l4 * v) = (b2 * l4) * (v ^ 3 - xi) + rB ∧
    (v ^ 3 = xi → A * (l0 + l1 * v) = rA ∧ B * (l4 * v) = rB) := by
  dsimp only
  refine ⟨by ring, by ring, ?_⟩
  intro hv
  constructor
  · linear_combination (a2 * l1) * hv
  · linear_combination (b2 * l4) * hv

/-- Full sparse `(0, 1, 4)` Miller line multiplication in the quadratic-over-cubic tower
`w^2 = v`, `v^3 = xi`:
`(A(v) + B(v) * w) * ((l0 + l1 * v) + (l4 * v) * w)` reduces modulo `(w^2 - v, v^3 - xi)`
to `C0(v) + C1(v) * w` with explicit polynomial quotients. -/
theorem sparse_014_fp12_mul {R : Type*} [CommRing R]
    (a0 a1 a2 b0 b1 b2 l0 l1 l4 v w xi : R) :
    let A : R := a0 + a1 * v + a2 * v ^ 2
    let B : R := b0 + b1 * v + b2 * v ^ 2
    let L : R := (l0 + l1 * v) + (l4 * v) * w
    let C0 : R := (a0 * l0 + xi * a2 * l1 + xi * b1 * l4) +
      (a0 * l1 + a1 * l0 + xi * b2 * l4) * v +
      (a1 * l1 + a2 * l0 + b0 * l4) * v ^ 2
    let C1 : R := (b0 * l0 + xi * b2 * l1 + xi * a2 * l4) +
      (b0 * l1 + b1 * l0 + a0 * l4) * v +
      (b1 * l1 + b2 * l0 + a1 * l4) * v ^ 2
    let Qw : R := B * (l4 * v)
    let Qv : R := (a2 * l1 + b1 * l4 + b2 * l4 * v) + (b2 * l1 + a2 * l4) * w
    (A + B * w) * L = Qw * (w ^ 2 - v) + Qv * (v ^ 3 - xi) + (C0 + C1 * w) ∧
    (w ^ 2 = v → v ^ 3 = xi → (A + B * w) * L = C0 + C1 * w) := by
  dsimp only
  refine ⟨by ring, ?_⟩
  intro hw hv
  have hid :
      (a0 + a1 * v + a2 * v ^ 2 + (b0 + b1 * v + b2 * v ^ 2) * w) *
        (l0 + l1 * v + l4 * v * w) =
      (b0 + b1 * v + b2 * v ^ 2) * (l4 * v) * (w ^ 2 - v) +
        (a2 * l1 + b1 * l4 + b2 * l4 * v + (b2 * l1 + a2 * l4) * w) * (v ^ 3 - xi) +
        (a0 * l0 + xi * a2 * l1 + xi * b1 * l4 +
          (a0 * l1 + a1 * l0 + xi * b2 * l4) * v +
          (a1 * l1 + a2 * l0 + b0 * l4) * v ^ 2 +
          (b0 * l0 + xi * b2 * l1 + xi * a2 * l4 +
            (b0 * l1 + b1 * l0 + a0 * l4) * v +
            (b1 * l1 + b2 * l0 + a1 * l4) * v ^ 2) * w) := by ring
  rw [hw, hv] at hid
  linear_combination hid

/-- Karatsuba 13-multiplication form of sparse `(0, 1, 4)` Miller line multiplication:
with `t0 = A * (l0 + l1 * v)`, `t1 = B * (l4 * v)`, and `t2 = (A + B) * (l0 + (l1 + l4) * v)`,
`(A + B * w) * ((l0 + l1 * v) + (l4 * v) * w) = t1 * (w^2 - v) + (t0 + v * t1) + (t2 - t0 - t1) * w`. -/
theorem sparse_014_karatsuba_13mul {R : Type*} [CommRing R]
    (A B l0 l1 l4 v w : R) :
    let t0 : R := A * (l0 + l1 * v)
    let t1 : R := B * (l4 * v)
    let t2 : R := (A + B) * (l0 + (l1 + l4) * v)
    (A + B * w) * ((l0 + l1 * v) + (l4 * v) * w) =
      t1 * (w ^ 2 - v) + (t0 + v * t1) + (t2 - t0 - t1) * w := by
  dsimp only
  ring

end ECDLP.R384J0
