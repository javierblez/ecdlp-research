import Mathlib.Tactic

namespace ECDLP.R358

/--
Discriminant of the Montgomery/2-torsion elliptic curve model
`E_{A, B} : y^2 = x^3 + A * x^2 + B * x`, namely `Δ(A, B) = 16 * B^2 * (A^2 - 4 * B)`.
-/
def disc {R : Type*} [CommRing R] (A B : R) : R :=
  16 * B ^ 2 * (A ^ 2 - 4 * B)

/--
Main theorem `ECDLP.R358.H3`: Vélu $2$-isogeny discriminant transformation, cubic product,
and $2^{12}$ dual scaling over any `CommRing R`.
For `Δ(A, B) = 16 * B^2 * (A^2 - 4 * B)`, `A' = -2 * A`, `B' = A^2 - 4 * B`:
1. `Δ(A', B') = 256 * B * (A^2 - 4 * B)^2`,
2. `Δ(A, B) * Δ(A', B') = (16 * B * (A^2 - 4 * B))^3`,
3. `Δ(-2 * A', A'^2 - 4 * B') = 4096 * Δ(A, B)`.
-/
theorem H3 {R : Type*} [CommRing R] (A B : R) :
    let A' : R := -2 * A
    let B' : R := A ^ 2 - 4 * B
    disc A' B' = 256 * B * (A ^ 2 - 4 * B) ^ 2 ∧
    disc A B * disc A' B' = (16 * B * (A ^ 2 - 4 * B)) ^ 3 ∧
    disc (-2 * A') (A' ^ 2 - 4 * B') = 4096 * disc A B := by
  dsimp only [disc]
  exact ⟨by ring, by ring, by ring⟩

/--
Dual $2$-isogeny codomain isomorphism: applying the Vélu $2$-isogeny twice yields
`E'' : y^2 = x^3 + (4*A)*x^2 + (16*B)*x`, which is isomorphic to `E_{A, B}` via
`(x, y) ↦ (4*x, 8*y)` (`u = 2`, scaling `Δ` by `u^12 = 2^12 = 4096` and preserving `j`).
-/
theorem dual_curve_isomorphism {R : Type*} [CommRing R] (A B x y : R)
    (hE : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    let A' : R := -2 * A
    let B' : R := A ^ 2 - 4 * B
    let A'' : R := -2 * A'
    let B'' : R := A' ^ 2 - 4 * B'
    A'' = 4 * A ∧
    B'' = 16 * B ∧
    (8 * y) ^ 2 = (4 * x) ^ 3 + A'' * (4 * x) ^ 2 + B'' * (4 * x) ∧
    256 * (A'' ^ 2 - 3 * B'') ^ 3 = 4096 * (256 * (A ^ 2 - 3 * B) ^ 3) := by
  refine ⟨by ring, by ring, ?_, by ring⟩
  linear_combination 64 * hE

/--
Exact $j$-invariant preservation under double Vélu $2$-isogeny: over any `Field F`
of characteristic `≠ 2`, if `disc A B ≠ 0` then `j(E'') = j(E)` where
`j(E_{A, B}) = 256 * (A^2 - 3*B)^3 / (B^2 * (A^2 - 4*B)) = 4096 * (A^2 - 3*B)^3 / disc A B`.
-/
theorem j_invariant_dual_invariance {F : Type*} [Field F] (A B : F)
    (h2 : (2 : F) ≠ 0) (hΔ : disc A B ≠ 0) :
    let A' : F := -2 * A
    let B' : F := A ^ 2 - 4 * B
    let A'' : F := -2 * A'
    let B'' : F := A' ^ 2 - 4 * B'
    disc A'' B'' ≠ 0 ∧
    (4096 * (A'' ^ 2 - 3 * B'') ^ 3) / disc A'' B'' =
      (4096 * (A ^ 2 - 3 * B) ^ 3) / disc A B := by
  intro A' B' A'' B''
  have h4096 : (4096 : F) ≠ 0 := by
    have : (4096 : F) = 2 ^ 12 := by norm_num
    rw [this]
    exact pow_ne_zero 12 h2
  have hdisc'' : disc A'' B'' = 4096 * disc A B := (H3 A B).2.2
  have hnum'' : 4096 * (A'' ^ 2 - 3 * B'') ^ 3 = 4096 * (4096 * (A ^ 2 - 3 * B) ^ 3) := by
    dsimp only [A'', B'', A', B']
    ring
  refine ⟨?_, ?_⟩
  · rw [hdisc'']
    exact mul_ne_zero h4096 hΔ
  · rw [hdisc'', hnum'', mul_div_mul_left _ _ h4096]

/--
Non-singularity preservation under Vélu $2$-isogeny: over any `Field F` of
characteristic `≠ 2`, `E_{A, B}` is non-singular if and only if its $2$-isogenous
codomain `E_{-2*A, A^2 - 4*B}` is non-singular.
-/
theorem nonsingular_preserved {F : Type*} [Field F] (A B : F) (h2 : (2 : F) ≠ 0) :
    disc A B ≠ 0 ↔ disc (-2 * A) (A ^ 2 - 4 * B) ≠ 0 := by
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2
  have h256 : (256 : F) ≠ 0 := by
    have : (256 : F) = 2 ^ 8 := by norm_num
    rw [this]
    exact pow_ne_zero 8 h2
  have hD' : disc (-2 * A) (A ^ 2 - 4 * B) = 256 * B * (A ^ 2 - 4 * B) ^ 2 := (H3 A B).1
  rw [hD']
  dsimp only [disc]
  constructor
  · intro h
    have hB : B ≠ 0 := by
      intro h0
      apply h
      rw [h0]
      ring
    have hQ : A ^ 2 - 4 * B ≠ 0 := by
      intro h0
      apply h
      rw [h0]
      ring
    exact mul_ne_zero (mul_ne_zero h256 hB) (pow_ne_zero 2 hQ)
  · intro h
    have hB : B ≠ 0 := by
      intro h0
      apply h
      rw [h0]
      ring
    have hQ : A ^ 2 - 4 * B ≠ 0 := by
      intro h0
      apply h
      rw [h0]
      ring
    exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hB)) hQ

/--
Translation invariance of the discriminant when re-centering a non-zero $2$-torsion point
`(r, 0)` to `(0, 0)` along a non-backtracking $2$-isogeny chain:
if `r^2 + A * r + B = 0`, substituting `x = u + r` transforms `y^2 = x^3 + A*x^2 + B*x`
into `y^2 = u^3 + (A + 3*r)*u^2 + (2*r^2 + A*r)*u` with the exact same discriminant and
$j$-numerator.
-/
theorem shift_2torsion_disc_invariant {R : Type*} [CommRing R] (A B r u : R)
    (hr : r ^ 2 + A * r + B = 0) :
    let As : R := A + 3 * r
    let Bs : R := 2 * r ^ 2 + A * r
    (u + r) ^ 3 + A * (u + r) ^ 2 + B * (u + r) = u ^ 3 + As * u ^ 2 + Bs * u ∧
    disc As Bs = disc A B ∧
    As ^ 2 - 3 * Bs = A ^ 2 - 3 * B := by
  dsimp only [disc]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (u + r) * hr
  · linear_combination
      -(16 * A ^ 2 * (B - (r ^ 2 + A * r)) -
        64 * (B ^ 2 - B * (r ^ 2 + A * r) + (r ^ 2 + A * r) ^ 2)) * hr
  · linear_combination 3 * hr

end ECDLP.R358
