import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B31F_1

def fp6Mul {R : Type*} [CommRing R] (xi : R) (a b : R × R × R) : R × R × R :=
  let (a0, a1, a2) := a
  let (b0, b1, b2) := b
  (a0 * b0 + xi * (a1 * b2 + a2 * b1),
   a0 * b1 + a1 * b0 + xi * (a2 * b2),
   a0 * b2 + a1 * b1 + a2 * b0)

def chSqr2 {R : Type*} [CommRing R] (xi : R) (a : R × R × R) : R × R × R :=
  let (a0, a1, a2) := a
  let s0 := a0 ^ 2
  let s1 := 2 * a0 * a1
  let s2 := (a0 - a1 + a2) ^ 2
  let s3 := 2 * a1 * a2
  let s4 := a2 ^ 2
  (s0 + xi * s3, s1 + xi * s4, s1 + s2 + s3 - s0 - s4)

def chSqr3 {F : Type*} [Field F] (xi : F) (a : F × F × F) : F × F × F :=
  let (a0, a1, a2) := a
  let t0 := a0 ^ 2
  let t1 := (a0 + a1 + a2) ^ 2
  let t2 := (a0 - a1 + a2) ^ 2
  let t3 := 2 * a1 * a2
  let t4 := a2 ^ 2
  (t0 + xi * t3, (t1 - t2) / 2 - t3 + xi * t4, (t1 + t2) / 2 - t0 - t4)

/-- Chung-Hasan (2007) Asymmetric Squaring `CH-SQR2` (`3S + 2M`) & `CH-SQR3` (`4S + 1M`) in
    `F_{p^6} = F_{p^2}[v]/(v^3 - ξ)` Equivalence & Frobenius Equivariance Theorem. -/
theorem chung_hasan_fp6_sqr2_sqr3 {F : Type*} [Field F] (xi ω a0 a1 a2 : F)
    (h2 : (2 : F) ≠ 0) (hω3 : ω ^ 3 = 1) :
    (chSqr2 xi (a0, a1, a2) = fp6Mul xi (a0, a1, a2) (a0, a1, a2)) ∧
    (chSqr3 xi (a0, a1, a2) = fp6Mul xi (a0, a1, a2) (a0, a1, a2)) ∧
    (let (c0, c1, c2) := chSqr2 xi (a0, a1, a2)
     chSqr2 xi (a0, ω * a1, ω ^ 2 * a2) = (c0, ω * c1, ω ^ 2 * c2)) := by
  dsimp only
  have hω4 : ω ^ 4 = ω := by calc ω ^ 4 = ω ^ 3 * ω := by ring
    _ = 1 * ω := by rw [hω3]
    _ = ω := by ring
  refine ⟨?_, ?_, ?_⟩
  · unfold chSqr2 fp6Mul; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · unfold chSqr3 fp6Mul; dsimp only
    refine Prod.ext (by ring) (Prod.ext ?_ ?_)
    · field_simp [h2]; ring
    · field_simp [h2]; ring
  · unfold chSqr2; dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (by ring))
    · ring_nf; simp only [hω3]; ring
    · ring_nf; simp only [hω4]

end B31F_1
