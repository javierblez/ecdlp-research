import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

namespace B57G_1

def psRes {F : Type*} [Field F] (c0 c1 c2 c3 a b c u e : F) : F :=
  u ^ 3 * c0 + u ^ 2 * (c1 * a) + u * (c2 * a * b) + c3 * a * b * c + e

def psT1 {F : Type*} [Field F] (c0 c1 c2 c3 a1 b1 c1w u1 a2 b2 c2w u2 : F) : F :=
  -(3 * u1 ^ 2 * u2 * c0 + c1 * (u1 ^ 2 * a2 + 2 * u1 * u2 * a1) +
    c2 * (u1 * (a1 * b2 + a2 * b1) + u2 * a1 * b1) +
    c3 * (a1 * b1 * c2w + a1 * b2 * c1w + a2 * b1 * c1w))

def psT2 {F : Type*} [Field F] (c0 c1 c2 c3 a1 b1 c1w u1 a2 b2 c2w u2 : F) : F :=
  -(3 * u1 * u2 ^ 2 * c0 + c1 * (u2 ^ 2 * a1 + 2 * u1 * u2 * a2) +
    c2 * (u2 * (a1 * b2 + a2 * b1) + u1 * a2 * b2) +
    c3 * (a2 * b2 * c1w + a2 * b1 * c2w + a1 * b2 * c2w))

/-- `ProtoStar` (Bünz-Chen EUROCRYPT 2024) Degree-3 Cubic IVC Folding Scheme over ANY `Field F` and `Module F G`:
    Standard Embedding, Exact Cubic Folding, Pedersen Commitment Folding & 4-Challenge Vandermonde Extraction. -/
theorem protostar_cubic_ivc_folding
    {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (c0 c1 c2 c3 a1 b1 c1w u1 e1 a2 b2 c2w u2 e2 T1 T2 : F) (G0 : G) :
    let R1 := psRes c0 c1 c2 c3 a1 b1 c1w u1 e1
    let R2 := psRes c0 c1 c2 c3 a2 b2 c2w u2 e2
    let T1s := psT1 c0 c1 c2 c3 a1 b1 c1w u1 a2 b2 c2w u2
    let T2s := psT2 c0 c1 c2 c3 a1 b1 c1w u1 a2 b2 c2w u2
    (psRes c0 c1 c2 c3 a1 b1 c1w 1 0 = c0 + c1 * a1 + c2 * a1 * b1 + c3 * a1 * b1 * c1w) ∧
    (∀ r : F,
      psRes c0 c1 c2 c3 (a1 + r * a2) (b1 + r * b2) (c1w + r * c2w) (u1 + r * u2)
        (e1 + r * T1 + r ^ 2 * T2 + r ^ 3 * e2) =
        R1 + r * (T1 - T1s) + r ^ 2 * (T2 - T2s) + r ^ 3 * R2) ∧
    (∀ r : F,
      (e1 + r * T1 + r ^ 2 * T2 + r ^ 3 * e2) • G0 =
        e1 • G0 + r • (T1 • G0) + (r ^ 2) • (T2 • G0) + (r ^ 3) • (e2 • G0)) ∧
    (∀ r1 r2 r3 r4 : F,
      r1 ≠ r2 → r1 ≠ r3 → r1 ≠ r4 → r2 ≠ r3 → r2 ≠ r4 → r3 ≠ r4 →
      psRes c0 c1 c2 c3 (a1 + r1 * a2) (b1 + r1 * b2) (c1w + r1 * c2w) (u1 + r1 * u2) (e1 + r1 * T1 + r1 ^ 2 * T2 + r1 ^ 3 * e2) = 0 →
      psRes c0 c1 c2 c3 (a1 + r2 * a2) (b1 + r2 * b2) (c1w + r2 * c2w) (u1 + r2 * u2) (e1 + r2 * T1 + r2 ^ 2 * T2 + r2 ^ 3 * e2) = 0 →
      psRes c0 c1 c2 c3 (a1 + r3 * a2) (b1 + r3 * b2) (c1w + r3 * c2w) (u1 + r3 * u2) (e1 + r3 * T1 + r3 ^ 2 * T2 + r3 ^ 3 * e2) = 0 →
      psRes c0 c1 c2 c3 (a1 + r4 * a2) (b1 + r4 * b2) (c1w + r4 * c2w) (u1 + r4 * u2) (e1 + r4 * T1 + r4 ^ 2 * T2 + r4 ^ 3 * e2) = 0 →
      R1 = 0 ∧ R2 = 0 ∧ T1 = T1s ∧ T2 = T2s) := by
  dsimp only
  have hfold : ∀ r : F,
      psRes c0 c1 c2 c3 (a1 + r * a2) (b1 + r * b2) (c1w + r * c2w) (u1 + r * u2)
        (e1 + r * T1 + r ^ 2 * T2 + r ^ 3 * e2) =
        psRes c0 c1 c2 c3 a1 b1 c1w u1 e1 +
        r * (T1 - psT1 c0 c1 c2 c3 a1 b1 c1w u1 a2 b2 c2w u2) +
        r ^ 2 * (T2 - psT2 c0 c1 c2 c3 a1 b1 c1w u1 a2 b2 c2w u2) +
        r ^ 3 * psRes c0 c1 c2 c3 a2 b2 c2w u2 e2 := fun r => by
    unfold psRes psT1 psT2; ring
  refine ⟨by unfold psRes; ring, hfold, ?_, ?_⟩
  · intro r
    rw [add_smul, add_smul, add_smul, mul_smul, mul_smul, mul_smul]
  · intro r1 r2 r3 r4 h12 h13 h14 h23 h24 h34 z1 z2 z3 z4
    rw [hfold r1] at z1; rw [hfold r2] at z2; rw [hfold r3] at z3; rw [hfold r4] at z4
    set a := psRes c0 c1 c2 c3 a1 b1 c1w u1 e1
    set b := T1 - psT1 c0 c1 c2 c3 a1 b1 c1w u1 a2 b2 c2w u2
    set c := T2 - psT2 c0 c1 c2 c3 a1 b1 c1w u1 a2 b2 c2w u2
    set d := psRes c0 c1 c2 c3 a2 b2 c2w u2 e2
    -- Newton divided differences on cubic a + b*r + c*r^2 + d*r^3 = 0 at 4 distinct points!
    have q12 : b + (r1 + r2) * c + (r1 ^ 2 + r1 * r2 + r2 ^ 2) * d = 0 :=
      (mul_eq_zero.mp (by
        calc (r1 - r2) * (b + (r1 + r2) * c + (r1 ^ 2 + r1 * r2 + r2 ^ 2) * d)
            = (a + r1 * b + r1 ^ 2 * c + r1 ^ 3 * d) - (a + r2 * b + r2 ^ 2 * c + r2 ^ 3 * d) := by ring
          _ = 0 := by rw [z1, z2, sub_self])).resolve_left (sub_ne_zero.mpr h12)
    have q13 : b + (r1 + r3) * c + (r1 ^ 2 + r1 * r3 + r3 ^ 2) * d = 0 :=
      (mul_eq_zero.mp (by
        calc (r1 - r3) * (b + (r1 + r3) * c + (r1 ^ 2 + r1 * r3 + r3 ^ 2) * d)
            = (a + r1 * b + r1 ^ 2 * c + r1 ^ 3 * d) - (a + r3 * b + r3 ^ 2 * c + r3 ^ 3 * d) := by ring
          _ = 0 := by rw [z1, z3, sub_self])).resolve_left (sub_ne_zero.mpr h13)
    have q14 : b + (r1 + r4) * c + (r1 ^ 2 + r1 * r4 + r4 ^ 2) * d = 0 :=
      (mul_eq_zero.mp (by
        calc (r1 - r4) * (b + (r1 + r4) * c + (r1 ^ 2 + r1 * r4 + r4 ^ 2) * d)
            = (a + r1 * b + r1 ^ 2 * c + r1 ^ 3 * d) - (a + r4 * b + r4 ^ 2 * c + r4 ^ 3 * d) := by ring
          _ = 0 := by rw [z1, z4, sub_self])).resolve_left (sub_ne_zero.mpr h14)
    have p123 : c + (r1 + r2 + r3) * d = 0 :=
      (mul_eq_zero.mp (by
        calc (r2 - r3) * (c + (r1 + r2 + r3) * d)
            = (b + (r1 + r2) * c + (r1 ^ 2 + r1 * r2 + r2 ^ 2) * d) -
              (b + (r1 + r3) * c + (r1 ^ 2 + r1 * r3 + r3 ^ 2) * d) := by ring
          _ = 0 := by rw [q12, q13, sub_self])).resolve_left (sub_ne_zero.mpr h23)
    have p124 : c + (r1 + r2 + r4) * d = 0 :=
      (mul_eq_zero.mp (by
        calc (r2 - r4) * (c + (r1 + r2 + r4) * d)
            = (b + (r1 + r2) * c + (r1 ^ 2 + r1 * r2 + r2 ^ 2) * d) -
              (b + (r1 + r4) * c + (r1 ^ 2 + r1 * r4 + r4 ^ 2) * d) := by ring
          _ = 0 := by rw [q12, q14, sub_self])).resolve_left (sub_ne_zero.mpr h24)
    have hd : d = 0 :=
      (mul_eq_zero.mp (by
        calc (r3 - r4) * d = (c + (r1 + r2 + r3) * d) - (c + (r1 + r2 + r4) * d) := by ring
          _ = 0 := by rw [p123, p124, sub_self])).resolve_left (sub_ne_zero.mpr h34)
    have hc : c = 0 := by
      calc c = (c + (r1 + r2 + r3) * d) - (r1 + r2 + r3) * d := by ring
        _ = 0 := by rw [p123, hd]; ring
    have hb : b = 0 := by
      calc b = (b + (r1 + r2) * c + (r1 ^ 2 + r1 * r2 + r2 ^ 2) * d) - (r1 + r2) * c - (r1 ^ 2 + r1 * r2 + r2 ^ 2) * d := by ring
        _ = 0 := by rw [q12, hc, hd]; ring
    have ha : a = 0 := by
      calc a = (a + r1 * b + r1 ^ 2 * c + r1 ^ 3 * d) - r1 * b - r1 ^ 2 * c - r1 ^ 3 * d := by ring
        _ = 0 := by rw [z1, hb, hc, hd]; ring
    exact ⟨ha, hd, sub_eq_zero.mp hb, sub_eq_zero.mp hc⟩

end B57G_1
