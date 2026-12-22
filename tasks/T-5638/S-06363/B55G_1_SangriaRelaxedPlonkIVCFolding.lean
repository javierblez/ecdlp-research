import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

namespace B55G_1

def sangRes {F : Type*} [Field F] (qL qR qO qM qC a b c u e : F) : F :=
  u * (qL * a + qR * b + qO * c) + qM * a * b + u ^ 2 * qC + e

def sangCross {F : Type*} [Field F] (qL qR qO qM qC a1 b1 c1 u1 a2 b2 c2 u2 : F) : F :=
  -(u1 * (qL * a2 + qR * b2 + qO * c2) + u2 * (qL * a1 + qR * b1 + qO * c1) +
    qM * (a1 * b2 + a2 * b1) + 2 * u1 * u2 * qC)

/-- `Sangria` (Mohnblatt 2023) Relaxed-PLONK IVC Folding Scheme over ANY `Field F` and `Module F G`:
    Standard-PLONK Embedding, Exact Folding Completeness, Commitment Folding & 3-Challenge Extraction. -/
theorem sangria_relaxed_plonk_ivc_folding
    {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (qL qR qO qM qC a1 b1 c1 u1 e1 a2 b2 c2 u2 e2 T : F) (G0 : G) :
    let R1 := sangRes qL qR qO qM qC a1 b1 c1 u1 e1
    let R2 := sangRes qL qR qO qM qC a2 b2 c2 u2 e2
    let Ts := sangCross qL qR qO qM qC a1 b1 c1 u1 a2 b2 c2 u2
    (sangRes qL qR qO qM qC a1 b1 c1 1 0 = qL * a1 + qR * b1 + qO * c1 + qM * a1 * b1 + qC) ∧
    (∀ r : F,
      sangRes qL qR qO qM qC (a1 + r * a2) (b1 + r * b2) (c1 + r * c2) (u1 + r * u2) (e1 + r * T + r ^ 2 * e2) =
        R1 + r * (T - Ts) + r ^ 2 * R2) ∧
    (∀ r : F, (e1 + r * T + r ^ 2 * e2) • G0 = e1 • G0 + r • (T • G0) + (r ^ 2) • (e2 • G0)) ∧
    (∀ r1 r2 r3 : F, r1 ≠ r2 → r1 ≠ r3 → r2 ≠ r3 →
      sangRes qL qR qO qM qC (a1 + r1 * a2) (b1 + r1 * b2) (c1 + r1 * c2) (u1 + r1 * u2) (e1 + r1 * T + r1 ^ 2 * e2) = 0 →
      sangRes qL qR qO qM qC (a1 + r2 * a2) (b1 + r2 * b2) (c1 + r2 * c2) (u1 + r2 * u2) (e1 + r2 * T + r2 ^ 2 * e2) = 0 →
      sangRes qL qR qO qM qC (a1 + r3 * a2) (b1 + r3 * b2) (c1 + r3 * c2) (u1 + r3 * u2) (e1 + r3 * T + r3 ^ 2 * e2) = 0 →
      R1 = 0 ∧ R2 = 0 ∧ T = Ts) := by
  dsimp only
  have hfold : ∀ r : F,
      sangRes qL qR qO qM qC (a1 + r * a2) (b1 + r * b2) (c1 + r * c2) (u1 + r * u2) (e1 + r * T + r ^ 2 * e2) =
        sangRes qL qR qO qM qC a1 b1 c1 u1 e1 +
        r * (T - sangCross qL qR qO qM qC a1 b1 c1 u1 a2 b2 c2 u2) +
        r ^ 2 * sangRes qL qR qO qM qC a2 b2 c2 u2 e2 := fun r => by
    unfold sangRes sangCross; ring
  refine ⟨by unfold sangRes; ring, hfold, ?_, ?_⟩
  · intro r
    rw [add_smul, add_smul, mul_smul, mul_smul]
  · intro r1 r2 r3 h12 h13 h23 e1h e2h e3h
    rw [hfold r1] at e1h; rw [hfold r2] at e2h; rw [hfold r3] at e3h
    set R1 := sangRes qL qR qO qM qC a1 b1 c1 u1 e1
    set R2 := sangRes qL qR qO qM qC a2 b2 c2 u2 e2
    set dT := T - sangCross qL qR qO qM qC a1 b1 c1 u1 a2 b2 c2 u2
    have d12 : r1 - r2 ≠ 0 := sub_ne_zero.mpr h12
    have d13 : r1 - r3 ≠ 0 := sub_ne_zero.mpr h13
    have d23 : r2 - r3 ≠ 0 := sub_ne_zero.mpr h23
    have l12 : dT + (r1 + r2) * R2 = 0 :=
      (mul_eq_zero.mp (by
        calc (r1 - r2) * (dT + (r1 + r2) * R2) = (R1 + r1 * dT + r1 ^ 2 * R2) - (R1 + r2 * dT + r2 ^ 2 * R2) := by ring
          _ = 0 := by rw [e1h, e2h, sub_self])).resolve_left d12
    have l13 : dT + (r1 + r3) * R2 = 0 :=
      (mul_eq_zero.mp (by
        calc (r1 - r3) * (dT + (r1 + r3) * R2) = (R1 + r1 * dT + r1 ^ 2 * R2) - (R1 + r3 * dT + r3 ^ 2 * R2) := by ring
          _ = 0 := by rw [e1h, e3h, sub_self])).resolve_left d13
    have hR2 : R2 = 0 :=
      (mul_eq_zero.mp (by
        calc (r2 - r3) * R2 = (dT + (r1 + r2) * R2) - (dT + (r1 + r3) * R2) := by ring
          _ = 0 := by rw [l12, l13, sub_self])).resolve_left d23
    have hdT : dT = 0 := by
      calc dT = (dT + (r1 + r2) * R2) - (r1 + r2) * R2 := by ring
        _ = 0 := by rw [l12, hR2]; ring
    have hR1 : R1 = 0 := by
      calc R1 = (R1 + r1 * dT + r1 ^ 2 * R2) - r1 * dT - r1 ^ 2 * R2 := by ring
        _ = 0 := by rw [e1h, hdT, hR2]; ring
    exact ⟨hR1, hR2, sub_eq_zero.mp hdT⟩

end B55G_1
