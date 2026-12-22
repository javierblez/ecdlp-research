import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring

namespace B62G_2

structure RelSlot (F G : Type*) where
  A : F
  B : F
  C : F
  u : F
  E : F
  CommW : G
  CommE : G

def slotSat {F G : Type*} [Field F] (s : RelSlot F G) : Prop :=
  s.A * s.B = s.u * s.C + s.E

def foldSlot {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (s1 s2 : RelSlot F G) (T : F) (CommT : G) (r : F) : RelSlot F G :=
  { A := s1.A + r * s2.A
    B := s1.B + r * s2.B
    C := s1.C + r * s2.C
    u := s1.u + r * s2.u
    E := s1.E + r * T + r ^ 2 * s2.E
    CommW := s1.CommW + r • s2.CommW
    CommE := s1.CommE + r • CommT + (r ^ 2) • s2.CommE }

/-- `SuperNova` (Kothapalli-Setty, CRYPTO 2023) Non-Uniform IVC Multi-Circuit Selector Folding:
    Selective `Function.update` Multi-Slot Preservation, Commitment Folding & 2-Challenge Active-Slot Extraction. -/
theorem supernova_nonuniform_ivc_folding
    {ιC F G : Type*} [DecidableEq ιC] [Field F] [AddCommGroup G] [Module F G]
    (slots : ιC → RelSlot F G) (pc : ιC) (inc : RelSlot F G) (CommT : G) :
    let T : F := (slots pc).A * inc.B + inc.A * (slots pc).B - (slots pc).u * inc.C - inc.u * (slots pc).C
    (∀ r : F, (∀ j : ιC, slotSat (slots j)) → slotSat inc →
      let slots' := Function.update slots pc (foldSlot (slots pc) inc T CommT r)
      (∀ j : ιC, slotSat (slots' j)) ∧
      (∀ j : ιC, j ≠ pc → slots' j = slots j) ∧
      (slots' pc).CommW = (slots pc).CommW + r • inc.CommW) ∧
    (∀ (r1 r2 : F) (T_p : F), r1 ≠ r2 → r1 ≠ 0 → r2 ≠ 0 →
      inc.u = 1 → inc.E = 0 →
      slotSat (foldSlot (slots pc) inc T_p CommT r1) →
      slotSat (foldSlot (slots pc) inc T_p CommT r2) →
      slotSat (slots pc) →
      inc.A * inc.B = inc.C ∧ T_p = T) := by
  dsimp only
  set s1 := slots pc
  set T : F := s1.A * inc.B + inc.A * s1.B - s1.u * inc.C - inc.u * s1.C
  refine ⟨?_, ?_⟩
  · intro r hall hinc
    refine ⟨?_, fun j hne => Function.update_of_ne hne _ _, by simp [foldSlot]⟩
    intro j
    by_cases hjp : j = pc
    · subst hjp
      rw [Function.update_self]
      have hs1 : s1.A * s1.B = s1.u * s1.C + s1.E := hall j
      have hs2 : inc.A * inc.B = inc.u * inc.C + inc.E := hinc
      unfold slotSat foldSlot; dsimp only
      calc (s1.A + r * inc.A) * (s1.B + r * inc.B)
          = s1.A * s1.B + r * (s1.A * inc.B + inc.A * s1.B) + r ^ 2 * (inc.A * inc.B) := by ring
        _ = (s1.u * s1.C + s1.E) + r * (s1.A * inc.B + inc.A * s1.B) + r ^ 2 * (inc.u * inc.C + inc.E) := by
              rw [hs1, hs2]
        _ = (s1.u + r * inc.u) * (s1.C + r * inc.C) + (s1.E + r * T + r ^ 2 * inc.E) := by
              dsimp only [T]; ring
    · rw [Function.update_of_ne hjp]; exact hall j
  · intro r1 r2 T_p hne hr1 hr2 hu1 he0 hf1 hf2 hs1
    unfold slotSat foldSlot at hf1 hf2; unfold slotSat at hs1; dsimp only at hf1 hf2
    set D2 := inc.A * inc.B - inc.C
    set D1 := T - T_p
    have hpoly : ∀ r : F, slotSat (foldSlot s1 inc T_p CommT r) → r * (D1 + r * D2) = 0 := by
      intro r hfr
      unfold slotSat foldSlot at hfr; dsimp only at hfr
      calc r * (D1 + r * D2)
          = ((s1.A + r * inc.A) * (s1.B + r * inc.B) -
             ((s1.u + r * inc.u) * (s1.C + r * inc.C) + (s1.E + r * T_p + r ^ 2 * inc.E))) -
            (s1.A * s1.B - (s1.u * s1.C + s1.E)) := by dsimp only [D1, D2, T]; rw [hu1, he0]; ring
        _ = 0 := by rw [hfr, hs1, sub_self, sub_self, sub_self]
    have hl1 : D1 + r1 * D2 = 0 := (mul_eq_zero.mp (hpoly r1 hf1)).resolve_left hr1
    have hl2 : D1 + r2 * D2 = 0 := (mul_eq_zero.mp (hpoly r2 hf2)).resolve_left hr2
    have hD2_0 : (r1 - r2) * D2 = 0 := by
      calc (r1 - r2) * D2 = (D1 + r1 * D2) - (D1 + r2 * D2) := by ring
        _ = 0 := by rw [hl1, hl2, sub_self]
    have hD2 : D2 = 0 := (mul_eq_zero.mp hD2_0).resolve_left (sub_ne_zero.mpr hne)
    have hD1 : D1 = 0 := by
      calc D1 = (D1 + r1 * D2) - r1 * D2 := by ring
        _ = 0 := by rw [hl1, hD2, mul_zero, sub_self]
    exact ⟨sub_eq_zero.mp hD2, (sub_eq_zero.mp hD1).symm⟩

end B62G_2
