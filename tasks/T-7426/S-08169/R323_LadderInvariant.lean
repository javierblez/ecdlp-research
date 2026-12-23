import Mathlib.Tactic

namespace ECDLP.R323

section Ladder

variable {G : Type*} [AddCommGroup G]

/-- Montgomery ladder bit-0 step: replace `(R0, R1)` by
`(2 R0, R0 + R1)`. -/
def ladderStep0 (R0 R1 : G) : G × G :=
  (R0 + R0, R0 + R1)

/-- Montgomery ladder bit-1 step: replace `(R0, R1)` by
`(R0 + R1, 2 R1)`. -/
def ladderStep1 (R0 R1 : G) : G × G :=
  (R0 + R1, R1 + R1)

/-- The Montgomery ladder bit step selected by `bit`. -/
def ladderStep (bit : Bool) (s : G × G) : G × G :=
  match bit with
  | false => ladderStep0 s.1 s.2
  | true => ladderStep1 s.1 s.2

/-- Bit-0 preserves the exact difference invariant `R1 - R0 = P`. -/
lemma ladderStep0_diff (R0 R1 P : G) (h : R1 - R0 = P) :
    (ladderStep0 R0 R1).2 - (ladderStep0 R0 R1).1 = P := by
  have h' : R1 = P + R0 := sub_eq_iff_eq_add.mp h
  unfold ladderStep0
  change (R0 + R1) - (R0 + R0) = P
  rw [sub_eq_iff_eq_add]
  rw [h']
  ac_rfl

/-- Bit-1 preserves the exact difference invariant `R1 - R0 = P`. -/
lemma ladderStep1_diff (R0 R1 P : G) (h : R1 - R0 = P) :
    (ladderStep1 R0 R1).2 - (ladderStep1 R0 R1).1 = P := by
  have h' : R1 = P + R0 := sub_eq_iff_eq_add.mp h
  unfold ladderStep1
  change (R1 + R1) - (R0 + R1) = P
  rw [sub_eq_iff_eq_add]
  rw [h']
  ac_rfl

/-- One arbitrary ladder bit preserves the exact difference invariant. -/
lemma ladderStep_diff (bit : Bool) (R0 R1 P : G) (h : R1 - R0 = P) :
    (ladderStep bit (R0, R1)).2 - (ladderStep bit (R0, R1)).1 = P := by
  cases bit
  · simpa [ladderStep] using ladderStep0_diff R0 R1 P h
  · simpa [ladderStep] using ladderStep1_diff R0 R1 P h

/-- `ECDLP.R323.H3`: both Montgomery ladder bit steps preserve the exact
difference invariant `R1 - R0 = P` in any additive commutative group. -/
theorem H3 (R0 R1 P : G) (h : R1 - R0 = P) :
    (ladderStep false (R0, R1)).2 - (ladderStep false (R0, R1)).1 = P ∧
    (ladderStep true (R0, R1)).2 - (ladderStep true (R0, R1)).1 = P := by
  constructor
  · simpa [ladderStep] using ladderStep0_diff R0 R1 P h
  · simpa [ladderStep] using ladderStep1_diff R0 R1 P h

/-- Execute a list of Montgomery ladder bits starting from `(R0, R1)`. -/
def ladder : List Bool → G × G → G × G
  | [], s => s
  | bit :: bits, s => ladder bits (ladderStep bit s)

/-- The exact difference invariant is preserved by every finite ladder bit
sequence. -/
theorem ladder_diff_invariant (bits : List Bool) (R0 R1 P : G)
    (h : R1 - R0 = P) :
    (ladder bits (R0, R1)).2 - (ladder bits (R0, R1)).1 = P := by
  induction bits generalizing R0 R1 with
  | nil => simpa [ladder] using h
  | cons bit bits ih =>
      have hs := ladderStep_diff bit R0 R1 P h
      have hrec := ih (ladderStep bit (R0, R1)).1
        (ladderStep bit (R0, R1)).2 hs
      simpa [ladder] using hrec

/-- Packaged ladder synthesis theorem: both bit steps preserve the invariant
and every finite ladder execution preserves the exact difference. -/
theorem main (bits : List Bool) (R0 R1 P : G) (h : R1 - R0 = P) :
    ((ladderStep false (R0, R1)).2 - (ladderStep false (R0, R1)).1 = P ∧
      (ladderStep true (R0, R1)).2 - (ladderStep true (R0, R1)).1 = P) ∧
    (ladder bits (R0, R1)).2 - (ladder bits (R0, R1)).1 = P := by
  exact ⟨H3 R0 R1 P h, ladder_diff_invariant bits R0 R1 P h⟩

end Ladder

end ECDLP.R323
