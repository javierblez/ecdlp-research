import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# R176.1: Schnorr Forking-Lemma Witness Extraction
In any `AddCommGroup G`, if `s1 • G0 = R + e1 • X` and `s2 • G0 = R + e2 • X`,
then `(s1 - s2) • G0 = (e1 - e2) • X`.
-/

theorem schnorr_forking_extract {G : Type*} [AddCommGroup G] (G0 R X : G) (s1 s2 e1 e2 : ℤ)
    (h1 : s1 • G0 = R + e1 • X) (h2 : s2 • G0 = R + e2 • X) :
    (s1 - s2) • G0 = (e1 - e2) • X := by
  rw [sub_zsmul, sub_zsmul, h1, h2]
  abel
