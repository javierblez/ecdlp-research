import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R184.1: Schnorr Two-Transcript Forking Lemma Key Extraction
Proves over any `CommRing R` that if `s1 = k + c1 * d` and `s2 = k + c2 * d`,
then `s1 - s2 = (c1 - c2) * d`.
-/

theorem schnorr_forking_extract {R : Type*} [CommRing R] (s1 s2 k c1 c2 d : R)
    (h1 : s1 = k + c1 * d) (h2 : s2 = k + c2 * d) :
    s1 - s2 = (c1 - c2) * d := by
  rw [h1, h2]; ring
