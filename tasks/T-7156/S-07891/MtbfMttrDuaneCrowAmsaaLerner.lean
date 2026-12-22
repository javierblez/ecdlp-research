import Mathlib.Tactic

/-!
# MTBF, MTTR, Duane Model, Crow-AMSAA, and Lerner Index

Five reliability-engineering and industrial-organization theorems:
1. MTBF availability bounds.
2. MTTR unavailability complement identity.
3. Duane reliability growth monotonicity.
4. Crow-AMSAA intensity positivity.
5. Lerner monopoly power bounds.
-/

namespace MtbfMttrDuaneCrowAmsaaLerner

theorem mtbf_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mtbf mttr : K) (hf : 0 < mtbf) (hr : 0 < mttr) :
    0 < mtbf / (mtbf + mttr) ∧ mtbf / (mtbf + mttr) < 1 :=
  ⟨div_pos hf (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem mttr_id {K : Type*} [Field K] (mtbf mttr : K) (hsum : mtbf + mttr ≠ 0) :
    1 - mtbf / (mtbf + mttr) = mttr / (mtbf + mttr) := by
  field_simp [hsum]
  ring

theorem duane_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b t1 t2 : K) (hb : 0 < b) (hlt : t1 < t2) : a + b * t1 < a + b * t2 := by
  nlinarith

theorem ca_pos {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam b t : K) (k : ℕ) (hl : 0 < lam) (hb : 0 < b) (ht : 0 < t) :
    0 < lam * b * t ^ k :=
  mul_pos (mul_pos hl hb) (pow_pos ht k)

theorem lerner_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P MC : K) (hMC : 0 < MC) (hle : MC ≤ P) :
    0 ≤ (P - MC) / P ∧ (P - MC) / P < 1 :=
  ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

end MtbfMttrDuaneCrowAmsaaLerner
