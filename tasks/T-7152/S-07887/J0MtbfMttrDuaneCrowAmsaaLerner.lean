import Mathlib.Tactic

/-!
# MTBF, MTTR, Duane Model, Crow-AMSAA, and Lerner Index

Five reliability-engineering and industrial-organization theorems:
1. Steady-state availability MTBF / (MTBF + MTTR) lies strictly in (0, 1) for positive inputs.
2. Repair-time availability complement 1 - MTBF / (MTBF + MTTR) = MTTR / (MTBF + MTTR).
3. Duane reliability growth linear log-MTBF a + b * t grows strictly with time t.
4. Crow-AMSAA intensity lam * b * t^(b - 1) is strictly positive for positive parameters.
5. Lerner monopoly power index (P - MC) / P lies in [0, 1) when 0 < MC <= P.
-/

namespace J0MtbfMttrDuaneCrowAmsaaLerner

/-- Steady-state availability MTBF / (MTBF + MTTR) lies in (0, 1) for positive MTBF, MTTR. -/
theorem mtbf_availability_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mtbf mttr : K) (hf : 0 < mtbf) (hr : 0 < mttr) :
    0 < mtbf / (mtbf + mttr) ∧ mtbf / (mtbf + mttr) < 1 :=
  ⟨div_pos hf (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Unavailability complement satisfies 1 - MTBF / (MTBF + MTTR) = MTTR / (MTBF + MTTR). -/
theorem mttr_unavailability_id {K : Type*} [Field K] (mtbf mttr : K)
    (hsum : mtbf + mttr ≠ 0) :
    1 - mtbf / (mtbf + mttr) = mttr / (mtbf + mttr) := by
  field_simp [hsum]
  ring

/-- Duane cumulative reliability growth curve a + b * t grows strictly with log-time t. -/
theorem duane_growth_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b t1 t2 : K) (hb : 0 < b) (hlt : t1 < t2) :
    a + b * t1 < a + b * t2 := by
  nlinarith

/-- Crow-AMSAA failure intensity lam * b * t^k is strictly positive for positive inputs. -/
theorem crow_amsaa_pos {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam b t : K) (k : ℕ) (hl : 0 < lam) (hb : 0 < b) (ht : 0 < t) :
    0 < lam * b * t ^ k :=
  mul_pos (mul_pos hl hb) (pow_pos ht k)

/-- Lerner index (P - MC) / P lies in [0, 1) when 0 < MC <= P. -/
theorem lerner_index_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P MC : K) (hMC : 0 < MC) (hle : MC ≤ P) :
    0 ≤ (P - MC) / P ∧ (P - MC) / P < 1 :=
  ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

end J0MtbfMttrDuaneCrowAmsaaLerner
