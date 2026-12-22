import Mathlib.Tactic

/-!
# Henderson-Hasselbalch, Fourier Optics, Richardson Number, Rankine Cycle, Ohsawa Bound

Five chemistry, optics, fluid-stability, and thermodynamics theorems:
1. Henderson-Hasselbalch balance midpoint.
2. Fourier optics intensity quadratic scaling.
3. Richardson Miles-Howard stability equivalence.
4. Rankine cycle thermal efficiency bounds.
5. Ohsawa positive ratio partition = 1.
-/

namespace HendersonFourierOpticRichardsonRankineOhsawa

theorem henderson_mid {K : Type*} [Field K] (pKa base acid : K)
    (hb : base ≠ 0) (heq : base = acid) : pKa + (base / acid - 1) = pKa := by
  subst heq; simp [div_self hb]

theorem fourier_intensity_scale {K : Type*} [CommRing K] (s re im : K) :
    (s * re) ^ 2 + (s * im) ^ 2 = s ^ 2 * (re ^ 2 + im ^ 2) := by
  ring

theorem richardson_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n2 s2 : K) (hs : 0 < s2) :
    (1 / 4 : K) ≤ n2 / s2 ↔ s2 ≤ 4 * n2 := by
  rw [le_div_iff₀ hs]; exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem rankine_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (qin qout : K) (hq : 0 < qin) (h0 : 0 ≤ qout) (hle : qout ≤ qin) :
    0 ≤ (qin - qout) / qin ∧ (qin - qout) / qin ≤ 1 :=
  ⟨div_nonneg (by linarith) hq.le, (div_le_one hq).mpr (by linarith)⟩

theorem ohsawa_partition {K : Type*} [Field K] (a b : K) (hsum : a + b ≠ 0) :
    a / (a + b) + b / (a + b) = 1 := by
  field_simp [hsum]

end HendersonFourierOpticRichardsonRankineOhsawa
