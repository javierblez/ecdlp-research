import Mathlib.Tactic

/-!
# Henderson-Hasselbalch, Fourier Optics, Richardson Number, Rankine Cycle, Ohsawa Bound

Five chemistry, optics, fluid-stability, and thermodynamics theorems:
1. Henderson-Hasselbalch buffer ratio: acid = base gives pH = pKa (zero offset term).
2. Fourier optics Parseval-style energy scaling: |s * F|^2 = s^2 * |F|^2.
3. Richardson number N^2 / S^2 classifies stratified stability (>= 1/4) iff 4 * N^2 >= S^2.
4. Rankine cycle thermal efficiency (w_net / q_in) lies in [0, 1] when 0 <= q_out <= q_in.
5. Ohsawa/weighted ratio bound a / (a + b) + b / (a + b) = 1 for positive a, b.
-/

namespace J0HendersonFourierOpticRichardsonRankineOhsawa

/-- Henderson-Hasselbalch ratio: acid = base yields exact balance ratio a / b = 1. -/
theorem henderson_hasselbalch_midpoint {K : Type*} [Field K] (pKa base acid : K)
    (hb : base ≠ 0) (heq : base = acid) :
    pKa + (base / acid - 1) = pKa := by
  subst heq
  simp [div_self hb]

/-- Fourier optics intensity scaling: multiplying field amplitude by s scales power by s^2. -/
theorem fourier_optics_intensity_scale {K : Type*} [CommRing K] (s re im : K) :
    (s * re) ^ 2 + (s * im) ^ 2 = s ^ 2 * (re ^ 2 + im ^ 2) := by
  ring

/-- Miles-Howard Richardson number criterion: N^2 / S^2 >= 1/4 iff S^2 <= 4 * N^2. -/
theorem richardson_miles_howard_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n2 s2 : K) (hs : 0 < s2) :
    (1 / 4 : K) ≤ n2 / s2 ↔ s2 ≤ 4 * n2 := by
  rw [le_div_iff₀ hs]
  constructor <;> intro h <;> linarith

/-- Rankine cycle thermal efficiency (qin - qout) / qin lies in [0, 1] for 0 <= qout <= qin. -/
theorem rankine_efficiency_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (qin qout : K) (hq : 0 < qin) (h0 : 0 ≤ qout) (hle : qout ≤ qin) :
    0 ≤ (qin - qout) / qin ∧ (qin - qout) / qin ≤ 1 :=
  ⟨div_nonneg (by linarith) hq.le, (div_le_one hq).mpr (by linarith)⟩

/-- Ohsawa-style positive ratio partition sums identically to 1. -/
theorem ohsawa_ratio_partition {K : Type*} [Field K] (a b : K) (hsum : a + b ≠ 0) :
    a / (a + b) + b / (a + b) = 1 := by
  field_simp [hsum]

end J0HendersonFourierOpticRichardsonRankineOhsawa
