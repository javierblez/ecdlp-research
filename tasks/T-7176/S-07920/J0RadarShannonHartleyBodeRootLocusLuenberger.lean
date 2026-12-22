import Mathlib.Tactic

/-!
# Radar Range, Shannon-Hartley, Bode Gain, Root Locus, and Luenberger Observer

Five RF-sensing, information-theory, and feedback-control theorems:
1. Radar two-way received power c * sig / R^4 decreases strictly with target range R.
2. Shannon-Hartley capacity scaling B * L grows strictly with bandwidth B for L > 0.
3. Bode dB gain additivity: 20 * (g1 + g2) = 20 * g1 + 20 * g2.
4. Root-locus characteristic equation 1 + k * G = 0 rearranges to k * G = -1.
5. Luenberger observer error dynamics (a - L * c) * e shrinks strictly when |a - L * c| < 1.
-/

namespace J0RadarShannonHartleyBodeRootLocusLuenberger

/-- Radar two-way echo power c * sig / R^4 strictly decreases with target range R. -/
theorem radar_range_fourth_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c sig R1 R2 : K) (hc : 0 < c) (hs : 0 < sig) (hR1 : 0 < R1) (hlt : R1 < R2) :
    c * sig / R2 ^ 4 < c * sig / R1 ^ 4 :=
  div_lt_div_of_pos_left (mul_pos hc hs) (pow_pos hR1 4)
    (pow_lt_pow_left₀ hlt hR1.le (by norm_num))

/-- Shannon-Hartley channel capacity B * L grows strictly with bandwidth B when SNR factor L > 0. -/
theorem shannon_hartley_bw_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (B1 B2 L : K) (hB : B1 < B2) (hL : 0 < L) :
    B1 * L < B2 * L :=
  mul_lt_mul_of_pos_right hB hL

/-- Bode magnitude cascade additivity in decibels. -/
theorem bode_gain_cascade {K : Type*} [CommRing K] (g1 g2 : K) :
    20 * (g1 + g2) = 20 * g1 + 20 * g2 := by
  ring

/-- Root-locus gain condition 1 + k * G = 0 iff k * G = -1. -/
theorem root_locus_iff {K : Type*} [CommRing K] (k G : K) :
    1 + k * G = 0 ↔ k * G = -1 :=
  ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

/-- Luenberger scalar observer error contracts: |(a - L*c) * e| < |e| when |a - L*c| < 1, e != 0. -/
theorem luenberger_contraction {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a L c e : K) (hstab : |a - L * c| < 1) (he : e ≠ 0) :
    |(a - L * c) * e| < |e| := by
  rw [abs_mul]
  nlinarith [abs_pos.mpr he]

end J0RadarShannonHartleyBodeRootLocusLuenberger
