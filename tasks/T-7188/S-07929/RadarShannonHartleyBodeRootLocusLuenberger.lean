import Mathlib.Tactic

/-!
# Radar Range, Shannon-Hartley, Bode Gain, Root Locus, and Luenberger Observer

Five RF-sensing, information-theory, and feedback-control theorems:
1. Radar inverse-fourth-power decay.
2. Shannon-Hartley bandwidth monotonicity.
3. Bode dB gain additivity.
4. Root-locus characteristic condition iff.
5. Luenberger observer scalar error contraction.
-/

namespace RadarShannonHartleyBodeRootLocusLuenberger

theorem radar_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c sig R1 R2 : K) (hc : 0 < c) (hs : 0 < sig) (hR1 : 0 < R1) (hlt : R1 < R2) :
    c * sig / R2 ^ 4 < c * sig / R1 ^ 4 :=
  div_lt_div_of_pos_left (mul_pos hc hs) (pow_pos hR1 4)
    (pow_lt_pow_left₀ hlt hR1.le (by norm_num))

theorem sh_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (B1 B2 L : K) (hB : B1 < B2) (hL : 0 < L) : B1 * L < B2 * L :=
  mul_lt_mul_of_pos_right hB hL

theorem bode_add {K : Type*} [CommRing K] (g1 g2 : K) :
    20 * (g1 + g2) = 20 * g1 + 20 * g2 := by
  ring

theorem rl_iff {K : Type*} [CommRing K] (k G : K) : 1 + k * G = 0 ↔ k * G = -1 :=
  ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

theorem luenberger_contract {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a L c e : K) (hstab : |a - L * c| < 1) (he : e ≠ 0) :
    |(a - L * c) * e| < |e| := by
  rw [abs_mul]
  nlinarith [abs_pos.mpr he]

end RadarShannonHartleyBodeRootLocusLuenberger
