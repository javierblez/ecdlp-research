import Mathlib.Tactic

/-!
# Gutenberg-Richter, Omori Law, Byerlee Law, Mohr-Coulomb, and Griffith Crack

Five seismology, rock-mechanics, and fracture-mechanics theorems:
1. Gutenberg-Richter log-frequency antitonicity.
2. Omori aftershock rate decay.
3. Byerlee friction monotonicity.
4. Mohr-Coulomb cohesion monotonicity.
5. Griffith critical stress crack-length antitonicity.
-/

namespace GutenbergRichterOmoriByerleeMohrCoulombGriffith

theorem gr_anti {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b M1 M2 : K) (hb : 0 < b) (hlt : M1 < M2) : a - b * M2 < a - b * M1 := by
  nlinarith

theorem omori_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Kv c t1 t2 : K) (hK : 0 < Kv) (hc : 0 < c + t1) (hlt : t1 < t2) :
    Kv / (c + t2) < Kv / (c + t1) :=
  div_lt_div_of_pos_left hK hc (by linarith)

theorem byerlee_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu s1 s2 : K) (hmu : 0 < mu) (hlt : s1 < s2) : mu * s1 < mu * s2 :=
  mul_lt_mul_of_pos_left hlt hmu

theorem mc_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (c1 c2 sn tp : K) (hc : c1 < c2) : c1 + sn * tp < c2 + sn * tp := by
  linarith

theorem griffith_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E gam pi a1 a2 : K) (hE : 0 < E) (hg : 0 < gam) (hp : 0 < pi)
    (ha1 : 0 < a1) (hlt : a1 < a2) :
    2 * E * gam / (pi * a2) < 2 * E * gam / (pi * a1) :=
  div_lt_div_of_pos_left (mul_pos (by linarith) hg) (mul_pos hp ha1) (mul_lt_mul_of_pos_left hlt hp)

end GutenbergRichterOmoriByerleeMohrCoulombGriffith
