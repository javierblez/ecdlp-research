import Mathlib.Tactic

/-!
# Gutenberg-Richter, Omori Law, Byerlee Law, Mohr-Coulomb, and Griffith Crack

Five seismology, rock-mechanics, and fracture-mechanics theorems:
1. Gutenberg-Richter linear log-count a - b * M strictly decreases with magnitude M.
2. Omori aftershock decay K / (c + t) strictly decreases with elapsed time t.
3. Byerlee rock friction mu * sn grows strictly with normal stress sn.
4. Mohr-Coulomb shear strength c + sn * mu increases strictly with cohesion c.
5. Griffith critical squared stress 2 * E * gamma / (pi * a) decreases strictly with crack size a.
-/

namespace J0GutenbergRichterOmoriByerleeMohrCoulombGriffith

/-- Gutenberg-Richter log-frequency a - b * M strictly decreases with magnitude M for b > 0. -/
theorem gutenberg_richter_anti {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b M1 M2 : K) (hb : 0 < b) (hlt : M1 < M2) :
    a - b * M2 < a - b * M1 := by
  nlinarith

/-- Omori aftershock rate K / (c + t) strictly decreases with time t after mainshock. -/
theorem omori_decay_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Kv c t1 t2 : K) (hK : 0 < Kv) (hc : 0 < c + t1) (hlt : t1 < t2) :
    Kv / (c + t2) < Kv / (c + t1) :=
  div_lt_div_of_pos_left hK hc (by linarith)

/-- Byerlee friction law mu * sn is strictly increasing in effective normal stress sn. -/
theorem byerlee_friction_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu s1 s2 : K) (hmu : 0 < mu) (hlt : s1 < s2) :
    mu * s1 < mu * s2 :=
  mul_lt_mul_of_pos_left hlt hmu

/-- Mohr-Coulomb failure envelope c + sn * tanphi increases strictly with cohesion c. -/
theorem mohr_coulomb_cohesion_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (c1 c2 sn tp : K) (hc : c1 < c2) :
    c1 + sn * tp < c2 + sn * tp := by
  linarith

/-- Griffith fracture squared stress 2 * E * gam / (pi * a) decreases with half-crack length a. -/
theorem griffith_crack_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E gam pi a1 a2 : K) (hE : 0 < E) (hg : 0 < gam) (hp : 0 < pi)
    (ha1 : 0 < a1) (hlt : a1 < a2) :
    2 * E * gam / (pi * a2) < 2 * E * gam / (pi * a1) :=
  div_lt_div_of_pos_left (mul_pos (by linarith) hg) (mul_pos hp ha1) (mul_lt_mul_of_pos_left hlt hp)

end J0GutenbergRichterOmoriByerleeMohrCoulombGriffith
