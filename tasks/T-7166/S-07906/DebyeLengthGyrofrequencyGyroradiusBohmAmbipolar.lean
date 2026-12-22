import Mathlib.Tactic

/-!
# Debye Length, Gyrofrequency, Gyroradius, Bohm Diffusion, and Ambipolar Diffusion

Five magnetized-plasma-physics theorems:
1. Debye length squared temperature monotonicity.
2. Cyclotron gyrofrequency field monotonicity.
3. Larmor gyroradius field antitonicity.
4. Bohm diffusion field antitonicity.
5. Ambipolar diffusion convex bounds.
-/

namespace DebyeLengthGyrofrequencyGyroradiusBohmAmbipolar

theorem debye_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (eps0 kB T1 T2 n q : K) (he : 0 < eps0) (hk : 0 < kB) (hT : T1 < T2)
    (hn : 0 < n) (hq : q ≠ 0) :
    eps0 * kB * T1 / (n * q ^ 2) < eps0 * kB * T2 / (n * q ^ 2) :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hT (mul_pos he hk))
    (mul_pos hn (sq_pos_of_ne_zero hq))

theorem gyro_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q B1 B2 m : K) (hq : 0 < q) (hB : B1 < B2) (hm : 0 < m) :
    q * B1 / m < q * B2 / m :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hB hq) hm

theorem gyroradius_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (m v q B1 B2 : K) (hm : 0 < m) (hv : 0 < v) (hq : 0 < q) (hB1 : 0 < B1) (hlt : B1 < B2) :
    m * v / (q * B2) < m * v / (q * B1) :=
  div_lt_div_of_pos_left (mul_pos hm hv) (mul_pos hq hB1) (mul_lt_mul_of_pos_left hlt hq)

theorem bohm_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (kB T e B1 B2 : K) (hk : 0 < kB) (hT : 0 < T) (he : 0 < e) (hB1 : 0 < B1) (hlt : B1 < B2) :
    kB * T / (16 * e * B2) < kB * T / (16 * e * B1) :=
  div_lt_div_of_pos_left (mul_pos hk hT) (mul_pos (by linarith) hB1)
    (mul_lt_mul_of_pos_left hlt (by linarith))

theorem ambipolar_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mui mue Di De : K) (hi : 0 < mui) (he : 0 < mue) (hD : Di ≤ De) :
    Di ≤ (mui * De + mue * Di) / (mui + mue) ∧
      (mui * De + mue * Di) / (mui + mue) ≤ De := by
  have hd : 0 < mui + mue := by linarith
  exact ⟨(le_div_iff₀ hd).mpr (by nlinarith), (div_le_iff₀ hd).mpr (by nlinarith)⟩

end DebyeLengthGyrofrequencyGyroradiusBohmAmbipolar
