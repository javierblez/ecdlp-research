import Mathlib.Tactic

/-!
# Debye Length, Gyrofrequency, Gyroradius, Bohm Diffusion, and Ambipolar Diffusion

Five magnetized-plasma-physics theorems:
1. Debye length squared eps0 * kB * T / (n * q^2) increases strictly with temperature T.
2. Cyclotron gyrofrequency |q| * B / m grows strictly with magnetic field B.
3. Larmor gyroradius m * v / (|q| * B) decreases strictly as magnetic field B increases.
4. Bohm diffusion coefficient kB * T / (16 * e * B) decreases strictly with field B.
5. Ambipolar diffusion D_a = (mu_i * D_e + mu_e * D_i) / (mu_i + mu_e) lies between D_i and D_e.
-/

namespace J0DebyeLengthGyrofrequencyGyroradiusBohmAmbipolar

/-- Debye squared length eps0 * kB * T / (n * q^2) grows strictly with temperature T. -/
theorem debye_length_temp_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (eps0 kB T1 T2 n q : K) (he : 0 < eps0) (hk : 0 < kB) (hT : T1 < T2)
    (hn : 0 < n) (hq : q ≠ 0) :
    eps0 * kB * T1 / (n * q ^ 2) < eps0 * kB * T2 / (n * q ^ 2) :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hT (mul_pos he hk))
    (mul_pos hn (sq_pos_of_ne_zero hq))

/-- Cyclotron gyrofrequency q * B / m grows strictly with magnetic field B. -/
theorem gyrofrequency_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q B1 B2 m : K) (hq : 0 < q) (hB : B1 < B2) (hm : 0 < m) :
    q * B1 / m < q * B2 / m :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hB hq) hm

/-- Gyroradius m * v / (q * B) decreases strictly as magnetic field B grows. -/
theorem gyroradius_field_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (m v q B1 B2 : K) (hm : 0 < m) (hv : 0 < v) (hq : 0 < q) (hB1 : 0 < B1) (hlt : B1 < B2) :
    m * v / (q * B2) < m * v / (q * B1) :=
  div_lt_div_of_pos_left (mul_pos hm hv) (mul_pos hq hB1) (mul_lt_mul_of_pos_left hlt hq)

/-- Bohm diffusion kB * T / (16 * e * B) decreases strictly with field strength B. -/
theorem bohm_diff_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (kB T e B1 B2 : K) (hk : 0 < kB) (hT : 0 < T) (he : 0 < e) (hB1 : 0 < B1) (hlt : B1 < B2) :
    kB * T / (16 * e * B2) < kB * T / (16 * e * B1) :=
  div_lt_div_of_pos_left (mul_pos hk hT) (mul_pos (by linarith) hB1)
    (mul_lt_mul_of_pos_left hlt (by linarith))

/-- Ambipolar diffusion coefficient lies in [Di, De] when Di <= De and mobilities are positive. -/
theorem ambipolar_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mui mue Di De : K) (hi : 0 < mui) (he : 0 < mue) (hD : Di ≤ De) :
    Di ≤ (mui * De + mue * Di) / (mui + mue) ∧
      (mui * De + mue * Di) / (mui + mue) ≤ De := by
  have hd : 0 < mui + mue := by linarith
  exact ⟨(le_div_iff₀ hd).mpr (by nlinarith), (div_le_iff₀ hd).mpr (by nlinarith)⟩

end J0DebyeLengthGyrofrequencyGyroradiusBohmAmbipolar
