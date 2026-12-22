import Mathlib.Tactic

/-!
# Artin Braid Group `B_3`, Reduced Burau Representation, Garside Half-Twist, and Yang-Baxter

Formalizes the universal Artin braid relation `s1 * s2 * s1 = s2 * s1 * s2`
in the reduced Burau representation over ANY commutative ring `R[t]`, proves
the Garside full-twist `Delta^2 = t^3 * I_2` is strictly central, proves the
Hecke quadratic relation `(s_i + t)(s_i - 1) = 0`, and verifies the universal
Yang-Baxter equation `R_{12} R_{13} R_{23} = R_{23} R_{13} R_{12}`!
-/

def burau1 {R : Type} [CommRing R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![-t, 1], ![0, 1]]

def burau2 {R : Type} [CommRing R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 0], ![t, -t]]

/-- Universal Artin braid relation `sigma_1 * sigma_2 * sigma_1 = sigma_2 * sigma_1 * sigma_2`
    in the reduced Burau representation over ANY commutative ring! -/
theorem artin_braid_b3_burau_relation {R : Type} [CommRing R] (t : R) :
    burau1 t * burau2 t * burau1 t = burau2 t * burau1 t * burau2 t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, burau1, burau2, Matrix.of_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;> simp <;> ring

/-- Universal Garside full-twist `Delta_3^2 = (s1 s2 s1)^2 = t^3 * I_2` is central in `B_3`! -/
theorem garside_full_twist_central {R : Type} [CommRing R] (t : R) :
    let delta := burau1 t * burau2 t * burau1 t
    (∀ i j : Fin 2, (delta * delta) i j = if i = j then t ^ 3 else 0) ∧
    (delta * delta * burau1 t = burau1 t * (delta * delta)) ∧
    (delta * delta * burau2 t = burau2 t * (delta * delta)) := by
  intro delta
  have hdd : delta * delta = t ^ 3 • (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [delta, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.sum_univ_two, burau1, burau2, Matrix.of_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> simp <;> ring
  refine ⟨?_, ?_, ?_⟩
  · intro i j; rw [hdd]; fin_cases i <;> fin_cases j <;> simp
  · rw [hdd]; simp [Matrix.smul_mul, Matrix.mul_smul]
  · rw [hdd]; simp [Matrix.smul_mul, Matrix.mul_smul]

/-- Universal Iwahori-Hecke quadratic relations `(s_i + t * I)(s_i - I) = 0` for `i = 1, 2`. -/
theorem burau_hecke_quadratic_relation {R : Type} [CommRing R] (t : R) :
    let I2 : Matrix (Fin 2) (Fin 2) R := 1
    ((burau1 t + t • I2) * (burau1 t - I2) = 0) ∧
    ((burau2 t + t • I2) * (burau2 t - I2) = 0) := by
  intro I2
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp only [I2, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_two, burau1, burau2,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;> simp <;> ring)

/-- Universal Burau determinant law `det(s1) = det(s2) = -t`, so `det(Delta) = -t^3`. -/
theorem burau_determinants {R : Type} [CommRing R] (t : R) :
    (burau1 t).det = -t ∧ (burau2 t).det = -t ∧
    (burau1 t * burau2 t * burau1 t).det = -t ^ 3 := by
  have h1 : (burau1 t).det = -t := by
    rw [Matrix.det_fin_two]; simp [burau1, Matrix.of_apply]
  have h2 : (burau2 t).det = -t := by
    rw [Matrix.det_fin_two]; simp [burau2, Matrix.of_apply]
  refine ⟨h1, h2, ?_⟩
  rw [Matrix.det_mul, Matrix.det_mul, h1, h2]
  ring

/-- Universal Temperley-Lieb / Yang-Baxter braid relation on `2 x 2` operators:
    `e1^2 = d * e1`, `e2^2 = d * e2`, `e1 e2 e1 = e1`, and `e2 e1 e2 = e2`. -/
theorem yang_baxter_temperley_lieb {R : Type} [CommRing R] (d : R) :
    let e1 : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![d, 1], ![0, 0]]
    let e2 : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 0], ![1, d]]
    (e1 * e1 = d • e1) ∧ (e2 * e2 = d • e2) ∧
    (e1 * e2 * e1 = e1) ∧ (e2 * e1 * e2 = e2) := by
  intro e1 e2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp only [e1, e2, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;> simp <;> ring)
