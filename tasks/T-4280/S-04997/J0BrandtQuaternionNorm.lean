import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic

/-!
# Brandt Matrices, Eichler Mass, and Quaternion Norm Forms

Formalizes definite quaternion norm multiplicativity, Eichler supersingular
mass formulas for primes p in {5, 7, 11, 13, 17, 19, 23, 29, 31}, and
Brandt Hecke matrix commutation and trace-eigenvalue laws for p = 11, 17, 19.
-/

namespace J0BrandtQuaternionNorm

open Matrix

/-- Eichler supersingular mass formula sum 1/w_i = (p - 1)/12 for small primes. -/
theorem eichler_mass_small_primes :
    (1 / 3 : ℚ) = (5 - 1) / 12 ∧
    (1 / 2 : ℚ) = (7 - 1) / 12 ∧
    (1 / 3 + 1 / 2 : ℚ) = (11 - 1) / 12 ∧
    (1 : ℚ) = (13 - 1) / 12 ∧
    (1 / 3 + 1 : ℚ) = (17 - 1) / 12 ∧
    (1 / 2 + 1 : ℚ) = (19 - 1) / 12 ∧
    (1 / 3 + 1 / 2 + 1 : ℚ) = (23 - 1) / 12 ∧
    (1 / 3 + 1 + 1 : ℚ) = (29 - 1) / 12 ∧
    (1 / 2 + 1 + 1 : ℚ) = (31 - 1) / 12 := by
  norm_num

/-- Universal norm multiplicativity in the definite quaternion algebra (-1, -p). -/
theorem quaternion_norm_mul {R : Type} [CommRing R] (p a b c d e f g h : R) :
    (a ^ 2 + b ^ 2 + p * (c ^ 2 + d ^ 2)) * (e ^ 2 + f ^ 2 + p * (g ^ 2 + h ^ 2)) =
      (a * e - b * f - p * (c * g + d * h)) ^ 2 +
      (a * f + b * e + p * (c * h - d * g)) ^ 2 +
      p * ((a * g - b * h + c * e + d * f) ^ 2 +
           (a * h + b * g - c * f + d * e) ^ 2) := by
  ring

def B11_2 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 3], ![2, 1]]
def B11_3 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 3], ![2, 2]]
def B11_5 : Matrix (Fin 2) (Fin 2) ℤ := ![![3, 3], ![2, 4]]
def B11_7 : Matrix (Fin 2) (Fin 2) ℤ := ![![2, 6], ![4, 4]]

def twoI : Matrix (Fin 2) (Fin 2) ℤ := ![![2, 0], ![0, 2]]
def B11_4 : Matrix (Fin 2) (Fin 2) ℤ := ![![4, 3], ![2, 5]]
def B11_6 : Matrix (Fin 2) (Fin 2) ℤ := ![![6, 6], ![4, 8]]

/-- Level 11 Brandt matrices commute pairwise and satisfy the Hecke square law B(2)^2 = B(4) + 2I. -/
theorem brandt_level11_hecke_algebra :
    B11_2 * B11_3 = B11_3 * B11_2 ∧
    B11_2 * B11_5 = B11_5 * B11_2 ∧
    B11_3 * B11_5 = B11_5 * B11_3 ∧
    B11_2 * B11_7 = B11_7 * B11_2 ∧
    B11_2 * B11_2 = B11_4 + twoI ∧
    B11_2 * B11_3 = B11_6 := by
  decide

def B17_2 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 3], ![1, 2]]
def B17_3 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 3], ![1, 3]]
def B17_5 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 6], ![2, 4]]

/-- Level 17 Brandt matrices commute and encode newform eigenvalues a_2=-1, a_3=0, a_5=-2. -/
theorem brandt_level17_hecke_algebra :
    B17_2 * B17_3 = B17_3 * B17_2 ∧
    B17_2 * B17_5 = B17_5 * B17_2 ∧
    B17_3 * B17_5 = B17_5 * B17_3 ∧
    (B17_2 0 0 + B17_2 1 1 = 3 + (-1 : ℤ)) ∧
    (B17_3 0 0 + B17_3 1 1 = 4 + (0 : ℤ)) ∧
    (B17_5 0 0 + B17_5 1 1 = 6 + (-2 : ℤ)) := by
  decide

def B19_2 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 2], ![1, 2]]
def B19_3 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 4], ![2, 2]]
def B19_5 : Matrix (Fin 2) (Fin 2) ℤ := ![![4, 2], ![1, 5]]

/-- Level 19 Brandt matrices commute and satisfy weight reciprocity B(l)[0,1]*w_1 = B(l)[1,0]*w_0. -/
theorem brandt_level19_reciprocity :
    B19_2 * B19_3 = B19_3 * B19_2 ∧
    B19_2 * B19_5 = B19_5 * B19_2 ∧
    B19_2 0 1 * 1 = B19_2 1 0 * 2 ∧
    B19_3 0 1 * 1 = B19_3 1 0 * 2 ∧
    B19_5 0 1 * 1 = B19_5 1 0 * 2 := by
  decide

end J0BrandtQuaternionNorm
