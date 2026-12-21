import Mathlib.Tactic

/-!
# Eichler-Zagier Weak and Eisenstein Jacobi Forms

Formalizes the Fourier-Jacobi expansions of the weak Jacobi generators phi_{-2,1}
and phi_{0,1}, the Eichler-Zagier discriminant invariance c(n, r) = C(4n - r^2),
and the Eisenstein-Jacobi identities E_{4,1} = (E_4 phi_{0,1} - E_6 phi_{-2,1})/12
and E_{6,1} = (E_6 phi_{0,1} - E_4^2 phi_{-2,1})/12.
-/

namespace J0EichlerZagierJacobi

def phiM2_q0 (r : ℤ) : ℤ := match r with
  | -1 => 1 | 0 => -2 | 1 => 1 | _ => 0

def phiM2_q1 (r : ℤ) : ℤ := match r with
  | -2 => -2 | -1 => 8 | 0 => -12 | 1 => 8 | 2 => -2 | _ => 0

def phiM2_q2 (r : ℤ) : ℤ := match r with
  | -3 => 1 | -2 => -12 | -1 => 39 | 0 => -56 | 1 => 39 | 2 => -12 | 3 => 1 | _ => 0

def phi01_q0 (r : ℤ) : ℤ := match r with
  | -1 => 1 | 0 => 10 | 1 => 1 | _ => 0

def phi01_q1 (r : ℤ) : ℤ := match r with
  | -2 => 10 | -1 => -64 | 0 => 108 | 1 => -64 | 2 => 10 | _ => 0

def phi01_q2 (r : ℤ) : ℤ := match r with
  | -3 => 1 | -2 => 108 | -1 => -513 | 0 => 808 | 1 => -513 | 2 => 108 | 3 => 1 | _ => 0

/-- At z = 0 (y = 1), phi_{-2,1}(tau, 0) = 0 while phi_{0,1}(tau, 0) = 12 through q^2. -/
theorem jacobi_generators_z0_eval :
    let rs : List ℤ := [-3, -2, -1, 0, 1, 2, 3]
    (rs.foldl (fun (acc : ℤ) r => acc + phiM2_q0 r) 0 = 0) ∧
    (rs.foldl (fun (acc : ℤ) r => acc + phiM2_q1 r) 0 = 0) ∧
    (rs.foldl (fun (acc : ℤ) r => acc + phiM2_q2 r) 0 = 0) ∧
    (rs.foldl (fun (acc : ℤ) r => acc + phi01_q0 r) 0 = 12) ∧
    (rs.foldl (fun (acc : ℤ) r => acc + phi01_q1 r) 0 = 0) ∧
    (rs.foldl (fun (acc : ℤ) r => acc + phi01_q2 r) 0 = 0) := by
  decide

/-- Eichler-Zagier discriminant invariance c(n, r) = C(4n - r^2) across q^0, q^1, q^2. -/
theorem phi01_discriminant_invariance :
    (phi01_q0 1 = phi01_q2 3 ∧ phi01_q0 (-1) = phi01_q2 (-3)) ∧
    (phi01_q0 0 = phi01_q1 2 ∧ phi01_q0 0 = phi01_q1 (-2)) ∧
    (phi01_q1 0 = phi01_q2 2 ∧ phi01_q1 0 = phi01_q2 (-2)) ∧
    (phi01_q1 1 = phi01_q1 (-1) ∧ phi01_q2 1 = phi01_q2 (-1)) := by
  decide

/-- Eisenstein-Jacobi relation E_{4,1} = (E_4 phi_{0,1} - E_6 phi_{-2,1}) / 12 at q^1. -/
theorem eisenstein_jacobi_e41_q1 :
    let rs : List ℤ := [-2, -1, 0, 1, 2]
    let e41 (r : ℤ) : ℤ := match r with
      | -2 => 1 | -1 => 56 | 0 => 126 | 1 => 56 | 2 => 1 | _ => 0
    rs.all (fun r =>
      (phi01_q1 r + 240 * phi01_q0 r) - (phiM2_q1 r - 504 * phiM2_q0 r) == 12 * e41 r) = true := by
  decide

/-- Eisenstein-Jacobi relation E_{4,1} = (E_4 phi_{0,1} - E_6 phi_{-2,1}) / 12 at q^2. -/
theorem eisenstein_jacobi_e41_q2 :
    let rs : List ℤ := [-3, -2, -1, 0, 1, 2, 3]
    let e41_2 (r : ℤ) : ℤ := match r with
      | -2 => 126 | -1 => 576 | 0 => 756 | 1 => 576 | 2 => 126 | _ => 0
    rs.all (fun r =>
      (phi01_q2 r + 240 * phi01_q1 r + 2160 * phi01_q0 r) -
      (phiM2_q2 r - 504 * phiM2_q1 r - 16632 * phiM2_q0 r) == 12 * e41_2 r) = true := by
  decide

/-- Eisenstein-Jacobi relation E_{6,1} = (E_6 phi_{0,1} - E_4^2 phi_{-2,1}) / 12 at q^1. -/
theorem eisenstein_jacobi_e61_q1 :
    let rs : List ℤ := [-2, -1, 0, 1, 2]
    let e61 (r : ℤ) : ℤ := match r with
      | -2 => 1 | -1 => -88 | 0 => -330 | 1 => -88 | 2 => 1 | _ => 0
    rs.all (fun r =>
      (phi01_q1 r - 504 * phi01_q0 r) - (phiM2_q1 r + 480 * phiM2_q0 r) == 12 * e61 r) = true := by
  decide

end J0EichlerZagierJacobi
