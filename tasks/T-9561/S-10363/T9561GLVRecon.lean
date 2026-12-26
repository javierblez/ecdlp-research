import Mathlib.Tactic

namespace ECDLP.R977

/--
H1: If $r \mid (v_{11} + \lambda v_{12})$ and $r \mid (v_{21} + \lambda v_{22})$,
then $r \mid ((k - c_1 v_{11} - c_2 v_{21}) + \lambda (-c_1 v_{12} - c_2 v_{22}) - k)$.
More precisely, $k_1 + \lambda k_2 \equiv k \pmod r$ where
$k_1 = k - c_1 v_{11} - c_2 v_{21}$ and $k_2 = -c_1 v_{12} - c_2 v_{22}$.
-/
theorem glv_recon_congruence (r lam v11 v12 v21 v22 k c1 c2 : ℤ)
    (h1 : r ∣ (v11 + lam * v12))
    (h2 : r ∣ (v21 + lam * v22)) :
    r ∣ ((k - c1 * v11 - c2 * v21) + lam * (-c1 * v12 - c2 * v22) - k) := by
  have h3 : (k - c1 * v11 - c2 * v21) + lam * (-c1 * v12 - c2 * v22) - k =
    - c1 * (v11 + lam * v12) - c2 * (v21 + lam * v22) := by ring
  rw [h3]
  exact dvd_sub (dvd_mul_of_dvd_right h1 (-c1)) (dvd_mul_of_dvd_right h2 c2)

end ECDLP.R977
