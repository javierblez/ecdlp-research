import Mathlib

namespace EisensteinAction

variable {G : Type*} [AddCommGroup G]

/-- The Z[omega] action on G induced by an order-3 endomorphism phi:
`a + b*omega` acts as `a • P + b • phi P`. -/
def eisAct (phi : G →+ G) (a b : ℤ) (P : G) : G :=
  a • P + b • phi P

lemma phi_sq_eq_neg (phi : G →+ G)
    (hphi : ∀ P : G, phi (phi P) + phi P + P = 0) (P : G) :
    phi (phi P) = - phi P - P := by
  have h := hphi P
  calc
    phi (phi P) = (phi (phi P) + phi P + P) - phi P - P := by abel
    _ = - phi P - P := by rw [h]; abel

/-- From phi^2 + phi + 1 = 0, the operator phi has order 3. -/
theorem phi_iterate_three (phi : G →+ G)
    (hphi : ∀ P : G, phi (phi P) + phi P + P = 0) (P : G) :
    (phi : G → G)^[3] P = P := by
  change phi (phi (phi P)) = P
  have h1 := phi_sq_eq_neg phi hphi P
  have h2 := hphi (phi P)
  have h2' : phi (phi (phi P)) = - phi (phi P) - phi P := by
    calc
      phi (phi (phi P)) =
          (phi (phi (phi P)) + phi (phi P) + phi P) - phi (phi P) - phi P := by abel
      _ = - phi (phi P) - phi P := by rw [h2]; abel
  rw [h2', h1]
  abel

/-- The Z[omega] -> End(G) action is a ring homomorphism on compositions:
(a + b*omega)(c + d*omega) = (ac - bd) + (ad + bc - bd)*omega. -/
theorem eisAct_mul (phi : G →+ G)
    (hphi : ∀ P : G, phi (phi P) + phi P + P = 0)
    (a b c d : ℤ) (P : G) :
    eisAct phi a b (eisAct phi c d P) =
      eisAct phi (a * c - b * d) (a * d + b * c - b * d) P := by
  unfold eisAct
  have hsq := phi_sq_eq_neg phi hphi P
  rw [map_add, map_zsmul, map_zsmul, hsq]
  simp only [smul_add, smul_sub, smul_smul, smul_neg]
  module

/-- Multiplication by the conjugate (a - b) - b*omega equals the norm
a^2 - ab + b^2 acting on P. -/
theorem eisAct_conj_norm (phi : G →+ G)
    (hphi : ∀ P : G, phi (phi P) + phi P + P = 0)
    (a b : ℤ) (P : G) :
    eisAct phi (a - b) (-b) (eisAct phi a b P) =
      (a^2 - a * b + b^2) • P := by
  have hm := eisAct_mul phi hphi (a - b) (-b) a b P
  have h1 : (a - b) * a - (-b) * b = a^2 - a * b + b^2 := by ring
  have h2 : (a - b) * b + (-b) * a - (-b) * b = 0 := by ring
  rw [h1, h2] at hm
  calc
    eisAct phi (a - b) (-b) (eisAct phi a b P) =
        eisAct phi (a^2 - a * b + b^2) 0 P := hm
    _ = (a^2 - a * b + b^2) • P := by
      unfold eisAct
      simp

end EisensteinAction
