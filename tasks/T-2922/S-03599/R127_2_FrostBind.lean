import Mathlib

namespace T0001_R127_2

/-- FROST binding-factor nonce combination in any `AddCommGroup`:
combining hiding nonce `D = d • P` and binding nonce `E = e_s • P` with session binding
factor `rho` yields effective nonce `(d + rho * e_s) • P = D + rho • E`. -/
theorem frost_binding_nonce_combine {G : Type*} [AddCommGroup G]
    (P D E : G) (d e_s rho : ℤ)
    (hD : D = d • P) (hE : E = e_s • P) :
    (d + rho * e_s) • P = D + rho • E := by
  rw [hD, hE, add_zsmul, mul_zsmul]

end T0001_R127_2
