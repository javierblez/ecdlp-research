import Mathlib.Tactic

namespace ECDLP.R255J0

/-- Montgomery REDC exact divisibility and congruence identity:
    given `R_base * R_inv - n * n_prime = 1` and `m = T * n_prime - q * R_base`,
    we have `T + m * n = R_base * (T * R_inv - q * n)`, proving `R_base | (T + m * n)`
    and `(T + m * n) / R_base == T * R_inv (mod n)`. -/
theorem montgomery_redc_div_cong {R : Type*} [CommRing R]
    (T m q n n_prime R_base R_inv : R)
    (hbez : R_base * R_inv - n * n_prime = 1)
    (hm : m = T * n_prime - q * R_base) :
    T + m * n = R_base * (T * R_inv - q * n) := by
  linear_combination n * hm - T * hbez

end ECDLP.R255J0
