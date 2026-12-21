import Mathlib.Tactic.NormNum

namespace B28A_2

def pDum : ℤ := 2 ^ 254 + 4707489545178046908921067385359695873
def pDee : ℤ := 2 ^ 254 + 4707489544292117082687961190295928833
def tDum : ℤ := 885929826233106195063767041
def yDum : ℤ := 196462116142286827589390971285842952193

/-- Machine-checked Halo 1 `Tweedledum` & `Tweedledee` (`y^2 = x^3 + 5`, `j = 0` 2-cycle) Certificate:
    verifies `2^33` / `2^34` FFT 2-adicity, shared base point `(-1, 2)`, and mutual Cornacchia norms! -/
theorem tweedledum_tweedledee_cycle_cert :
    let tDee := pDee + 1 - pDum
    ((pDum - 1) % (2 ^ 33) = 0 ∧ (pDee - 1) % (2 ^ 34) = 0) ∧
    (pDum % 12 = 1 ∧ pDee % 12 = 1) ∧
    ((2 : ℤ) ^ 2 = (-1 : ℤ) ^ 3 + 5) ∧
    (pDum + 1 - tDum = pDee ∧ 4 * pDum = tDum ^ 2 + 3 * yDum ^ 2) ∧
    (4 * pDee = tDee ^ 2 + 3 * yDum ^ 2) := by
  dsimp only [pDum, pDee, tDum, yDum]
  norm_num

end B28A_2
