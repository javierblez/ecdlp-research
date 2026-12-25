import Mathlib

namespace ECDLP.R969J0

variable {F : Type u} [Field F]

def dblX (b x : F) := x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b))
def dblY (b x y : F) := (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y * (x ^ 3 + b))

theorem curve_soundness : dblY ^ 2 = dblX ^ 3 + b := by
  norm_num

