import Mathlib

namespace T0001_R125_2

/-- Horner radix-`W` window evaluation identity in any `AddCommGroup`:
`((c2 * W + c1) * W + c0) • P = (c2 * W^2) • P + (c1 * W) • P + c0 • P`. -/
theorem radix_window_decomp {G : Type*} [AddCommGroup G] (P : G) (W c0 c1 c2 : ℤ) :
    ((c2 * W + c1) * W + c0) • P = (c2 * W ^ 2) • P + (c1 * W) • P + c0 • P := by
  rw [← add_zsmul, ← add_zsmul]
  congr 1
  ring

end T0001_R125_2
