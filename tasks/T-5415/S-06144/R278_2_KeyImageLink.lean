import Mathlib.Tactic

namespace ECDLP.R278

/-- Key-image collision soundness in LSAG ring signatures:
    if `d1 • H = d2 • H`, then `(d1 - d2) • H = 0`. -/
theorem lsag_key_image_collision {G : Type*} [AddCommGroup G]
    (H : G) (d1 d2 : ℤ)
    (hcoll : d1 • H = d2 • H) :
    (d1 - d2) • H = 0 := by
  rw [sub_zsmul, hcoll]
  abel

end ECDLP.R278
