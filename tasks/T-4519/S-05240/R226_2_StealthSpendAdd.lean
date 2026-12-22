import Mathlib.Tactic

namespace StealthSpendAdd

theorem stealth_spend_key_add {G : Type*} [AddCommGroup G] (c b : ℤ) (G0 : G) :
    c • G0 + b • G0 = (c + b) • G0 := by
  rw [add_zsmul]

end StealthSpendAdd
