import Mathlib.Tactic

namespace MQVScalarSym

theorem mqv_implicit_scalar_sym (rA eA dA rB eB dB : ℤ) :
    (rA + eA * dA) * (rB + eB * dB) = (rB + eB * dB) * (rA + eA * dA) := by
  ring

end MQVScalarSym
