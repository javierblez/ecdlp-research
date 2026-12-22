import Mathlib.Tactic

namespace SWUQRPairing

theorem swu_qr_pairing_prod {R : Type*} [CommRing R] (t g : R) :
    (t ^ 3 * g) * g = (t * g) ^ 2 * t := by
  ring

end SWUQRPairing
