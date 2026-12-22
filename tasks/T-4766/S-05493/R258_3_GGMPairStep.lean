import Mathlib.Tactic

namespace ECDLP.R258

/-- Shoup GGM quadratic pair-count induction step:
    extending a transcript from `q` to `q + 1` group elements adds exactly `q` new unordered pairs,
    satisfying `(q + 1) * q - q * (q - 1) = 2 * q`. -/
theorem shoup_ggm_pair_step {R : Type*} [CommRing R]
    (q : R) :
    (q + 1) * q - q * (q - 1) = 2 * q := by
  ring

end ECDLP.R258
