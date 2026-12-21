import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R131.2: Verifiable OPRF (VOPRF) DLEQ Soundness Check
In any AddCommGroup, if `Y = k • G`, `Z = k • B`, and `s = t + c * k`, then
`s • G - c • Y = t • G ∧ s • B - c • Z = t • B`.
-/

theorem oprf_voprf_dleq_check
    {G : Type*} [AddCommGroup G]
    (gen B Y Z : G) (k t c s : ℤ)
    (hY : Y = k • gen) (hZ : Z = k • B) (hs : s = t + c * k) :
    s • gen - c • Y = t • gen ∧ s • B - c • Z = t • B := by
  constructor
  · rw [hs, hY, add_zsmul, ← mul_zsmul]; abel
  · rw [hs, hZ, add_zsmul, ← mul_zsmul]; abel
