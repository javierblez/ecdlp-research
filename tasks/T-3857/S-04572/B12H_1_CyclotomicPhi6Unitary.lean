import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs

namespace B12H_1

/-- Abstract `j = 0` cyclotomic subgroup theorem over any `CommGroup M` with Frobenius endomorphism
    `σ : M →* M` (representing `x ↦ x^(p^(k/6))` on `k = 6, 12, 24, 48` curves):
    any element `g ∈ G_{Φ_6}` satisfying `g * σ^2(g) = σ(g)` AUTOMATICALLY satisfies:
    (1) unitary conjugation inversion `g * σ^3(g) = 1` (i.e. `g^(-1) = σ^3(g)`), and
    (2) order-6 Frobenius periodicity `σ^6(g) = g`. -/
theorem cyclotomic_phi6_implies_unitary_and_ord6 {M : Type*} [CommGroup M]
    (sigma : M →* M) (g : M) (hphi6 : g * sigma (sigma g) = sigma g) :
    g * sigma (sigma (sigma g)) = 1 ∧
    sigma (sigma (sigma (sigma (sigma (sigma g))))) = g := by
  have h1 : sigma g * sigma (sigma (sigma g)) = sigma (sigma g) := by
    have := congrArg sigma hphi6
    simpa [map_mul] using this
  have hunit : g * sigma (sigma (sigma g)) = 1 := by
    have hmul : (g * sigma (sigma (sigma g))) * sigma g = 1 * sigma g := by
      calc (g * sigma (sigma (sigma g))) * sigma g
          = g * (sigma g * sigma (sigma (sigma g))) := by rw [mul_assoc, mul_comm (sigma (sigma (sigma g))) (sigma g)]
        _ = g * sigma (sigma g) := by rw [h1]
        _ = sigma g := hphi6
        _ = 1 * sigma g := (one_mul _).symm
    exact mul_right_cancel hmul
  have hunit3 : sigma (sigma (sigma g)) * sigma (sigma (sigma (sigma (sigma (sigma g))))) = 1 := by
    have hstep1 := congrArg sigma hunit
    have hstep2 := congrArg sigma hstep1
    have hstep3 := congrArg sigma hstep2
    simpa [map_mul, map_one] using hstep3
  have hord6 : sigma (sigma (sigma (sigma (sigma (sigma g))))) = g := by
    apply mul_left_cancel (a := sigma (sigma (sigma g)))
    rw [hunit3, mul_comm (sigma (sigma (sigma g))) g, hunit]
  exact ⟨hunit, hord6⟩

end B12H_1
