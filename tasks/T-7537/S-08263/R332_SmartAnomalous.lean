import Mathlib.Tactic

namespace ECDLP.R332

/-- Toy elliptic formal-group law retaining the first nonlinear term:
`F(t,s) = t + s + c*t*s`. -/
def formalGroupLaw {R : Type*} [CommRing R] (c t s : R) : R :=
  t + s + c * t * s

/-- Linearization modulo `p^2`: on the kernel of reduction, formal parameters
are multiples of `p`, so the quadratic term is `p^2 * c * u * v = 0` in
`ZMod (p^2)` and the formal group law is strictly additive. -/
theorem formal_group_linear_mod_p2 (p c : ℕ) (u v : ZMod (p * p)) :
    formalGroupLaw (c : ZMod (p * p))
        ((p : ZMod (p * p)) * u) ((p : ZMod (p * p)) * v) =
      (p : ZMod (p * p)) * u + (p : ZMod (p * p)) * v := by
  unfold formalGroupLaw
  have hp2 : (p : ZMod (p * p)) * (p : ZMod (p * p)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  have hcross :
      (c : ZMod (p * p)) * ((p : ZMod (p * p)) * u) *
        ((p : ZMod (p * p)) * v) = 0 := by
    calc
      (c : ZMod (p * p)) * ((p : ZMod (p * p)) * u) *
          ((p : ZMod (p * p)) * v)
          = (c : ZMod (p * p)) * ((p : ZMod (p * p)) * (p : ZMod (p * p))) *
              (u * v) := by ring
      _ = 0 := by rw [hp2, mul_zero, zero_mul]
  rw [hcross, add_zero]

/-- Abstract Smart lift extraction map:
`w ↦ k*u_P + r*w` in `ZMod p`, where `w` is the lift-dependent formal
parameter and `r` is the group order (or `p` for anomalous curves). -/
def smartExtractMap (p : ℕ) (k r uP w : ZMod p) : ZMod p :=
  k * uP + r * w

/-- In the anomalous case `r = p`, the lift-dependent error vanishes modulo
`p`, so `ψ_p([p]P̃) = u_P` depends only on the reduction `P`. -/
theorem anomalous_lift_error_vanishes (p : ℕ) (k uP w : ZMod p) :
    smartExtractMap p k (p : ZMod p) uP w = k * uP := by
  unfold smartExtractMap
  rw [ZMod.natCast_self p, zero_mul, add_zero]

/-- Changing the point lift `P̃ ↦ P̃ + R` with `R ∈ E_1` leaves the anomalous
extraction `ψ_p([p]P̃) mod p` strictly invariant. -/
theorem anomalous_lift_invariance (p : ℕ) (k uP w1 w2 : ZMod p) :
    smartExtractMap p k (p : ZMod p) uP w1 =
      smartExtractMap p k (p : ZMod p) uP w2 := by
  rw [anomalous_lift_error_vanishes, anomalous_lift_error_vanishes]

/-- Smart anomalous extraction: for `u_P ≠ 0`, the ratio of lifted
`[p]`-outputs recovers `k` exactly modulo `p`:
`ψ_p([p]Q̃) / ψ_p([p]P̃) = k`. -/
theorem smart_anomalous_extract (p : ℕ) [Fact (Nat.Prime p)]
    (k uP wP wQ : ZMod p) (hu : uP ≠ 0) :
    smartExtractMap p k (p : ZMod p) uP wQ /
      smartExtractMap p 1 (p : ZMod p) uP wP = k := by
  rw [anomalous_lift_error_vanishes, anomalous_lift_error_vanishes]
  rw [one_mul]
  exact mul_div_cancel_right₀ k hu

/-- Non-anomalous lift obstruction: when the coefficient `r` is nonzero in
`ZMod p`, the two lifts `w1 ≠ w2` always produce distinct extracted values
`ψ_p([r]Q̃) mod p`. -/
theorem non_anomalous_lift_obstruction (p : ℕ) [Fact (Nat.Prime p)]
    (k r uP w1 w2 : ZMod p) (hr : r ≠ 0) (hne : w1 ≠ w2) :
    smartExtractMap p k r uP w1 ≠ smartExtractMap p k r uP w2 := by
  unfold smartExtractMap
  intro h
  apply hne
  have hdiff : r * (w1 - w2) = 0 := by linear_combination h
  have hsub : w1 - w2 = 0 := (mul_eq_zero.mp hdiff).resolve_left hr
  exact sub_eq_zero.mp hsub

/-- Injectivity criterion requested for the non-anomalous lift map: whenever
`p ∣ (r * r_inv - 1)` for integers `r, r_inv`, the map
`w ↦ k*u_P + r*w (mod p)` is injective on `ZMod p`. -/
theorem lift_map_injective_of_mul_inv (p : ℕ) [Fact (Nat.Prime p)]
    (k uP : ZMod p) (r r_inv : ℤ)
    (hdiv : (p : ℤ) ∣ (r * r_inv - 1))
    (w1 w2 : ZMod p) (hne : w1 ≠ w2) :
    smartExtractMap p k (r : ZMod p) uP w1 ≠
      smartExtractMap p k (r : ZMod p) uP w2 := by
  have hzero : (((r * r_inv - 1 : ℤ) : ZMod p) = 0) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (r * r_inv - 1) p).mpr hdiv
  have hmul : (r : ZMod p) * (r_inv : ZMod p) = 1 := by
    push_cast at hzero
    linear_combination hzero
  have hr0 : (r : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  exact non_anomalous_lift_obstruction p k (r : ZMod p) uP w1 w2 hr0 hne

/-- Packaged Smart anomalous dichotomy. -/
theorem main (p : ℕ) [Fact (Nat.Prime p)] :
    (∀ (c : ℕ) (u v : ZMod (p * p)),
      formalGroupLaw (c : ZMod (p * p))
          ((p : ZMod (p * p)) * u) ((p : ZMod (p * p)) * v) =
        (p : ZMod (p * p)) * u + (p : ZMod (p * p)) * v) ∧
    (∀ (k uP w : ZMod p),
      smartExtractMap p k (p : ZMod p) uP w = k * uP) ∧
    (∀ (k uP w1 w2 : ZMod p),
      smartExtractMap p k (p : ZMod p) uP w1 =
        smartExtractMap p k (p : ZMod p) uP w2) ∧
    (∀ (k uP wP wQ : ZMod p), uP ≠ 0 →
      smartExtractMap p k (p : ZMod p) uP wQ /
        smartExtractMap p 1 (p : ZMod p) uP wP = k) ∧
    (∀ (k r uP w1 w2 : ZMod p), r ≠ 0 → w1 ≠ w2 →
      smartExtractMap p k r uP w1 ≠ smartExtractMap p k r uP w2) ∧
    (∀ (k uP : ZMod p) (r r_inv : ℤ), (p : ℤ) ∣ (r * r_inv - 1) →
      ∀ w1 w2 : ZMod p, w1 ≠ w2 →
        smartExtractMap p k (r : ZMod p) uP w1 ≠
          smartExtractMap p k (r : ZMod p) uP w2) := by
  refine ⟨fun c u v => formal_group_linear_mod_p2 p c u v,
    fun k uP w => anomalous_lift_error_vanishes p k uP w,
    fun k uP w1 w2 => anomalous_lift_invariance p k uP w1 w2,
    fun k uP wP wQ hu => smart_anomalous_extract p k uP wP wQ hu,
    fun k r uP w1 w2 hr hne =>
      non_anomalous_lift_obstruction p k r uP w1 w2 hr hne,
    fun k uP r r_inv hdiv w1 w2 hne =>
      lift_map_injective_of_mul_inv p k uP r r_inv hdiv w1 w2 hne⟩

end ECDLP.R332
