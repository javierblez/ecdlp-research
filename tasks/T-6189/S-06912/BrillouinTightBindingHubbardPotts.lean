import Mathlib.Tactic

/-!
# Brillouin Zone, Tight-Binding, Hubbard, Heisenberg, and Potts Models

Five condensed-matter and statistical-physics theorems:
1. 1D Brillouin zone width 2*pi/a and midpoint symmetry.
2. Tight-binding dispersion bandwidth [-2*t, 2*t].
3. Hubbard on-site double-occupancy indicator identity.
4. Classical 2D Heisenberg exchange bounds [-J, J].
5. Two-state Potts-Ising exact equivalence (1 + s1*s2)/2 = delta(s1, s2).
-/

namespace BrillouinTightBindingHubbardPotts

/-- 1D Brillouin zone width equals 2*pi/a and centers at 0. -/
theorem brillouin_width {K : Type*} [Field K] [CharZero K] (pi a : K) (ha : a ≠ 0) :
    pi / a - (-(pi / a)) = 2 * pi / a ∧ (-(pi / a) + pi / a) / 2 = 0 :=
  ⟨by field_simp [ha]; ring, by ring⟩

/-- Tight-binding dispersion stays within [-2*t, 2*t]. -/
theorem tight_binding_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (t c : K) (ht : 0 ≤ t) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    -(2 * t) ≤ -2 * t * c ∧ -2 * t * c ≤ 2 * t :=
  ⟨by nlinarith, by nlinarith⟩

/-- Hubbard U*n_up*n_dn triggers iff both spin states are occupied. -/
theorem hubbard_onsite_indicator {K : Type*} [Field K] (U : K) (u d : Bool) :
    U * (if u then 1 else 0) * (if d then 1 else 0) = if u && d then U else 0 := by
  cases u <;> cases d <;> simp

/-- Classical 2D Heisenberg exchange energy stays in [-J, J]. -/
theorem heisenberg_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (J x1 y1 x2 y2 : K) (hJ : 0 ≤ J)
    (h1 : x1 ^ 2 + y1 ^ 2 = 1) (h2 : x2 ^ 2 + y2 ^ 2 = 1) :
    -J ≤ -J * (x1 * x2 + y1 * y2) ∧ -J * (x1 * x2 + y1 * y2) ≤ J := by
  have hcs : (x1 * x2 + y1 * y2) ^ 2 ≤ 1 := by
    have hid : (x1 * x2 + y1 * y2) ^ 2 + (x1 * y2 - y1 * x2) ^ 2 =
        (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) := by ring
    rw [h1, h2, one_mul] at hid
    nlinarith [sq_nonneg (x1 * y2 - y1 * x2)]
  have hlo : -1 ≤ x1 * x2 + y1 * y2 := by nlinarith
  have hhi : x1 * x2 + y1 * y2 ≤ 1 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Two-state Potts Kronecker interaction equals (1 + s1*s2)/2 for Ising spins. -/
theorem potts_eq_ising (s1 s2 : ℤ) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) :
    (1 + s1 * s2) / 2 = if s1 = s2 then 1 else 0 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> norm_num

end BrillouinTightBindingHubbardPotts
