import Mathlib.Tactic

/-!
# Brillouin Zone, Tight-Binding Dispersion, Hubbard Model, Heisenberg, and Potts

Five condensed-matter-physics and lattice-statistical-mechanics theorems:
1. 1D Brillouin zone [-pi/a, pi/a] length equals reciprocal lattice vector 2*pi/a.
2. 1D tight-binding band dispersion E(k) = -2*t*cos(ka) stays in [-2*t, 2*t].
3. Hubbard on-site interaction U*n_up*n_dn vanishes for empty/singly-occupied sites.
4. Classical Heisenberg isotropic exchange E = -J * <S1, S2> bounds [-J, J] for unit spins.
5. 2-state Potts model Kronecker interaction reduces identically to Ising spin product.
-/

namespace J0BrillouinTightBindingHubbardHeisenberg

/-- 1D first Brillouin zone width equals reciprocal lattice constant 2*pi/a and is symmetric. -/
theorem brillouin_zone_width {K : Type*} [Field K] [CharZero K] (pi a : K) (ha : a ≠ 0) :
    pi / a - (-(pi / a)) = 2 * pi / a ∧ (-(pi / a) + pi / a) / 2 = 0 := by
  exact ⟨by field_simp [ha]; ring, by ring⟩

/-- 1D tight-binding dispersion E = -2*t*c lies in [-2*t, 2*t] for |c| <= 1 and t >= 0. -/
theorem tight_binding_bandwidth {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (t c : K) (ht : 0 ≤ t) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    -(2 * t) ≤ -2 * t * c ∧ -2 * t * c ≤ 2 * t := by
  exact ⟨by nlinarith, by nlinarith⟩

/-- Hubbard on-site term U * n_up * n_dn vanishes iff double occupancy is absent (n_i in {0, 1}). -/
theorem hubbard_double_occupancy {K : Type*} [Field K] (U : K) (nUp nDn : Bool) :
    let occ (b : Bool) : K := if b then 1 else 0
    U * occ nUp * occ nDn = if nUp && nDn then U else 0 := by
  cases nUp <;> cases nDn <;> simp

/-- Classical Heisenberg exchange energy -J*(s1·s2) lies in [-J, J] for unit vectors in K^2. -/
theorem heisenberg_exchange_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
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

/-- Two-state Potts delta interaction equals (1 + s1 * s2) / 2 for Ising spins s_i in {-1, 1}. -/
theorem potts_two_state_eq_ising (s1 s2 : ℤ)
    (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) :
    (1 + s1 * s2) / 2 = if s1 = s2 then 1 else 0 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> norm_num

end J0BrillouinTightBindingHubbardHeisenberg
