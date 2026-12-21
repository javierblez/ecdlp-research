import Mathlib

variable {K : Type*} [Field K]

/-- A primitive cube root of unity satisfies `omega ^ 2 + omega + 1 = 0`. -/
theorem cube_root_sum (omega : K) (hw3 : omega ^ 3 = 1) (hw1 : omega ≠ 1) :
    omega ^ 2 + omega + 1 = 0 := by
  have h : (omega - 1) * (omega ^ 2 + omega + 1) = 0 := by
    calc
      (omega - 1) * (omega ^ 2 + omega + 1) = omega ^ 3 - 1 := by ring
      _ = 0 := by rw [hw3]; ring
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hw1)

theorem cube_root_sq_ne_one (omega : K) (hw3 : omega ^ 3 = 1) (hw1 : omega ≠ 1) :
    omega ^ 2 ≠ 1 := by
  intro h
  have : omega = 1 := by
    calc
      omega = 1 * omega := by ring
      _ = omega ^ 2 * omega := by rw [h]
      _ = omega ^ 3 := by ring
      _ = 1 := hw3
  exact hw1 this

theorem cube_root_sq_ne (omega : K) (hw3 : omega ^ 3 = 1) (hw1 : omega ≠ 1) :
    omega ^ 2 ≠ omega := by
  intro h
  have hmul : omega * (omega - 1) = 0 := by
    calc
      omega * (omega - 1) = omega ^ 2 - omega := by ring
      _ = 0 := by rw [h]; ring
  rcases mul_eq_zero.mp hmul with h0 | h1
  · have : omega ^ 3 = 0 := by rw [h0]; ring
    rw [hw3] at this
    exact one_ne_zero this
  · exact hw1 (sub_eq_zero.mp h1)

/-- If `x0` is a root of `x ^ 3 + b`, so are the cube-root multiples. -/
theorem j0_orbit_roots (b x0 omega : K) (hx : x0 ^ 3 + b = 0) (hw3 : omega ^ 3 = 1) :
    (omega * x0) ^ 3 + b = 0 ∧ (omega ^ 2 * x0) ^ 3 + b = 0 := by
  constructor
  · calc
      (omega * x0) ^ 3 + b = omega ^ 3 * x0 ^ 3 + b := by ring
      _ = x0 ^ 3 + b := by rw [hw3]; ring
      _ = 0 := hx
  · calc
      (omega ^ 2 * x0) ^ 3 + b = (omega ^ 3) ^ 2 * x0 ^ 3 + b := by ring
      _ = x0 ^ 3 + b := by rw [hw3]; ring
      _ = 0 := hx

/-- For a nonzero root and a primitive cube root, the three orbit points are distinct. -/
theorem j0_orbit_distinct (x0 omega : K) (hx : x0 ≠ 0)
    (hw3 : omega ^ 3 = 1) (hw1 : omega ≠ 1) :
    x0 ≠ omega * x0 ∧ x0 ≠ omega ^ 2 * x0 ∧ omega * x0 ≠ omega ^ 2 * x0 := by
  have hsq1 : omega ^ 2 ≠ 1 := cube_root_sq_ne_one omega hw3 hw1
  have hsq : omega ^ 2 ≠ omega := cube_root_sq_ne omega hw3 hw1
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : x0 * (1 - omega) = 0 := by
      calc
        x0 * (1 - omega) = x0 - omega * x0 := by ring
        _ = 0 := by rw [← h]; ring
    rcases mul_eq_zero.mp this with h0 | h1
    · exact hx h0
    · exact hw1 (sub_eq_zero.mp h1).symm
  · intro h
    have : x0 * (1 - omega ^ 2) = 0 := by
      calc
        x0 * (1 - omega ^ 2) = x0 - omega ^ 2 * x0 := by ring
        _ = 0 := by rw [← h]; ring
    rcases mul_eq_zero.mp this with h0 | h1
    · exact hx h0
    · exact hsq1 (sub_eq_zero.mp h1).symm
  · intro h
    have : x0 * (omega - omega ^ 2) = 0 := by
      calc
        x0 * (omega - omega ^ 2) = omega * x0 - omega ^ 2 * x0 := by ring
        _ = 0 := by rw [← h]; ring
    rcases mul_eq_zero.mp this with h0 | h1
    · exact hx h0
    · exact hsq (sub_eq_zero.mp h1).symm

/-- Exact splitting of the difference of cubes along the cube-root orbit. -/
theorem j0_cubic_splitting (x x0 omega : K) (hw3 : omega ^ 3 = 1) (hw1 : omega ≠ 1) :
    x ^ 3 - x0 ^ 3 = (x - x0) * (x - omega * x0) * (x - omega ^ 2 * x0) := by
  have hsum : omega ^ 2 + omega + 1 = 0 := cube_root_sum omega hw3 hw1
  have hpair : omega + omega ^ 2 + omega ^ 3 = 0 := by
    calc
      omega + omega ^ 2 + omega ^ 3 = omega ^ 2 + omega + 1 := by rw [hw3]; ring
      _ = 0 := hsum
  calc
    x ^ 3 - x0 ^ 3 =
        (x - x0) * (x - omega * x0) * (x - omega ^ 2 * x0) +
          x0 * (omega ^ 2 + omega + 1) * x ^ 2 -
          x0 ^ 2 * (omega + omega ^ 2 + omega ^ 3) * x +
          x0 ^ 3 * (omega ^ 3 - 1) := by ring
    _ = (x - x0) * (x - omega * x0) * (x - omega ^ 2 * x0) := by
      rw [hsum, hpair, hw3]
      ring

/-- Every root of `x ^ 3 + b` lies on the cube-root orbit of a given nonzero root. -/
theorem j0_root_on_orbit (b x x0 omega : K)
    (hx : x ^ 3 + b = 0) (hx0 : x0 ^ 3 + b = 0)
    (hw3 : omega ^ 3 = 1) (hw1 : omega ≠ 1) :
    x = x0 ∨ x = omega * x0 ∨ x = omega ^ 2 * x0 := by
  have hdiff : x ^ 3 - x0 ^ 3 = 0 := by
    calc
      x ^ 3 - x0 ^ 3 = (x ^ 3 + b) - (x0 ^ 3 + b) := by ring
      _ = 0 := by rw [hx, hx0]; ring
  have hprod : (x - x0) * (x - omega * x0) * (x - omega ^ 2 * x0) = 0 := by
    rw [← j0_cubic_splitting x x0 omega hw3 hw1, hdiff]
  rcases mul_eq_zero.mp hprod with hleft | h2
  · rcases mul_eq_zero.mp hleft with h0 | h1
    · exact Or.inl (sub_eq_zero.mp h0)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h2))

/-- Multiplication by a primitive cube root cycles the three orbit roots. -/
theorem j0_phi_three_cycle (x0 omega : K) (hw3 : omega ^ 3 = 1) :
    omega * (omega * x0) = omega ^ 2 * x0 ∧
      omega * (omega ^ 2 * x0) = x0 ∧
      omega * x0 = omega * x0 := by
  refine ⟨by ring, ?_, rfl⟩
  calc
    omega * (omega ^ 2 * x0) = omega ^ 3 * x0 := by ring
    _ = x0 := by rw [hw3]; ring

/-- A root of `x ^ 3 + b` exists exactly when `-b` is a cube. -/
theorem j0_root_iff_cube (b : K) :
    (∃ x : K, x ^ 3 + b = 0) ↔ ∃ c : K, c ^ 3 = -b := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, eq_neg_of_add_eq_zero_left hx⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    calc
      c ^ 3 + b = -b + b := by rw [hc]
      _ = 0 := by ring

/-- For nonzero `b`, the cubic has either no root or exactly the three orbit roots. -/
theorem j0_root_dichotomy (b omega : K) (hb : b ≠ 0)
    (hw3 : omega ^ 3 = 1) (hw1 : omega ≠ 1) :
    (¬ ∃ x : K, x ^ 3 + b = 0) ∨
      ∃ x0 : K, x0 ≠ 0 ∧ x0 ^ 3 + b = 0 ∧
        (omega * x0) ^ 3 + b = 0 ∧ (omega ^ 2 * x0) ^ 3 + b = 0 ∧
        x0 ≠ omega * x0 ∧ x0 ≠ omega ^ 2 * x0 ∧ omega * x0 ≠ omega ^ 2 * x0 ∧
        ∀ x : K, x ^ 3 + b = 0 → x = x0 ∨ x = omega * x0 ∨ x = omega ^ 2 * x0 := by
  by_cases h : ∃ x : K, x ^ 3 + b = 0
  · rcases h with ⟨x0, hx0⟩
    have hx0nz : x0 ≠ 0 := by
      intro h0
      apply hb
      calc
        b = x0 ^ 3 + b := by rw [h0]; ring
        _ = 0 := hx0
    have horbit := j0_orbit_roots b x0 omega hx0 hw3
    have hdist := j0_orbit_distinct x0 omega hx0nz hw3 hw1
    refine Or.inr ⟨x0, hx0nz, hx0, horbit.1, horbit.2, hdist.1, hdist.2.1, hdist.2.2, ?_⟩
    intro x hx
    exact j0_root_on_orbit b x x0 omega hx hx0 hw3 hw1
  · exact Or.inl h

/-- If `x ^ 3 + b` has no root, then `-b` is not a cube. -/
theorem j0_noncube_barrier (b : K) (h : ¬ ∃ x : K, x ^ 3 + b = 0) :
    ¬ ∃ c : K, c ^ 3 = -b := by
  intro hc
  exact h ((j0_root_iff_cube b).mpr hc)

/-- The point `(x, 0)` lies on `y ^ 2 = x ^ 3 + b` exactly when `x ^ 3 + b = 0`. -/
theorem j0_two_torsion_point (b x : K) :
    (0 : K) ^ 2 = x ^ 3 + b ↔ x ^ 3 + b = 0 := by
  constructor
  · intro h
    simpa using h.symm
  · intro h
    simp [h]
