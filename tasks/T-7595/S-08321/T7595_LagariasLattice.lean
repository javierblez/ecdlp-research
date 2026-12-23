import Mathlib

namespace LagariasLattice

/-- The canonical (m+1) x (m+1) integer basis matrix of the Lagarias
simultaneous Diophantine lattice: row 0 is `(1, v_1, ..., v_m)` and row `j+1`
is `p` times the `j`-th standard basis vector. -/
noncomputable def B (m : ℕ) (v : Fin m → ℤ) (p : ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 : ℤ) (fun j' => v j') j)
      (fun i' => Fin.cases (0 : ℤ) (fun j' => if j' = i' then p else 0) j) i

lemma B_zero_zero {m : ℕ} (v : Fin m → ℤ) (p : ℤ) : B m v p 0 0 = 1 := by
  simp [B]

lemma B_zero_succ {m : ℕ} (v : Fin m → ℤ) (p : ℤ) (j : Fin m) :
    B m v p 0 j.succ = v j := by
  simp [B]

lemma B_succ_zero {m : ℕ} (v : Fin m → ℤ) (p : ℤ) (i : Fin m) :
    B m v p i.succ 0 = 0 := by
  simp [B]

lemma B_succ_succ {m : ℕ} (v : Fin m → ℤ) (p : ℤ) (i j : Fin m) :
    B m v p i.succ j.succ = if j = i then p else 0 := by
  simp [B]

/-- The Lagarias lattice as a submodule of `Fin (m+1) → ℤ`. -/
noncomputable def Lambda (m : ℕ) (v : Fin m → ℤ) (p : ℤ) :
    Submodule ℤ (Fin (m + 1) → ℤ) :=
  Submodule.span ℤ (Set.range (fun i => B m v p i))

theorem det_B {m : ℕ} (v : Fin m → ℤ) (p : ℤ) :
    (B m v p).det = p ^ m := by
  have htri : (B m v p).IsUpperTriangular := by
    intro i j hij
    obtain rfl | ⟨i', rfl⟩ := i.eq_zero_or_eq_succ
    · exact absurd hij (by simp)
    · obtain rfl | ⟨j', rfl⟩ := j.eq_zero_or_eq_succ
      · exact B_succ_zero v p i'
      · have hji : j'.val < i'.val := by
          have h' : j'.val + 1 < i'.val + 1 := by simpa using hij
          omega
        have hne : j' ≠ i' := Fin.ne_of_val_ne (Nat.ne_of_lt hji)
        simp [B_succ_succ, hne]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_succ]
  simp [B_zero_zero, B_succ_succ, Finset.prod_const, Fintype.card_fin]

lemma sum_apply_zero {m : ℕ} (v : Fin m → ℤ) (p : ℤ)
    (c : Fin (m + 1) → ℤ) :
    (∑ i, c i • B m v p i) 0 = c 0 := by
  rw [Fin.sum_univ_succ]
  simp [B_zero_zero, B_succ_zero]

lemma sum_apply_succ {m : ℕ} (v : Fin m → ℤ) (p : ℤ)
    (c : Fin (m + 1) → ℤ) (j : Fin m) :
    (∑ i, c i • B m v p i) j.succ = c 0 * v j + c j.succ * p := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp only [B_zero_succ, B_succ_succ]
  have hsum : ∑ i' : Fin m, c i'.succ * (if j = i' then p else 0) =
      c j.succ * p := by
    rw [Fintype.sum_eq_single j]
    · simp
    · intro b hb
      have hjb : j ≠ b := fun h => hb h.symm
      simp [hjb]
  rw [hsum]

theorem mem_Lambda_iff {m : ℕ} (v : Fin m → ℤ) (p : ℤ)
    (u : Fin (m + 1) → ℤ) :
    u ∈ Lambda m v p ↔ ∀ j : Fin m, p ∣ (u j.succ - u 0 * v j) := by
  constructor
  · intro hu j
    rw [Lambda, Submodule.mem_span_range_iff_exists_fun] at hu
    rcases hu with ⟨c, rfl⟩
    rw [sum_apply_succ, sum_apply_zero]
    refine ⟨c j.succ, ?_⟩
    ring
  · intro hu
    rw [Lambda, Submodule.mem_span_range_iff_exists_fun]
    have hk : ∀ j : Fin m, ∃ k : ℤ, u j.succ - u 0 * v j = p * k := by
      intro j
      rcases hu j with ⟨k, hk⟩
      exact ⟨k, by simpa [mul_comm] using hk⟩
    choose k hk using hk
    refine ⟨Fin.cases (u 0) (fun j => k j), ?_⟩
    funext x
    refine Fin.cases ?_ ?_ x
    · rw [sum_apply_zero]
      simp
    · intro j
      rw [sum_apply_succ]
      have h := hk j
      simp only [Fin.cases_zero, Fin.cases_succ]
      linarith

lemma coord_sq_le_sum {m : ℕ} (u : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    u i ^ 2 ≤ ∑ j, u j ^ 2 := by
  simpa using Finset.single_le_sum (fun j _ => sq_nonneg (u j))
    (Finset.mem_univ i)

lemma abs_lt_of_sum_sq_lt {m : ℕ} (u : Fin (m + 1) → ℤ) (p : ℤ)
    (hp : 0 < p) (hsum : ∑ i, u i ^ 2 < p ^ 2) (i : Fin (m + 1)) :
    |u i| < p := by
  have hsq : u i ^ 2 < p ^ 2 :=
    lt_of_le_of_lt (coord_sq_le_sum u i) hsum
  exact abs_lt_of_sq_lt_sq hsq (le_of_lt hp)

theorem nondegenerate {m : ℕ} (v : Fin m → ℤ) (p : ℤ) (hp : 2 ≤ p)
    (u : Fin (m + 1) → ℤ) (hu_mem : u ∈ Lambda m v p) (hu_ne : u ≠ 0)
    (hsum : ∑ i, u i ^ 2 < p ^ 2) :
    0 < |u 0| ∧ |u 0| < p := by
  have hp0 : 0 < p := by omega
  have hcond := (mem_Lambda_iff v p u).mp hu_mem
  have hlt : ∀ i, |u i| < p := fun i => abs_lt_of_sum_sq_lt u p hp0 hsum i
  have hu0 : u 0 ≠ 0 := by
    intro hu0
    apply hu_ne
    funext x
    refine Fin.cases hu0 ?_ x
    intro j
    have hd : p ∣ u j.succ := by
      simpa [hu0] using hcond j
    exact Int.eq_zero_of_abs_lt_dvd hd (hlt j.succ)
  exact ⟨abs_pos.mpr hu0, hlt 0⟩

theorem simultaneous_approximation {m : ℕ} (v : Fin m → ℤ) (p : ℤ) (hp : 0 < p)
    (u : Fin (m + 1) → ℤ) (hu_mem : u ∈ Lambda m v p)
    (hsum : ∑ i, u i ^ 2 < p ^ 2) :
    ∀ j : Fin m, ∃ a : ℤ,
      |(u 0 : ℚ) * (v j : ℚ) / (p : ℚ) - (a : ℚ)| < 1 := by
  have hlt : ∀ i, |u i| < p := fun i => abs_lt_of_sum_sq_lt u p hp hsum i
  have hcond := (mem_Lambda_iff v p u).mp hu_mem
  intro j
  rcases hcond j with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  have hkQ : (u j.succ : ℚ) - (u 0 : ℚ) * (v j : ℚ) = (p : ℚ) * (k : ℚ) := by
    exact_mod_cast hk
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hpne : (p : ℚ) ≠ 0 := ne_of_gt hpQ
  have heq : (u 0 : ℚ) * (v j : ℚ) / (p : ℚ) - ((-k : ℤ) : ℚ) =
      (u j.succ : ℚ) / (p : ℚ) := by
    rw [Int.cast_neg]
    field_simp [hpne]
    linarith
  rw [heq]
  have hltQ : |(u j.succ : ℚ)| < (p : ℚ) := by exact_mod_cast hlt j.succ
  rw [abs_div, abs_of_pos hpQ, div_lt_one hpQ]
  exact hltQ

end LagariasLattice
