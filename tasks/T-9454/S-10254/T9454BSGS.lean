import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# T-9454: Baby-Step Giant-Step (BSGS) Completeness, Soundness, and Sharp AM-GM Optimality

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.BSGS`:
1. Division-algorithm completeness: for `M > 0`, `L > 0`, `r ≤ M * L`, and `n < r`,
   `j = n % M < M`, `i = n / M < L`, and `Q - (i * M) • P = j • P`.
2. Collision-to-dlog soundness: point recovery `(i * M + j) • P = Q`, modular recovery
   in `ZMod r`, exact `ℕ` equality `i * M + j = n`, and pair uniqueness.
3. Shifted bounded-interval `[a, a + W]` completeness and exact integer/natural recovery.
4. Sharp time-space AM-GM barrier over `ℕ`, `ℤ`, and `ℝ`: `4 * r ≤ (M + L)^2` when
   `r ≤ M * L`, `M + r / M ≥ 2 * sqrt r` (equality iff `M^2 = r`), scaling law `α + 1 / α`,
   and discrete ceiling coverage `(Nat.sqrt r + 1)^2 > r`.
-/

namespace ECDLP.BSGS

section Correctness

variable {G : Type*} [AddCommGroup G]

/-- Two natural scalar multiples of `P` coincide iff they agree in `ZMod r` (`r = addOrderOf P`). -/
theorem nsmul_eq_iff_zmod {P : G} {r : ℕ} (hr : addOrderOf P = r) (a b : ℕ) :
    a • P = b • P ↔ ((a : ZMod r) = (b : ZMod r)) := by
  rw [nsmul_eq_nsmul_iff_modEq, hr, ZMod.natCast_eq_natCast_iff]

/-- Division-algorithm completeness of BSGS: given `M > 0`, `L > 0`, `r ≤ M * L`, `n < r`,
and `Q = n • P`, setting `j = n % M` and `i = n / M` yields `j < M`, `i < L`, and
`Q - (i * M) • P = j • P`. -/
theorem bsgs_completeness {P Q : G} {r M L n : ℕ}
    (hM : 0 < M) (hML : r ≤ M * L) (hn : n < r) (hQ : Q = n • P) :
    n % M < M ∧ n / M < L ∧ Q - ((n / M) * M) • P = (n % M) • P := by
  have hlt : n < M * L := lt_of_lt_of_le hn hML
  have hj : n % M < M := Nat.mod_lt n hM
  have hi : n / M < L := by
    rw [Nat.div_lt_iff_lt_mul hM]
    simpa [mul_comm] using hlt
  have hdiv : (n / M) * M + n % M = n := by
    have h := Nat.div_add_mod n M
    linarith [mul_comm M (n / M)]
  have hQn : Q = ((n / M) * M + n % M) • P := by
    rw [hQ, hdiv]
  refine ⟨hj, hi, ?_⟩
  rw [hQn, add_nsmul]
  abel

/-- Existential completeness corollary: a baby-step / giant-step collision always exists
in `[0, L) × [0, M)`. -/
theorem bsgs_exists_collision {P Q : G} {r M L n : ℕ}
    (hM : 0 < M) (hML : r ≤ M * L) (hn : n < r) (hQ : Q = n • P) :
    ∃ i < L, ∃ j < M, Q - (i * M) • P = j • P := by
  rcases bsgs_completeness hM hML hn hQ with ⟨hj, hi, hcol⟩
  exact ⟨n / M, hi, n % M, hj, hcol⟩

/-- Unconditional point recovery from a BSGS collision: `Q - (i * M) • P = j • P`
implies `(i * M + j) • P = Q`. -/
theorem bsgs_collision_point {P Q : G} {M i j : ℕ}
    (hcol : Q - (i * M) • P = j • P) :
    (i * M + j) • P = Q := by
  rw [add_nsmul, ← hcol]
  abel

/-- Modular collision-to-dlog soundness in `ZMod r`: if `addOrderOf P = r`, `Q = n • P`,
and `Q - (i * M) • P = j • P`, then `((i * M + j : ℕ) : ZMod r) = (n : ZMod r)`. -/
theorem bsgs_collision_zmod {P Q : G} {r M i j n : ℕ} (hr : addOrderOf P = r)
    (hQ : Q = n • P) (hcol : Q - (i * M) • P = j • P) :
    ((i * M + j : ℕ) : ZMod r) = (n : ZMod r) := by
  have hpt : (i * M + j) • P = n • P := by
    rw [bsgs_collision_point hcol, hQ]
  exact (nsmul_eq_iff_zmod hr (i * M + j) n).mp hpt

/-- Exact `ℕ` recovery without wrap-around: if `i * M + j < r` and `n < r`, then a BSGS
collision recovers `i * M + j = n` identically in `ℕ`. -/
theorem bsgs_collision_exact_nat {P Q : G} {r M i j n : ℕ} (hr : addOrderOf P = r)
    (hQ : Q = n • P) (hcol : Q - (i * M) • P = j • P)
    (hij : i * M + j < r) (hn : n < r) :
    i * M + j = n := by
  have : NeZero r := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le n) hn)⟩
  have hz := bsgs_collision_zmod hr hQ hcol
  have hval := congrArg ZMod.val hz
  rwa [ZMod.val_natCast_of_lt hij, ZMod.val_natCast_of_lt hn] at hval

/-- Uniqueness of valid BSGS collision pairs `(i, j)` with `j < M` and `i * M + j < r`. -/
theorem bsgs_collision_unique_pair {P Q : G} {r M i1 j1 i2 j2 : ℕ} (hr : addOrderOf P = r)
    (hcol1 : Q - (i1 * M) • P = j1 • P) (hcol2 : Q - (i2 * M) • P = j2 • P)
    (hj1 : j1 < M) (hj2 : j2 < M) (h1 : i1 * M + j1 < r) (h2 : i2 * M + j2 < r) :
    i1 = i2 ∧ j1 = j2 := by
  have hQ2 : Q = (i2 * M + j2) • P := (bsgs_collision_point hcol2).symm
  have heq : i1 * M + j1 = i2 * M + j2 :=
    bsgs_collision_exact_nat hr hQ2 hcol1 h1 h2
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le j1) hj1
  have hi : i1 = i2 := by
    have hd1 : (i1 * M + j1) / M = i1 := by
      rw [mul_comm i1 M, Nat.mul_add_div hM, Nat.div_eq_of_lt hj1, add_zero]
    have hd2 : (i2 * M + j2) / M = i2 := by
      rw [mul_comm i2 M, Nat.mul_add_div hM, Nat.div_eq_of_lt hj2, add_zero]
    rw [← hd1, ← hd2, heq]
  subst hi
  exact ⟨rfl, by omega⟩

/-- Shifted bounded-interval `[a, a + W]` BSGS completeness: if `Q = n • P` with
`a ≤ n ≤ a + W`, `M > 0`, and `W + 1 ≤ M * L`, then shifting `Q' = Q - a • P` yields
`j = (n - a) % M < M`, `i = (n - a) / M < L`, `Q' - (i * M) • P = j • P`, and `a + i * M + j = n`. -/
theorem bsgs_shifted_completeness {P Q : G} {W M L a n : ℕ}
    (hM : 0 < M) (hML : W + 1 ≤ M * L) (han : a ≤ n) (hnW : n ≤ a + W) (hQ : Q = n • P) :
    let d := n - a
    d % M < M ∧ d / M < L ∧
      (Q - a • P) - ((d / M) * M) • P = (d % M) • P ∧
      a + (d / M) * M + d % M = n := by
  dsimp only
  have hd : n - a < W + 1 := by omega
  have hQ' : Q - a • P = (n - a) • P := by
    have hsplit : a + (n - a) = n := by omega
    have hQn : Q = (a + (n - a)) • P := by rw [hQ, hsplit]
    rw [hQn, add_nsmul]
    abel
  rcases bsgs_completeness hM hML hd hQ' with ⟨hj, hi, hcol⟩
  have hdiv : (n - a) / M * M + (n - a) % M = n - a := by
    have h := Nat.div_add_mod (n - a) M
    linarith [mul_comm M ((n - a) / M)]
  refine ⟨hj, hi, hcol, by omega⟩

/-- Shifted bounded-interval `[a, a + W]` exact recovery: if `W < r`, `a ≤ n ≤ a + W`,
`i * M + j ≤ W`, and `(Q - a • P) - (i * M) • P = j • P`, then `a + i * M + j = n`. -/
theorem bsgs_shifted_exact_recovery {P Q : G} {r W M i j a n : ℕ} (hr : addOrderOf P = r)
    (hWr : W < r) (han : a ≤ n) (hnW : n ≤ a + W) (hijW : i * M + j ≤ W)
    (hQ : Q = n • P) (hcol : (Q - a • P) - (i * M) • P = j • P) :
    a + i * M + j = n := by
  have hQ' : Q - a • P = (n - a) • P := by
    have hsplit : a + (n - a) = n := by omega
    have hQn : Q = (a + (n - a)) • P := by rw [hQ, hsplit]
    rw [hQn, add_nsmul]
    abel
  have hijr : i * M + j < r := lt_of_le_of_lt hijW hWr
  have hdr : n - a < r := lt_of_le_of_lt (by omega : n - a ≤ W) hWr
  have hd : i * M + j = n - a := bsgs_collision_exact_nat hr hQ' hcol hijr hdr
  omega

end Correctness

section TimeSpaceOptimality

/-- Exact integer AM-GM square-difference identity: `(M + L)^2 - 4 * M * L = (M - L)^2`. -/
theorem amgm_int_identity (M L : ℤ) :
    (M + L) ^ 2 - 4 * M * L = (M - L) ^ 2 := by
  ring

/-- Integer time-space AM-GM barrier: if `r ≤ M * L`, then `4 * r ≤ (M + L)^2`. -/
theorem bsgs_amgm_int_ge {r M L : ℤ} (hML : r ≤ M * L) :
    4 * r ≤ (M + L) ^ 2 := by
  nlinarith [sq_nonneg (M - L)]

/-- Sharp integer equality characterization: under `r ≤ M * L`, `(M + L)^2 = 4 * r`
iff `M = L ∧ M^2 = r`. -/
theorem bsgs_amgm_int_eq_iff {r M L : ℤ} (hML : r ≤ M * L) :
    (M + L) ^ 2 = 4 * r ↔ M = L ∧ M ^ 2 = r := by
  constructor
  · intro heq
    have hsq : (M - L) ^ 2 ≤ 0 := by nlinarith [amgm_int_identity M L]
    have h0 : M - L = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg (M - L)))
    have hMeqL : M = L := by linarith
    subst hMeqL
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- Natural-number time-space AM-GM barrier: if `r ≤ M * L`, then `4 * r ≤ (M + L)^2`. -/
theorem bsgs_amgm_nat_ge {r M L : ℕ} (hML : r ≤ M * L) :
    4 * r ≤ (M + L) ^ 2 := by
  have hz : (4 * (r : ℤ)) ≤ ((M : ℤ) + (L : ℤ)) ^ 2 :=
    bsgs_amgm_int_ge (by exact_mod_cast hML)
  exact_mod_cast hz

/-- Sharp natural-number equality characterization: under `r ≤ M * L`,
`(M + L)^2 = 4 * r ↔ M = L ∧ M^2 = r`. -/
theorem bsgs_amgm_nat_eq_iff {r M L : ℕ} (hML : r ≤ M * L) :
    (M + L) ^ 2 = 4 * r ↔ M = L ∧ M ^ 2 = r := by
  have hMLz : (r : ℤ) ≤ (M : ℤ) * (L : ℤ) := by exact_mod_cast hML
  have hiff := bsgs_amgm_int_eq_iff hMLz
  constructor
  · intro h
    have hz : ((M : ℤ) + (L : ℤ)) ^ 2 = 4 * (r : ℤ) := by exact_mod_cast h
    rcases hiff.mp hz with ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- Exact nonnegative excess identity over `ℝ`: for `r ≥ 0` and `M ≠ 0`,
`M + r / M - 2 * Real.sqrt r = (M - Real.sqrt r)^2 / M`. -/
theorem bsgs_work_excess_identity {r M : ℝ} (hr : 0 ≤ r) (hM : M ≠ 0) :
    M + r / M - 2 * Real.sqrt r = (M - Real.sqrt r) ^ 2 / M := by
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
  field_simp [hM]
  nlinarith [hsq]

/-- Sharp AM-GM time-space optimality barrier over `ℝ`: for all `r > 0` and `M > 0`,
`2 * Real.sqrt r ≤ M + r / M`. -/
theorem bsgs_amgm_real_ge {r M : ℝ} (hr : 0 < r) (hM : 0 < M) :
    2 * Real.sqrt r ≤ M + r / M := by
  have hex := bsgs_work_excess_identity (le_of_lt hr) (ne_of_gt hM)
  have hnn : 0 ≤ (M - Real.sqrt r) ^ 2 / M := div_nonneg (sq_nonneg _) (le_of_lt hM)
  linarith

/-- Sharp equality characterization over `ℝ`: for `r > 0` and `M > 0`,
`M + r / M = 2 * Real.sqrt r ↔ M ^ 2 = r`. -/
theorem bsgs_amgm_real_eq_iff {r M : ℝ} (hr : 0 < r) (hM : 0 < M) :
    M + r / M = 2 * Real.sqrt r ↔ M ^ 2 = r := by
  have hex := bsgs_work_excess_identity (le_of_lt hr) (ne_of_gt hM)
  have hMne : M ≠ 0 := ne_of_gt hM
  constructor
  · intro h
    have hdiv : (M - Real.sqrt r) ^ 2 / M = 0 := by linarith
    have hsq : (M - Real.sqrt r) ^ 2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hMne
    have hEq : M = Real.sqrt r := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [hEq, Real.sq_sqrt (le_of_lt hr)]
  · intro h
    have hEq : M = Real.sqrt r := by
      rw [← h, Real.sqrt_sq (le_of_lt hM)]
    have hdiv : (M - Real.sqrt r) ^ 2 / M = 0 := by
      rw [hEq, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div]
    linarith

/-- Sharp equality characterization in square-root form: `M = Real.sqrt r`. -/
theorem bsgs_amgm_real_eq_sqrt_iff {r M : ℝ} (hr : 0 < r) (hM : 0 < M) :
    M + r / M = 2 * Real.sqrt r ↔ M = Real.sqrt r := by
  rw [bsgs_amgm_real_eq_iff hr hM]
  constructor
  · intro h
    rw [← h, Real.sqrt_sq (le_of_lt hM)]
  · intro h
    rw [h, Real.sq_sqrt (le_of_lt hr)]

/-- General scaling symmetry law: at `M = α * Real.sqrt r` (`α > 0`),
`M + r / M = (α + 1 / α) * Real.sqrt r` (symmetric under `α ↦ 1 / α`). -/
theorem bsgs_work_scaled {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    let M := α * Real.sqrt r
    M + r / M = (α + 1 / α) * Real.sqrt r := by
  intro M
  have hsne : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
  have hαne : α ≠ 0 := ne_of_gt hα
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (le_of_lt hr)
  dsimp only [M]
  field_simp [hsne, hαne]
  nlinarith [hsq]

/-- Discrete ceiling coverage: setting `M = Nat.sqrt r + 1` always satisfies `r < M^2`,
guaranteeing full `[0, r)` BSGS coverage with `L = M` giant steps. -/
theorem bsgs_nat_sqrt_ceil_covers (r : ℕ) :
    r < (Nat.sqrt r + 1) ^ 2 := by
  have h := Nat.lt_succ_sqrt r
  simpa [sq] using h

/-- Exact square optimality: when `r = k^2`, `M = L = Nat.sqrt r = k` achieves exact
coverage `M * L = r` and exact minimum `M + L = 2 * k`. -/
theorem bsgs_nat_sqrt_exact_square (k : ℕ) :
    Nat.sqrt (k ^ 2) = k ∧ Nat.sqrt (k ^ 2) * Nat.sqrt (k ^ 2) = k ^ 2 := by
  have hs : Nat.sqrt (k ^ 2) = k := by
    simp [sq]
  exact ⟨hs, by rw [hs, sq]⟩

end TimeSpaceOptimality

end ECDLP.BSGS
