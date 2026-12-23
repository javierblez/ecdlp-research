import Mathlib

namespace J0CMControls

/-! ## Cube-root scaling preserves the quadratic character -/

lemma intCast_val {p : ℕ} [NeZero p] (a : ZMod p) :
    ((a.val : ℤ) : ZMod p) = a := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem isSquare_of_cube_eq_one {p : ℕ} [Fact p.Prime] (beta : ZMod p)
    (hbeta : beta ^ 3 = 1) : IsSquare beta := by
  refine ⟨beta ^ 2, ?_⟩
  symm
  calc beta ^ 2 * beta ^ 2 = beta ^ 3 * beta := by ring
    _ = beta := by rw [hbeta, one_mul]

theorem cubeRoot_ne_zero {p : ℕ} [Fact p.Prime] (beta : ZMod p)
    (hbeta : beta ^ 3 = 1) : beta ≠ 0 := by
  intro h
  rw [h] at hbeta
  norm_num at hbeta

theorem legendreSym_eq_one_of_cube_eq_one {p : ℕ} [Fact p.Prime] {beta : ZMod p}
    (hbeta : beta ^ 3 = 1) : legendreSym p (beta.val : ℤ) = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [legendreSym.eq_one_iff p (a := (beta.val : ℤ))]
  · rw [intCast_val]; exact isSquare_of_cube_eq_one beta hbeta
  · rw [intCast_val]; exact cubeRoot_ne_zero beta hbeta

theorem quadraticChar_cubeRoot_mul {p : ℕ} [Fact p.Prime] (beta x : ZMod p)
    (hbeta : beta ^ 3 = 1) :
    quadraticChar (ZMod p) (beta * x) = quadraticChar (ZMod p) x := by
  rw [map_mul]
  have h1 : quadraticChar (ZMod p) beta = 1 := by
    rw [quadraticChar_one_iff_isSquare (cubeRoot_ne_zero beta hbeta)]
    exact isSquare_of_cube_eq_one beta hbeta
  rw [h1, one_mul]

theorem legendreSym_cubeRoot_mul {p : ℕ} [Fact p.Prime] (beta x : ZMod p)
    (hbeta : beta ^ 3 = 1) :
    legendreSym p ((beta * x).val : ℤ) = legendreSym p (x.val : ℤ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp only [legendreSym]
  rw [intCast_val (beta * x), intCast_val x]
  exact quadraticChar_cubeRoot_mul beta x hbeta

theorem legendreSym_mul_of_cube_eq_one {p : ℕ} [Fact p.Prime] {b a : ℤ}
    (hb : ((b : ZMod p) ^ 3) = 1) :
    legendreSym p (b * a) = legendreSym p a := by
  rw [legendreSym.mul]
  have hb1 : legendreSym p b = 1 := by
    rw [legendreSym.eq_one_iff p (a := b) (cubeRoot_ne_zero (b : ZMod p) hb)]
    exact isSquare_of_cube_eq_one (b : ZMod p) hb
  rw [hb1, one_mul]

/-! ## Negation flips affine y-parity over an odd prime field -/

theorem yVal_neg_add_mod_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {y : ZMod p} (hy : y ≠ 0) :
    ((-y).val % 2) + (y.val % 2) = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero y := ⟨hy⟩
  rw [ZMod.val_neg_of_ne_zero y]
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2)
  have hlt : y.val < p := ZMod.val_lt y
  have hpos : 0 < y.val := ZMod.val_pos.mpr hy
  omega

end J0CMControls
