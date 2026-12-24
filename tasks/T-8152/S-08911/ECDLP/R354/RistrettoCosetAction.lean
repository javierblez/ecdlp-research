import Mathlib.Tactic

namespace ECDLP.R354

/--
Main theorem `ECDLP.R354.H1`: Ed25519 / Ristretto255 $4$-torsion coset curve invariance.
For any modulus `p` dividing `i^2 + 1` and any integer point `(x, y)` satisfying the
twisted Edwards curve equation `y^2 - x^2 ≡ 1 + d * x^2 * y^2 (mod p)`, both the
$2$-torsion shift `(-x, -y)` and the $4$-torsion shift `(i * y, i * x)` remain on the
curve modulo `p`.
-/
theorem H1 (p i d x y : Int)
    (hi : p ∣ i ^ 2 + 1)
    (hE : p ∣ (y ^ 2 - x ^ 2) - (1 + d * x ^ 2 * y ^ 2)) :
    p ∣ ((-y) ^ 2 - (-x) ^ 2) - (1 + d * (-x) ^ 2 * (-y) ^ 2) ∧
    p ∣ ((i * x) ^ 2 - (i * y) ^ 2) - (1 + d * (i * y) ^ 2 * (i * x) ^ 2) := by
  constructor
  · have hneg :
        ((-y) ^ 2 - (-x) ^ 2) - (1 + d * (-x) ^ 2 * (-y) ^ 2) =
        (y ^ 2 - x ^ 2) - (1 + d * x ^ 2 * y ^ 2) := by ring
    rw [hneg]
    exact hE
  · rcases hi with ⟨k, hk⟩
    rcases hE with ⟨m, hm⟩
    refine ⟨m + k * (x ^ 2 - y ^ 2 - d * (i ^ 2 - 1) * x ^ 2 * y ^ 2), ?_⟩
    linear_combination hm + (x ^ 2 - y ^ 2 - d * (i ^ 2 - 1) * x ^ 2 * y ^ 2) * hk

/--
Full $4$-torsion coset orbit invariance and cyclic period $4$ modulo `p`:
all four representatives `(x, y)`, `(i * y, i * x)`, `(-x, -y)`, `(-i * y, -i * x)` lie on
the curve modulo `p`, and iterating `τ(x, y) = (i * y, i * x)` produces `(-x, -y)` at step 2,
`(-i * y, -i * x)` at step 3, and `(x, y)` at step 4 modulo `p`.
-/
theorem four_torsion_orbit_invariance_and_period (p i d x y : Int)
    (hi : p ∣ i ^ 2 + 1)
    (hE : p ∣ (y ^ 2 - x ^ 2) - (1 + d * x ^ 2 * y ^ 2)) :
    p ∣ ((-i * x) ^ 2 - (-i * y) ^ 2) - (1 + d * (-i * y) ^ 2 * (-i * x) ^ 2) ∧
    (p ∣ i * (i * x) - (-x) ∧ p ∣ i * (i * y) - (-y)) ∧
    (p ∣ i * (i * (i * y)) - (-i * y) ∧ p ∣ i * (i * (i * x)) - (-i * x)) ∧
    (p ∣ i ^ 4 * x - x ∧ p ∣ i ^ 4 * y - y) := by
  have h1 := H1 p i d x y hi hE
  rcases hi with ⟨k, hk⟩
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h3 :
        ((-i * x) ^ 2 - (-i * y) ^ 2) - (1 + d * (-i * y) ^ 2 * (-i * x) ^ 2) =
        ((i * x) ^ 2 - (i * y) ^ 2) - (1 + d * (i * y) ^ 2 * (i * x) ^ 2) := by ring
    rw [h3]
    exact h1.2
  · refine ⟨k * x, ?_⟩
    linear_combination x * hk
  · refine ⟨k * y, ?_⟩
    linear_combination y * hk
  · refine ⟨k * i * y, ?_⟩
    linear_combination (i * y) * hk
  · refine ⟨k * i * x, ?_⟩
    linear_combination (i * x) * hk
  · refine ⟨k * (i ^ 2 - 1) * x, ?_⟩
    linear_combination ((i ^ 2 - 1) * x) * hk
  · refine ⟨k * (i ^ 2 - 1) * y, ?_⟩
    linear_combination ((i ^ 2 - 1) * y) * hk

/--
Exact algebraic justification over any `CommRing R` with `i^2 = -1`:
1. The four affine $4$-torsion points `(0, 1)`, `(i, 0)`, `(0, -1)`, `(-i, 0)` lie on
   `y^2 - x^2 = 1 + d * x^2 * y^2`.
2. In the twisted Edwards addition law `(x1*y2 + y1*x2, y1*y2 + x1*x2) / (1 ± d*x1*x2*y1*y2)`
   for `a = -1`, adding each $4$-torsion point has trivial denominator `1` and yields
   exact coset shifts `(x, y)`, `(i*y, i*x)`, `(-x, -y)`, `(-i*y, -i*x)`.
3. All four shifted points satisfy the curve equation identically.
-/
theorem twisted_edwards_four_torsion_action {R : Type*} [CommRing R] (i d x y : R)
    (hi : i ^ 2 = -1)
    (hE : y ^ 2 - x ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    ((1 : R) ^ 2 - 0 ^ 2 = 1 + d * 0 ^ 2 * 1 ^ 2 ∧
     (0 : R) ^ 2 - i ^ 2 = 1 + d * i ^ 2 * 0 ^ 2 ∧
     (-1 : R) ^ 2 - 0 ^ 2 = 1 + d * 0 ^ 2 * (-1) ^ 2 ∧
     (0 : R) ^ 2 - (-i) ^ 2 = 1 + d * (-i) ^ 2 * 0 ^ 2) ∧
    ((x * 0 + y * i = i * y ∧ y * 0 + x * i = i * x ∧ 1 + d * x * i * y * 0 = 1) ∧
     (x * (-1) + y * 0 = -x ∧ y * (-1) + x * 0 = -y ∧ 1 + d * x * 0 * y * (-1) = 1) ∧
     (x * 0 + y * (-i) = -i * y ∧ y * 0 + x * (-i) = -i * x ∧ 1 + d * x * (-i) * y * 0 = 1)) ∧
    ((-y) ^ 2 - (-x) ^ 2 = 1 + d * (-x) ^ 2 * (-y) ^ 2 ∧
     (i * x) ^ 2 - (i * y) ^ 2 = 1 + d * (i * y) ^ 2 * (i * x) ^ 2 ∧
     (-i * x) ^ 2 - (-i * y) ^ 2 = 1 + d * (-i * y) ^ 2 * (-i * x) ^ 2) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_⟩⟩
  · ring
  · linear_combination -hi
  · ring
  · linear_combination -hi
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · linear_combination hE
  · linear_combination hE + (x ^ 2 - y ^ 2 - d * (i ^ 2 - 1) * x ^ 2 * y ^ 2) * hi
  · linear_combination hE + (x ^ 2 - y ^ 2 - d * (i ^ 2 - 1) * x ^ 2 * y ^ 2) * hi

/--
Freeness of the $4$-torsion coset action on twisted Edwards curves over any field `F`
with `2 ≠ 0` and `i^2 = -1`: for every affine curve point `(x, y)`, the four coset
representatives `(x, y)`, `(i * y, i * x)`, `(-x, -y)`, `(-i * y, -i * x)` are
pairwise distinct (every coset has exact cardinality $4$).
-/
theorem four_torsion_coset_pairwise_distinct {F : Type*} [Field F] (i d x y : F)
    (h2 : (2 : F) ≠ 0)
    (hi : i ^ 2 = -1)
    (hE : y ^ 2 - x ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    (x, y) ≠ (i * y, i * x) ∧
    (x, y) ≠ (-x, -y) ∧
    (x, y) ≠ (-i * y, -i * x) ∧
    (i * y, i * x) ≠ (-x, -y) ∧
    (i * y, i * x) ≠ (-i * y, -i * x) ∧
    (-x, -y) ≠ (-i * y, -i * x) := by
  have hnot00 : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨rfl, rfl⟩
    have h01 : (0 : F) = 1 := by linear_combination hE
    exact zero_ne_one h01
  have h12 : (x, y) ≠ (i * y, i * x) := by
    intro h
    have hx : x = i * y := congrArg Prod.fst h
    have hy : y = i * x := congrArg Prod.snd h
    have h2y : (2 : F) * y = 0 := by linear_combination hy + i * hx + y * hi
    have hy0 : y = 0 := (mul_eq_zero.mp h2y).resolve_left h2
    have hx0 : x = 0 := by rw [hx, hy0, mul_zero]
    exact hnot00 ⟨hx0, hy0⟩
  have h13 : (x, y) ≠ (-x, -y) := by
    intro h
    have hx : x = -x := congrArg Prod.fst h
    have hy : y = -y := congrArg Prod.snd h
    have h2x : (2 : F) * x = 0 := by linear_combination hx
    have h2y : (2 : F) * y = 0 := by linear_combination hy
    exact hnot00 ⟨(mul_eq_zero.mp h2x).resolve_left h2, (mul_eq_zero.mp h2y).resolve_left h2⟩
  have h14 : (x, y) ≠ (-i * y, -i * x) := by
    intro h
    have hx : x = -i * y := congrArg Prod.fst h
    have hy : y = -i * x := congrArg Prod.snd h
    have h2y : (2 : F) * y = 0 := by linear_combination hy - i * hx + y * hi
    have hy0 : y = 0 := (mul_eq_zero.mp h2y).resolve_left h2
    have hx0 : x = 0 := by rw [hx, hy0, mul_zero]
    exact hnot00 ⟨hx0, hy0⟩
  have h23 : (i * y, i * x) ≠ (-x, -y) := by
    intro h
    have hx : i * y = -x := congrArg Prod.fst h
    have hy : i * x = -y := congrArg Prod.snd h
    have h2y : (2 : F) * y = 0 := by linear_combination hy - i * hx + y * hi
    have hy0 : y = 0 := (mul_eq_zero.mp h2y).resolve_left h2
    have hx0 : x = 0 := by
      have : -x = 0 := by rw [← hx, hy0, mul_zero]
      exact neg_eq_zero.mp this
    exact hnot00 ⟨hx0, hy0⟩
  have h24 : (i * y, i * x) ≠ (-i * y, -i * x) := by
    intro h
    have hx : i * y = -i * y := congrArg Prod.fst h
    have hy : i * x = -i * x := congrArg Prod.snd h
    have hi0 : i ≠ 0 := by
      intro h0
      have h01 : (0 : F) = 1 := by linear_combination -hi + i * h0
      exact zero_ne_one h01
    have h2iy : (2 : F) * (i * y) = 0 := by linear_combination hx
    have h2ix : (2 : F) * (i * x) = 0 := by linear_combination hy
    have hy0 : y = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h2iy).resolve_left h2)).resolve_left hi0
    have hx0 : x = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h2ix).resolve_left h2)).resolve_left hi0
    exact hnot00 ⟨hx0, hy0⟩
  have h34 : (-x, -y) ≠ (-i * y, -i * x) := by
    intro h
    have hx : -x = -i * y := congrArg Prod.fst h
    have hy : -y = -i * x := congrArg Prod.snd h
    have h2y : (2 : F) * y = 0 := by linear_combination -hy - i * hx + y * hi
    have hy0 : y = 0 := (mul_eq_zero.mp h2y).resolve_left h2
    have hx0 : x = 0 := by
      have : -x = 0 := by rw [hx, hy0, mul_zero]
      exact neg_eq_zero.mp this
    exact hnot00 ⟨hx0, hy0⟩
  exact ⟨h12, h13, h14, h23, h24, h34⟩

/--
Concrete Ed25519 field modulus congruence: `p = 2^255 - 19` satisfies `p % 8 = 5`, hence
`p % 4 = 1` (guaranteeing existence of `i = sqrt(-1) mod p` via `2^((p - 1) / 4) mod p`),
and `2 ∣ p - 1` so `2` is invertible modulo `p`.
-/
theorem ed25519_field_mod_eight :
    (2 ^ 255 - 19 : Int) % 8 = 5 ∧ (2 ^ 255 - 19 : Int) % 4 = 1 := by
  norm_num

end ECDLP.R354
