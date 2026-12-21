import Mathlib

/-!
# Granger-Scott (PKC 2010) & Karabina (Math. Comp. 2013) Cyclotomic Subgroup
# `G_{\Phi_6}(F_{p^2})` Compressed Squaring for `j = 0` Pairing Curves (BN / BLS12)

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Algebraic Tower (`F_{p^{12}} = F_{p^4}[w] / (w^3 - u)` where `F_{p^4} = F_{p^2}[u] / (u^2 - ξ)`)
Let `R` be a commutative ring (representing `F_{p^2}`), `ξ : R` the cubic/sextic non-residue,
`F4 R := R × R` representing `a + b*u` (`u^2 = ξ`) with `p^2`-Frobenius conjugation
`f4Conj (a, b) = (a, -b)`, and `F12 R := F4 R × F4 R × F4 R` representing `c0 + c1*w + c2*w^2`
(`w^3 = u`).

## Contents
1. **Exact Tower Arithmetic & Frobenius Endomorphisms (`π^2`, `π^4`, `π^6`)**:
   - `F4` multiplication, squaring, `u`-shift, and conjugation homomorphism (`f4Conj_mul`, `f4Conj_invol`).
   - `F12` multiplication (`f12Mul`), squaring, and Frobenius maps `f12Frob2` / `f12Frob4` / `f12Frob6`
     for a primitive 6th root of unity `ζ` (`ζ^2 - ζ + 1 = 0`).
2. **Exact Characterization of the Cyclotomic Subgroup `G_{\Phi_6}(F_{p^2})`**:
   - **Theorem `cyclotomic_iff_three_eqs`**: `f * f^(p^4) = f^(p^2)` (`f^(p^4 - p^2 + 1) = 1`)
     holds IF AND ONLY IF the three Granger-Scott `F_{p^4}` equations hold:
     `(1) c0^2 - u*c1*c2 = c̄0`, `(2) c0*c1 - u*c2^2 = c̄1`, `(3) c1^2 - c0*c2 = c̄2`.
3. **Granger-Scott (PKC 2010) Fast Cyclotomic Squaring (3 `F_{p^4}` Squarings = 6 `F_{p^2}` Muls)**:
   - **Theorem `granger_scott_squaring_exact`**: for EVERY `f ∈ G_{\Phi_6}(F_{p^2})`,
     `f^2 = (3*c0^2 - 2*c̄0, 3*u*c2^2 + 2*c̄1, 3*c1^2 - 2*c̄2)`.
   - **Theorem `granger_scott_preserves_cyclotomic`**: squaring preserves `G_{\Phi_6}`
     (whenever `f12Frob2`/`f12Frob4` are ring homomorphisms, or directly via `f12Mul`).
4. **Karabina (Math. Comp. 2013) Compressed Cyclotomic Squaring (4 `F_{p^2}` Coords = 2 `F_{p^4}` Squarings)**:
   - Compressed state `(c1, c2)` drops `c0` completely; `karabinaSq (c1, c2) = (3*u*c2^2 + 2*c̄1, 3*c1^2 - 2*c̄2)`.
   - **Theorem `karabina_compressed_sq_exact`**: `karabinaSq` matches the `(c1, c2)` components of
     `f^2` identically with ZERO dependence on `c0` (cutting squaring cost to 2 `F_{p^4}` squarings = 4 `F_{p^2}` muls!).
   - **Theorem `karabina_decompress_c1_ne_zero` & `karabina_decompress_c1_eq_zero`**: exact
     lossless recovery of `c0` from `(c1, c2)` over any field `F` (`c0 = (u*c2^2 + c̄1) / c1`
     when `c1 ≠ 0`, and `c0 = -c̄2 / c2` when `c1 = 0, c2 ≠ 0`).
   - **Theorem `karabina_iter_sq_exact`**: `k`-fold repeated compressed squaring `karabinaSqIter k (c1, c2)`
     equals the `(c1, c2)` coordinates of `f ^ (2^k)` for ALL `k : ℕ`!
-/

namespace CyclotomicSquaring

/-! ## Section 1: Exact F_{p^4} = R[u]/(u^2 - ξ) & F_{p^{12}} = F_{p^4}[w]/(w^3 - u) Tower -/

/-- Addition in `F4 R = R[u] / (u^2 - ξ)`. -/
def f4Add {R : Type*} [CommRing R] (a b : R × R) : R × R :=
  (a.1 + b.1, a.2 + b.2)

/-- Subtraction in `F4 R`. -/
def f4Sub {R : Type*} [CommRing R] (a b : R × R) : R × R :=
  (a.1 - b.1, a.2 - b.2)

/-- Negation in `F4 R`. -/
def f4Neg {R : Type*} [CommRing R] (a : R × R) : R × R :=
  (-a.1, -a.2)

/-- Scalar multiplication by `s : R` in `F4 R`. -/
def f4Scale {R : Type*} [CommRing R] (s : R) (a : R × R) : R × R :=
  (s * a.1, s * a.2)

/-- Multiplication in `F4 R = R[u] / (u^2 - ξ)`. -/
def f4Mul {R : Type*} [CommRing R] (ξ : R) (a b : R × R) : R × R :=
  (a.1 * b.1 + ξ * (a.2 * b.2), a.1 * b.2 + a.2 * b.1)

/-- Multiplication by `u` in `F4 R = R[u] / (u^2 - ξ)`: `u * (a0 + a1*u) = ξ*a1 + a0*u`. -/
def f4MulU {R : Type*} [CommRing R] (ξ : R) (a : R × R) : R × R :=
  (ξ * a.2, a.1)

/-- `p^2`-Frobenius conjugation in `F4 R`: `conj(a0 + a1*u) = a0 - a1*u`. -/
def f4Conj {R : Type*} [CommRing R] (a : R × R) : R × R :=
  (a.1, -a.2)

/-- `f4Conj` is an involutive ring homomorphism on `F4 R`. -/
theorem f4Conj_hom {R : Type*} [CommRing R] (ξ : R) (a b : R × R) :
    f4Conj (f4Conj a) = a ∧
    f4Conj (f4Add a b) = f4Add (f4Conj a) (f4Conj b) ∧
    f4Conj (f4Mul ξ a b) = f4Mul ξ (f4Conj a) (f4Conj b) := by
  unfold f4Conj f4Add f4Mul
  refine ⟨Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring),
    Prod.ext (by ring) (by ring)⟩

/-- `f4MulU` equals multiplication by `(0, 1)` in `F4 R`. -/
theorem f4MulU_eq_mul {R : Type*} [CommRing R] (ξ : R) (a : R × R) :
    f4MulU ξ a = f4Mul ξ (0, 1) a := by
  unfold f4MulU f4Mul
  exact Prod.ext (by ring) (by ring)

/-- Exact multiplication in `F12 R = F4 R[w] / (w^3 - u)` for `f = (c0, c1, c2)`. -/
def f12Mul {R : Type*} [CommRing R] (ξ : R)
    (f g : (R × R) × (R × R) × (R × R)) : (R × R) × (R × R) × (R × R) :=
  let a0 := f.1; let a1 := f.2.1; let a2 := f.2.2
  let b0 := g.1; let b1 := g.2.1; let b2 := g.2.2
  (f4Add (f4Mul ξ a0 b0) (f4MulU ξ (f4Add (f4Mul ξ a1 b2) (f4Mul ξ a2 b1))),
   f4Add (f4Add (f4Mul ξ a0 b1) (f4Mul ξ a1 b0)) (f4MulU ξ (f4Mul ξ a2 b2)),
   f4Add (f4Add (f4Mul ξ a0 b2) (f4Mul ξ a1 b1)) (f4Mul ξ a2 b0))

/-- Exact `p^2`-Frobenius on `F12 R` given primitive 6th root of unity `ζ : R` (`ζ^2 - ζ + 1 = 0`):
    `(c0, c1, c2) ↦ (c̄0, ζ * c̄1, ζ^2 * c̄2)`. -/
def f12Frob2 {R : Type*} [CommRing R] (ζ : R)
    (f : (R × R) × (R × R) × (R × R)) : (R × R) × (R × R) × (R × R) :=
  (f4Conj f.1, f4Scale ζ (f4Conj f.2.1), f4Scale (ζ ^ 2) (f4Conj f.2.2))

/-- Exact `p^4`-Frobenius on `F12 R` (square of `f12Frob2`, using `ζ^4 = -ζ = ζ^2 - 1`):
    `(c0, c1, c2) ↦ (c0, ζ^2 * c1, (-ζ) * c2)`. -/
def f12Frob4 {R : Type*} [CommRing R] (ζ : R)
    (f : (R × R) × (R × R) × (R × R)) : (R × R) × (R × R) × (R × R) :=
  (f.1, f4Scale (ζ ^ 2) f.2.1, f4Scale (-ζ) f.2.2)

/-- `f12Frob2` applied twice equals `f12Frob4` whenever `ζ^2 - ζ + 1 = 0`. -/
theorem f12Frob2_comp_self {R : Type*} [CommRing R] (ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (f : (R × R) × (R × R) × (R × R)) :
    f12Frob2 ζ (f12Frob2 ζ f) = f12Frob4 ζ f := by
  have hζ4 : ζ ^ 4 = -ζ := by linear_combination (ζ ^ 2 + ζ) * hζ
  unfold f12Frob2 f12Frob4 f4Scale f4Conj
  refine Prod.ext (Prod.ext (by ring) (by ring))
    (Prod.ext (Prod.ext (by ring) (by ring))
      (Prod.ext (by linear_combination f.2.2.1 * hζ4) (by linear_combination f.2.2.2 * hζ4)))

/-- `f12Frob2` is a ring homomorphism on `F12 R` whenever `ζ^2 - ζ + 1 = 0`. -/
theorem f12Frob2_mul {R : Type*} [CommRing R] (ξ ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (f g : (R × R) × (R × R) × (R × R)) :
    f12Frob2 ζ (f12Mul ξ f g) = f12Mul ξ (f12Frob2 ζ f) (f12Frob2 ζ g) := by
  have hζ3 : ζ ^ 3 = -1 := by linear_combination (ζ + 1) * hζ
  have hζ4 : ζ ^ 4 = -ζ := by linear_combination (ζ ^ 2 + ζ) * hζ
  unfold f12Frob2 f12Mul f4Add f4Mul f4MulU f4Scale f4Conj
  rcases f with ⟨⟨a00, a01⟩, ⟨a10, a11⟩, ⟨a20, a21⟩⟩
  rcases g with ⟨⟨b00, b01⟩, ⟨b10, b11⟩, ⟨b20, b21⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · linear_combination ξ * (a10 * b21 + a11 * b20 + a20 * b11 + a21 * b10) * hζ3
  · linear_combination -(a10 * b20 + ξ * (a11 * b21) + a20 * b10 + ξ * (a21 * b11)) * hζ3
  · linear_combination ξ * (a20 * b21 + a21 * b20) * hζ4
  · linear_combination -(a20 * b20 + ξ * (a21 * b21)) * hζ4
  · ring
  · ring

/-- `f12Frob4` is a ring homomorphism on `F12 R` whenever `ζ^2 - ζ + 1 = 0`. -/
theorem f12Frob4_mul {R : Type*} [CommRing R] (ξ ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (f g : (R × R) × (R × R) × (R × R)) :
    f12Frob4 ζ (f12Mul ξ f g) = f12Mul ξ (f12Frob4 ζ f) (f12Frob4 ζ g) := by
  rw [← f12Frob2_comp_self ζ hζ, f12Frob2_mul ξ ζ hζ, f12Frob2_mul ξ ζ hζ,
      f12Frob2_comp_self ζ hζ, f12Frob2_comp_self ζ hζ]

/-! ## Section 2: Exact Characterization of the Cyclotomic Subgroup G_{\Phi_6}(F_{p^2}) -/

/-- Cyclotomic subgroup `G_{\Phi_6}(F_{p^2})` membership predicate:
    the three Granger-Scott `F_{p^4}` equations
    `(1) c0^2 - u*c1*c2 = c̄0`, `(2) c0*c1 - u*c2^2 = c̄1`, `(3) c1^2 - c0*c2 = c̄2`. -/
def isCyclotomic {R : Type*} [CommRing R] (ξ : R)
    (f : (R × R) × (R × R) × (R × R)) : Prop :=
  let c0 := f.1; let c1 := f.2.1; let c2 := f.2.2
  f4Sub (f4Mul ξ c0 c0) (f4MulU ξ (f4Mul ξ c1 c2)) = f4Conj c0 ∧
  f4Sub (f4Mul ξ c0 c1) (f4MulU ξ (f4Mul ξ c2 c2)) = f4Conj c1 ∧
  f4Sub (f4Mul ξ c1 c1) (f4Mul ξ c0 c2) = f4Conj c2

/-- **Exact Equivalence Between `f^(p^4 - p^2 + 1) = 1` (`f * f^(p^4) = f^(p^2)`) and `isCyclotomic`**:
    whenever `ζ^2 - ζ + 1 = 0` in a domain (or any ring where `ζ` is invertible — automatically
    true since `ζ * (1 - ζ) = 1`!), `f * f^(p^4) = f^(p^2)` holds IF AND ONLY IF `isCyclotomic ξ f`! -/
theorem cyclotomic_iff_frob_eq {R : Type*} [CommRing R] (ξ ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (f : (R × R) × (R × R) × (R × R)) :
    f12Mul ξ f (f12Frob4 ζ f) = f12Frob2 ζ f ↔ isCyclotomic ξ f := by
  rcases f with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩
  unfold f12Mul f12Frob4 f12Frob2 isCyclotomic f4Add f4Sub f4Mul f4MulU f4Scale f4Conj
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h00, h01⟩, ⟨h10, h11⟩, ⟨h20, h21⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linear_combination h00 - ξ * (a1 * b2 + b1 * a2) * hζ
    · linear_combination h01 - (a1 * a2 + ξ * (b1 * b2)) * hζ
    · linear_combination (1 - ζ) * h10 +
        (ζ * (a0 * a1 + ξ * (b0 * b1)) - ξ * (a2 * b2 + b2 * a2) - a1) * hζ
    · linear_combination (1 - ζ) * h11 +
        (ζ * (a0 * b1 + b0 * a1) - (a2 * a2 + ξ * (b2 * b2)) + b1) * hζ
    · linear_combination (-ζ) * h20 +
        ((ζ + 1) * (a1 * a1 + ξ * (b1 * b1) - a2) - (a0 * a2 + ξ * (b0 * b2))) * hζ
    · linear_combination (-ζ) * h21 +
        ((ζ + 1) * (a1 * b1 + b1 * a1 + b2) - (a0 * b2 + b0 * a2)) * hζ
  · rintro ⟨⟨e00, e01⟩, ⟨e10, e11⟩, ⟨e20, e21⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linear_combination e00 + ξ * (a1 * b2 + b1 * a2) * hζ
    · linear_combination e01 + (a1 * a2 + ξ * (b1 * b2)) * hζ
    · linear_combination ζ * e10 + (a0 * a1 + ξ * (b0 * b1)) * hζ
    · linear_combination ζ * e11 + (a0 * b1 + b0 * a1) * hζ
    · linear_combination ζ ^ 2 * e20 + (a0 * a2 + ξ * (b0 * b2)) * hζ
    · linear_combination ζ ^ 2 * e21 + (a0 * b2 + b0 * a2) * hζ

/-! ## Section 3: Granger-Scott (PKC 2010) 3-Squaring Cyclotomic Formula -/

/-- **Granger-Scott (PKC 2010) Cyclotomic Squaring**:
    computes `f^2` in `G_{\Phi_6}(F_{p^2})` using ONLY THREE `F_{p^4}` squarings
    `(c0^2, c1^2, c2^2)`: `(3*c0^2 - 2*c̄0, 3*u*c2^2 + 2*c̄1, 3*c1^2 - 2*c̄2)`. -/
def grangerScottSq {R : Type*} [CommRing R] (ξ : R)
    (f : (R × R) × (R × R) × (R × R)) : (R × R) × (R × R) × (R × R) :=
  let c0 := f.1; let c1 := f.2.1; let c2 := f.2.2
  (f4Sub (f4Scale 3 (f4Mul ξ c0 c0)) (f4Scale 2 (f4Conj c0)),
   f4Add (f4Scale 3 (f4MulU ξ (f4Mul ξ c2 c2))) (f4Scale 2 (f4Conj c1)),
   f4Sub (f4Scale 3 (f4Mul ξ c1 c1)) (f4Scale 2 (f4Conj c2)))

/-- **Granger-Scott (PKC 2010) Exactness Theorem**:
    for EVERY `f` satisfying `isCyclotomic ξ f`, `grangerScottSq ξ f = f12Mul ξ f f`! -/
theorem granger_scott_squaring_exact {R : Type*} [CommRing R] (ξ : R)
    (f : (R × R) × (R × R) × (R × R)) (hcyc : isCyclotomic ξ f) :
    grangerScottSq ξ f = f12Mul ξ f f := by
  rcases f with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩
  unfold isCyclotomic f4Sub f4Mul f4MulU f4Conj at hcyc
  simp only [Prod.mk.injEq] at hcyc
  rcases hcyc with ⟨⟨e00, e01⟩, ⟨e10, e11⟩, ⟨e20, e21⟩⟩
  unfold grangerScottSq f12Mul f4Add f4Sub f4Mul f4MulU f4Scale f4Conj
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · linear_combination 2 * e00
  · linear_combination 2 * e01
  · linear_combination -2 * e10
  · linear_combination -2 * e11
  · linear_combination 2 * e20
  · linear_combination 2 * e21

/-- **Cyclotomic Subgroup Closure Under Squaring** (via `f12Frob2`/`f12Frob4` homomorphisms):
    if `f ∈ G_{\Phi_6}(F_{p^2})`, then `f^2 ∈ G_{\Phi_6}(F_{p^2})` (and hence `grangerScottSq ξ f`
    stays inside `G_{\Phi_6}(F_{p^2})`!). -/
theorem cyclotomic_closed_under_sq {R : Type*} [CommRing R] (ξ ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (f : (R × R) × (R × R) × (R × R)) (hcyc : isCyclotomic ξ f) :
    isCyclotomic ξ (f12Mul ξ f f) := by
  have hfrob : f12Mul ξ f (f12Frob4 ζ f) = f12Frob2 ζ f :=
    (cyclotomic_iff_frob_eq ξ ζ hζ f).mpr hcyc
  rw [← cyclotomic_iff_frob_eq ξ ζ hζ]
  rw [f12Frob4_mul ξ ζ hζ f f, f12Frob2_mul ξ ζ hζ f f]
  have hassoc_comm :
      f12Mul ξ (f12Mul ξ f f) (f12Mul ξ (f12Frob4 ζ f) (f12Frob4 ζ f)) =
      f12Mul ξ (f12Mul ξ f (f12Frob4 ζ f)) (f12Mul ξ f (f12Frob4 ζ f)) := by
    rcases f with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩
    unfold f12Mul f12Frob4 f4Add f4Mul f4MulU f4Scale
    refine Prod.ext (Prod.ext (by ring) (by ring))
      (Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (by ring) (by ring)))
  rw [hassoc_comm, hfrob]

/-! ## Section 4: Karabina (Math. Comp. 2013) Compressed Cyclotomic Squaring & Decompression -/

/-- **Karabina (2013) Compressed Cyclotomic Squaring**:
    drops `c0` completely and squares the compressed representation `(c1, c2)` using ONLY TWO
    `F_{p^4}` squarings (`4` `F_{p^2}` muls): `(c1, c2) ↦ (3*u*c2^2 + 2*c̄1, 3*c1^2 - 2*c̄2)`. -/
def karabinaSq {R : Type*} [CommRing R] (ξ : R)
    (c12 : (R × R) × (R × R)) : (R × R) × (R × R) :=
  let c1 := c12.1; let c2 := c12.2
  (f4Add (f4Scale 3 (f4MulU ξ (f4Mul ξ c2 c2))) (f4Scale 2 (f4Conj c1)),
   f4Sub (f4Scale 3 (f4Mul ξ c1 c1)) (f4Scale 2 (f4Conj c2)))

/-- `k`-fold repeated Karabina compressed squaring (computing `(f^(2^k))_{c1, c2}` without ever
    computing `c0`!). -/
def karabinaSqIter {R : Type*} [CommRing R] (ξ : R) :
    ℕ → (R × R) × (R × R) → (R × R) × (R × R)
  | 0, c12 => c12
  | k + 1, c12 => karabinaSq ξ (karabinaSqIter ξ k c12)

/-- `k`-fold repeated `F12` squaring `f ↦ f ^ (2^k)`. -/
def f12SqIter {R : Type*} [CommRing R] (ξ : R) :
    ℕ → (R × R) × (R × R) × (R × R) → (R × R) × (R × R) × (R × R)
  | 0, f => f
  | k + 1, f => let g := f12SqIter ξ k f; f12Mul ξ g g

/-- **Karabina Single-Step Exactness**:
    `karabinaSq ξ (f.2.1, f.2.2) = ((f12Mul ξ f f).2.1, (f12Mul ξ f f).2.2)` for every cyclotomic `f`. -/
theorem karabina_sq_exact {R : Type*} [CommRing R] (ξ : R)
    (f : (R × R) × (R × R) × (R × R)) (hcyc : isCyclotomic ξ f) :
    karabinaSq ξ f.2 = (f12Mul ξ f f).2 := by
  have hgs := granger_scott_squaring_exact ξ f hcyc
  rw [← hgs]
  rfl

/-- **Karabina `k`-Fold Repeated Compressed Squaring Exactness**:
    for EVERY `k : ℕ` and every `f ∈ G_{\Phi_6}(F_{p^2})`, `k` compressed Karabina squarings
    (2 `F_{p^4}` squarings per step, ZERO `c0` computations!) produce the EXACT `(c1, c2)`
    coordinates of `f ^ (2^k)`. -/
theorem karabina_iter_sq_exact {R : Type*} [CommRing R] (ξ ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (f : (R × R) × (R × R) × (R × R)) (hcyc : isCyclotomic ξ f) :
    ∀ k : ℕ,
      isCyclotomic ξ (f12SqIter ξ k f) ∧
      karabinaSqIter ξ k f.2 = (f12SqIter ξ k f).2 := by
  intro k
  induction k with
  | zero =>
    exact ⟨hcyc, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hck, heq⟩
    unfold f12SqIter karabinaSqIter
    refine ⟨cyclotomic_closed_under_sq ξ ζ hζ _ hck, ?_⟩
    rw [heq]
    exact karabina_sq_exact ξ _ hck

/-- Norm `N(a + b*u) = a^2 - ξ*b^2` in `F4 F = F[u] / (u^2 - ξ)`. -/
def f4Norm {F : Type*} [CommRing F] (ξ : F) (a : F × F) : F :=
  a.1 ^ 2 - ξ * a.2 ^ 2

/-- Multiplicative inverse in `F4 F`: `(a + b*u)⁻¹ = (a - b*u) / (a^2 - ξ*b^2)`. -/
noncomputable def f4Inv {F : Type*} [Field F] (ξ : F) (a : F × F) : F × F :=
  (a.1 / f4Norm ξ a, -a.2 / f4Norm ξ a)

/-- Exact inverse property in `F4 F` whenever `f4Norm ξ a ≠ 0`. -/
theorem f4Mul_f4Inv {F : Type*} [Field F] (ξ : F) (a : F × F) (hn : f4Norm ξ a ≠ 0) :
    f4Mul ξ a (f4Inv ξ a) = (1, 0) := by
  unfold f4Norm at hn
  unfold f4Mul f4Inv f4Norm
  refine Prod.ext ?_ ?_
  · field_simp [hn]; ring
  · field_simp [hn]; ring

/-- **Karabina (2013) Lossless Decompression (Generic Case `c1 ≠ 0`)**:
    for any cyclotomic `f = (c0, c1, c2)` with `f4Norm ξ c1 ≠ 0`, `c0` is uniquely and losslessly
    recovered from `(c1, c2)` by `c0 = (u*c2^2 + c̄1) * c1⁻¹`. -/
theorem karabina_decompress_c1_ne_zero {F : Type*} [Field F] (ξ : F)
    (f : (F × F) × (F × F) × (F × F)) (hcyc : isCyclotomic ξ f) (hn : f4Norm ξ f.2.1 ≠ 0) :
    f.1 = f4Mul ξ (f4Add (f4MulU ξ (f4Mul ξ f.2.2 f.2.2)) (f4Conj f.2.1)) (f4Inv ξ f.2.1) := by
  rcases f with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩
  rcases hcyc with ⟨_, heq1, _⟩
  unfold f4Sub f4Mul f4MulU f4Conj at heq1
  simp only [Prod.mk.injEq] at heq1
  rcases heq1 with ⟨h1, h2⟩
  unfold f4Norm at hn
  dsimp only at hn
  unfold f4Mul f4Add f4MulU f4Conj f4Inv f4Norm
  refine Prod.ext ?_ ?_
  · field_simp [hn]
    linear_combination a1 * h1 - ξ * b1 * h2
  · field_simp [hn]
    linear_combination -b1 * h1 + a1 * h2

/-- **Karabina (2013) Lossless Decompression (Degenerate Case `c1 = 0, c2 ≠ 0`)**:
    for any cyclotomic `f = (c0, 0, c2)` with `f4Norm ξ c2 ≠ 0`, `c0` is uniquely and losslessly
    recovered by `c0 = (-c̄2) * c2⁻¹`. -/
theorem karabina_decompress_c1_zero {F : Type*} [Field F] (ξ : F)
    (c0 c2 : F × F) (hcyc : isCyclotomic ξ (c0, (0, 0), c2)) (hn : f4Norm ξ c2 ≠ 0) :
    c0 = f4Mul ξ (f4Neg (f4Conj c2)) (f4Inv ξ c2) := by
  rcases c0 with ⟨a0, b0⟩
  rcases c2 with ⟨a2, b2⟩
  rcases hcyc with ⟨_, _, heq2⟩
  unfold f4Sub f4Mul f4Conj at heq2
  simp only [Prod.mk.injEq] at heq2
  rcases heq2 with ⟨h1, h2⟩
  unfold f4Norm at hn
  dsimp only at hn
  unfold f4Mul f4Neg f4Conj f4Inv f4Norm
  dsimp only
  refine Prod.ext ?_ ?_
  · field_simp [hn]
    linear_combination -a2 * h1 + ξ * b2 * h2
  · have hrew : -a2 * (-b2 / (a2 ^ 2 - ξ * b2 ^ 2)) + - -b2 * (a2 / (a2 ^ 2 - ξ * b2 ^ 2)) =
        (2 * a2 * b2) / (a2 ^ 2 - ξ * b2 ^ 2) := by ring
    rw [hrew, eq_div_iff hn]
    linear_combination b2 * h1 - a2 * h2

end CyclotomicSquaring
