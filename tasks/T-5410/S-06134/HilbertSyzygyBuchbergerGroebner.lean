import Mathlib.Tactic

/-!
# Hilbert Syzygy, Koszul Complex, Buchberger S-Polynomial, and Nakayama Trick

Formalizes the Koszul-resolution alternating Betti-number identity (Hilbert syzygy),
Buchberger's S-polynomial leading-term cancellation and coprime criterion,
Hilbert-polynomial finite differences for `P^2` and the twisted cubic, and the
`2x2` adjugate determinant identity behind Nakayama's lemma.
-/

/-- Hilbert syzygy / Koszul complex Euler-characteristic vanishing:
    for `n >= 1`, `sum_{k=0}^n (-1)^k * C(n, k) = 0` (exactness of the minimal free
    resolution of the residue field over `k[x_1, ..., x_n]`). -/
theorem hilbert_syzygy_koszul_euler (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) = 0 := by
  have h := add_pow (-1 : ℤ) (1 : ℤ) n
  have hzero : (-1 + 1 : ℤ) ^ n = 0 := by
    rw [neg_add_cancel, zero_pow (by omega)]
  rw [hzero] at h
  simpa using h.symm

/-- Buchberger S-polynomial leading-term cancellation:
    for `f = c1 * m1 + r1` and `g = c2 * m2 + r2` with common multiple `M = g1 * m1 = g2 * m2`,
    `S(f, g) = c2 * g1 * f - c1 * g2 * g = c2 * g1 * r1 - c1 * g2 * r2` eliminates the
    leading monomial identically over any commutative ring. -/
theorem buchberger_spoly_cancellation {R : Type} [CommRing R]
    (c1 c2 m1 m2 g1 g2 r1 r2 : R) (hlcm : g1 * m1 = g2 * m2) :
    let f := c1 * m1 + r1
    let g := c2 * m2 + r2
    c2 * g1 * f - c1 * g2 * g = c2 * g1 * r1 - c1 * g2 * r2 := by
  intro f g
  simp only [f, g]
  linear_combination c1 * c2 * hlcm

/-- Buchberger's first criterion (coprime leading monomials):
    if `f = u + r1` and `g = v + r2`, then `v * f - u * g = r1 * g - r2 * f`
    explicitly represents `S(f, g)` as a combination of `f` and `g` with smaller terms. -/
theorem buchberger_coprime_criterion {R : Type} [CommRing R] (u v r1 r2 : R) :
    let f := u + r1
    let g := v + r2
    v * f - u * g = r1 * g - r2 * f := by
  intro f g
  simp only [f, g]
  ring

/-- Hilbert polynomial finite differences:
    the twisted cubic `H(d) = 3*d + 1` has constant first difference `3`,
    and `P^2`'s `H(d) = (d + 1)*(d + 2)/2` has constant second difference `1`. -/
theorem hilbert_polynomial_differences {K : Type} [Field K] [CharZero K] (d : K) :
    let Hcubic (t : K) := 3 * t + 1
    let HP2 (t : K) := (t + 1) * (t + 2) / 2
    Hcubic (d + 1) - Hcubic d = 3 ∧
    (HP2 (d + 2) - 2 * HP2 (d + 1) + HP2 d = 1) := by
  intro Hcubic HP2
  simp only [Hcubic, HP2]
  exact ⟨by ring, by ring⟩

/-- Nakayama determinant trick (`2x2` adjugate identity):
    for `M = I_2 - A`, `adj(M) * M = det(M) * I_2`, so `M * v = 0` forces `det(M) * v = 0`. -/
theorem nakayama_adjugate_2x2 {R : Type} [CommRing R] (a b c d v1 v2 : R)
    (h1 : (1 - a) * v1 + (-b) * v2 = 0)
    (h2 : (-c) * v1 + (1 - d) * v2 = 0) :
    let detM := (1 - a) * (1 - d) - b * c
    detM * v1 = 0 ∧ detM * v2 = 0 := by
  intro detM
  refine ⟨?_, ?_⟩
  · linear_combination (1 - d) * h1 + b * h2
  · linear_combination c * h1 + (1 - a) * h2
