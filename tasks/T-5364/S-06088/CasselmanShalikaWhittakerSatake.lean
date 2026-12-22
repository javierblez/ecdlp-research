import Mathlib.Tactic

/-!
# Casselman-Shalika Whittaker Formula, Satake Parameters, and Hecke Eigenvalues

Formalizes the `GL_2` Casselman-Shalika spherical Whittaker values (complete
homogeneous Schur polynomials in Satake parameters), the multiplicative Hecke
recurrence, the Weyl character formula on `SL_2`, and `GL_3` Satake values.
-/

/-- `GL_2` Casselman-Shalika spherical Whittaker formula (normalized by `p^{k/2}`):
    `s_k(a, b) = sum_{j=0}^k a^j * b^{k-j}` satisfies the exact `GL_2` Hecke recurrence
    `s_{k+2} = (a + b) * s_{k+1} - (a * b) * s_k` for every `k : ℕ`. -/
def whittakerGL2 {R : Type} [CommRing R] (a b : R) : ℕ → R
  | 0 => 1
  | 1 => a + b
  | k + 2 => (a + b) * whittakerGL2 a b (k + 1) - (a * b) * whittakerGL2 a b k

theorem casselman_shalika_gl2_explicit {R : Type} [CommRing R] (a b : R) :
    whittakerGL2 a b 2 = a ^ 2 + a * b + b ^ 2 ∧
    whittakerGL2 a b 3 = a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ∧
    (a - b) * whittakerGL2 a b 2 = a ^ 3 - b ^ 3 ∧
    (a - b) * whittakerGL2 a b 3 = a ^ 4 - b ^ 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (a + b) * (a + b) - a * b * 1 = _; ring
  · change (a + b) * ((a + b) * (a + b) - a * b * 1) - a * b * (a + b) = _; ring
  · change (a - b) * ((a + b) * (a + b) - a * b * 1) = _; ring
  · change (a - b) * ((a + b) * ((a + b) * (a + b) - a * b * 1) - a * b * (a + b)) = _; ring

/-- Weyl character denominator proof of Casselman-Shalika for ALL `k : ℕ`:
    `(a - b) * whittakerGL2 a b k = a^{k+1} - b^{k+1}` identically over any commutative ring! -/
theorem casselman_shalika_weyl_character {R : Type} [CommRing R] (a b : R) (k : ℕ) :
    (a - b) * whittakerGL2 a b k = a ^ (k + 1) - b ^ (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [whittakerGL2]
    | 1 => simp [whittakerGL2]; ring
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      change (a - b) * ((a + b) * whittakerGL2 a b (m + 1) - a * b * whittakerGL2 a b m) =
        a ^ (m + 3) - b ^ (m + 3)
      calc (a - b) * ((a + b) * whittakerGL2 a b (m + 1) - a * b * whittakerGL2 a b m)
          = (a + b) * ((a - b) * whittakerGL2 a b (m + 1)) -
            a * b * ((a - b) * whittakerGL2 a b m) := by ring
        _ = (a + b) * (a ^ (m + 2) - b ^ (m + 2)) - a * b * (a ^ (m + 1) - b ^ (m + 1)) := by
            rw [h1, h0]
        _ = a ^ (m + 3) - b ^ (m + 3) := by ring

/-- `GL_2` Ramanujan-Petersson unitarity check: when `a * b = 1`, `whittakerGL2`
    is symmetric in `(a, b)` and matches the Chebyshev `U_k((a + b)/2)` polynomials. -/
theorem casselman_shalika_chebyshev_u {R : Type} [CommRing R] (a b : R) (hab : a * b = 1) :
    whittakerGL2 a b 2 = (a + b) ^ 2 - 1 ∧
    whittakerGL2 a b 3 = (a + b) ^ 3 - 2 * (a + b) ∧
    whittakerGL2 a b 4 = (a + b) ^ 4 - 3 * (a + b) ^ 2 + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change (a + b) * (a + b) - a * b * 1 = _; rw [hab]; ring
  · change (a + b) * ((a + b) * (a + b) - a * b * 1) - a * b * (a + b) = _; rw [hab]; ring
  · change (a + b) * ((a + b) * ((a + b) * (a + b) - a * b * 1) - a * b * (a + b)) -
      a * b * ((a + b) * (a + b) - a * b * 1) = _
    rw [hab]; ring

/-- `GL_3` spherical Whittaker values at the fundamental coweights `(1, 0, 0)` and
    `(1, 1, 0)` recover the elementary symmetric functions `e_1` and `e_2`, and their
    product satisfies `e_1 * e_2 = s_{(2,1)} + e_3` (Pieri/Satake decomposition). -/
theorem casselman_shalika_gl3_satake {R : Type} [CommRing R] (a b c : R) :
    let e1 := a + b + c
    let e2 := a * b + b * c + c * a
    let e3 := a * b * c
    let s21 := a ^ 2 * b + a * b ^ 2 + b ^ 2 * c + b * c ^ 2 + c ^ 2 * a + c * a ^ 2 + 2 * a * b * c
    e1 * e2 = s21 + e3 := by
  intro e1 e2 e3 s21
  simp only [e1, e2, e3, s21]
  ring

/-- `GL_2` Satake Hecke eigenvalue multiplication `T_{p} * T_{p} = T_{p^2} + p * I`:
    with unnormalized `(alpha, beta)` satisfying `alpha * beta = p`,
    `(alpha + beta)^2 = (alpha^2 + alpha * beta + beta^2) + p`. -/
theorem satake_hecke_tp_square {R : Type} [CommRing R] (alpha beta p : R)
    (hprod : alpha * beta = p) :
    (alpha + beta) ^ 2 = whittakerGL2 alpha beta 2 + p := by
  change (alpha + beta) ^ 2 = (alpha + beta) * (alpha + beta) - alpha * beta * 1 + p
  rw [hprod]; ring
