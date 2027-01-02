import Mathlib.Tactic

/-!
# R1142: Coppersmith small-root interval tiling, hybrid residual search,
# and full-range degree-`d >= 2` collapse

Prime-order subgroup `<P>` of order `r` on a general prime-field curve
`E / F_p : y^2 = x^3 + a*x + b` (`p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`).

## Proved results

* `H1`: interval tiling `K X >= S`, lattice dimension `omega >= d >= 1`,
  cost `C_lat >= omega^2`, and work `W_cop >= K C_lat` enforce
  `S omega^2 <= X W_cop` and `S d^2 <= X W_cop`.
* `H2`: hybrid Coppersmith-residual search satisfies
  `r <= K X W_res^2` and `4 d^2 r <= X W_tot^3` via the exact
  natural-number identity `(a+b)^3 >= 4 a b^2`.
* `H3`: full-range degree-`d >= 2` collapse: from `X^2 <= r`,
  `r <= K X`, `omega^2 <= C_lat`, and `K C_lat <= W_cop` (plus
  `d <= omega`) we get `d^4 r <= W_cop^2`, `16 r <= W_cop^2`, and
  `r <= W_cop^2`.

Evidence label: **proved** algebraic barrier/cost-accounting implications
(Lean 4, zero `sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1142

/-- Prime-field elliptic-curve parameters
`E / F_p : y^2 = x^3 + a*x + b` with `p > 3`, nonzero discriminant,
prime subgroup order `r`. -/
structure CurveParams where
  p : Nat
  a : Nat
  b : Nat
  r : Nat
  p_prime : Nat.Prime p
  p_gt_three : 3 < p
  disc_nonzero : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0
  r_prime : Nat.Prime r

/-- `ECDLP.R1142.H1`: Coppersmith interval-tiling and lattice-dimension
conservation. -/
theorem H1 (S K X omega d C_lat W_cop : Nat)
    (hd : 1 <= d)
    (hωd : d <= omega)
    (hCover : S <= K * X)
    (hC : C_lat >= omega ^ 2)
    (hW : W_cop >= K * C_lat) :
    S * omega ^ 2 <= X * W_cop ∧
      S * d ^ 2 <= X * W_cop := by
  have _ := hd
  have hKC : K * omega ^ 2 <= W_cop := by
    have h := Nat.mul_le_mul_left K hC
    exact le_trans h hW
  have hCoverMul : S * omega ^ 2 <= K * X * omega ^ 2 :=
    Nat.mul_le_mul_right (omega ^ 2) hCover
  have hRearrange : K * X * omega ^ 2 = X * (K * omega ^ 2) := by ring
  have hFirst : S * omega ^ 2 <= X * W_cop := by
    rw [hRearrange] at hCoverMul
    exact le_trans hCoverMul (Nat.mul_le_mul_left X hKC)
  have hd2 : d ^ 2 <= omega ^ 2 :=
    Nat.pow_le_pow_left hωd 2
  have hSd : S * d ^ 2 <= S * omega ^ 2 :=
    Nat.mul_le_mul_left S hd2
  have hSecond : S * d ^ 2 <= X * W_cop := le_trans hSd hFirst
  exact ⟨hFirst, hSecond⟩

/-- Exact natural-number cubic inequality `(a + b)^3 >= 4 a b^2`. -/
lemma cube_add_ge_four_mul_mul_sq (a b : Nat) :
    (a + b) ^ 3 >= 4 * a * b ^ 2 := by
  nlinarith [Nat.zero_le a, Nat.zero_le b,
    sq_nonneg (a : Int), sq_nonneg (b : Int),
    sq_nonneg ((a : Int) - 2 * (b : Int))]

/-- `ECDLP.R1142.H2`: hybrid Coppersmith-residual search conservation. -/
theorem H2 (r K X d C_lat R_rem W_res W_tot : Nat)
    (hC : C_lat >= d ^ 2)
    (hR : r <= K * X * R_rem)
    (hRem : R_rem <= W_res ^ 2)
    (hTot : W_tot >= K * C_lat + W_res) :
    r <= K * X * W_res ^ 2 ∧
      4 * d ^ 2 * r <= X * W_tot ^ 3 := by
  have hKX : K * X * R_rem <= K * X * W_res ^ 2 :=
    Nat.mul_le_mul_left (K * X) hRem
  have hFirst : r <= K * X * W_res ^ 2 := le_trans hR hKX
  set a := K * C_lat
  set b := W_res
  have hTot' : W_tot >= a + b := hTot
  have hcube : (a + b) ^ 3 <= W_tot ^ 3 := Nat.pow_le_pow_left hTot' 3
  have hAB : 4 * a * b ^ 2 <= (a + b) ^ 3 :=
    cube_add_ge_four_mul_mul_sq a b
  have hCmul : 4 * (K * d ^ 2) * b ^ 2 <= 4 * a * b ^ 2 := by
    have hKC : K * d ^ 2 <= K * C_lat := Nat.mul_le_mul_left K hC
    have h := Nat.mul_le_mul_left (4 * b ^ 2) hKC
    have heqL : 4 * (K * d ^ 2) * b ^ 2 =
        (K * d ^ 2) * (4 * b ^ 2) := by ring
    have heqR : 4 * a * b ^ 2 = (K * C_lat) * (4 * b ^ 2) := by
      dsimp [a]
      ring
    have h' : (K * d ^ 2) * (4 * b ^ 2) <=
        (K * C_lat) * (4 * b ^ 2) := by
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
    rw [heqL, heqR]
    exact h'
  have hWresMul : 4 * d ^ 2 * (K * X * W_res ^ 2) =
      X * (4 * (K * d ^ 2) * b ^ 2) := by
    dsimp [b]
    ring
  have hXMon : X * (4 * (K * d ^ 2) * b ^ 2) <= X * (a + b) ^ 3 :=
    Nat.mul_le_mul_left X (le_trans hCmul hAB)
  have hXW : X * (a + b) ^ 3 <= X * W_tot ^ 3 :=
    Nat.mul_le_mul_left X hcube
  have hRight : 4 * d ^ 2 * r <= X * W_tot ^ 3 := by
    have hScale : 4 * d ^ 2 * r <= 4 * d ^ 2 * (K * X * W_res ^ 2) :=
      Nat.mul_le_mul_left (4 * d ^ 2) hFirst
    rw [hWresMul] at hScale
    exact le_trans hScale (le_trans hXMon hXW)
  exact ⟨hFirst, hRight⟩

/-- `ECDLP.R1142.H3`: full-range degree-`d >= 2` Coppersmith collapse. -/
theorem H3 (r d omega X C_lat K W_cop : Nat)
    (hr : 1 <= r)
    (hd : 2 <= d)
    (hωd : d <= omega)
    (hC : omega ^ 2 <= C_lat)
    (hX : X ^ 2 <= r)
    (hKX : r <= K * X)
    (hW : K * C_lat <= W_cop) :
    d ^ 4 * r <= W_cop ^ 2 ∧
      16 * r <= W_cop ^ 2 ∧
      r <= W_cop ^ 2 := by
  have hK2 : r <= K ^ 2 := by
    have h1 : r * r <= K ^ 2 * X ^ 2 := by
      have hsq := Nat.pow_le_pow_left hKX 2
      calc
        r * r = r ^ 2 := by ring
        _ <= (K * X) ^ 2 := hsq
        _ = K ^ 2 * X ^ 2 := by ring
    have h2 : K ^ 2 * X ^ 2 <= K ^ 2 * r :=
      Nat.mul_le_mul_left (K ^ 2) hX
    have h3 : r * r <= K ^ 2 * r := le_trans h1 h2
    have h4 : r * r <= r * K ^ 2 := by
      simpa [Nat.mul_comm] using h3
    exact Nat.le_of_mul_le_mul_left h4 (by omega : 0 < r)
  have hd2 : d ^ 2 <= omega ^ 2 := Nat.pow_le_pow_left hωd 2
  have hdC : d ^ 2 <= C_lat := le_trans hd2 hC
  have hKd : K * d ^ 2 <= W_cop := by
    have h1 : K * d ^ 2 <= K * C_lat := Nat.mul_le_mul_left K hdC
    exact le_trans h1 hW
  have hKdSq : (K * d ^ 2) ^ 2 <= W_cop ^ 2 :=
    Nat.pow_le_pow_left hKd 2
  have hKdEq : (K * d ^ 2) ^ 2 = K ^ 2 * d ^ 4 := by ring
  have hKdR : K ^ 2 * d ^ 4 <= W_cop ^ 2 := by
    rw [hKdEq] at hKdSq
    exact hKdSq
  have hd4 : d ^ 4 >= 16 := by
    have hsq : 2 ^ 2 <= d ^ 2 := Nat.pow_le_pow_left hd 2
    have h4 : (2 ^ 2) ^ 2 <= (d ^ 2) ^ 2 := Nat.pow_le_pow_left hsq 2
    have h4num : 16 <= (d ^ 2) ^ 2 := by
      norm_num at h4 ⊢
      exact h4
    have hEq : (d ^ 2) ^ 2 = d ^ 4 := by ring
    rwa [hEq] at h4num
  have h1 : d ^ 4 * r <= W_cop ^ 2 := by
    have h := Nat.mul_le_mul_right (d ^ 4) hK2
    have hEqL : d ^ 4 * r = r * d ^ 4 := by ring
    rw [hEqL]
    exact le_trans h hKdR
  have h2 : 16 * r <= W_cop ^ 2 := by
    have h := Nat.mul_le_mul_right r hd4
    exact le_trans h h1
  have h3 : r <= W_cop ^ 2 := by
    have hrr : r <= 16 * r := by
      have h := Nat.mul_le_mul_right r (by omega : 1 <= 16)
      simpa using h
    exact le_trans hrr h2
  exact ⟨h1, h2, h3⟩

/-- Alias `main` for `ECDLP.R1142.H3` (completes the R1142 main chain). -/
theorem main (r d omega X C_lat K W_cop : Nat)
    (hr : 1 <= r)
    (hd : 2 <= d)
    (hωd : d <= omega)
    (hC : omega ^ 2 <= C_lat)
    (hX : X ^ 2 <= r)
    (hKX : r <= K * X)
    (hW : K * C_lat <= W_cop) :
    d ^ 4 * r <= W_cop ^ 2 ∧
      16 * r <= W_cop ^ 2 ∧
      r <= W_cop ^ 2 :=
  H3 r d omega X C_lat K W_cop hr hd hωd hC hX hKX hW

end R1142
end ECDLP
