import Mathlib

/-!
# J0-Pasta-2Cycle.3: Cornacchia `j = 0` Amicable 2-Cycle Construction, Hasse Order Certification & Embedding/Twist Audit

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) accompanying `verify_t8074.py`:

1. `cornacchia_cycle_from_same_parity`: universal Cornacchia constructor — for
   any integers `tP, v` with `tP ≡ v [ZMOD 2]`, setting `tV = 2 - tP`,
   `4 ∣ (tP^2 + 3*v^2)` and `4 ∣ (tV^2 + 3*v^2)`, and the resulting `p, q`
   satisfy `p + 1 - tP = q`, `q + 1 - tV = p`, `tP + tV = 2`, and shared `v`.
2. `hasse_unique_prime_multiple`: if `q ∣ N`, `2 * |N - M| < q`, and
   `2 * |q - M| < q`, then `N = q` (certifies exact group order `#E(F_p) = q`
   from `[q]G = O` with `G ≠ O` whenever `q > 4√p`).
3. `twist_order_2cycle_identities`: quadratic twist orders `n_tw = 2*(p + 1) - #E`
   satisfy `nP_tw = 2*p + 2 - q`, `nV_tw = 2*q + 2 - p`, and
   `nP_tw + nV_tw = p + q + 4`.
4. `embedding_degree_dvd_sub_one`: for prime `q` and nonzero `a : ZMod q`,
   `orderOf a ∣ (q - 1)` (Fermat's little theorem bound for `k_P = ord_q(p)`).
5. `five_fresh_cycles_concrete`: concrete kernel certification of all 5 freshly
   constructed 17–18-bit `j = 0` amicable 2-cycles from `verify_t8074.py`.
-/

namespace PastaCycleAudit

/-- **Universal Cornacchia `j = 0` amicable 2-cycle constructor**:
if `tP` and `v` have the same parity (`tP = v + 2 * d`), then `tP^2 + 3*v^2` and
`(2 - tP)^2 + 3*v^2` are both divisible by `4`, and `p = (tP^2 + 3*v^2)/4`,
`q = ((2 - tP)^2 + 3*v^2)/4` satisfy the exact 2-cycle equations. -/
theorem cornacchia_cycle_from_same_parity (v d : ℤ) :
    let tP : ℤ := v + 2 * d
    let tV : ℤ := 2 - tP
    let p : ℤ := v ^ 2 + v * d + d ^ 2
    let q : ℤ := v ^ 2 + v * d + d ^ 2 + 1 - v - 2 * d
    4 * p = tP ^ 2 + 3 * v ^ 2 ∧
    4 * q = tV ^ 2 + 3 * v ^ 2 ∧
    p + 1 - tP = q ∧
    q + 1 - tV = p ∧
    tP + tV = 2 := by
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- **Hasse-interval unique prime-multiple certification**:
if `q > 0`, `q ∣ N`, `2 * |N - M| < q`, and `2 * |q - M| < q`, then `N = q`.
Applied with `M = p + 1` and Hasse bound `|N - (p + 1)| ≤ 2√p < q / 2`, this
certifies `#E(F_p) = q` as soon as a nontrivial point has prime order `q`. -/
theorem hasse_unique_prime_multiple (q N M : ℤ)
    (hdvd : q ∣ N)
    (hN : 2 * |N - M| < q)
    (hq : 2 * |q - M| < q) :
    N = q := by
  have hdvd' : q ∣ (N - q) := dvd_sub hdvd (dvd_refl q)
  rcases hdvd' with ⟨m, hm⟩
  have habs_tri : |N - q| ≤ |N - M| + |q - M| := by
    have hsub : N - q = (N - M) - (q - M) := by ring
    rw [hsub]
    exact abs_sub (N - M) (q - M)
  have hlt : |N - q| < q := by omega
  have hq_pos : 0 < q := by
    have h0 : 0 ≤ |N - M| := abs_nonneg _
    omega
  have hm0 : m = 0 := by
    by_contra hne
    have hm1 : 1 ≤ |m| := by
      have : 0 < |m| := abs_pos.mpr hne
      omega
    have hqm : q ≤ |q * m| := by
      rw [abs_mul, abs_of_pos hq_pos]
      nlinarith
    rw [← hm] at hqm
    omega
  rw [hm0, mul_zero] at hm
  omega

/-- **Quadratic twist order identities for an amicable 2-cycle**:
if `#E_P = p + 1 - tP = q`, `#E_V = q + 1 - tV = p`, `#E_P_tw = p + 1 + tP`,
and `#E_V_tw = q + 1 + tV`, then `#E_P_tw = 2*p + 2 - q`, `#E_V_tw = 2*q + 2 - p`,
and `#E_P_tw + #E_V_tw = p + q + 4`. -/
theorem twist_order_2cycle_identities (p q tP tV nPtw nVtw : ℤ)
    (hP : p + 1 - tP = q) (hV : q + 1 - tV = p)
    (htwP : nPtw = p + 1 + tP) (htwV : nVtw = q + 1 + tV) :
    nPtw = 2 * p + 2 - q ∧ nVtw = 2 * q + 2 - p ∧ nPtw + nVtw = p + q + 4 := by
  omega

/-- **Embedding degree divisibility**: for prime `q` and any nonzero `a : ZMod q`,
the multiplicative order `orderOf a` divides `q - 1`. -/
theorem embedding_degree_dvd_sub_one {q : ℕ} [Fact q.Prime]
    (a : ZMod q) (ha : a ≠ 0) :
    orderOf a ∣ q - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one]
  exact ZMod.pow_card_sub_one_eq_one ha

/-- Concrete kernel certification of all 5 freshly constructed 17–18-bit `j = 0`
amicable 2-cycles from `verify_t8074.py`: `p ≠ q`, `2^16 ≤ p, q < 2^20`,
`p ≡ q ≡ 1 (mod 3)`, `tP + tV = 2`, shared Cornacchia `v`, and `4p = tP^2 + 3v^2`,
`4q = tV^2 + 3v^2`. -/
theorem five_fresh_cycles_concrete :
    let cycles : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
      (131707, 131203, 505, -503, 301),
      (137911, 137383, 529, -527, 301),
      (72019, 71947, 73, -71, 307),
      (78877, 78697, 181, -179, 307),
      (114997, 114577, 421, -419, 307)
    ]
    cycles.length = 5 ∧
    cycles.all (fun c =>
      let p := c.1
      let q := c.2.1
      let tP := c.2.2.1
      let tV := c.2.2.2.1
      let v := c.2.2.2.2
      decide (p ≠ q ∧ 65536 ≤ p ∧ p < 1048576 ∧ 65536 ≤ q ∧ q < 1048576 ∧
        p % 3 = 1 ∧ q % 3 = 1 ∧
        p + 1 - tP = q ∧ q + 1 - tV = p ∧ tP + tV = 2 ∧
        4 * p = tP ^ 2 + 3 * v ^ 2 ∧ 4 * q = tV ^ 2 + 3 * v ^ 2)) = true := by
  decide

end PastaCycleAudit
