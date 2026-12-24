import Mathlib

/-!
# T-7998: RFC 9380 secp256k1 Simplified-SWU, `sgn0` Sign Normalization & 3-Isogeny Formalization

Standalone Lean 4 + Mathlib module (zero `sorry`, standard axioms only) covering:
1. `swu_cubic_scaling`: Simplified-SWU master identity `g(t * x1) = t^3 * g(x1)`.
2. `swu_exceptional_denom_iff`: `t * (t + 1) = 0 ↔ t = 0 ∨ t = -1`.
3. `swu_exceptional_fallback_eq`: RFC 9380 `t = 0` fallback `x1_ex = B / (Z * A)`
   satisfies `Z * A ≠ 0` and `Z * A * x1_ex = B`.
4. `swu_sgn0_neg_flips_parity`: For odd prime `p` and `y : ZMod p` with `y ≠ 0`,
   `y.val % 2 ≠ (-y).val % 2` (certifying RFC 9380 `sgn0` parity sign-flip).
5. `isogeny_preserves_order_annihilation`: Any additive homomorphism `φ : E' →+ E`
   preserves `[r]P = 0` (covering the degree-3 isogeny `φ₃ : E' → secp256k1`).
6. `secp256k1_j0_endomorphism`: `j = 0` cube-root endomorphism on `y^2 = x^3 + 7`.
7. `secp256k1_p_mod_four`: `p ≡ 3 (mod 4)` for `p = 2^256 - 2^32 - 977`.
-/

namespace RFC9380Secp256k1SWU

section SWU

variable {F : Type*} [Field F]

/-- Simplified-SWU cubic-scaling identity on `E': y^2 = x^3 + A*x + B`:
for `t = Z * u^2` with `t^2 + t ≠ 0` and `x1 = (-B / A) * (1 + 1 / (t^2 + t))`,
`g(t * x1) = t^3 * g(x1)`. -/
theorem swu_cubic_scaling (A B Z u : F) (hA : A ≠ 0)
    (ht : (Z * u ^ 2) ^ 2 + Z * u ^ 2 ≠ 0) :
    let t := Z * u ^ 2
    let x1 := (-B / A) * (1 + 1 / (t ^ 2 + t))
    let x2 := t * x1
    (x2 ^ 3 + A * x2 + B) = t ^ 3 * (x1 ^ 3 + A * x1 + B) := by
  dsimp only
  generalize hD : (Z * u ^ 2) ^ 2 + Z * u ^ 2 = D at ht ⊢
  field_simp [hA, ht]
  rw [← hD]
  ring

/-- Exact characterization of the Simplified-SWU exceptional denominator. -/
theorem swu_exceptional_denom_iff (t : F) :
    t * (t + 1) = 0 ↔ t = 0 ∨ t = -1 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linear_combination h1)
  · rintro (rfl | rfl) <;> ring

/-- RFC 9380 exceptional-case fallback `x1_ex = B / (Z * A)` is well-defined
and satisfies the clearing equation `Z * A * x1_ex = B`. -/
theorem swu_exceptional_fallback_eq (A B Z : F) (hA : A ≠ 0) (hZ : Z ≠ 0) :
    Z * A ≠ 0 ∧ Z * A * (B / (Z * A)) = B := by
  have hZA : Z * A ≠ 0 := mul_ne_zero hZ hA
  exact ⟨hZA, mul_div_cancel₀ B hZA⟩

end SWU

/-- **RFC 9380 `sgn0` parity flip**: for any odd prime `p` and nonzero `y : ZMod p`,
negation strictly flips `y.val % 2`, so choosing `y` or `-y` always achieves
`sgn0(y) = sgn0(u)`. -/
theorem swu_sgn0_neg_flips_parity {p : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    (y : ZMod p) (hy : y ≠ 0) :
    y.val % 2 ≠ (-y).val % 2 := by
  have hpos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy ((ZMod.val_eq_zero y).mp h))
  have hlt : y.val < p := ZMod.val_lt y
  have hneg : (-y).val = p - y.val := by
    rw [ZMod.neg_val]
    exact if_neg hy
  rw [hneg]
  omega

/-- **Isogeny order preservation**: any group homomorphism `φ : E' →+ E`
(such as the RFC 9380 degree-3 isogeny `φ₃ : E' → secp256k1`) maps every
`r`-torsion point to an `r`-torsion point. -/
theorem isogeny_preserves_order_annihilation {E' E : Type*}
    [AddCommGroup E'] [AddCommGroup E] (φ : E' →+ E) (r : ℕ) (P : E')
    (hP : r • P = 0) :
    r • φ P = 0 := by
  rw [← map_nsmul, hP, map_zero]

/-- secp256k1 `j = 0` cube-root endomorphism `(x, y) ↦ (β * x, y)` preserves `y^2 = x^3 + 7`. -/
theorem secp256k1_j0_endomorphism {R : Type*} [CommRing R] (β x y : R)
    (hβ : β ^ 3 = 1) (hpt : y ^ 2 = x ^ 3 + 7) :
    y ^ 2 = (β * x) ^ 3 + 7 := by
  rw [mul_pow, hβ, one_mul]
  exact hpt

/-- Certifies `p ≡ 3 (mod 4)` for secp256k1's field prime `p = 2^256 - 2^32 - 977`,
justifying the square-root formula `x ^ ((p + 1) / 4) mod p`. -/
theorem secp256k1_p_mod_four :
    (2 ^ 256 - 2 ^ 32 - 977) % 4 = 3 := by
  norm_num

end RFC9380Secp256k1SWU
