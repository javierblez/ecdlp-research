import Mathlib.Tactic

namespace ECDLP.R387J0

/--
Quartic polynomial `Q5 b u` in `u = x^3` representing the 5th division polynomial
`ψ_5(x)` of a `j = 0` CM elliptic curve `E_b : y^2 = x^3 + b`:
`Q5(b, u) = 5 u^4 + 380 b u^3 - 240 b^2 u^2 - 1600 b^3 u - 256 b^4`.
-/
def Q5 (b u : Int) : Int :=
  5 * u ^ 4 + 380 * b * u ^ 3 - 240 * b ^ 2 * u ^ 2 - 1600 * b ^ 3 * u - 256 * b ^ 4

/--
Main theorem `ECDLP.R387J0.H2`: CM `φ`-invariance of the 5th division polynomial.
Whenever `p ∣ (β^3 - 1)`, we have `p ∣ (Q5 b ((β * x)^3) - Q5 b (x^3))`, establishing
that the CM endomorphism `φ(x, y) = (β x, y)` preserves `ψ_5(x) = Q5(b, x^3)` modulo `p`.
-/
theorem H2 (p β b x : Int) (hβ : p ∣ β ^ 3 - 1) :
    p ∣ Q5 b ((β * x) ^ 3) - Q5 b (x ^ 3) := by
  unfold Q5
  rcases hβ with ⟨k, hk⟩
  refine ⟨k * x ^ 3 *
      (5 * (β ^ 9 + β ^ 6 + β ^ 3 + 1) * x ^ 9 +
       380 * b * (β ^ 6 + β ^ 3 + 1) * x ^ 6 -
       240 * b ^ 2 * (β ^ 3 + 1) * x ^ 3 -
       1600 * b ^ 3), ?_⟩
  linear_combination
    x ^ 3 *
      (5 * (β ^ 9 + β ^ 6 + β ^ 3 + 1) * x ^ 9 +
       380 * b * (β ^ 6 + β ^ 3 + 1) * x ^ 6 -
       240 * b ^ 2 * (β ^ 3 + 1) * x ^ 3 -
       1600 * b ^ 3) * hk

/--
Exact reduction of the classical 5th division polynomial `ψ_5 = ψ_4 * ψ_2^3 - ψ_3^3`
on `E_b : y^2 = x^3 + b` (`a = 0`) to `Q5 b (x^3)`:
with `ψ_2 = 2 y`, `ψ_3 = 3 x (x^3 + 4 b)`, `ψ_4 = 4 y (x^6 + 20 b x^3 - 8 b^2)`,
substituting `y^2 = x^3 + b` yields `ψ_4 * ψ_2^3 - ψ_3^3 = Q5 b (x^3)`.
-/
theorem psi5_eq_Q5_cube (b x y : Int) (hE : y ^ 2 = x ^ 3 + b) :
    (4 * y * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2)) * (2 * y) ^ 3 -
      (3 * x * (x ^ 3 + 4 * b)) ^ 3 = Q5 b (x ^ 3) := by
  unfold Q5
  linear_combination
    32 * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) * (y ^ 2 + x ^ 3 + b) * hE

/--
Generic `CommRing` version of `Q5`: both `φ(x, y) = (β x, y)` and `φ^2(x, y) = (β^2 x, y)`
preserve the curve equation `y^2 = x^3 + b` and leave `Q5(b, x^3)` strictly invariant
whenever `β^3 = 1`.
-/
def Q5Ring {R : Type*} [CommRing R] (b u : R) : R :=
  5 * u ^ 4 + 380 * b * u ^ 3 - 240 * b ^ 2 * u ^ 2 - 1600 * b ^ 3 * u - 256 * b ^ 4

theorem phi_invariance_comm_ring {R : Type*} [CommRing R] (β b x y : R)
    (hβ : β ^ 3 = 1) (hE : y ^ 2 = x ^ 3 + b) :
    y ^ 2 = (β * x) ^ 3 + b ∧
    y ^ 2 = (β ^ 2 * x) ^ 3 + b ∧
    Q5Ring b ((β * x) ^ 3) = Q5Ring b (x ^ 3) ∧
    Q5Ring b ((β ^ 2 * x) ^ 3) = Q5Ring b (x ^ 3) := by
  have h1 : (β * x) ^ 3 = x ^ 3 := by
    calc
      (β * x) ^ 3 = β ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [hβ]
      _ = x ^ 3 := one_mul _
  have h2 : (β ^ 2 * x) ^ 3 = x ^ 3 := by
    calc
      (β ^ 2 * x) ^ 3 = (β ^ 3) ^ 2 * x ^ 3 := by ring
      _ = 1 ^ 2 * x ^ 3 := by rw [hβ]
      _ = x ^ 3 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; exact hE
  · rw [h2]; exact hE
  · rw [h1]
  · rw [h2]

/--
Exact 3-fold CM orbit structure of the roots of `ψ_5(x) = Q5(b, x^3)` over any field `F`
with `2 ≠ 0`, `b ≠ 0`, and a primitive cube root of unity `β` (`β^2 + β + 1 = 0`, `β ≠ 1`):
every root `x` of `Q5Ring b (x^3) = 0` is nonzero, its three CM images
`x`, `β * x`, `β^2 * x` are pairwise distinct, and all three satisfy `Q5Ring b (·^3) = 0`
with the identical cube value `u = x^3`. Thus the 12 roots of `ψ_5(x)` partition into
4 CM orbits of exact size 3 (one per root of the degree-4 polynomial `Q5(b, u)`).
-/
theorem phi_orbit_three_distinct {F : Type*} [Field F] (β b x : F)
    (h2 : (2 : F) ≠ 0)
    (hb : b ≠ 0)
    (hβ_poly : β ^ 2 + β + 1 = 0)
    (hβ_ne1 : β ≠ 1)
    (hroot : Q5Ring b (x ^ 3) = 0) :
    x ≠ 0 ∧
    x ≠ β * x ∧
    x ≠ β ^ 2 * x ∧
    β * x ≠ β ^ 2 * x ∧
    Q5Ring b ((β * x) ^ 3) = 0 ∧
    Q5Ring b ((β ^ 2 * x) ^ 3) = 0 := by
  have hβ3 : β ^ 3 = 1 := by
    linear_combination (β - 1) * hβ_poly
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx] at hroot
    unfold Q5Ring at hroot
    have h256 : (2 : F) ^ 8 * b ^ 4 = 0 := by linear_combination -hroot
    have h28 : (2 : F) ^ 8 ≠ 0 := pow_ne_zero 8 h2
    have hb4 : b ^ 4 ≠ 0 := pow_ne_zero 4 hb
    exact mul_ne_zero h28 hb4 h256
  have hβ0 : β ≠ 0 := by
    intro h0
    have h01 : (0 : F) = 1 := by linear_combination hβ3 - β ^ 2 * h0
    exact zero_ne_one h01
  have hβ2_ne1 : β ^ 2 ≠ 1 := by
    intro hβ2
    have hβ_eq : β = -2 := by linear_combination hβ_poly - hβ2
    have h3 : (3 : F) = 0 := by linear_combination hβ2 - (β - 2) * hβ_eq
    have hβ1 : β = 1 := by linear_combination hβ_eq - h3
    exact hβ_ne1 hβ1
  have h1 : x ≠ β * x := by
    intro h
    have : (1 - β) * x = 0 := by linear_combination h
    have h1β : 1 - β = 0 := (mul_eq_zero.mp this).resolve_right hx0
    exact hβ_ne1 (by linear_combination -h1β)
  have h2_ne : x ≠ β ^ 2 * x := by
    intro h
    have : (1 - β ^ 2) * x = 0 := by linear_combination h
    have h1β2 : 1 - β ^ 2 = 0 := (mul_eq_zero.mp this).resolve_right hx0
    exact hβ2_ne1 (by linear_combination -h1β2)
  have h3_ne : β * x ≠ β ^ 2 * x := by
    intro h
    have : β * (1 - β) * x = 0 := by linear_combination h
    have h1β : 1 - β = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hx0)).resolve_left hβ0
    exact hβ_ne1 (by linear_combination -h1β)
  have hc1 : (β * x) ^ 3 = x ^ 3 := by
    calc
      (β * x) ^ 3 = β ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [hβ3]
      _ = x ^ 3 := one_mul _
  have hc2 : (β ^ 2 * x) ^ 3 = x ^ 3 := by
    calc
      (β ^ 2 * x) ^ 3 = (β ^ 3) ^ 2 * x ^ 3 := by ring
      _ = 1 ^ 2 * x ^ 3 := by rw [hβ3]
      _ = x ^ 3 := by ring
  refine ⟨hx0, h1, h2_ne, h3_ne, ?_, ?_⟩
  · rw [hc1]; exact hroot
  · rw [hc2]; exact hroot

/--
Disjointness of $2$-torsion (`y = 0`, i.e., `x^3 = -b`) and $5$-torsion:
evaluating `Q5(b, -b)` yields `729 * b^4 = 3^6 * b^4`, which is nonzero whenever
`char ≠ 3` and `b ≠ 0`.
-/
theorem Q5_at_two_torsion {R : Type*} [CommRing R] (b : R) :
    Q5Ring b (-b) = 729 * b ^ 4 := by
  unfold Q5Ring
  ring

end ECDLP.R387J0
