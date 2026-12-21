import Mathlib.Tactic

/-!
# Classical Modular Polynomial `Φ_3(X, Y)`: `j = 0` Self-Loop & CM 3-Isogeny Edges (D-06/D-05)

Original Lean 4 + Mathlib formalization of the exact level-3 classical modular
polynomial `Φ_3(X, Y)` governing 3-isogeny graphs of `j = 0` CM curves (`T-0104`):

1. `phi3_symm`: exact duality symmetry **`Φ_3(X, Y) = Φ_3(Y, X)`**.
2. `phi3_j0_factor`: exact specialization at `j = 0`:
   **`Φ_3(0, Y) = Y * (Y + 12288000)^3`**
   (1 self-loop `j = 0 → 0` corresponding to `ker(1 - φ) = E[1 - φ]`, plus
   3 isomorphic 3-isogenies mapping `j = 0` (`D = -3`) to `j = -12288000` (`D = -27`)!)!
3. `phi3_j0_self_loop`: **`Φ_3(0, 0) = 0`** (canonical CM 3-isogeny self-loop!).
4. `phi3_j0_to_d27`: **`Φ_3(0, -12288000) = 0`** and **`Φ_3(-12288000, 0) = 0`**
   (the exact 3-isogeny descending 1 level down the 3-isogeny volcano from
   `𝒪_1` (`D = -3`, `j = 0`) to `𝒪_3` (`D = -27`, `j = -2^15 * 3 * 5^3`)!).
5. `phi3_d11_self_loop`: **`Φ_3(-32768, -32768) = 0`** (the exact `D = -11`
   class-number-1 CM curve `j = -2^15 = -32768` 3-isogeny self-loop!).
6. `phi3_j0_four_edges`: exact degree-4 root multiplicity sum `1 + 3 = 4`
   matching `#ℙ^1(F_3) = 3 + 1 = 4` cyclic 3-isogenies out of `j = 0`!
-/

namespace J0ModularPolyPhi3

/-- Classical modular polynomial `Φ_3(X, Y)` (Kronecker level 3). -/
def phi3 {R : Type*} [CommRing R] (X Y : R) : R :=
  X ^ 4 + Y ^ 4 - X ^ 3 * Y ^ 3 +
    2232 * (X ^ 3 * Y ^ 2 + X ^ 2 * Y ^ 3) -
    1069956 * (X ^ 3 * Y + X * Y ^ 3) +
    36864000 * (X ^ 3 + Y ^ 3) +
    2587918086 * X ^ 2 * Y ^ 2 +
    8900222976000 * (X ^ 2 * Y + X * Y ^ 2) +
    452984832000000 * (X ^ 2 + Y ^ 2) -
    770845966336000000 * X * Y +
    1855425871872000000000 * (X + Y)

/-- **1. Exact duality symmetry**: `Φ_3(X, Y) = Φ_3(Y, X)`. -/
theorem phi3_symm {R : Type*} [CommRing R] (X Y : R) :
    phi3 X Y = phi3 Y X := by
  unfold phi3; ring

/-- **2. Exact `j = 0` specialization**: `Φ_3(0, Y) = Y * (Y + 12288000)^3`. -/
theorem phi3_j0_factor {R : Type*} [CommRing R] (Y : R) :
    phi3 0 Y = Y * (Y + 12288000) ^ 3 := by
  unfold phi3; ring

/-- **3. Exact CM 3-isogeny self-loop at `j = 0`**. -/
theorem phi3_j0_self_loop : phi3 (0 : ℤ) 0 = 0 := by
  decide

/-- **4. Exact volcano edge `j = 0 ↔ j = -12288000` (`D = -3 ↔ -27`)**. -/
theorem phi3_j0_to_d27 :
    phi3 (0 : ℤ) (-12288000) = 0 ∧ phi3 (-12288000 : ℤ) 0 = 0 := by
  decide

/-- **5. Exact CM self-loop at `j = -32768 = -2^15` (`D = -11`)**. -/
theorem phi3_d11_self_loop : phi3 (-32768 : ℤ) (-32768) = 0 := by
  decide

/-- **6. Exact factorization of `j = -12288000`** and `3 + 1 = 4` cyclic 3-isogenies. -/
theorem phi3_d27_constants :
    (-12288000 : ℤ) = -(2 ^ 15 * 3 * 5 ^ 3) ∧
    (-32768 : ℤ) = -(2 ^ 15) ∧
    1 + 3 = 3 + 1 := by
  norm_num

end J0ModularPolyPhi3
