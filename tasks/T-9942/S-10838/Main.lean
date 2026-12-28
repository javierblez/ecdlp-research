import Mathlib

namespace ECDLP.R1089

/-- Huff curve `H_{a,b} : a*x*(y^2 - 1) = b*y*(x^2 - 1)`. -/
def OnHuff {K : Type*} [Field K] (a b x y : K) : Prop :=
  a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1)

/-- The Weierstrass model `W_{a,b} : v^2 = u*(u + a^2)*(u + b^2)`. -/
def OnWeierHuff {K : Type*} [Field K] (a b u v : K) : Prop :=
  v ^ 2 = u * (u + a ^ 2) * (u + b ^ 2)

/-- Forward map, u-coordinate. -/
def huffToWU {K : Type*} [Field K] (a b x y : K) : K := a * b / (x * y)

/-- Forward map, v-coordinate. -/
def huffToWV {K : Type*} [Field K] (a b x y : K) : K :=
  a * b * (a ^ 2 - b ^ 2) / (a * x - b * y)

/-- Backward map, x-coordinate. -/
def wToHuffX {K : Type*} [Field K] (a b u v : K) : K := b * (u + a ^ 2) / v

/-- Backward map, y-coordinate. -/
def wToHuffY {K : Type*} [Field K] (a b u v : K) : K := a * (u + b ^ 2) / v

/-- Forward curve soundness away from `x = 0`, `y = 0`, `a*x = b*y`. -/
theorem forward_sound {K : Type*} [Field K] (a b x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hd : a * x - b * y ≠ 0)
    (h : OnHuff a b x y) :
    OnWeierHuff a b (huffToWU a b x y) (huffToWV a b x y) := by
  unfold OnHuff at h
  unfold OnWeierHuff huffToWU huffToWV
  field_simp
  linear_combination
    (a ^ 2 * b ^ 2 * (a ^ 3 * x ^ 2 * y + a ^ 2 * b * x - a * b ^ 2 * y
      - b ^ 3 * x * y ^ 2)) * h

/-- Backward curve soundness away from `v = 0`. -/
theorem backward_sound {K : Type*} [Field K] (a b u v : K)
    (hv : v ≠ 0) (h : OnWeierHuff a b u v) :
    OnHuff a b (wToHuffX a b u v) (wToHuffY a b u v) := by
  unfold OnWeierHuff at h
  unfold OnHuff wToHuffX wToHuffY
  field_simp
  linear_combination (-(a * b * (a ^ 2 - b ^ 2))) * h

/-- Forward-then-backward roundtrip is the identity on the Huff side,
away from the exceptional locus `x = 0`, `y = 0`, `a*x = b*y`,
`a = 0`, `b = 0`, `a^2 = b^2`. -/
theorem roundtrip_huff {K : Type*} [Field K] (a b x y : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - b ^ 2 ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (_hd : a * x - b * y ≠ 0)
    (h : OnHuff a b x y) :
    wToHuffX a b (huffToWU a b x y) (huffToWV a b x y) = x ∧
    wToHuffY a b (huffToWU a b x y) (huffToWV a b x y) = y := by
  unfold OnHuff at h
  unfold wToHuffX wToHuffY huffToWU huffToWV
  constructor
  · field_simp
    linear_combination (-b) * h
  · field_simp
    linear_combination (-a) * h

/-- Backward-then-forward roundtrip is the identity on the Weierstrass
side, away from `v = 0`, `a = 0`, `b = 0`, `a^2 = b^2` (which with
`OnWeierHuff` also force `u + a^2 ≠ 0` and `u + b^2 ≠ 0`). -/
theorem roundtrip_weier {K : Type*} [Field K] (a b u v : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - b ^ 2 ≠ 0)
    (hv : v ≠ 0) (h : OnWeierHuff a b u v) :
    huffToWU a b (wToHuffX a b u v) (wToHuffY a b u v) = u ∧
    huffToWV a b (wToHuffX a b u v) (wToHuffY a b u v) = v := by
  have hua : u + a ^ 2 ≠ 0 := by
    intro h0
    apply hv
    unfold OnWeierHuff at h
    rw [h0] at h
    simp at h
    exact h
  have hub : u + b ^ 2 ≠ 0 := by
    intro h0
    apply hv
    unfold OnWeierHuff at h
    rw [h0] at h
    simp at h
    exact h
  unfold OnWeierHuff at h
  unfold huffToWU huffToWV wToHuffX wToHuffY
  constructor
  · field_simp
    linear_combination h
  · field_simp
    rw [show u + a ^ 2 - (u + b ^ 2) = a ^ 2 - b ^ 2 by ring, div_self hab]

/-- `H2 K`: the exact two-sided birational equivalence
`H_{a,b} ↔ W_{a,b}` over an arbitrary field `K`, away from the
exceptional loci stated in each clause. -/
def H2 (K : Type*) [Field K] : Prop :=
  (∀ a b x y : K, x ≠ 0 → y ≠ 0 → a * x - b * y ≠ 0 → OnHuff a b x y →
    OnWeierHuff a b (huffToWU a b x y) (huffToWV a b x y)) ∧
  (∀ a b u v : K, v ≠ 0 → OnWeierHuff a b u v →
    OnHuff a b (wToHuffX a b u v) (wToHuffY a b u v)) ∧
  (∀ a b x y : K, a ≠ 0 → b ≠ 0 → a ^ 2 - b ^ 2 ≠ 0 →
    x ≠ 0 → y ≠ 0 → a * x - b * y ≠ 0 → OnHuff a b x y →
    wToHuffX a b (huffToWU a b x y) (huffToWV a b x y) = x ∧
    wToHuffY a b (huffToWU a b x y) (huffToWV a b x y) = y) ∧
  (∀ a b u v : K, a ≠ 0 → b ≠ 0 → a ^ 2 - b ^ 2 ≠ 0 →
    v ≠ 0 → OnWeierHuff a b u v →
    huffToWU a b (wToHuffX a b u v) (wToHuffY a b u v) = u ∧
    huffToWV a b (wToHuffX a b u v) (wToHuffY a b u v) = v)

/-- The two-sided birational equivalence holds over every field. -/
theorem H2_proved (K : Type*) [Field K] : H2 K :=
  ⟨fun a b x y hx hy hd h => forward_sound a b x y hx hy hd h,
   fun a b u v hv h => backward_sound a b u v hv h,
   fun a b x y ha hb hab hx hy hd h =>
     roundtrip_huff a b x y ha hb hab hx hy hd h,
   fun a b u v ha hb hab hv h => roundtrip_weier a b u v ha hb hab hv h⟩

end ECDLP.R1089
