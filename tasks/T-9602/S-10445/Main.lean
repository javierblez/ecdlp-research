import Mathlib
import Mathlib.Tactic

/-- T-9602 — Forward Vélu 3-isogeny soundness on `j = 0` curves `E_b → E_{-27b}`.

For any field `K` and `b, x, y : K` with `y² = x³ + b` (`OnJ0`) and `x ≠ 0`, the
Vélu 3-isogeny image
  X = (x³ + 4b) / x²,   Y = y(x³ − 8b) / x³
satisfies `Y² = X³ − 27b`, i.e. lies on `E_{-27b}`.

The proof is pure ring algebra:
  Y² = (x³+b)(x³−8b)² / x⁶   and   X³ − 27b = ((x³+4b)³ − 27b·x⁶) / x⁶,
and `(x³+b)(x³−8b)² = (x³+4b)³ − 27b·x⁶` holds over any commutative ring.

Only standard Lean axioms are used; no `sorry`.
-/

def OnJ0 {K : Type*} [Field K] (b x y : K) : Prop := y ^ 2 = x ^ 3 + b

def iso3X {K : Type*} [Field K] (b x : K) : K := (x ^ 3 + 4 * b) / x ^ 2

def iso3Y {K : Type*} [Field K] (b x y : K) : K := y * (x ^ 3 - 8 * b) / x ^ 3

def H1 (K : Type*) [Field K] : Prop :=
  ∀ (b x y : K), OnJ0 b x y → x ≠ 0 → OnJ0 (-27 * b) (iso3X b x) (iso3Y b x y)

--------------------------------------------------------------------------------
-- Forward Vélu 3-isogeny soundness: R979.H1
--------------------------------------------------------------------------------

theorem h1_proof {K : Type*} [Field K] : H1 K := by
  intro b x y hyx hxnz
  have h₁ : y ^ 2 = x ^ 3 + b := hyx
  have h₂ : x ≠ 0 := hxnz
  have h₃ : x ^ 2 ≠ 0 := pow_ne_zero 2 h₂
  have h₄ : x ^ 3 ≠ 0 := pow_ne_zero 3 h₂
  have h₅ : x ^ 6 ≠ 0 := pow_ne_zero 6 h₂

  -- Y² = (x³ + b)(x³ − 8b)² / x⁶, using y² = x³ + b.
  have h₆ : (iso3Y b x y) ^ 2 = ((x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2) / x ^ 6 := by
    calc
      (iso3Y b x y) ^ 2 = (y * (x ^ 3 - 8 * b) / x ^ 3) ^ 2 := rfl
      _ = (y * (x ^ 3 - 8 * b)) ^ 2 / (x ^ 3) ^ 2 := by
        field_simp [h₄]
        <;> ring
      _ = y ^ 2 * (x ^ 3 - 8 * b) ^ 2 / x ^ 6 := by
        ring_nf
        <;> field_simp [h₄]
        <;> ring
      _ = (x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2 / x ^ 6 := by
        rw [h₁]
        <;> ring

  -- X³ = (x³ + 4b)³ / x⁶.
  have h₇ : (iso3X b x) ^ 3 = (x ^ 3 + 4 * b) ^ 3 / x ^ 6 := by
    calc
      (iso3X b x) ^ 3 = ((x ^ 3 + 4 * b) / x ^ 2) ^ 3 := rfl
      _ = (x ^ 3 + 4 * b) ^ 3 / (x ^ 2) ^ 3 := by
        field_simp [h₃]
        <;> ring
      _ = (x ^ 3 + 4 * b) ^ 3 / x ^ 6 := by ring

  -- The key ring identity: (x³ + b)(x³ − 8b)² = (x³ + 4b)³ − 27b·x⁶.
  have h₈ : (x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2 = (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by
    ring

  -- Assemble: Y² = X³ + (−27b), i.e. Y² = X³ − 27b.
  have h₉ : (iso3Y b x y) ^ 2 = (iso3X b x) ^ 3 + (-27 * b) := by
    calc
      (iso3Y b x y) ^ 2 = ((x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2) / x ^ 6 := by rw [h₆]
      _ = ((x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6) / x ^ 6 := by rw [h₈]
      _ = (x ^ 3 + 4 * b) ^ 3 / x ^ 6 + (-27 * b) := by
        field_simp [h₅]
        <;> ring
        <;> simp [neg_mul]
      _ = (iso3X b x) ^ 3 + (-27 * b) := by rw [h₇]

  -- OnJ0 (-27·b) X Y  is exactly  Y² = X³ + (−27b).
  exact h₉
