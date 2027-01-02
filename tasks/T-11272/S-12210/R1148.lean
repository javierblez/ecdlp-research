import Mathlib.Tactic

/-!
# R1148 Step 2: `k`-Tree List-Size and Generic-Collision Work Conservation
(`ECDLP.R1148.H2`)

## Computational model

Consider a Wagner `k`-tree generalized-birthday solver whose leaves are `k`
lists of elliptic-curve group elements (or scalar-tagged group elements) of
size `L` per list.  Building the `k` leaf lists requires at least `k * L`
generic group operations/elements (`W_tree`), because generic group
representations cannot reuse bit-level structure inside a list without
already constructing its `L` entries.

A generic-group algorithm sees opaque group elements and can only perform
group operations and equality tests.  It cannot exploit bit-level target
cancellation across `Q`-dependent leaves: if a linear combination of leaves
involving `Q = [n]P` has nonzero net `Q`-coefficient `B`, then recovering the
target scalar requires either a group collision (equality of opaque group
elements) or an algebraic `k`-sum relation with invertible coefficient `B`
(handled separately in `H1`).  In a generic group without such a collision,
the `k` tree lists must still be generated at cost at least `k * L`, and after
adding extraction overhead `C_ext` the total work obeys
`W_tot >= W_tree + C_ext`.

## Proved conservation

Given natural numbers `r, c, k, L, W_tree, C_ext, W_tot` with
`k * L <= W_tree`, `W_tree + C_ext <= W_tot`, and `r <= c * W_tree^2`,
`H2` proves:

* `k * L <= W_tot` (total list material fits inside total work);
* `r <= c * W_tot^2` (generic work floor transfers to total work);
* `r + c * C_ext^2 <= c * W_tot^2` (extraction overhead is also absorbed).

The statement is purely natural-number algebraic/monotone accounting; the
initial `k*L` and generic `r <= c W_tree^2` bounds are explicit model
hypotheses.  It distinguishes unconstrained `Z/rZ` additive `k`-sums (where
target-independent algebra can find relations) from generic elliptic-curve
`k`-sums with `Q`-dependent leaves (where no bit-level cancellation is
available without a group collision).

Evidence label: **proved** algebraic work conservation (Lean 4, zero `sorry`,
standard axioms only).
-/

namespace ECDLP
namespace R1148

/-- `ECDLP.R1148.H2`: `k`-tree list-size and generic-collision work
conservation. -/
theorem H2 (r c k L W_tree C_ext W_tot : Nat)
    (h_list : k * L ≤ W_tree)
    (h_overhead : W_tree + C_ext ≤ W_tot)
    (h_floor : r ≤ c * W_tree ^ 2) :
    k * L ≤ W_tot ∧
      r ≤ c * W_tot ^ 2 ∧
      r + c * C_ext ^ 2 ≤ c * W_tot ^ 2 := by
  have h_tree_le_tot : W_tree ≤ W_tot := by
    calc
      W_tree ≤ W_tree + C_ext := Nat.le_add_right W_tree C_ext
      _ ≤ W_tot := h_overhead
  have h_list_le_tot : k * L ≤ W_tot := le_trans h_list h_tree_le_tot
  have h_sq : W_tree ^ 2 ≤ W_tot ^ 2 :=
    Nat.pow_le_pow_left h_tree_le_tot 2
  have h_floor_tot : r ≤ c * W_tot ^ 2 :=
    le_trans h_floor (Nat.mul_le_mul_left c h_sq)
  have h_overhead_tot : W_tree + C_ext ≤ W_tot := h_overhead
  have h_sum_sq : (W_tree + C_ext) ^ 2 ≤ W_tot ^ 2 :=
    Nat.pow_le_pow_left h_overhead_tot 2
  have h_mid :
      c * W_tree ^ 2 + c * C_ext ^ 2 ≤ c * (W_tree + C_ext) ^ 2 := by
    calc
      c * W_tree ^ 2 + c * C_ext ^ 2 =
          c * (W_tree ^ 2 + C_ext ^ 2) := by ring
      _ ≤ c * (W_tree ^ 2 + C_ext ^ 2) + c * (2 * W_tree * C_ext) :=
          Nat.le_add_right _ _
      _ = c * (W_tree ^ 2 + 2 * W_tree * C_ext + C_ext ^ 2) := by ring
      _ = c * (W_tree + C_ext) ^ 2 := by ring
  have h_extract :
      r + c * C_ext ^ 2 ≤ c * W_tree ^ 2 + c * C_ext ^ 2 :=
    Nat.add_le_add_right h_floor (c * C_ext ^ 2)
  have h_final :
      r + c * C_ext ^ 2 ≤ c * (W_tree + C_ext) ^ 2 :=
    le_trans h_extract h_mid
  have h_final_tot :
      r + c * C_ext ^ 2 ≤ c * W_tot ^ 2 :=
    le_trans h_final (Nat.mul_le_mul_left c h_sum_sq)
  exact ⟨h_list_le_tot, h_floor_tot, h_final_tot⟩

/-- Total list-size bound alone. -/
theorem H2_list_size (r c k L W_tree C_ext W_tot : Nat)
    (h_list : k * L ≤ W_tree)
    (h_overhead : W_tree + C_ext ≤ W_tot)
    (h_floor : r ≤ c * W_tree ^ 2) :
    k * L ≤ W_tot :=
  (H2 r c k L W_tree C_ext W_tot h_list h_overhead h_floor).1

/-- Generic work-floor transfer alone. -/
theorem H2_floor_transfer (r c k L W_tree C_ext W_tot : Nat)
    (h_list : k * L ≤ W_tree)
    (h_overhead : W_tree + C_ext ≤ W_tot)
    (h_floor : r ≤ c * W_tree ^ 2) :
    r ≤ c * W_tot ^ 2 :=
  (H2 r c k L W_tree C_ext W_tot h_list h_overhead h_floor).2.1

/-- Overhead absorption bound alone. -/
theorem H2_overhead_absorbed (r c k L W_tree C_ext W_tot : Nat)
    (h_list : k * L ≤ W_tree)
    (h_overhead : W_tree + C_ext ≤ W_tot)
    (h_floor : r ≤ c * W_tree ^ 2) :
    r + c * C_ext ^ 2 ≤ c * W_tot ^ 2 :=
  (H2 r c k L W_tree C_ext W_tot h_list h_overhead h_floor).2.2

/-- Root alias `main` for `ECDLP.R1148.H2`. -/
theorem main (r c k L W_tree C_ext W_tot : Nat)
    (h_list : k * L ≤ W_tree)
    (h_overhead : W_tree + C_ext ≤ W_tot)
    (h_floor : r ≤ c * W_tree ^ 2) :
    k * L ≤ W_tot ∧
      r ≤ c * W_tot ^ 2 ∧
      r + c * C_ext ^ 2 ≤ c * W_tot ^ 2 :=
  H2 r c k L W_tree C_ext W_tot h_list h_overhead h_floor

end R1148
end ECDLP
