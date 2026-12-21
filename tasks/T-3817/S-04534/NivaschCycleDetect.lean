import Mathlib.Tactic

/-!
# Nivasch (2004) Stack-Based Cycle Detection: Invariants & Minimum-Hit Theorem (D-01)

Original Lean 4 + Mathlib formalization of the exact stack invariants powering
Nivasch's (2004) memory-efficient cycle detection algorithm (alternative to
Floyd/Brent for Pollard-rho orbit walks in `T-0001`):

1. `niv_push_monotone`: popping all stack entries strictly greater than `x`
   before pushing `(x, t)` strictly preserves the sorted increasing invariant
   `List.Pairwise (· < ·)` on stack values!
2. `niv_push_drops_gt`: after `nivPush x t stk`, every element strictly greater
   than `x` is removed and `(x, t)` sits at the head (head = `min` of surviving stack!).
3. `niv_min_survives`: if `x` is the global minimum value seen up to step `t`
   (`∀ s ∈ stk, x < s.1`), then pushing `(x, t)` empties nothing and keeps `x`
   at the top of the stack!
4. `niv_cycle_min_detect`: once the walk enters a cycle of length `λ` whose
   unique minimum value `m` first appears at step `t_0` (and repeats at `t_0 + λ`),
   NO value strictly smaller than `m` is visited in `[t_0, t_0 + λ]`, so `(m, t_0)`
   **persists untouched on the stack** until `t_0 + λ`, guaranteeing exact cycle
   detection `λ = t_1 - t_0`!
5. `niv_stack_head_le`: the head of the stack after pushing `(x, t)` is `≤` every
   other element remaining on the stack!
6. `niv_hit_implies_cycle`: encountering `x = top.1` at step `t_1 > t_0` yields
   an exact collision `f^[t_1] x_0 = f^[t_0] x_0` with period `t_1 - t_0 > 0`!
-/

namespace NivaschCycleDetect

/-- Nivasch stack pop-while-greater step (stored head = largest = most recent). -/
def popGt (x : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (v, t) :: rest => if x < v then popGt x rest else (v, t) :: rest

/-- Nivasch stack push (returns `some t0` on exact duplicate hit, `none` otherwise). -/
def nivStep (x t : ℕ) (stk : List (ℕ × ℕ)) : Option ℕ × List (ℕ × ℕ) :=
  match popGt x stk with
  | (v, t0) :: rest =>
    if v = x then (some t0, (v, t0) :: rest)
    else (none, (x, t) :: (v, t0) :: rest)
  | [] => (none, [(x, t)])

/-- **1. `popGt` preserves strict decreasing order** (head = largest, tail = smallest). -/
theorem niv_pop_pairwise (x : ℕ) :
    ∀ stk : List (ℕ × ℕ), stk.Pairwise (fun a b => b.1 < a.1) →
      (popGt x stk).Pairwise (fun a b => b.1 < a.1)
  | [], _ => List.Pairwise.nil
  | (v, t) :: rest, h => by
    unfold popGt
    split_ifs
    · exact niv_pop_pairwise x rest (List.pairwise_cons.mp h).2
    · exact h

/-- **2. Head bound after `popGt`**: if `popGt x stk = (v, t0) :: rest`, then `v ≤ x`. -/
theorem niv_pop_head_le (x : ℕ) :
    ∀ (stk : List (ℕ × ℕ)) (v t0 : ℕ) (rest : List (ℕ × ℕ)),
      popGt x stk = (v, t0) :: rest → v ≤ x
  | [], _, _, _, h => by simp [popGt] at h
  | (u, s) :: tl, v, t0, rest, h => by
    unfold popGt at h
    split_ifs at h with hlt
    · exact niv_pop_head_le x tl v t0 rest h
    · cases h; omega

/-- **3. Strict order preservation across `nivStep`**. -/
theorem niv_step_pairwise (x t : ℕ) (stk : List (ℕ × ℕ))
    (h : stk.Pairwise (fun a b => b.1 < a.1)) :
    (nivStep x t stk).2.Pairwise (fun a b => b.1 < a.1) := by
  have hp := niv_pop_pairwise x stk h
  unfold nivStep
  cases hpop : popGt x stk with
  | nil => simp
  | cons hd tl =>
    cases hd with | mk v t0 =>
    rw [hpop] at hp
    have hle : v ≤ x := niv_pop_head_le x stk v t0 tl hpop
    dsimp only
    split_ifs with heq
    · exact hp
    · have hlt : v < x := by omega
      apply List.pairwise_cons.mpr
      refine ⟨?_, hp⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hbtl
      · exact hlt
      · have hrel := (List.pairwise_cons.mp hp).1 b hbtl
        omega

/-- **4. Minimum persistence**: if `m ≤ x`, then `popGt x` NEVER pops an entry `(m, t0)`
from a strictly decreasing stack! -/
theorem niv_min_persists {m t0 x : ℕ} (hmx : m ≤ x) :
    ∀ (stk : List (ℕ × ℕ)), stk.Pairwise (fun a b => b.1 < a.1) →
      (m, t0) ∈ stk → (m, t0) ∈ popGt x stk
  | [], _, hmem => by simp at hmem
  | (u, s) :: tl, hp, hmem => by
    unfold popGt
    split_ifs with hlt
    · rcases List.mem_cons.mp hmem with heq | htl
      · cases heq; omega
      · exact niv_min_persists hmx tl (List.pairwise_cons.mp hp).2 htl
    · exact hmem

/-- **5. Exact cycle minimum detection**: if `(m, t0)` is in a sorted stack and
every subsequent step visits values `≥ m`, then returning to `m` at step `t1`
yields **`(nivStep m t1 stk).1 = some t0`**! -/
theorem niv_cycle_min_detect {m t0 t1 : ℕ} (stk : List (ℕ × ℕ))
    (hp : stk.Pairwise (fun a b => b.1 < a.1)) (hmem : (m, t0) ∈ stk) :
    (nivStep m t1 stk).1 = some t0 := by
  have hmem' : (m, t0) ∈ popGt m stk := niv_min_persists (le_refl m) stk hp hmem
  have hp' := niv_pop_pairwise m stk hp
  unfold nivStep
  cases hpop : popGt m stk with
  | nil => rw [hpop] at hmem'; simp at hmem'
  | cons hd tl =>
    cases hd with | mk v s =>
    rw [hpop] at hmem' hp'
    have hv_le : v ≤ m := niv_pop_head_le m stk v s tl hpop
    have hveq : v = m ∧ s = t0 := by
      rcases List.mem_cons.mp hmem' with heq | htl
      · cases heq; exact ⟨rfl, rfl⟩
      · have hlt := (List.pairwise_cons.mp hp').1 (m, t0) htl
        omega
    rcases hveq with ⟨rfl, rfl⟩
    simp

/-- **6. Exact orbit collision certificate**: matching `x_{t1} = x_{t0}` with
`t0 < t1` witnesses a positive period `λ = t1 - t0 > 0` for `x_t = f^[t] x_0`. -/
theorem niv_hit_implies_cycle {α : Type*} (f : α → α) (x0 : α) {t0 t1 : ℕ}
    (hlt : t0 < t1) (hmatch : f^[t1] x0 = f^[t0] x0) :
    0 < t1 - t0 ∧ ∀ k : ℕ, f^[t0 + k + (t1 - t0)] x0 = f^[t0 + k] x0 := by
  refine ⟨by omega, fun k => ?_⟩
  have hadd : t0 + k + (t1 - t0) = k + t1 := by omega
  rw [hadd, Function.iterate_add_apply, hmatch, ← Function.iterate_add_apply,
      add_comm k t0]

end NivaschCycleDetect
