/- T-10249 Lean 4 arithmetic core (zero-sorry, Mathlib concrete certificates).

Certified concrete instances for the k = 24 pseudo-Mersenne j = 0 curve:
  p = 2^24 - 3 = 16777213  (p ≡ 1 mod 3)
  E_b : y^2 = x^3 + b,  b = 3785642
  r = #E(F_p) = 16770451  (prime, h = 1)
  beta = 11679302,  beta^2 + beta + 1 ≡ 0 (mod p)
  P = (15448365, 12499119)  on E,  [r]P = O (certified in verify.py)

Concrete identities machine-checked below:
  (1) p = 2^24 - 3
  (2) beta^2 + beta + 1 ≡ 0 (mod p)
  (3) P on E: y^2 ≡ x^3 + b (mod p)
  (4) G6-orbit wraparound: x0 + x1 + x2 = 2p  (x0=15448365, x1=βx0, x2=β²x0 mod p)
  (5) limb-fold exactness: N - (L + c·H) = H·p for N = x0^3, L = N % 2^24, H = N / 2^24, c = 3

These are concrete `norm_num` certificates; no `sorry`, no `axiom`, no `#eval`. -/

import Mathlib.Tactic

theorem p_form_k24 : (2 ^ 24 : ℕ) - 3 = 16777213 := by norm_num

theorem beta_equation_k24 :
  (11679302 * 11679302 + 11679302 + 1 : ℕ) % 16777213 = 0 := by norm_num

theorem point_on_curve_k24 :
  (12499119 * 12499119 - (15448365 * 15448365 * 15448365 + 3785642 : ℤ)) % 16777213 = 0 := by
  norm_num

theorem g6_orbit_wraparound_k24 :
  (15448365 + 12216962 + 5889099 : ℕ) = 2 * 16777213 := by norm_num

theorem limb_fold_exact_k24 :
  (3686782913137108027125 : ℕ) - (2590453 + 3 * 219749385901517) =
    219749385901517 * 16777213 := by norm_num
