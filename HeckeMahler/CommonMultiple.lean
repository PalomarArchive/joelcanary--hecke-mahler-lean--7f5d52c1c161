/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import Mathlib

/-!
# Hecke–Mahler, step 5: a small common multiple

With `X = B^p`, `S = 1 + X + ⋯ + X^t`, `T = 1 + X + ⋯ + X^(t-1)`, the number
`L = (X^t - 1) S = T (X^(t+1) - 1)` is a common multiple of `X^t - 1` and `X^(t+1) - 1`
(it is their lcm, but we never need that) and `L < 2 X^(2t)`.
-/

@[expose] public section

namespace HeckeMahler

open Finset

theorem common_multiple (X t : ℕ) (hX : 2 ≤ X) :
    ((X : ℝ) ^ t - 1) * ((∑ i ∈ range (t + 1), X ^ i : ℕ) : ℝ) =
      ((∑ i ∈ range t, X ^ i : ℕ) : ℝ) * ((X : ℝ) ^ (t + 1) - 1) ∧
    ((X : ℝ) ^ t - 1) * ((∑ i ∈ range (t + 1), X ^ i : ℕ) : ℝ) < 2 * (X : ℝ) ^ (2 * t) := by
  push_cast
  set x : ℝ := (X : ℝ) with hx
  have hx2 : (2 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hX
  have geo : ∀ n, (∑ i ∈ range n, x ^ i) * (x - 1) = x ^ n - 1 := fun n => geom_sum_mul x n
  set S := ∑ i ∈ range (t + 1), x ^ i with hS
  set T := ∑ i ∈ range t, x ^ i with hT
  have gS := geo (t + 1)
  have gT := geo t
  rw [← hS] at gS
  rw [← hT] at gT
  refine ⟨by linear_combination (-S) * gT + T * gS, ?_⟩
  have hxt : 0 < x ^ t := by positivity
  have hS0 : 0 < S := by
    rw [hS, sum_range_succ]
    have : 0 ≤ ∑ i ∈ range t, x ^ i := sum_nonneg (fun i _ => by positivity)
    linarith
  -- S (x - 1) = x^(t+1) - 1 < x · x^t and x ≤ 2 (x - 1), hence S < 2 x^t
  have hSlt : S < 2 * x ^ t := by
    have h1 : S * (x - 1) < x * x ^ t := by rw [gS, pow_succ]; linarith
    nlinarith
  calc (x ^ t - 1) * S ≤ x ^ t * S := by nlinarith
    _ < x ^ t * (2 * x ^ t) := by nlinarith
    _ = 2 * x ^ (2 * t) := by ring

end HeckeMahler
