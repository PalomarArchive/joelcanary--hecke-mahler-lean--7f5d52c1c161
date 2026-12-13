/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import Mathlib
public import HeckeMahler.Series

/-!
# Hecke–Mahler, step 4: Lemma 3.3 (integrality)

`g = F (p/q)` satisfies `g(z) = P(z) + z^p g(z)` because `⌊(n+q)p/q⌋ = ⌊np/q⌋ + p`;
hence `(w^p - 1) g(1/w) = ∑_{i<q} w^(p - ⌊(i+1)p/q⌋)`, an integer when `w = B^u`.
-/

@[expose] public section

namespace HeckeMahler

open Finset

theorem lemma33 {p q : ℕ} (hq : 0 < q) (hpq : q ≤ p) {w : ℝ} (hw : 1 < w) :
    (w ^ p - 1) * F ((p : ℝ) / q) w⁻¹ =
      ∑ i ∈ range q, w ^ (p - ⌊((i : ℝ) + 1) * ((p : ℝ) / q)⌋₊) := by
  set b : ℕ → ℕ := fun n => ⌊((n : ℝ) + 1) * ((p : ℝ) / q)⌋₊ with hbdef
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hr1 : (1 : ℝ) ≤ (p : ℝ) / q := by
    rw [le_div_iff₀ hqR, one_mul]; exact_mod_cast hpq
  have hqp : (q : ℝ) * ((p : ℝ) / q) = p := by field_simp
  have hw0 : w ≠ 0 := by linarith
  have hz0 : 0 ≤ w⁻¹ := inv_nonneg.mpr (by linarith)
  have hz1 : w⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw
  have hbn : ∀ n, n ≤ b n := fun n => by
    simp only [hbdef]; apply Nat.le_floor; nlinarith
  have hper : ∀ n, b (n + q) = b n + p := fun n => by
    simp only [hbdef]
    rw [show (((n + q : ℕ) : ℝ) + 1) * ((p : ℝ) / q) = ((n : ℝ) + 1) * ((p : ℝ) / q) + (p : ℕ) by
      push_cast; linear_combination hqp]
    exact Nat.floor_add_natCast (by positivity) p
  have hle : ∀ i < q, b i ≤ p := fun i hi => by
    have h1 : ((i : ℝ) + 1) * ((p : ℝ) / q) ≤ (q : ℝ) * ((p : ℝ) / q) :=
      mul_le_mul_of_nonneg_right (by have : i + 1 ≤ q := hi; exact_mod_cast this) (by positivity)
    have := Nat.floor_mono (h1.trans hqp.le)
    simpa [hbdef] using this
  have hs := summable_pow_of_ge hz0 hz1 hbn
  have hF : F ((p : ℝ) / q) w⁻¹ = ∑' n, w⁻¹ ^ b n := rfl
  have htail : ∑' i, w⁻¹ ^ b (i + q) = w⁻¹ ^ p * ∑' n, w⁻¹ ^ b n := by
    simp_rw [hper, pow_add]
    rw [hs.tsum_mul_right, mul_comm]
  have hsplit := hs.sum_add_tsum_nat_add q
  rw [htail] at hsplit
  have hterm : ∀ i ∈ range q, w ^ (p - b i) = w ^ p * w⁻¹ ^ b i := fun i hi => by
    have hi' := hle i (mem_range.mp hi)
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hw0), ← pow_add,
      Nat.sub_add_cancel hi']
  rw [sum_congr rfl hterm, ← mul_sum, hF]
  have hwp : w ^ p * w⁻¹ ^ p = 1 := by rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hw0)]
  linear_combination (-(w ^ p)) * hsplit + (∑' n, w⁻¹ ^ b n) * hwp

/-- Lemma 3.3 as stated in the paper: `(B^{up} - 1) g(B^{-u})` is an integer. -/
theorem lemma33_int {p q : ℕ} (hq : 0 < q) (hpq : q ≤ p) {B u : ℕ} (hB : 2 ≤ B) (hu : 1 ≤ u) :
    ∃ k : ℕ, ((B : ℝ) ^ (u * p) - 1) * F ((p : ℝ) / q) ((B : ℝ) ^ u)⁻¹ = k := by
  have hw : (1 : ℝ) < (B : ℝ) ^ u :=
    one_lt_pow₀ (by exact_mod_cast hB) (by omega)
  refine ⟨∑ i ∈ range q, (B ^ u) ^ (p - ⌊((i : ℝ) + 1) * ((p : ℝ) / q)⌋₊), ?_⟩
  rw [pow_mul, lemma33 hq hpq hw]
  norm_cast

end HeckeMahler
