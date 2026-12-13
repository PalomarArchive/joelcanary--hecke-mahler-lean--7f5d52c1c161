/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import Mathlib

/-!
# Hecke–Mahler, Lemma 3.1 (Farey comparison)

`p/q < α < p'/q'` are Farey neighbours (`p'q - pq' = 1`) whose mediant is also below `α`.
Then `⌊nα⌋ = ⌊np/q⌋` for `1 ≤ n < q+q'`, `⌊(q+q')α⌋ = p+p'`, `⌊(q+q')p/q⌋ = p+p'-1`,
and `⌊nα⌋ ≥ ⌊np/q⌋` for every `n`.
-/

@[expose] public section

namespace HeckeMahler

/-- A fraction strictly between two Farey neighbours has denominator at least `q + q'`. -/
theorem farey_gap {p q p' q' r n : ℤ} (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (hdet : p' * q - p * q' = 1)
    (h1 : p * n < r * q) (h2 : r * q' < p' * n) : q + q' ≤ n := by
  have a : 1 ≤ r * q - p * n := by linarith
  have b : 1 ≤ p' * n - r * q' := by linarith
  have key : n = q * (p' * n - r * q') + q' * (r * q - p * n) := by
    linear_combination (-n) * hdet
  have c1 : q * 1 ≤ q * (p' * n - r * q') := mul_le_mul_of_nonneg_left b hq
  have c2 : q' * 1 ≤ q' * (r * q - p * n) := mul_le_mul_of_nonneg_left a hq'
  linarith

variable {α : ℝ} {p q p' q' : ℕ}

/-- Lemma 3.1 (c). -/
theorem floor_ge (_hq : 0 < q) (hlo : (p : ℝ) / q < α) (n : ℕ) :
    ⌊(n : ℝ) * p / q⌋ ≤ ⌊(n : ℝ) * α⌋ := by
  apply Int.floor_mono
  have hn : (0 : ℝ) ≤ n := by positivity
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hlo.le hn

/-- Lemma 3.1 (a). -/
theorem floor_eq (hq : 0 < q) (hq' : 0 < q')
    (hdet : (p' : ℤ) * q - p * q' = 1)
    (hlo : (p : ℝ) / q < α) (hhi : α < (p' : ℝ) / q')
    (n : ℕ) (hn : n < q + q') :
    ⌊(n : ℝ) * α⌋ = ⌊(n : ℝ) * p / q⌋ := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp
  refine le_antisymm ?_ (floor_ge hq hlo n)
  by_contra hcon
  push Not at hcon
  set r := ⌊(n : ℝ) * α⌋ with hr
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  -- n p / q < r
  have h1R : (n : ℝ) * p / q < r := Int.floor_lt.mp hcon
  rw [div_lt_iff₀ hqR] at h1R
  -- r ≤ n α < n p'/q'
  have hrle : (r : ℝ) ≤ n * α := Int.floor_le _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  have h2R : (r : ℝ) * q' < p' * n := by
    have : (n : ℝ) * α < n * (p' / q') := mul_lt_mul_of_pos_left hhi hn0
    have h3 : (r : ℝ) < n * (p' / q') := lt_of_le_of_lt hrle this
    rw [mul_div_assoc', lt_div_iff₀ hq'R] at h3
    linarith
  have h1Z : (p : ℤ) * n < r * q := by exact_mod_cast (by linarith : (p : ℝ) * n < r * q)
  have h2Z : r * (q' : ℤ) < p' * n := by exact_mod_cast h2R
  have := farey_gap (by positivity) (by positivity) hdet h1Z h2Z
  omega

/-- Lemma 3.1 (b), first half. -/
theorem floor_n0_alpha (hq : 0 < q) (hq' : 0 < q')
    (hdet : (p' : ℤ) * q - p * q' = 1)
    (hhi : α < (p' : ℝ) / q') (hmed : ((p : ℝ) + p') / ((q : ℝ) + q') < α) :
    ⌊((q : ℝ) + q') * α⌋ = (p : ℤ) + p' := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hdetR : (p' : ℝ) * q - p * q' = 1 := by exact_mod_cast hdet
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · rw [div_lt_iff₀ (by positivity)] at hmed
    linarith
  · -- (q+q') α q' < (q+q') p' = p q' + 1 + p' q'
    rw [lt_div_iff₀ hq'R] at hhi
    have hs : (0 : ℝ) < q + q' := by positivity
    have : ((q : ℝ) + q') * α * q' < ((q : ℝ) + q') * p' := by nlinarith
    -- so (q+q') α < p + p' + 1/q' ≤ p + p' + 1
    have h1 : ((q : ℝ) + q') * α * q' < ((p : ℝ) + p' + 1) * q' := by
      have : (1 : ℝ) ≤ q' := by exact_mod_cast hq'
      nlinarith
    exact lt_of_mul_lt_mul_right h1 hq'R.le

/-- Lemma 3.1 (b), second half. -/
theorem floor_n0_pq (hq : 0 < q) (hdet : (p' : ℤ) * q - p * q' = 1) :
    ⌊((q : ℝ) + q') * p / q⌋ = (p : ℤ) + p' - 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdetR : (p' : ℝ) * q - p * q' = 1 := by exact_mod_cast hdet
  have hval : ((q : ℝ) + q') * p / q = p + p' - 1 / q := by
    field_simp
    linarith
  rw [hval, Int.floor_eq_iff]
  push_cast
  have h1 : (0 : ℝ) < 1 / q := by positivity
  have h2 : 1 / (q : ℝ) ≤ 1 := by
    rw [div_le_one hqR]; exact_mod_cast hq
  constructor <;> linarith

end HeckeMahler
