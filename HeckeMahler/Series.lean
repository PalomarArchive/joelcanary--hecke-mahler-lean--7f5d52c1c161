/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import Mathlib
public import HeckeMahler.Farey

/-!
# Hecke–Mahler, step 3: the series and Lemma 3.2

`F x z = ∑_{n ≥ 1} z ^ ⌊n x⌋` (here `f_α = F α`, `g = F (p/q)`), and
`(1 - z) z^m ≤ |D(z)| ≤ z^m / (1 - z)` with `D = F α - F (p/q)`, `m = p + p' - 1`.
-/

@[expose] public section

namespace HeckeMahler

open Finset

theorem step_le {e : ℕ → ℕ} (he : ∀ n, e n + 1 ≤ e (n + 1)) (n k : ℕ) :
    e n + k ≤ e (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := he (n + k)
    show e n + (k + 1) ≤ e (n + k + 1)
    omega

theorem summable_pow_of_ge {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) {e : ℕ → ℕ}
    (he : ∀ n, n ≤ e n) : Summable (fun n => z ^ e n) :=
  Summable.of_nonneg_of_le (fun _ => pow_nonneg hz0 _)
    (fun n => pow_le_pow_of_le_one hz0 hz1.le (he n)) (summable_geometric_of_lt_one hz0 hz1)

theorem tsum_pow_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) {e : ℕ → ℕ}
    (he : ∀ n, e n + 1 ≤ e (n + 1)) : ∑' n, z ^ e n ≤ z ^ e 0 / (1 - z) := by
  have hge : ∀ n, e 0 + n ≤ e n := fun n => by simpa using step_le he 0 n
  have hgeo := summable_geometric_of_lt_one hz0 hz1
  have hle : ∀ n, z ^ e n ≤ z ^ e 0 * z ^ n := fun n => by
    rw [← pow_add]; exact pow_le_pow_of_le_one hz0 hz1.le (hge n)
  have hs1 : Summable (fun n => z ^ e n) :=
    summable_pow_of_ge hz0 hz1 (fun n => le_trans (Nat.le_add_left n (e 0)) (hge n))
  calc ∑' n, z ^ e n ≤ ∑' n : ℕ, z ^ e 0 * z ^ n :=
        Summable.tsum_le_tsum hle hs1 (hgeo.mul_left _)
    _ = z ^ e 0 / (1 - z) := by
        rw [Summable.tsum_mul_left _ hgeo, tsum_geometric_of_lt_one hz0 hz1, div_eq_mul_inv]

/-- Abstract form of Lemma 3.2: exponent sequences that agree before `N` and differ by one at `N`. -/
theorem gap_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) {a b : ℕ → ℕ} (N : ℕ)
    (hba : ∀ n, b n ≤ a n) (hb : ∀ n, b n + 1 ≤ b (n + 1))
    (heq : ∀ n < N, a n = b n) (hN : a N = b N + 1) :
    0 ≤ ∑' n, z ^ b n - ∑' n, z ^ a n ∧
    (1 - z) * z ^ b N ≤ ∑' n, z ^ b n - ∑' n, z ^ a n ∧
    ∑' n, z ^ b n - ∑' n, z ^ a n ≤ z ^ b N / (1 - z) := by
  have hbn : ∀ n, n ≤ b n := fun n => by
    have := step_le hb 0 n; simp at this; omega
  have hsb := summable_pow_of_ge hz0 hz1 hbn
  have hsa := summable_pow_of_ge hz0 hz1 (fun n => le_trans (hbn n) (hba n))
  have hst : Summable (fun n => z ^ b n - z ^ a n) := hsb.sub hsa
  have ht0 : ∀ n, 0 ≤ z ^ b n - z ^ a n := fun n =>
    sub_nonneg.mpr (pow_le_pow_of_le_one hz0 hz1.le (hba n))
  rw [← hsb.tsum_sub hsa]
  refine ⟨tsum_nonneg ht0, ?_, ?_⟩
  · have h := Summable.le_tsum hst N (fun j _ => ht0 j)
    rw [hN, pow_succ] at h
    calc (1 - z) * z ^ b N = z ^ b N - z ^ b N * z := by ring
      _ ≤ _ := h
  · rw [← hst.sum_add_tsum_nat_add N]
    have hzero : ∑ i ∈ range N, (z ^ b i - z ^ a i) = 0 :=
      sum_eq_zero (fun i hi => by rw [heq i (mem_range.mp hi), sub_self])
    rw [hzero, zero_add]
    have hsN : Summable (fun i => z ^ b (i + N)) := (summable_nat_add_iff N).mpr hsb
    have hsN' : Summable (fun i => z ^ b (i + N) - z ^ a (i + N)) :=
      (summable_nat_add_iff N).mpr hst
    calc ∑' i, (z ^ b (i + N) - z ^ a (i + N)) ≤ ∑' i, z ^ b (i + N) :=
          Summable.tsum_le_tsum (fun i => by linarith [pow_nonneg hz0 (a (i + N))]) hsN' hsN
      _ ≤ z ^ b (0 + N) / (1 - z) :=
          tsum_pow_le hz0 hz1 (e := fun i => b (i + N)) (fun i => by
            show b (i + N) + 1 ≤ b (i + 1 + N)
            have := hb (i + N)
            rw [show i + 1 + N = i + N + 1 by omega]
            exact this)
      _ = z ^ b N / (1 - z) := by rw [zero_add]

/-- `F x z = ∑_{n ≥ 1} z ^ ⌊n x⌋`. -/
noncomputable def F (x z : ℝ) : ℝ := ∑' n : ℕ, z ^ ⌊((n : ℝ) + 1) * x⌋₊

theorem natFloor_cast {x : ℝ} (hx : 0 ≤ x) : ((⌊x⌋₊ : ℕ) : ℤ) = ⌊x⌋ := by
  rw [eq_comm, Int.floor_eq_iff]; push_cast
  exact ⟨Nat.floor_le hx, Nat.lt_floor_add_one x⟩

variable {α : ℝ} {p q p' q' : ℕ}

/-- Lemma 3.2. With `D = F α - F (p/q)` and `m = p + p' - 1`:
`0 ≤ -D`, `(1 - z) z^m ≤ -D` and `-D ≤ z^m / (1 - z)`. -/
theorem lemma32 (hq : 0 < q) (hq' : 0 < q') (hdet : (p' : ℤ) * q - p * q' = 1)
    (hlo : (p : ℝ) / q < α) (hhi : α < (p' : ℝ) / q')
    (hmed : ((p : ℝ) + p') / ((q : ℝ) + q') < α) (hpq : q ≤ p)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ F ((p : ℝ) / q) z - F α z ∧
    (1 - z) * z ^ (p + p' - 1) ≤ F ((p : ℝ) / q) z - F α z ∧
    F ((p : ℝ) / q) z - F α z ≤ z ^ (p + p' - 1) / (1 - z) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hr1 : (1 : ℝ) ≤ (p : ℝ) / q := by
    rw [le_div_iff₀ hqR, one_mul]; exact_mod_cast hpq
  have hα0 : (0 : ℝ) ≤ α := by linarith
  have hp1 : 1 ≤ p := le_trans hq hpq
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = q + q' := ⟨q + q' - 1, by omega⟩
  have hNR : (N : ℝ) + 1 = (q : ℝ) + q' := by exact_mod_cast hN
  have hba : ∀ n : ℕ, ⌊((n : ℝ) + 1) * ((p : ℝ) / q)⌋₊ ≤ ⌊((n : ℝ) + 1) * α⌋₊ := fun n =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left hlo.le (by positivity))
  have hbs : ∀ n : ℕ, ⌊((n : ℝ) + 1) * ((p : ℝ) / q)⌋₊ + 1 ≤
      ⌊(((n + 1 : ℕ) : ℝ) + 1) * ((p : ℝ) / q)⌋₊ := by
    intro n
    rw [← Nat.floor_add_one (show (0 : ℝ) ≤ ((n : ℝ) + 1) * ((p : ℝ) / q) by positivity)]
    apply Nat.floor_mono
    push_cast
    nlinarith
  have heq : ∀ n < N, ⌊((n : ℝ) + 1) * α⌋₊ = ⌊((n : ℝ) + 1) * ((p : ℝ) / q)⌋₊ := by
    intro n hn
    have h1 := floor_eq hq hq' hdet hlo hhi (n + 1) (by omega)
    push_cast at h1
    rw [← mul_div_assoc]
    have h2 := natFloor_cast (x := ((n : ℝ) + 1) * α) (by positivity)
    have h3 := natFloor_cast (x := ((n : ℝ) + 1) * p / q) (by positivity)
    rw [h1, ← h3] at h2
    exact_mod_cast h2
  have hbN : ⌊((N : ℝ) + 1) * ((p : ℝ) / q)⌋₊ = p + p' - 1 := by
    rw [hNR, ← mul_div_assoc]
    have h1 := floor_n0_pq (q' := q') hq hdet
    have h2 := natFloor_cast (x := ((q : ℝ) + q') * p / q) (by positivity)
    rw [h1] at h2
    omega
  have haN : ⌊((N : ℝ) + 1) * α⌋₊ = p + p' := by
    rw [hNR]
    have h1 := floor_n0_alpha hq hq' hdet hhi hmed
    have h2 := natFloor_cast (x := ((q : ℝ) + q') * α) (by positivity)
    rw [h1] at h2
    omega
  have hN' : ⌊((N : ℝ) + 1) * α⌋₊ = ⌊((N : ℝ) + 1) * ((p : ℝ) / q)⌋₊ + 1 := by
    rw [haN, hbN]; omega
  have key := gap_bounds hz0 hz1 (a := fun n => ⌊((n : ℝ) + 1) * α⌋₊)
    (b := fun n => ⌊((n : ℝ) + 1) * ((p : ℝ) / q)⌋₊) N hba hbs heq hN'
  rw [hbN] at key
  exact key

end HeckeMahler
