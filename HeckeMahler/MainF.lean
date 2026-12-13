/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import Mathlib
public import HeckeMahler.SternBrocot
public import HeckeMahler.Series
public import HeckeMahler.Integrality
public import HeckeMahler.CommonMultiple

/-!
# Hecke–Mahler, step 6: the main theorem for `f_α = F α`

If `d₀ + d₁ f_α(B^{-t}) + d₂ f_α(B^{-t-1}) = 0` with integers `dᵢ`, then all `dᵢ = 0`.
-/

@[expose] public section

namespace HeckeMahler

open Finset

set_option maxHeartbeats 1000000 in
theorem main_F {α : ℝ} (hα : Irrational α) (hα1 : 1 < α) {B t : ℕ} (hB : 2 ≤ B) (ht : 1 ≤ t)
    (d₀ d₁ d₂ : ℤ)
    (hrel : (d₀ : ℝ) + d₁ * F α ((B : ℝ) ^ t)⁻¹ + d₂ * F α ((B : ℝ) ^ (t + 1))⁻¹ = 0) :
    d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 0 := by
  -- the two points
  have hBR : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  have hBt : (2 : ℝ) ≤ (B : ℝ) ^ t := le_trans hBR (le_self_pow₀ (by linarith) (by omega))
  have hBt1 : (2 : ℝ) ≤ (B : ℝ) ^ (t + 1) := le_trans hBR (le_self_pow₀ (by linarith) (by omega))
  obtain ⟨z₁, hz₁⟩ : ∃ z : ℝ, z = ((B : ℝ) ^ t)⁻¹ := ⟨_, rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z : ℝ, z = ((B : ℝ) ^ (t + 1))⁻¹ := ⟨_, rfl⟩
  rw [← hz₁, ← hz₂] at hrel
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / 2 := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; norm_num
  have hy1 : y < 1 := by rw [hy]; norm_num
  have hz₁0 : 0 < z₁ := by rw [hz₁]; positivity
  have hz₂0 : 0 < z₂ := by rw [hz₂]; positivity
  have hz₁y : z₁ ≤ y := by rw [hz₁, hy, one_div]; exact inv_anti₀ (by norm_num) hBt
  have hz₂y : z₂ ≤ y := by rw [hz₂, hy, one_div]; exact inv_anti₀ (by norm_num) hBt1
  have hβy : (B : ℝ)⁻¹ ≤ y := by rw [hy, one_div]; exact inv_anti₀ (by norm_num) hBR
  have hβ0 : 0 < (B : ℝ)⁻¹ := by positivity
  have hz₂eq : z₂ = z₁ * (B : ℝ)⁻¹ := by rw [hz₂, hz₁, pow_succ, mul_inv]
  have hz₂z₁ : z₂ ≤ z₁ := by
    rw [hz₂eq]; have : (B : ℝ)⁻¹ ≤ 1 := by linarith
    nlinarith
  -- choice of N
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 * (|(d₁ : ℝ)| + |(d₂ : ℝ)| + 1) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hK0) hy1
  have hKN : K * y ^ N < 1 := by
    have := (lt_div_iff₀ hK0).mp hN
    linarith [mul_comm K (y ^ N)]
  -- a Farey pair with p' - p > N
  obtain ⟨p, q, p', q', hq, hq', hdet, hlo, hhi, hmed, hpq, hpp⟩ :=
    exists_farey_pair hα hα1 (N + 1)
  have hp1 : 1 ≤ p := le_trans hq hpq
  -- Lemma 3.2 at both points
  obtain ⟨hE1n, hE1l, hE1u⟩ :=
    lemma32 hq hq' hdet hlo hhi hmed hpq hz₁0.le (by linarith : z₁ < 1)
  obtain ⟨hE2n, hE2l, hE2u⟩ :=
    lemma32 hq hq' hdet hlo hhi hmed hpq hz₂0.le (by linarith : z₂ < 1)
  -- Lemma 3.3 at both points
  obtain ⟨k₁, hk₁⟩ := lemma33_int hq hpq hB ht
  obtain ⟨k₂, hk₂⟩ := lemma33_int hq hpq hB (by omega : 1 ≤ t + 1)
  rw [← hz₁] at hk₁
  rw [← hz₂] at hk₂
  have e1 : (B : ℝ) ^ (t * p) = ((B : ℝ) ^ p) ^ t := by rw [← pow_mul, mul_comm]
  have e2 : (B : ℝ) ^ ((t + 1) * p) = ((B : ℝ) ^ p) ^ (t + 1) := by rw [← pow_mul, mul_comm]
  rw [e1] at hk₁
  rw [e2] at hk₂
  -- the common multiple
  have hXn : 2 ≤ B ^ p := le_trans hB (Nat.le_self_pow (by omega) B)
  obtain ⟨hcm1, hcm2⟩ := common_multiple (B ^ p) t hXn
  set Sn : ℕ := ∑ i ∈ range (t + 1), (B ^ p) ^ i with hSn
  set Tn : ℕ := ∑ i ∈ range t, (B ^ p) ^ i with hTn
  rw [Nat.cast_pow] at hcm1 hcm2
  -- names
  set m := p + p' - 1 with hm
  have hmN : 2 * p + N ≤ m := by omega
  have hmN' : N ≤ m := by omega
  set g₁ := F ((p : ℝ) / q) z₁ with hg₁
  set g₂ := F ((p : ℝ) / q) z₂ with hg₂
  set f₁ := F α z₁ with hf₁
  set f₂ := F α z₂ with hf₂
  set R : ℝ := (d₁ : ℝ) * (g₁ - f₁) + d₂ * (g₂ - f₂) with hRdef
  -- upper bounds for the gaps
  have hu : ∀ z : ℝ, 0 < z → z ≤ y → z ^ m / (1 - z) ≤ 2 * z ^ m := by
    intro z hz0 hzy
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (pow_pos hz0 m).le (by linarith : (0 : ℝ) ≤ 1 - 2 * z)]
  have hE1 : g₁ - f₁ ≤ 2 * z₁ ^ m := le_trans hE1u (hu z₁ hz₁0 hz₁y)
  have hE2 : g₂ - f₂ ≤ 2 * z₁ ^ m :=
    le_trans hE2u (le_trans (hu z₂ hz₂0 hz₂y) (by linarith [pow_le_pow_left₀ hz₂0.le hz₂z₁ m]))
  -- L > 0
  have hX2 : (2 : ℝ) ≤ (B : ℝ) ^ p := by exact_mod_cast hXn
  have hXt : (2 : ℝ) ≤ ((B : ℝ) ^ p) ^ t := le_trans hX2 (le_self_pow₀ (by linarith) (by omega))
  have hS1 : (1 : ℝ) ≤ Sn := by
    have : 1 ≤ Sn := by rw [hSn, sum_range_succ', pow_zero]; omega
    exact_mod_cast this
  have hLpos : 0 < (((B : ℝ) ^ p) ^ t - 1) * (Sn : ℝ) := mul_pos (by linarith) (by linarith)
  -- the integer M = L · R
  obtain ⟨M, hMdef⟩ : ∃ M : ℤ,
      M = (((B : ℤ) ^ p) ^ t - 1) * Sn * d₀ + d₁ * Sn * k₁ + d₂ * Tn * k₂ := ⟨_, rfl⟩
  have hM : (M : ℝ) = (((B : ℝ) ^ p) ^ t - 1) * Sn * R := by
    rw [hMdef, hRdef]; push_cast
    linear_combination (((B : ℝ) ^ p) ^ t - 1) * Sn * hrel - d₁ * Sn * hk₁
      - d₂ * Tn * hk₂ - d₂ * g₂ * hcm1
  -- |L R| < 1
  have hXz : ((B : ℝ) ^ p) ^ (2 * t) * z₁ ^ (2 * p) = 1 := by
    rw [hz₁, inv_pow, ← pow_mul, ← pow_mul, show p * (2 * t) = t * (2 * p) by ring]
    exact mul_inv_cancel₀ (by positivity)
  have hX2t : ((B : ℝ) ^ p) ^ (2 * t) * z₁ ^ m ≤ y ^ N := by
    have h1 : z₁ ^ m ≤ z₁ ^ (2 * p) * z₁ ^ N := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hz₁0.le (by linarith) hmN
    have h2 : z₁ ^ N ≤ y ^ N := pow_le_pow_left₀ hz₁0.le hz₁y N
    calc ((B : ℝ) ^ p) ^ (2 * t) * z₁ ^ m
        ≤ ((B : ℝ) ^ p) ^ (2 * t) * (z₁ ^ (2 * p) * z₁ ^ N) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (((B : ℝ) ^ p) ^ (2 * t) * z₁ ^ (2 * p)) * z₁ ^ N := by ring
      _ = z₁ ^ N := by rw [hXz, one_mul]
      _ ≤ y ^ N := h2
  have hR : |R| ≤ 2 * (|(d₁ : ℝ)| + |(d₂ : ℝ)|) * z₁ ^ m := by
    calc |R| ≤ |(d₁ : ℝ) * (g₁ - f₁)| + |(d₂ : ℝ) * (g₂ - f₂)| := abs_add_le _ _
      _ = |(d₁ : ℝ)| * (g₁ - f₁) + |(d₂ : ℝ)| * (g₂ - f₂) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hE1n, abs_of_nonneg hE2n]
      _ ≤ |(d₁ : ℝ)| * (2 * z₁ ^ m) + |(d₂ : ℝ)| * (2 * z₁ ^ m) :=
          add_le_add (mul_le_mul_of_nonneg_left hE1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hE2 (abs_nonneg _))
      _ = 2 * (|(d₁ : ℝ)| + |(d₂ : ℝ)|) * z₁ ^ m := by ring
  have hKexp : K * y ^ N = 8 * (|(d₁ : ℝ)| + |(d₂ : ℝ)| + 1) * y ^ N := by rw [hK]
  have hD : 0 ≤ |(d₁ : ℝ)| + |(d₂ : ℝ)| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hyN : 0 < y ^ N := pow_pos hy0 N
  have hMlt : |(M : ℝ)| < 1 := by
    rw [hM, abs_mul, abs_of_pos hLpos]
    calc (((B : ℝ) ^ p) ^ t - 1) * Sn * |R|
        ≤ (2 * ((B : ℝ) ^ p) ^ (2 * t)) * (2 * (|(d₁ : ℝ)| + |(d₂ : ℝ)|) * z₁ ^ m) :=
          mul_le_mul hcm2.le hR (abs_nonneg _) (by positivity)
      _ = 4 * (|(d₁ : ℝ)| + |(d₂ : ℝ)|) * (((B : ℝ) ^ p) ^ (2 * t) * z₁ ^ m) := by ring
      _ ≤ 4 * (|(d₁ : ℝ)| + |(d₂ : ℝ)|) * y ^ N :=
          mul_le_mul_of_nonneg_left hX2t (by positivity)
      _ < 1 := by
          have h4 : 4 * (|(d₁ : ℝ)| + |(d₂ : ℝ)|) * y ^ N ≤ K * y ^ N := by
            rw [hKexp]
            linarith [mul_nonneg (abs_nonneg (d₁ : ℝ)) hyN.le,
              mul_nonneg (abs_nonneg (d₂ : ℝ)) hyN.le]
          linarith
  have hM0 : M = 0 := by
    have : |M| < 1 := by exact_mod_cast hMlt
    exact Int.abs_lt_one_iff.mp this
  have hR0 : R = 0 := by
    have h := hM
    rw [hM0, Int.cast_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hLpos.ne'
  -- separation: d₁ = 0
  have hP : 0 < z₁ ^ m := pow_pos hz₁0 m
  have hd₁ : d₁ = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(d₁ : ℝ)| := by
      have : 1 ≤ |d₁| := Int.one_le_abs hne
      exact_mod_cast this
    have heq : |(d₁ : ℝ)| * (g₁ - f₁) = |(d₂ : ℝ)| * (g₂ - f₂) := by
      have h' : (d₁ : ℝ) * (g₁ - f₁) = -((d₂ : ℝ) * (g₂ - f₂)) := by
        rw [hRdef] at hR0; linarith
      have := congrArg abs h'
      rwa [abs_neg, abs_mul, abs_mul, abs_of_nonneg hE1n, abs_of_nonneg hE2n] at this
    have hlow : z₁ ^ m / 2 ≤ g₁ - f₁ := by
      refine le_trans ?_ hE1l
      have hh : (1 : ℝ) / 2 ≤ 1 - z₁ := by linarith
      calc z₁ ^ m / 2 = (1 / 2) * z₁ ^ m := by ring
        _ ≤ (1 - z₁) * z₁ ^ m := mul_le_mul_of_nonneg_right hh hP.le
    have hβm : ((B : ℝ)⁻¹) ^ m ≤ y ^ N :=
      le_trans (pow_le_pow_left₀ hβ0.le hβy m) (pow_le_pow_of_le_one hy0.le hy1.le hmN')
    have hup : g₂ - f₂ ≤ 2 * z₁ ^ m * y ^ N := by
      have : z₂ ^ m = z₁ ^ m * ((B : ℝ)⁻¹) ^ m := by rw [hz₂eq, mul_pow]
      calc g₂ - f₂ ≤ z₂ ^ m / (1 - z₂) := hE2u
        _ ≤ 2 * z₂ ^ m := hu z₂ hz₂0 hz₂y
        _ = 2 * (z₁ ^ m * ((B : ℝ)⁻¹) ^ m) := by rw [this]
        _ ≤ 2 * z₁ ^ m * y ^ N := by linarith [mul_le_mul_of_nonneg_left hβm hP.le]
    have hA : z₁ ^ m / 2 ≤ |(d₂ : ℝ)| * (2 * z₁ ^ m * y ^ N) := by
      calc z₁ ^ m / 2 ≤ g₁ - f₁ := hlow
        _ ≤ |(d₁ : ℝ)| * (g₁ - f₁) := le_mul_of_one_le_left hE1n h1
        _ = |(d₂ : ℝ)| * (g₂ - f₂) := heq
        _ ≤ |(d₂ : ℝ)| * (2 * z₁ ^ m * y ^ N) := mul_le_mul_of_nonneg_left hup (abs_nonneg _)
    have hB4 : 4 * |(d₂ : ℝ)| * y ^ N < 1 := by
      have h4 : 4 * |(d₂ : ℝ)| * y ^ N ≤ K * y ^ N := by
        rw [hKexp]
        linarith [mul_nonneg (abs_nonneg (d₁ : ℝ)) hyN.le,
          mul_nonneg (abs_nonneg (d₂ : ℝ)) hyN.le]
      linarith
    linarith [mul_pos hP (by linarith : (0 : ℝ) < 1 - 4 * |(d₂ : ℝ)| * y ^ N)]
  -- then d₂ = 0 and d₀ = 0
  have hE2pos : 0 < g₂ - f₂ :=
    lt_of_lt_of_le (mul_pos (by linarith) (pow_pos hz₂0 m)) hE2l
  have hd₂ : d₂ = 0 := by
    have h : (d₂ : ℝ) * (g₂ - f₂) = 0 := by
      have := hR0
      rw [hRdef, hd₁, Int.cast_zero, zero_mul, zero_add] at this
      exact this
    have : (d₂ : ℝ) = 0 := (mul_eq_zero.mp h).resolve_right hE2pos.ne'
    exact_mod_cast this
  refine ⟨?_, hd₁, hd₂⟩
  rw [hd₁, hd₂] at hrel
  simp at hrel
  exact_mod_cast hrel

end HeckeMahler
