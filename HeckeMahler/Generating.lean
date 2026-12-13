/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import Mathlib
public import HeckeMahler.SternBrocot
public import HeckeMahler.Series

/-!
# Hecke–Mahler, Lemma 2.1

`h_θ(z) = ∑_{k ≥ 0} ⌊kθ⌋ z^k` and `z f_α(z) = (1 - z) h_θ(z)` for `α = 1/θ`, `0 < θ < 1` irrational.
`(1 - z) h_θ` is the sum of the jumps of `⌊kθ⌋`, and the jumps sit exactly at `k = ⌊nα⌋ + 1`.
-/

@[expose] public section

namespace HeckeMahler

/-- `h_θ(z) = ∑_{k ≥ 0} ⌊kθ⌋ z^k` (the `k = 0` term vanishes). -/
noncomputable def H (θ z : ℝ) : ℝ := ∑' k : ℕ, ((⌊(k : ℝ) * θ⌋ : ℤ) : ℝ) * z ^ k

variable {θ : ℝ}

theorem floor_bounds (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    0 ≤ ((⌊(k : ℝ) * θ⌋ : ℤ) : ℝ) ∧ ((⌊(k : ℝ) * θ⌋ : ℤ) : ℝ) ≤ k := by
  constructor
  · exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  · have h1 := Int.floor_le ((k : ℝ) * θ)
    have h2 : (k : ℝ) * θ ≤ k := by
      have : (0 : ℝ) ≤ k := by positivity
      nlinarith
    linarith

theorem summable_H (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun k : ℕ => ((⌊(k : ℝ) * θ⌋ : ℤ) : ℝ) * z ^ k) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (r := z)
    (by rw [Real.norm_eq_abs, abs_of_nonneg hz0]; exact hz1)
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (floor_bounds hθ0 hθ1 k).1 (pow_nonneg hz0 _)) (fun k => ?_) hs
  simp only [pow_one]
  exact mul_le_mul_of_nonneg_right (floor_bounds hθ0 hθ1 k).2 (pow_nonneg hz0 _)

theorem one_sub_mul_H (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (1 - z) * H θ z =
      ∑' k : ℕ, ((⌊((k : ℝ) + 1) * θ⌋ - ⌊(k : ℝ) * θ⌋ : ℤ) : ℝ) * z ^ (k + 1) := by
  set f : ℕ → ℝ := fun k => ((⌊(k : ℝ) * θ⌋ : ℤ) : ℝ) * z ^ k with hf
  have hs : Summable f := summable_H hθ0 hθ1 hz0 hz1
  have hHf : H θ z = ∑' k, f k := rfl
  have hf0 : f 0 = 0 := by simp [hf]
  have hs1 : Summable (fun k => f (k + 1)) := (summable_nat_add_iff 1).mpr hs
  have hs2 : Summable (fun k => z * f k) := hs.mul_left z
  have hshift := hs.tsum_eq_zero_add
  rw [hf0, zero_add] at hshift
  calc (1 - z) * H θ z = ∑' k, f (k + 1) - ∑' k, z * f k := by
        rw [hHf, hs.tsum_mul_left]; linear_combination hshift
    _ = ∑' k, (f (k + 1) - z * f k) := (hs1.tsum_sub hs2).symm
    _ = _ := by
        congr 1; ext k; simp only [hf]; push_cast; ring

/-- The jump of `⌊kθ⌋` at `k = ⌊nα⌋ + 1` is `1`. -/
theorem jump_at (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ : Irrational θ) (n : ℕ) :
    ⌊(((⌊((n : ℝ) + 1) * θ⁻¹⌋₊ : ℕ) : ℝ) + 1) * θ⌋ - ⌊((⌊((n : ℝ) + 1) * θ⁻¹⌋₊ : ℕ) : ℝ) * θ⌋ = 1 := by
  have hx0 : (0 : ℝ) ≤ ((n : ℝ) + 1) * θ⁻¹ := by positivity
  have ha1 := Nat.floor_le hx0
  have ha2 := Nat.lt_floor_add_one (((n : ℝ) + 1) * θ⁻¹)
  have hne : ((⌊((n : ℝ) + 1) * θ⁻¹⌋₊ : ℕ) : ℝ) ≠ ((n : ℝ) + 1) * θ⁻¹ := by
    have := irr_ne hθ.inv ⌊((n : ℝ) + 1) * θ⁻¹⌋₊ (n + 1) (Nat.succ_pos n)
    push_cast at this
    intro e; apply this; rw [e]; ring
  have hlt := lt_of_le_of_ne ha1 hne
  have hxθ : ((n : ℝ) + 1) * θ⁻¹ * θ = (n : ℝ) + 1 := by field_simp
  have e1 : ((⌊((n : ℝ) + 1) * θ⁻¹⌋₊ : ℕ) : ℝ) * θ < (n : ℝ) + 1 := by
    have := mul_lt_mul_of_pos_right hlt hθ0; rwa [hxθ] at this
  have e2 : (n : ℝ) + 1 < (((⌊((n : ℝ) + 1) * θ⁻¹⌋₊ : ℕ) : ℝ) + 1) * θ := by
    have := mul_lt_mul_of_pos_right ha2 hθ0; rwa [hxθ] at this
  have h1 : ⌊((⌊((n : ℝ) + 1) * θ⁻¹⌋₊ : ℕ) : ℝ) * θ⌋ < (n : ℤ) + 1 :=
    Int.floor_lt.mpr (by push_cast; exact e1)
  have h2 : (n : ℤ) + 1 ≤ ⌊(((⌊((n : ℝ) + 1) * θ⁻¹⌋₊ : ℕ) : ℝ) + 1) * θ⌋ :=
    Int.le_floor.mpr (by push_cast; exact e2.le)
  have h3 : ⌊(((⌊((n : ℝ) + 1) * θ⁻¹⌋₊ : ℕ) : ℝ) + 1) * θ⌋ ≤
      ⌊((⌊((n : ℝ) + 1) * θ⁻¹⌋₊ : ℕ) : ℝ) * θ⌋ + 1 := by
    have hle : (((⌊((n : ℝ) + 1) * θ⁻¹⌋₊ : ℕ) : ℝ) + 1) * θ ≤
        ((⌊((n : ℝ) + 1) * θ⁻¹⌋₊ : ℕ) : ℝ) * θ + 1 := by linarith
    have := Int.floor_mono hle
    rwa [Int.floor_add_one] at this
  omega

/-- Every jump of `⌊kθ⌋` sits at some `k = ⌊nα⌋ + 1`. -/
theorem jump_support (hθ0 : 0 < θ) (hθ : Irrational θ) (k : ℕ)
    (hk : ⌊((k : ℝ) + 1) * θ⌋ - ⌊(k : ℝ) * θ⌋ ≠ 0) :
    ∃ n : ℕ, ⌊((n : ℝ) + 1) * θ⁻¹⌋₊ = k := by
  have hmono : ⌊(k : ℝ) * θ⌋ ≤ ⌊((k : ℝ) + 1) * θ⌋ := Int.floor_mono (by nlinarith)
  have hj : ⌊(k : ℝ) * θ⌋ + 1 ≤ ⌊((k : ℝ) + 1) * θ⌋ := by omega
  have hnn : 0 ≤ ⌊(k : ℝ) * θ⌋ := Int.floor_nonneg.mpr (by positivity)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) + 1 = ⌊((k : ℝ) + 1) * θ⌋ :=
    ⟨(⌊((k : ℝ) + 1) * θ⌋ - 1).toNat, by omega⟩
  refine ⟨n, ?_⟩
  have hnR : (n : ℝ) + 1 = ((⌊((k : ℝ) + 1) * θ⌋ : ℤ) : ℝ) := by exact_mod_cast hn
  have u1 : (n : ℝ) + 1 ≤ ((k : ℝ) + 1) * θ := by
    have := Int.floor_le (((k : ℝ) + 1) * θ); rw [← hnR] at this; exact this
  have u2 : (k : ℝ) * θ < (n : ℝ) + 1 := by
    have := Int.lt_floor_add_one ((k : ℝ) * θ)
    have h' : ((⌊(k : ℝ) * θ⌋ : ℤ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      rw [hnR]; exact_mod_cast hj
    linarith
  have v1 : ((n : ℝ) + 1) * θ⁻¹ ≤ (k : ℝ) + 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hθ0]; exact u1
  have v2 : (k : ℝ) < ((n : ℝ) + 1) * θ⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ hθ0]; exact u2
  have hne := irr_ne hθ.inv (k + 1) (n + 1) (Nat.succ_pos n)
  push_cast at hne
  have v1' : ((n : ℝ) + 1) * θ⁻¹ < (k : ℝ) + 1 :=
    lt_of_le_of_ne v1 (fun e => hne (by rw [← e]; ring))
  rw [Nat.floor_eq_iff (by positivity)]
  exact ⟨v2.le, v1'⟩

/-- Lemma 2.1: `(1 - z) h_θ(z) = z f_α(z)` with `α = θ⁻¹`. -/
theorem lemma21 (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ : Irrational θ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) : (1 - z) * H θ z = z * F θ⁻¹ z := by
  rw [one_sub_mul_H hθ0 hθ1 hz0 hz1]
  have hinv1 : 1 < θ⁻¹ := by
    have := mul_inv_cancel₀ hθ0.ne'
    nlinarith [inv_pos.mpr hθ0]
  set c : ℕ → ℝ := fun k => ((⌊((k : ℝ) + 1) * θ⌋ - ⌊(k : ℝ) * θ⌋ : ℤ) : ℝ) * z ^ (k + 1)
    with hc
  set a : ℕ → ℕ := fun n => ⌊((n : ℝ) + 1) * θ⁻¹⌋₊ with ha
  have hinj : Function.Injective a := by
    apply StrictMono.injective
    apply strictMono_nat_of_lt_succ
    intro n
    simp only [ha]
    have h0 : (0 : ℝ) ≤ ((n : ℝ) + 1) * θ⁻¹ := by positivity
    have : ⌊((n : ℝ) + 1) * θ⁻¹ + 1⌋₊ ≤ ⌊(((n + 1 : ℕ) : ℝ) + 1) * θ⁻¹⌋₊ :=
      Nat.floor_mono (by push_cast; linarith)
    rw [Nat.floor_add_one h0] at this
    omega
  have hsupp : Function.support c ⊆ Set.range a := by
    intro k hk
    rw [Function.mem_support] at hk
    have hj : ⌊((k : ℝ) + 1) * θ⌋ - ⌊(k : ℝ) * θ⌋ ≠ 0 := by
      intro h0; apply hk; simp only [hc]; rw [h0]; simp
    exact jump_support hθ0 hθ k hj
  have key := hinj.tsum_eq hsupp
  rw [← key]
  have hval : ∀ n, c (a n) = z * z ^ a n := by
    intro n
    simp only [hc, ha]
    rw [jump_at hθ0 hθ1 hθ n]
    push_cast; ring
  calc ∑' n, c (a n) = ∑' n, z * z ^ a n := tsum_congr hval
    _ = z * ∑' n, z ^ a n := tsum_mul_left
    _ = z * F θ⁻¹ z := rfl

end HeckeMahler
