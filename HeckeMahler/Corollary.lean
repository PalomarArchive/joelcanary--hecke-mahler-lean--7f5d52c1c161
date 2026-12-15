/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import Mathlib
public import HeckeMahler.Series
public import HeckeMahler.MainF

/-!
# Corollary: `S(s) = ∑_{n ≥ 1} 2^{-s ⌊n log₂ 3⌋}`

`1, S(s), S(s+1)` are linearly independent over `ℚ` for every integer `s ≥ 1`.
-/

@[expose] public section

namespace HeckeMahler

/-- Clearing denominators: integer independence of `1, x, y` gives `ℚ`-linear independence. -/
theorem linIndep_of_int {x y : ℝ}
    (h : ∀ c₀ c₁ c₂ : ℤ, (c₀ : ℝ) + c₁ * x + c₂ * y = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) :
    LinearIndependent ℚ ![(1 : ℝ), x, y] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Rat.smul_def, mul_one] at hg
  set a := g 0
  set b := g 1
  set c := g 2
  have hda : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
  have hdb : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
  have hdc : (c.den : ℝ) ≠ 0 := by exact_mod_cast c.den_pos.ne'
  have ha : (a.num : ℝ) = (a : ℝ) * a.den := by rw [Rat.cast_def, div_mul_cancel₀ _ hda]
  have hb : (b.num : ℝ) = (b : ℝ) * b.den := by rw [Rat.cast_def, div_mul_cancel₀ _ hdb]
  have hc : (c.num : ℝ) = (c : ℝ) * c.den := by rw [Rat.cast_def, div_mul_cancel₀ _ hdc]
  obtain ⟨hA, hB, hC⟩ := h (a.num * (b.den * c.den)) (b.num * (a.den * c.den))
    (c.num * (a.den * b.den)) (by
      push_cast
      linear_combination ((a.den : ℝ) * b.den * c.den) * hg + ((b.den : ℝ) * c.den) * ha
        + ((a.den : ℝ) * c.den) * x * hb + ((a.den : ℝ) * b.den) * y * hc)
  have pa : ((b.den * c.den : ℕ) : ℤ) ≠ 0 := by positivity
  have pb : ((a.den * c.den : ℕ) : ℤ) ≠ 0 := by positivity
  have pc : ((a.den * b.den : ℕ) : ℤ) ≠ 0 := by positivity
  have h0 : a = 0 := Rat.num_eq_zero.mp ((mul_eq_zero.mp (by exact_mod_cast hA)).resolve_right pa)
  have h1 : b = 0 := Rat.num_eq_zero.mp ((mul_eq_zero.mp (by exact_mod_cast hB)).resolve_right pb)
  have h2 : c = 0 := Rat.num_eq_zero.mp ((mul_eq_zero.mp (by exact_mod_cast hC)).resolve_right pc)
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem irrational_logb_two_three : Irrational (Real.logb 2 3) := by
  rintro ⟨q, hq⟩
  have hpos : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := by rw [hq]; exact hpos
    exact_mod_cast this
  have h3 : (2 : ℝ) ^ (q : ℝ) = 3 := by
    rw [hq, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  have hnum : 0 < q.num := Rat.num_pos.mpr hq0
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = q.num := ⟨q.num.toNat, Int.toNat_of_nonneg hnum.le⟩
  have ha0 : a ≠ 0 := by
    have : (0 : ℤ) < a := by rw [ha]; exact hnum
    omega
  have hqd : (q : ℝ) * q.den = a := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast q.den_pos.ne'), ← ha]
    push_cast; ring
  have key : (2 : ℝ) ^ a = 3 ^ q.den := by
    have := congrArg (fun x : ℝ => x ^ q.den) h3
    rw [← Real.rpow_mul_natCast (x := 2) (by norm_num) (q : ℝ) q.den, hqd,
      Real.rpow_natCast] at this
    exact this
  have key' : 2 ^ a = 3 ^ q.den := by exact_mod_cast key
  have he : Even (2 ^ a) := Nat.even_pow.mpr ⟨even_two, ha0⟩
  rw [key'] at he
  have := (Nat.even_pow.mp he).1
  norm_num at this

theorem one_lt_logb_two_three : 1 < Real.logb 2 3 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num), Real.rpow_one]
  norm_num

/-- `S(s) = ∑_{n ≥ 1} 2^{-s ⌊n log₂ 3⌋}`. -/
noncomputable def S (s : ℕ) : ℝ :=
  ∑' n : ℕ, (2 : ℝ) ^ (-((s : ℤ) * ⌊((n : ℝ) + 1) * Real.logb 2 3⌋))

theorem S_eq (s : ℕ) : S s = F (Real.logb 2 3) ((2 : ℝ) ^ s)⁻¹ := by
  unfold S F
  congr 1
  ext n
  have hx : (0 : ℝ) ≤ ((n : ℝ) + 1) * Real.logb 2 3 := by
    have := one_lt_logb_two_three; positivity
  rw [← natFloor_cast hx,
    show (s : ℤ) * ((⌊((n : ℝ) + 1) * Real.logb 2 3⌋₊ : ℕ) : ℤ) =
      ((s * ⌊((n : ℝ) + 1) * Real.logb 2 3⌋₊ : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, pow_mul, inv_pow]

/-- **Corollary.** `1, S(s), S(s+1)` are linearly independent over `ℚ` for every integer `s ≥ 1`. -/
theorem S_linearIndependent {s : ℕ} (hs : 1 ≤ s) :
    LinearIndependent ℚ ![(1 : ℝ), S s, S (s + 1)] := by
  apply linIndep_of_int
  intro c₀ c₁ c₂ h
  rw [S_eq, S_eq] at h
  exact main_F irrational_logb_two_three one_lt_logb_two_three (B := 2) (le_refl 2) hs c₀ c₁ c₂
    (by push_cast; exact h)

end HeckeMahler
