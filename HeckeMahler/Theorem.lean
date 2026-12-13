/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import Mathlib
public import HeckeMahler.Generating
public import HeckeMahler.MainF

/-!
# Hecke–Mahler values at `B^{-t}` and `B^{-t-1}`: the theorem

For `θ ∈ (0,1)` irrational and integers `B ≥ 2`, `t ≥ 1`, the numbers
`1, h_θ(B^{-t}), h_θ(B^{-t-1})` are linearly independent over `ℚ`, where
`h_θ(z) = ∑_{k ≥ 1} ⌊kθ⌋ z^k`.
-/

@[expose] public section

namespace HeckeMahler

variable {θ : ℝ}

/-- `(w - 1) h_θ(1/w) = f_{1/θ}(1/w)` for `w = B^u`. -/
theorem H_eq_F (hθ : Irrational θ) (hθ0 : 0 < θ) (hθ1 : θ < 1) {B u : ℕ} (hB : 2 ≤ B)
    (hu : 1 ≤ u) : ((B : ℝ) ^ u - 1) * H θ ((B : ℝ) ^ u)⁻¹ = F θ⁻¹ ((B : ℝ) ^ u)⁻¹ := by
  have hBR : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hw : (2 : ℝ) ≤ (B : ℝ) ^ u := le_trans hBR (le_self_pow₀ (by linarith) (by omega))
  have hz0 : 0 ≤ ((B : ℝ) ^ u)⁻¹ := by positivity
  have hz1 : ((B : ℝ) ^ u)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have l21 := lemma21 hθ0 hθ1 hθ hz0 hz1
  have hwz : (B : ℝ) ^ u * ((B : ℝ) ^ u)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  linear_combination (B : ℝ) ^ u * l21 + (H θ ((B : ℝ) ^ u)⁻¹ + F θ⁻¹ ((B : ℝ) ^ u)⁻¹) * hwz

/-- **Theorem** (integer coefficients). -/
theorem hecke_mahler_int (hθ : Irrational θ) (hθ0 : 0 < θ) (hθ1 : θ < 1) {B t : ℕ}
    (hB : 2 ≤ B) (ht : 1 ≤ t) (c₀ c₁ c₂ : ℤ)
    (h : (c₀ : ℝ) + c₁ * H θ ((B : ℝ) ^ t)⁻¹ + c₂ * H θ ((B : ℝ) ^ (t + 1))⁻¹ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have k1 := H_eq_F hθ hθ0 hθ1 hB ht
  have k2 := H_eq_F hθ hθ0 hθ1 hB (by omega : 1 ≤ t + 1)
  have hinv1 : 1 < θ⁻¹ := by
    have := mul_inv_cancel₀ hθ0.ne'
    nlinarith [inv_pos.mpr hθ0]
  obtain ⟨h0, h1, h2⟩ := main_F hθ.inv hinv1 hB ht
    (c₀ * ((B : ℤ) ^ t - 1) * ((B : ℤ) ^ (t + 1) - 1)) (c₁ * ((B : ℤ) ^ (t + 1) - 1))
    (c₂ * ((B : ℤ) ^ t - 1)) (by
      push_cast
      rw [← k1, ← k2]
      linear_combination ((B : ℝ) ^ t - 1) * ((B : ℝ) ^ (t + 1) - 1) * h)
  have hb1 : (2 : ℤ) ≤ (B : ℤ) ^ t := by
    have := le_trans hB (Nat.le_self_pow (by omega : t ≠ 0) B); exact_mod_cast this
  have hb2 : (2 : ℤ) ≤ (B : ℤ) ^ (t + 1) := by
    have := le_trans hB (Nat.le_self_pow (by omega : t + 1 ≠ 0) B); exact_mod_cast this
  have n1 : (B : ℤ) ^ t - 1 ≠ 0 := ne_of_gt (by linarith)
  have n2 : (B : ℤ) ^ (t + 1) - 1 ≠ 0 := ne_of_gt (by linarith)
  refine ⟨?_, (mul_eq_zero.mp h1).resolve_right n2, (mul_eq_zero.mp h2).resolve_right n1⟩
  exact ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right n2)).resolve_right n1)

/-- **Theorem** (rational coefficients). -/
theorem hecke_mahler (hθ : Irrational θ) (hθ0 : 0 < θ) (hθ1 : θ < 1) {B t : ℕ}
    (hB : 2 ≤ B) (ht : 1 ≤ t) (a b c : ℚ)
    (h : (a : ℝ) + b * H θ ((B : ℝ) ^ t)⁻¹ + c * H θ ((B : ℝ) ^ (t + 1))⁻¹ = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hda : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
  have hdb : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
  have hdc : (c.den : ℝ) ≠ 0 := by exact_mod_cast c.den_pos.ne'
  have ha : (a.num : ℝ) = (a : ℝ) * a.den := by rw [Rat.cast_def, div_mul_cancel₀ _ hda]
  have hb : (b.num : ℝ) = (b : ℝ) * b.den := by rw [Rat.cast_def, div_mul_cancel₀ _ hdb]
  have hc : (c.num : ℝ) = (c : ℝ) * c.den := by rw [Rat.cast_def, div_mul_cancel₀ _ hdc]
  obtain ⟨hA, hB', hC⟩ := hecke_mahler_int hθ hθ0 hθ1 hB ht
    (a.num * (b.den * c.den)) (b.num * (a.den * c.den)) (c.num * (a.den * b.den)) (by
      push_cast
      linear_combination ((a.den : ℝ) * b.den * c.den) * h + ((b.den : ℝ) * c.den) * ha
        + ((a.den : ℝ) * c.den) * H θ ((B : ℝ) ^ t)⁻¹ * hb
        + ((a.den : ℝ) * b.den) * H θ ((B : ℝ) ^ (t + 1))⁻¹ * hc)
  have pa : ((b.den * c.den : ℕ) : ℤ) ≠ 0 := by positivity
  have pb : ((a.den * c.den : ℕ) : ℤ) ≠ 0 := by positivity
  have pc : ((a.den * b.den : ℕ) : ℤ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · exact Rat.num_eq_zero.mp ((mul_eq_zero.mp (by exact_mod_cast hA)).resolve_right pa)
  · exact Rat.num_eq_zero.mp ((mul_eq_zero.mp (by exact_mod_cast hB')).resolve_right pb)
  · exact Rat.num_eq_zero.mp ((mul_eq_zero.mp (by exact_mod_cast hC)).resolve_right pc)

/-- **Theorem** (as linear independence over `ℚ`). -/
theorem hecke_mahler_linearIndependent (hθ : Irrational θ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {B t : ℕ} (hB : 2 ≤ B) (ht : 1 ≤ t) :
    LinearIndependent ℚ ![(1 : ℝ), H θ ((B : ℝ) ^ t)⁻¹, H θ ((B : ℝ) ^ (t + 1))⁻¹] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Rat.smul_def, mul_one] at hg
  obtain ⟨h0, h1, h2⟩ := hecke_mahler hθ hθ0 hθ1 hB ht (g 0) (g 1) (g 2) hg
  intro i
  fin_cases i <;> simp [h0, h1, h2]

end HeckeMahler
