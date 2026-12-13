/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import Mathlib

/-!
# Hecke–Mahler, step 2: Farey pairs from the Stern–Brocot descent

For irrational `α > 1` and every `N` there are Farey neighbours `p/q < α < p'/q'`
(`p'q - pq' = 1`) with `q ≤ p`, mediant `(p+p')/(q+q') < α`, and `p' ≥ p + N`.
No continued fractions are needed.
-/

@[expose] public section

namespace HeckeMahler

/-- A Stern–Brocot state for `α`: Farey neighbours `p/q < α < p'/q'` (multiplicative form). -/
structure SB (α : ℝ) where
  p : ℕ
  q : ℕ
  p' : ℕ
  q' : ℕ
  hq : 0 < q
  hq' : 0 < q'
  hdet : (p' : ℤ) * q - p * q' = 1
  hlo : (p : ℝ) < α * q
  hhi : α * q' < p'
  hpq : q ≤ p

/-- The mediant of the state lies below `α`. -/
def SB.leftReady {α : ℝ} (s : SB α) : Prop :=
  ((s.p : ℝ) + s.p') < α * ((s.q : ℝ) + s.q')

variable {α : ℝ}

theorem irr_ne (h : Irrational α) (x y : ℕ) (hy : 0 < y) : (x : ℝ) ≠ α * y := by
  intro hxy
  have hyR : (y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  have e : α = ((x : ℤ) : ℝ) / ((y : ℤ) : ℝ) := by
    rw [Int.cast_natCast, Int.cast_natCast, eq_div_iff hyR]; exact hxy.symm
  exact (irrational_iff_ne_rational α).mp h x y (by exact_mod_cast hy.ne') e

/-- Move the upper endpoint (right moves) until the mediant falls below `α`. -/
theorem right_moves (h : Irrational α) (s : SB α) :
    ∃ (t : SB α) (k : ℕ), t.p = s.p ∧ t.p' = k * s.p + s.p' ∧
      t.leftReady ∧ (k = 0 → s.leftReady) := by
  classical
  have hpos : 0 < α * s.q - s.p := by linarith [s.hlo]
  let P : ℕ → Prop := fun k =>
    ((k : ℝ) + 1) * s.p + s.p' < α * (((k : ℝ) + 1) * s.q + s.q')
  have hex : ∃ k, P k := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((s.p' - α * s.q') / (α * s.q - s.p))
    refine ⟨k, ?_⟩
    rw [div_lt_iff₀ hpos] at hk
    show ((k : ℝ) + 1) * s.p + s.p' < α * (((k : ℝ) + 1) * s.q + s.q')
    nlinarith
  obtain ⟨k, hk, hmin⟩ : ∃ k, P k ∧ ∀ j < k, ¬ P j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hpos' : 0 < k * s.q + s.q' := lt_of_lt_of_le s.hq' (Nat.le_add_left _ _)
  have hhi' : α * ((k * s.q + s.q' : ℕ) : ℝ) < ((k * s.p + s.p' : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos k with h0 | hk0
    · subst h0; simpa using s.hhi
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hnot := hmin j (by omega)
      simp only [P, not_lt] at hnot
      have hne := irr_ne h ((j + 1) * s.p + s.p') ((j + 1) * s.q + s.q') hpos'
      push_cast at hne ⊢
      exact lt_of_le_of_ne hnot (fun e => hne e.symm)
  refine ⟨⟨s.p, s.q, k * s.p + s.p', k * s.q + s.q', s.hq, hpos', ?_, s.hlo, hhi', s.hpq⟩,
    k, rfl, rfl, ?_, ?_⟩
  · push_cast; linear_combination s.hdet
  · show (s.p : ℝ) + ((k * s.p + s.p' : ℕ) : ℝ) < α * ((s.q : ℝ) + ((k * s.q + s.q' : ℕ) : ℝ))
    push_cast
    linear_combination hk
  · intro h0
    subst h0
    show (s.p : ℝ) + s.p' < α * ((s.q : ℝ) + s.q')
    have := hk
    simp only [P, Nat.cast_zero, zero_add, one_mul] at this
    exact this

/-- Move the lower endpoint (left moves) until the mediant rises above `α`. -/
theorem left_moves (h : Irrational α) (hα : 1 < α) (s : SB α) :
    ∃ (t : SB α) (j : ℕ), t.p = s.p + j * s.p' ∧ t.p' = s.p' ∧ ¬ t.leftReady := by
  classical
  have hq'R : (0 : ℝ) < s.q' := by exact_mod_cast s.hq'
  have hpos : 0 < (s.p' : ℝ) - α * s.q' := by linarith [s.hhi]
  have hq'p' : s.q' ≤ s.p' := by
    have : (s.q' : ℝ) < s.p' := by nlinarith [s.hhi]
    exact_mod_cast this.le
  let Q : ℕ → Prop := fun j =>
    α * ((s.q : ℝ) + ((j : ℝ) + 1) * s.q') < s.p + ((j : ℝ) + 1) * s.p'
  have hex : ∃ j, Q j := by
    obtain ⟨j, hj⟩ := exists_nat_gt ((α * s.q - s.p) / (s.p' - α * s.q'))
    refine ⟨j, ?_⟩
    rw [div_lt_iff₀ hpos] at hj
    show α * ((s.q : ℝ) + ((j : ℝ) + 1) * s.q') < s.p + ((j : ℝ) + 1) * s.p'
    nlinarith
  obtain ⟨j, hj, hmin⟩ : ∃ j, Q j ∧ ∀ i < j, ¬ Q i :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hposq : 0 < s.q + j * s.q' := lt_of_lt_of_le s.hq (Nat.le_add_right _ _)
  have hlo' : ((s.p + j * s.p' : ℕ) : ℝ) < α * ((s.q + j * s.q' : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos j with h0 | hj0
    · subst h0; simpa using s.hlo
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hnot := hmin i (by omega)
      simp only [Q, not_lt] at hnot
      have hne := irr_ne h (s.p + (i + 1) * s.p') (s.q + (i + 1) * s.q') hposq
      push_cast at hne ⊢
      exact lt_of_le_of_ne hnot hne
  have hpq' : s.q + j * s.q' ≤ s.p + j * s.p' :=
    Nat.add_le_add s.hpq (Nat.mul_le_mul_left _ hq'p')
  refine ⟨⟨s.p + j * s.p', s.q + j * s.q', s.p', s.q', hposq, s.hq', ?_, hlo', s.hhi, hpq'⟩,
    j, rfl, rfl, ?_⟩
  · push_cast; linear_combination s.hdet
  · show ¬ (((s.p + j * s.p' : ℕ) : ℝ) + s.p' < α * (((s.q + j * s.q' : ℕ) : ℝ) + s.q'))
    push_cast
    rw [not_lt]
    have := hj
    simp only [Q] at this
    linear_combination this.le

/-- Starting state `⌊α⌋/1 < α < (⌊α⌋+1)/1`. -/
noncomputable def start (h : Irrational α) (hα : 1 < α) : SB α where
  p := ⌊α⌋₊
  q := 1
  p' := ⌊α⌋₊ + 1
  q' := 1
  hq := one_pos
  hq' := one_pos
  hdet := by push_cast; ring
  hlo := by
    have h1 : (⌊α⌋₊ : ℝ) ≤ α := Nat.floor_le (by linarith)
    have h2 := irr_ne h ⌊α⌋₊ 1 one_pos
    simp only [Nat.cast_one, mul_one] at h2 ⊢
    exact lt_of_le_of_ne h1 h2
  hhi := by simpa using Nat.lt_floor_add_one α
  hpq := Nat.le_floor (by simpa using hα.le)

/-- Main result of step 2. -/
theorem exists_sb (h : Irrational α) (hα : 1 < α) (N : ℕ) :
    ∃ s : SB α, s.leftReady ∧ s.p + N ≤ s.p' := by
  induction N with
  | zero =>
    obtain ⟨t, k, htp, htp', hl, -⟩ := right_moves h (start h hα)
    refine ⟨t, hl, ?_⟩
    rw [htp, htp']
    simp only [start]
    generalize k * ⌊α⌋₊ = m
    omega
  | succ N ih =>
    obtain ⟨s, hs, hN⟩ := ih
    obtain ⟨T, j, hTp, hTp', hTnot⟩ := left_moves h hα s
    obtain ⟨U, k, hUp, hUp', hUl, hk0⟩ := right_moves h T
    refine ⟨U, hUl, ?_⟩
    have hk : k ≠ 0 := fun h0 => hTnot (hk0 h0)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hp1 : 1 ≤ s.p := le_trans s.hq s.hpq
    rw [hUp, hUp', hTp']
    have : (k' + 1) * T.p = k' * T.p + T.p := by ring
    rw [this]
    generalize k' * T.p = m
    omega

/-- Step 2 in the form used by `Lema31.lean`. -/
theorem exists_farey_pair (h : Irrational α) (hα : 1 < α) (N : ℕ) :
    ∃ p q p' q' : ℕ, 0 < q ∧ 0 < q' ∧ (p' : ℤ) * q - p * q' = 1 ∧
      (p : ℝ) / q < α ∧ α < (p' : ℝ) / q' ∧ ((p : ℝ) + p') / ((q : ℝ) + q') < α ∧
      q ≤ p ∧ p + N ≤ p' := by
  obtain ⟨s, hl, hN⟩ := exists_sb h hα N
  have hqR : (0 : ℝ) < s.q := by exact_mod_cast s.hq
  have hq'R : (0 : ℝ) < s.q' := by exact_mod_cast s.hq'
  refine ⟨s.p, s.q, s.p', s.q', s.hq, s.hq', s.hdet, ?_, ?_, ?_, s.hpq, hN⟩
  · rw [div_lt_iff₀ hqR]; linarith [s.hlo]
  · rw [lt_div_iff₀ hq'R]; linarith [s.hhi]
  · have hl' : ((s.p : ℝ) + s.p') < α * ((s.q : ℝ) + s.q') := hl
    rw [div_lt_iff₀ (by positivity)]; linarith

end HeckeMahler
