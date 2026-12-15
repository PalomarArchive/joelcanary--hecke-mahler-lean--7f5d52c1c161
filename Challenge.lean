/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Apache License 2.0, see LICENSE.
-/

module

public import Mathlib

/-!
# Linear independence of Hecke–Mahler values at multiplicatively dependent points

For `θ ∈ (0, 1)`, the Hecke–Mahler series is `h_θ(z) = ∑_{k ≥ 1} ⌊kθ⌋ z^k`. Classical results on its
values (Bundschuh, Nishioka, Masser, and the Sturmian-number literature) concern a single point, several
points with multiplicatively independent bases, or unbounded partial quotients of `θ`.

* `hecke_mahler_linearIndependent`: for **every** irrational `θ ∈ (0, 1)` and integers `B ≥ 2`, `t ≥ 1`,
  the numbers `1`, `h_θ(B^{-t})` and `h_θ(B^{-t-1})` are linearly independent over `ℚ`.
  The two points are multiplicatively dependent, and no condition on the continued fraction of `θ` is assumed.
* `S_linearIndependent`: with `S(s) = ∑_{n ≥ 1} 2^{-s ⌊n log₂ 3⌋}`, the numbers `1`, `S(s)`, `S(s+1)` are
  linearly independent over `ℚ` for every integer `s ≥ 1`.
* `summable_H`: the series defining `h_θ(z)` converges for `0 ≤ z < 1`, so `H θ z` is its actual sum.

The proof is elementary: Farey neighbours of `1/θ`, a periodicity giving integrality of
`(B^{up} - 1) g(B^{-u})` for the rational approximant `g`, and a size argument.
-/

@[expose] public section

namespace HeckeMahler

/-- The Hecke–Mahler series `h_θ(z) = ∑_{k ≥ 1} ⌊kθ⌋ z^k`. The sum runs over all `k : ℕ`; the term `k = 0`
is `0`. It is a `tsum`, which is the actual sum when the series converges (see `summable_H`). -/
noncomputable def H (θ z : ℝ) : ℝ := ∑' k : ℕ, ((⌊(k : ℝ) * θ⌋ : ℤ) : ℝ) * z ^ k

/-- The series of `h_θ(z)` converges for `0 < θ < 1` and `0 ≤ z < 1`. -/
theorem summable_H {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun k : ℕ => ((⌊(k : ℝ) * θ⌋ : ℤ) : ℝ) * z ^ k) := by
  sorry

/-- **Theorem.** For irrational `θ ∈ (0, 1)` and integers `B ≥ 2`, `t ≥ 1`, the numbers
`1, h_θ(B^{-t}), h_θ(B^{-t-1})` are linearly independent over `ℚ`. -/
theorem hecke_mahler_linearIndependent {θ : ℝ} (hθ : Irrational θ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {B t : ℕ} (hB : 2 ≤ B) (ht : 1 ≤ t) :
    LinearIndependent ℚ ![(1 : ℝ), H θ ((B : ℝ) ^ t)⁻¹, H θ ((B : ℝ) ^ (t + 1))⁻¹] := by
  sorry

/-- `S(s) = ∑_{n ≥ 1} 2^{-s ⌊n log₂ 3⌋}` (the sum runs over `n + 1` for `n : ℕ`). -/
noncomputable def S (s : ℕ) : ℝ :=
  ∑' n : ℕ, (2 : ℝ) ^ (-((s : ℤ) * ⌊((n : ℝ) + 1) * Real.logb 2 3⌋))

/-- **Corollary.** `1, S(s), S(s+1)` are linearly independent over `ℚ` for every integer `s ≥ 1`. -/
theorem S_linearIndependent {s : ℕ} (hs : 1 ≤ s) :
    LinearIndependent ℚ ![(1 : ℝ), S s, S (s + 1)] := by
  sorry

end HeckeMahler
