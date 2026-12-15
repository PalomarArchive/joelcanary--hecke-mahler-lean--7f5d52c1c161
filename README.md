# Linear independence of Hecke–Mahler values at `B^{-t}` and `B^{-t-1}`

Lean 4 proofs, with Mathlib, of the following statement about the Hecke–Mahler series
`h_θ(z) = ∑_{k ≥ 1} ⌊kθ⌋ z^k`.

> **Theorem.** Let `θ ∈ (0, 1)` be irrational and let `B ≥ 2`, `t ≥ 1` be integers. Then `1`, `h_θ(B^{-t})` and
> `h_θ(B^{-t-1})` are linearly independent over `ℚ`.

The two points are multiplicatively dependent (`B^{-t-1} = B^{-t} · B^{-1}`), and nothing is assumed about the
continued fraction of `θ`.

| Result | Lean name | File |
|---|---|---|
| The series of `h_θ(z)` converges for `0 ≤ z < 1` | `HeckeMahler.summable_H` | `HeckeMahler/Generating.lean` |
| `1, h_θ(B^{-t}), h_θ(B^{-t-1})` are linearly independent over `ℚ` | `HeckeMahler.hecke_mahler_linearIndependent` | `HeckeMahler/Theorem.lean` |
| With `S(s) = ∑_{n ≥ 1} 2^{-s⌊n log₂ 3⌋}`: `1, S(s), S(s+1)` are linearly independent over `ℚ` for every integer `s ≥ 1` | `HeckeMahler.S_linearIndependent` | `HeckeMahler/Corollary.lean` |

The statements, with the two definitions they use, are in [`Challenge.lean`](Challenge.lean);
[`Solution.lean`](Solution.lean) imports the proofs. No `sorry`, no `native_decide`; every result depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## The proof

Write `α = 1/θ > 1` and `f_α(z) = ∑_{n ≥ 1} z^{⌊nα⌋}`.

1. **`z f_α(z) = (1 − z) h_θ(z)`** (`Generating.lean`). `(1 − z) h_θ(z)` is the sum of the jumps of `⌊kθ⌋`,
   and the jumps are exactly at `k = ⌊nα⌋ + 1`, each of size one.
2. **Farey pairs** (`SternBrocot.lean`, `Farey.lean`). For every `N` there are neighbours `p/q < α < p'/q'`
   (`p'q − pq' = 1`) whose mediant is also below `α`, with `q ≤ p` and `p' − p ≥ N`. They come from the
   Stern–Brocot descent; no continued-fraction theory is used. For such a pair, `⌊nα⌋ = ⌊np/q⌋` for
   `n < q + q'`, while at `n₀ = q + q'` the two floors are `p + p'` and `p + p' − 1`.
3. **The gap** (`Series.lean`). With `g = f_{p/q}`, `m = p + p' − 1` and `0 ≤ z < 1`:
   `(1 − z) z^m ≤ g(z) − f_α(z) ≤ z^m / (1 − z)`.
4. **Integrality** (`Integrality.lean`). `⌊(n + q)p/q⌋ = ⌊np/q⌋ + p` gives
   `(B^{up} − 1) g(B^{-u}) ∈ ℤ`.
5. **A common multiple** (`CommonMultiple.lean`). With `X = B^p`, `L = (X^t − 1)(1 + X + ⋯ + X^t)` is a multiple
   of `X^t − 1` and of `X^{t+1} − 1`, and `L < 2 X^{2t}`.
6. **Conclusion** (`MainF.lean`, `Theorem.lean`). If `d₀ + d₁ f_α(B^{-t}) + d₂ f_α(B^{-t-1}) = 0` with integers
   `dᵢ`, then `L` times the gap part is an integer of absolute value at most `4(|d₁| + |d₂|) B^{-t(p' − p − 1)}`,
   hence `0` once `p' − p` is large. The two gaps then have sizes `≍ B^{-tm}` and `≍ B^{-(t+1)m}`, which forces
   `d₁ = d₂ = 0`, and then `d₀ = 0`. Clearing denominators gives the statement over `ℚ`.

The corollary is the case `θ = 1/log₂ 3`, `B = 2`, `t = s`; `Corollary.lean` also proves that `log₂ 3` is
irrational. `1 − S(1)` is the constant of [OEIS A401012](https://oeis.org/A401012).

## Background

The series `∑ (g − 1) g^{-⌊jβ⌋}` was studied by Bundschuh (1980); the algebraic independence of values of
Hecke–Mahler series at several points is known under conditions on the partial quotients of `θ` or on the bases
(Nishioka, Masser, and later work on Sturmian numbers). Bugeaud, Kim, Laurent and Nogueira (2021) proved the
linear independence of `1, ξ₀, ξ₁` for Sturmian numbers with the same base and slope, by a method close to this
one. The statement here is that of a manuscript by the author, submitted for publication; the sources and the
comparison with earlier results are in `formalization.yaml`.

## Build

```sh
lake exe cache get
lake build
```

Lean and Mathlib 4.35.0.

## Licence

Apache License 2.0, see [`LICENSE`](LICENSE).
