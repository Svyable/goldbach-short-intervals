# Cully–Hugill–Dudek §4 lower bound — transcription and Lean gaps

Date: 2026-12-08 (Burner 3G1b). Paper read firsthand:
Cully-Hugill & Dudek, "An explicit mean-value estimate for the PNT in
intervals", arXiv:2206.00433v2, §4 (pp. "4 An explicit bound for Goldbach
numbers"). The Chirre–Hagen paper (arXiv:2512.23534) uses the same
argument with its own constants (202 → 2.5571, `a = 10⁻¹³`, `C = 122.75`
instead of `C = 9696`).

## 1. The argument, transcribed (CHD §4)

From their Theorem 1 (Selberg bound, constant 202): for `x ≥ 10⁸`,
`δ ∈ (0, 10⁻⁸]`, `a ∈ [10⁻⁸, 1)`:

    ∫_{ax}^x |θ(t + δt) − θ(t) − δt|² dt ≤ 202 · δ · x² · log²x.   (24)

Suppose `(x, x + h]` contains no sum of two primes, `1 ≤ h ≤ x`. Then,
for any `y`, at least one of the two intervals

    (y, y + h/2],  (x − y, x − y + h/2]                            (25)

contains no prime. Both intervals can be written as

    (x/2 + kh/2, x/2 + (k+1)h/2],

and for any `k ∈ K = [(2a−1)x/h + 1, (1−2a)x/h − 1]` with `a ∈ (0, 1/2]`,
which defines one of the intervals in (25), there is another `k ∈ K`
defining the other interval, such that both lie in `(ax, x − ax]`. Each
pair lies symmetrically about the midpoint of `(ax, x − ax]`, so
`(ax, x − ax]` is completely covered by at most `(1−2a)x/h` pairs of
the form (25). Therefore at least `(1−2a)x/h` of these intervals
covering `(ax, x − ax]` contain no prime.

As these intervals span `h/2`, for `δ ≤ h/(2x)`:

    |θ(t + δt) − θ(t) − δt| = δt

on a set `I` of `t ∈ (ax, x − ax]` of measure `(1/2 − a)x`. Therefore

    ∫_{ax}^x |θ(t + δt) − θ(t) − δt|² dt > ∫_I δ²t² dt
        > δ² ∫_{ax}^{x/2} t² dt = δ²x³/3 · (1/8 − a³).

Taking `δ = h/(2x)` with `h = C log²x`, this contradicts (24) for

    C ≥ 6·202 / (1/8 − a³),

and all `x` satisfying `log²x / x ≤ 2 / (10⁸·C)`. The lower bound on `C`
is minimised at the smallest `a = 10⁻⁸`, giving `C = 9696`, for all
`x ≥ 6·10¹⁴`; the computation in [22] (Goldbach to `4·10¹⁸`) closes
`x ≥ 2`.

In Chirre–Hagen's version the same computation with constant 2.5571,
`a = 10⁻¹³` gives `C > 6·2.5571/(1/8 − a³) ≈ 122.7408`, so `C = 122.75`
works whenever `122.75·(log x)²/(2x) ≤ 10⁻¹³`, true for `x ≥ 1.1·10¹⁸`.

## 2. What the Lean fragment takes, and what it does not prove

`Solution.lean` states the lower bound as the Prop-valued definition
`NoGoldbachLowerBound` (hypothesis (ii) of the conditional assembly) and
proves the assembly from it. The proof of the lower bound itself is NOT
in Lean. Its three missing pieces, in order of difficulty:

### (a) The covering / pairing argument

"If `(x, x+h]` has no Goldbach number, then for every `y` one of the
two intervals in (25) is prime-free; the intervals cover `(ax, x−ax]`
in symmetric pairs; at least `(1−2a)x/h` of them are prime-free."

This is elementary counting (no analysis), but it is a real
formalization: it needs prime-counting in intervals, the pairing
`k ↔ k'` symmetric about `x/2`, and the measure estimate for the
prime-free set `I`. Estimated 150–300 lines of Lean, mostly about
`Finset`/`Nat.Prime` interval combinatorics. No Mathlib blocker in
principle — just work nobody has done.

### (b) The leftmost-set principle

"For `I ⊆ (ax, x]` measurable with `μ(I) ≥ (1/2 − a)x`,
`∫_I t² dt ≥ ∫_{ax}^{x/2} t² dt`."

Proof: write `∫_I t² = ∫_{ax}^{x/2} t² + ∫_{I ∩ (x/2, x]} t² − ∫_{(ax,x/2]\I} t²`;
on `I ∩ (x/2, x]` we have `t² ≥ (x/2)²`, on `(ax, x/2] \ I` we have
`t² ≤ (x/2)²`, and
`μ(I ∩ (x/2, x]) − μ((ax, x/2] \ I) = μ(I) − (x/2 − ax) ≥ 0`.
Needs measurable-set integral comparisons in Mathlib
(`MeasureTheory` set-integral monotonicity). Estimated 50–100 lines.

### (c) Interval-integrability of the θ-step-function

Both the lower bound and the step from Theorem 3 to its sub-interval
form (5.1) need `IntervalIntegrable` of
`t ↦ (θ((1+δ)t) − θ(t) − δt)²` on `[1, x]`. `θ` is a step function with
finitely many jumps (at the primes `≤ (1+δ)x`); the route is
`θ(t) = ∑_{p ∈ P} log p · 𝟙_{[p,∞)}(t)` for the finite set `P` of primes
`≤ (1+δ)x`, each indicator interval-integrable, finite sums and affine
reparametrisation preserving integrability. Mathlib has the pieces
(`Chebyshev.theta`, indicator integrability); nobody has assembled them
for `θ`. Estimated 50–100 lines. This is the single most reusable gap:
it also unblocks the (5.1) restriction step.

## 3. The remaining numerical gap (range condition)

The assembly takes as a hypothesis, for `x ≥ 1.1·10¹⁸`:

    122.75 · (log x)² / (2x) ≤ 10⁻¹³.

At `x = 1.1·10¹⁸` this holds with only ~4% slack (`log²x ≈ 1725`
against a budget of `≈ 1792`), so no crude bound proves it: the bound
`log x < 4·x^(1/4)` used for `h_le_x` is far too weak here (it would
need `x ≥ 10³¹`). A proof would need a verified numerical bound on
`log` at `1.1·10¹⁸` (e.g. via `Real.exp` interval bounds) plus
monotonicity of `log²x / x` for `x ≥ e²` — or a verified
`Real.log` computation for the endpoint. This is a separate small
numerical project, not a Mathlib gap.

## 4. Status

- Transcription (Theorem 2, Theorem 3, (5.1), lower bound, verified-to):
  done in `Solution.lean` as Prop-valued definitions, RH-labelled.
- Proved in Lean: `interval_nonempty`, `constant_122_75`, `h_le_x`,
  `small_x_goldbach`, `assembly_contradiction`, `goldbach_of_selberg`
  (conditional assembly).
- Open: (a), (b), (c) above, the range condition, the explicit-formula
  core (blocker 1, shared with 770/985/695/462 — burner 3A9), the mpmath
  step `I₂ ≤ 34794.8` (blocker 2), and the `4·10¹⁸` computation (blocker 3,
  stays a hypothesis).
