module

import Mathlib

/-!
# Challenge — Goldbach numbers in short intervals (Chirre–Hagen, constant 123)

Theorem 1 of Chirre & Hagen, "On Goldbach numbers in short intervals",
arXiv:2512.23534 (Dec 2025), Res. Number Theory 12 (2026) art. 82
(refereed): assuming the Riemann Hypothesis, for every real `x ≥ 2` there
is an even integer in `(x, x + 123 log²x]` that is a sum of two primes.
This improves Cully-Hugill–Dudek's constant 9696 to 123. (Do NOT use the
Hexagon / Vynohradov–Hubbard constant-1 version: its provenance states
the proofs were "produced largely by Claude" and the author "has not
independently verified the analytic proofs".)

Status: statement only. The proof needs the explicit formula for ψ(x)
under RH + Saffari–Vaughan averaging — the analytic core that is missing
from Mathlib (see `Solution.lean` and the gap spec in the parent
directory's `GRH-MINDBLOWERS.md` §1). Nothing here is proved.

The "unconditional" in this package means: conditional only on the
machine-verified Dirichlet-GRH import (`lsernau/grh-lean`,
`LFunction_ne_zero_of_half_lt_re`; RH for ζ is part of it). No human has
read the Nov 20 archive end-to-end; Clay still lists RH unsolved. That
caveat must stay attached to every claim from this package.
-/

/-- An even natural number that is a sum of two primes. -/
def GoldbachNumber (n : ℕ) : Prop :=
  Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q

/-- Chirre–Hagen Theorem 1, as a conditional statement: RH is taken as a
hypothesis (the import discharges it; the hypothesis is kept explicit so
the statement is honest about what it rests on). -/
theorem goldbach_in_short_interval (hRH : RiemannHypothesis) :
    ∀ x : ℝ, 2 ≤ x →
      ∃ n : ℕ, x < n ∧ (n : ℝ) ≤ x + 123 * (Real.log x) ^ 2 ∧ GoldbachNumber n := by
  sorry
