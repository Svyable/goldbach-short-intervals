# Goldbach numbers in short intervals — Chirre–Hagen, constant 123

Scaffolded 2026-12-08 (Burner 3GM). Palomar-style package, toolchain
v4.35.0-rc2. No repo, no PR, no submission.

**Theorem** (Chirre & Hagen, arXiv:2512.23534, Res. Number Theory 12
(2026) art. 82, Thm 1 — refereed, verified firsthand): assuming RH, for
every real x ≥ 2 there is an even integer in (x, x + 123 log²x] that is
a sum of two primes. The word "Goldbach" in the statement is the gasp.

**Status:** 1 lemma proved (`interval_nonempty`, pure real analysis),
4 sorries (incl. the placeholder def). The analytic input (explicit formula for ψ(x) under RH +
zero counting + Selberg-integral bound) is the missing Mathlib core —
the same core blocking 770/985/695/462. The assembly is stated as
`goldbach_of_selberg` (from a precisely stated Selberg-bound hypothesis);
the hypothesis's exact constants must still be fixed against §4 of the
paper before assembly work begins.

**Honesty:** everything here is conditional on the machine-verified
Dirichlet-GRH import; no human has read the Nov 20 archive end-to-end;
Clay still lists RH unsolved. Never present as unconditional.

## Lean check

Attempt: `lake env lean Challenge.lean` / `Solution.lean` — bounded
attempt on this cell (see below). If starved, CI is the checker.

## Lean check verdict (Dec 8, 06:22 CST)

`lean Challenge.lean` (direct, rc2 toolchain, LEAN_PATH from the
erdos-514 prebuilt Mathlib oleans): **timed out at 200s, exit 124, no
output** — the cell starved it (load ~2.8 even after a runtime restart;
I/O-bound on olean reads, same pattern as the 770/985 attempts).
Nothing is Lean-checked, including the one proved lemma
(`interval_nonempty`, pure real analysis — the proof text is elementary
and should elaborate on a quiet cell or via CI). CI is the checker.
