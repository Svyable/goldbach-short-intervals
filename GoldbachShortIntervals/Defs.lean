module

public import Mathlib

@[expose] public section

/-- An even natural number that is a sum of two primes.
Verbatim copy of `GoldbachNumber` in `Challenge.lean` (kept in sync).
`Challenge.lean` stands alone for the Palomar layout and is not imported
by solution-side files: importing the `Challenge` lib's root module does
not resolve in this scaffold (both `import` and `public import` leave
the name unknown), so solution files use this copy instead — the same
pattern as `Erdos517/Defs.lean` in `Svyable/erdos-517`. -/
def GoldbachNumber (n : ℕ) : Prop :=
  Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q
