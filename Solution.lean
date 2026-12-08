module

public import Mathlib
public import GoldbachShortIntervals.Defs

/-!
# Solution — Goldbach numbers in short intervals, constant 123
## Conditional assembly (Burner 3G1b)

Transcription + the largest provable fragment, per
`../goldbach-selberg-3G1.md` (§1, §4) and Cully–Hugill–Dudek §4
(arXiv:2206.00433), read firsthand.

## What is proved here (sorry-free)

- `interval_nonempty` — the interval has positive length for `x ≥ 2`.
- `constant_122_75` — pure arithmetic: `2.5571 < 122.75 * (1/8 - 10⁻³⁹) / 6`
  and `122.75 < 123`.
- `h_le_x` — the interval length `122.75 * log²x` is at most `x` for
  `x ≥ 1.1·10¹⁸` (crude bound `log x < 4 * x ^ (1/4 : ℝ)`).
- `small_x_goldbach` — from Goldbach verified to `4·10¹⁸`, every
  `x ∈ [2, 1.1·10¹⁸)` has a Goldbach number in `(x, x + 2]`.
- `assembly_contradiction` — from the sub-interval Selberg bound (i) and
  the no-Goldbach lower bound (ii), with `δ = 122.75 log²x / (2x)`,
  `a = 10⁻¹³`, a contradiction follows for `x ≥ 1.1·10¹⁸`.
- `goldbach_of_selberg` — the conditional assembly: from (i) + (ii) +
  (iii) Goldbach verified to `4·10¹⁸`, plus the range condition
  `δ ≤ 10⁻¹³` for large `x`, Theorem 1 follows.

## What is NOT proved here (explicit hypotheses, never hidden)

- (i) `SelbergThetaBound` / `SelbergSubBound` — Chirre–Hagen Theorem 3
  (§4) and its sub-interval form (5.1). Blocked on the explicit-formula /
  zero-counting core (missing from Mathlib) and on the mpmath numerical
  step `I₂ ≤ 34794.8` (§4.2.1). The ψ-input `SelbergPsiBound` (Theorem 2,
  §3) is transcribed the same way.
- (ii) `NoGoldbachLowerBound` — the Cully–Hugill–Dudek §4 lower bound.
  Its proof needs the Montgomery–Vaughan covering argument, the
  leftmost-set principle for `∫_E t²`, and interval-integrability of the
  θ-step-function; see `research/CHD-LOWER-BOUND.md`. None of these is in
  Lean yet.
- (iii) `GoldbachVerifiedTo` — the computation up to `4·10¹⁸`
  (Herzog–Oliveira e Silva–Pardi); `decide` over `4·10¹⁸` is not feasible.
- The range condition `δ ≤ 10⁻¹³` for `x ≥ 1.1·10¹⁸`, i.e.
  `122.75 log²x / (2x) ≤ 10⁻¹³`: a tight numerical log estimate with no
  short proof from current Mathlib log bounds; taken as a hypothesis of
  the assembly. (The crude bound `log x < 4 * x ^ (1/4 : ℝ)` proves
  `h ≤ x` but is far too weak for this one.)
- The step from Theorem 3 to its sub-interval form (5.1) — monotonicity
  of the integral of a square — needs the same θ-integrability gap, so
  the assembly takes (5.1) itself as its hypothesis (i).

RH is labelled in every statement that rests on it. Nothing here is the
unconditional theorem: do not present `goldbach_of_selberg` as such.
-/

open Chebyshev
open MeasureTheory

@[expose] public section

/-- Selberg integral `J_θ(x, δ)` (Chirre–Hagen (1.1)), with Mathlib's
`Chebyshev.theta`. -/
noncomputable def selbergIntegralTheta (x δ : ℝ) : ℝ :=
  ∫ y in Set.Icc 1 x, (θ ((1 + δ) * y) - θ y - δ * y) ^ 2

/-- Selberg integral `J_ψ(x, δ)` (Chirre–Hagen (1.2)), with Mathlib's
`Chebyshev.psi`. -/
noncomputable def selbergIntegralPsi (x δ : ℝ) : ℝ :=
  ∫ y in Set.Icc 1 x, (ψ ((1 + δ) * y) - ψ y - δ * y) ^ 2

/-- Selberg integral over the sub-interval `[a * x, x]`, as used in
Chirre–Hagen §5 (5.1) and Cully–Hugill–Dudek §4. -/
noncomputable def selbergIntegralThetaSub (x δ a : ℝ) : ℝ :=
  ∫ y in Set.Icc (a * x) x, (θ ((1 + δ) * y) - θ y - δ * y) ^ 2

/-- Chirre–Hagen Theorem 2 (§3): the ψ-input, transcribed exactly.
Assume RH. For `x ≥ 10¹³` and `δ ∈ (0, 10⁻¹³]`:
`J_ψ(x, δ) ≤ 2.2258 · δ · log²(2.0001/δ) · x²`.
UNPROVED in Lean (blocker 1: explicit formula / zero counting). Stated
as a Prop-valued definition so the assembly can take it as a hypothesis;
it is NOT claimed as proved. -/
def SelbergPsiBound : Prop :=
  RiemannHypothesis →
    ∀ x δ : ℝ, 10 ^ 13 ≤ x → 0 < δ → δ ≤ 1 / 10 ^ 13 →
      selbergIntegralPsi x δ
        ≤ 2.2258 * δ * (Real.log (2.0001 / δ)) ^ 2 * x ^ 2

/-- Chirre–Hagen Theorem 3 (§4): the Selberg-integral bound, transcribed
exactly. Assume RH. For `x ≥ 10¹³` and `δ ∈ (0, 10⁻¹³]`:
`J_θ(x, δ) ≤ 2.5571 · δ · log²(2.0001/δ) · x²`.
UNPROVED in Lean (blockers 1–2: explicit formula / zero counting, plus
the mpmath numerical step `I₂ ≤ 34794.8` in §4.2.1). Stated as a
Prop-valued definition; NOT claimed as proved. -/
def SelbergThetaBound : Prop :=
  RiemannHypothesis →
    ∀ x δ : ℝ, 10 ^ 13 ≤ x → 0 < δ → δ ≤ 1 / 10 ^ 13 →
      selbergIntegralTheta x δ
        ≤ 2.5571 * δ * (Real.log (2.0001 / δ)) ^ 2 * x ^ 2

/-- Chirre–Hagen (5.1): the Selberg bound on the sub-interval `[a * x, x]`,
for `a ∈ [10⁻¹³, 1)`. This is Theorem 3 restricted to the sub-interval
(monotonicity of the integral of a square); the restriction step needs
interval-integrability of the θ-step-function, a noted gap — see
`research/CHD-LOWER-BOUND.md`. -/
def SelbergSubBound : Prop :=
  ∀ x δ a : ℝ, 10 ^ 13 ≤ x → 0 < δ → δ ≤ 1 / 10 ^ 13 → 1 / 10 ^ 13 ≤ a → a < 1 →
    selbergIntegralThetaSub x δ a
      ≤ 2.5571 * δ * (Real.log (2.0001 / δ)) ^ 2 * x ^ 2

/-- Cully–Hugill–Dudek §4 lower bound (the Montgomery–Vaughan argument),
transcribed exactly. If `(x, x + h]` contains no Goldbach number, with
`1 ≤ h ≤ x`, `a ∈ (0, 1/2]`, `δ ≤ h / (2x)`, then the Selberg integral
over `[a * x, x]` exceeds `δ²x³/3 · (1/8 − a³)`.
PROOF NOT FORMALIZED: the covering argument + the leftmost-set principle
+ θ-integrability are not yet in Lean; see `research/CHD-LOWER-BOUND.md`.
This is hypothesis (ii) of the conditional assembly. -/
def NoGoldbachLowerBound : Prop :=
  ∀ x h δ a : ℝ, 2 ≤ x → 1 ≤ h → h ≤ x → 0 < a → a ≤ 1 / 2 →
    0 < δ → δ ≤ h / (2 * x) →
    (∀ n : ℕ, x < n → (n : ℝ) ≤ x + h → ¬ GoldbachNumber n) →
    δ ^ 2 * x ^ 3 / 3 * (1 / 8 - a ^ 3) < selbergIntegralThetaSub x δ a

/-- The computational input: Goldbach verified up to `N`
(Herzog–Oliveira e Silva–Pardi, Math. Comp. 83 (2014): every even
`n ≤ 4·10¹⁸` is a sum of two primes). Stated as an explicit hypothesis —
`decide` over `4·10¹⁸` is not feasible in Lean. -/
def GoldbachVerifiedTo (N : ℝ) : Prop :=
  ∀ n : ℕ, Even n → (n : ℝ) ≤ N → GoldbachNumber n

open Real in
/-- The interval in Chirre–Hagen Theorem 1 is nonempty: for `x ≥ 2`,
`log x ≥ log 2 > 0`, so `123 log²x > 0`. -/
theorem interval_nonempty (x : ℝ) (hx : 2 ≤ x) :
    x < x + 123 * (Real.log x) ^ 2 := by
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hpos : 0 < 123 * (Real.log x) ^ 2 := by positivity
  linarith

/-- Pure-arithmetic constant computation (Chirre–Hagen §5): with
`a = 10⁻¹³`, the threshold constant `6 · 2.5571 / (1/8 − a³)` is below
122.75, and 122.75 < 123. -/
theorem constant_122_75 :
    (2.5571 : ℝ) < 122.75 * (1 / 8 - (1 / 10 ^ 13 : ℝ) ^ 3) / 6 ∧
      (122.75 : ℝ) < 123 := by
  constructor <;> norm_num

/-- The interval length `h = 122.75 * log²x` is at most `x` for
`x ≥ 1.1·10¹⁸`, via the crude bound `log x < 4 * x ^ (1/4 : ℝ)`
(from `log t ≤ t - 1`). -/
theorem h_le_x {x : ℝ} (hx : 11 * 10 ^ 17 ≤ x) :
    122.75 * (Real.log x) ^ 2 ≤ x := by
  have hxpos : (0:ℝ) < x := by linarith
  have hlog : Real.log x < 4 * x ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)
    rw [Real.log_rpow hxpos] at h1
    have h2 : (0:ℝ) < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _
    linarith
  have h3 : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hxpos)]
    norm_num
  have hsq : (Real.log x) ^ 2 < 16 * x ^ (1 / 2 : ℝ) := by
    have h4 : (Real.log x) ^ 2 < (4 * x ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hlog (Real.log_nonneg (by linarith : (1:ℝ) ≤ x))
        (by norm_num : (2 : ℕ) ≠ 0)
    rw [mul_pow, h3] at h4
    norm_num at h4
    exact h4
  have hsqrt : (1964:ℝ) ≤ Real.sqrt x := by
    have h1 : (1964:ℝ) ^ 2 ≤ 11 * 10 ^ 17 := by norm_num
    calc (1964:ℝ) = Real.sqrt ((1964:ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith)
  have h5 : x ^ (1 / 2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  rw [h5] at hsq
  have h6 : (122.75:ℝ) * (Real.log x) ^ 2 < 1964 * Real.sqrt x := by
    have h7 : (122.75:ℝ) * (Real.log x) ^ 2 < 122.75 * (16 * Real.sqrt x) :=
      mul_lt_mul_of_pos_left hsq (by norm_num)
    have heq : (122.75:ℝ) * (16 * Real.sqrt x) = 1964 * Real.sqrt x := by ring
    rw [heq] at h7
    exact h7
  have h8 : 1964 * Real.sqrt x ≤ x := by
    have h9 := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg x)
    rw [Real.mul_self_sqrt (le_of_lt hxpos)] at h9
    exact h9
  linarith [h6, h8]

/-- Small-`x` case: from Goldbach verified to `4·10¹⁸`, every `x` with
`2 ≤ x < 1.1·10¹⁸` has a Goldbach number in `(x, x + 2]`, hence in
`(x, x + 123 log²x]`. -/
theorem small_x_goldbach (hV : GoldbachVerifiedTo (4 * 10 ^ 18))
    {x : ℝ} (hx : 2 ≤ x) (hx0 : x < 11 * 10 ^ 17) :
    ∃ n : ℕ, Even n ∧ x < n ∧ (n : ℝ) ≤ x + 2 ∧ GoldbachNumber n := by
  have hxpos : (0:ℝ) < x := by linarith
  set m : ℕ := ⌊x⌋₊ + 1 with hm
  have hm_gt : x < (m : ℝ) := by
    rw [hm]
    push_cast
    exact Nat.lt_floor_add_one x
  have hm_le : (m : ℝ) ≤ x + 1 := by
    rw [hm]
    push_cast
    have hfl := Nat.floor_le hxpos.le
    linarith
  by_cases hE : Even m
  · refine ⟨m, hE, hm_gt, by linarith, ?_⟩
    apply hV m hE
    have h4 : (11:ℝ) * 10 ^ 17 + 1 ≤ 4 * 10 ^ 18 := by norm_num
    linarith [hm_le, hx0, h4]
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hE
    have hE2 : Even (m + 1) := hodd.add_one
    refine ⟨m + 1, hE2, by push_cast; linarith [hm_gt], by push_cast; linarith [hm_le], ?_⟩
    apply hV (m + 1) hE2
    push_cast
    have h4 : (11:ℝ) * 10 ^ 17 + 2 ≤ 4 * 10 ^ 18 := by norm_num
    linarith [hm_le, hx0, h4]

/-- Assembly algebra (Chirre–Hagen §5): from the sub-interval Selberg
bound (i) and the no-Goldbach lower bound (ii), with
`δ = 122.75 log²x / (2x)` and `a = 10⁻¹³`, a contradiction follows for
`x ≥ 1.1·10¹⁸` — provided the range condition `δ ≤ 10⁻¹³` holds (taken
as a hypothesis: the numerical log estimate behind it has no short
Mathlib proof; see the header). -/
theorem assembly_contradiction
    (hJ : SelbergSubBound) (hLB : NoGoldbachLowerBound)
    {x : ℝ} (hx : 11 * 10 ^ 17 ≤ x)
    (hδ13 : (122.75 * (Real.log x) ^ 2) / (2 * x) ≤ 1 / 10 ^ 13)
    (hno : ∀ n : ℕ, x < n → (n : ℝ) ≤ x + 122.75 * (Real.log x) ^ 2 → ¬ GoldbachNumber n) :
    False := by
  have hxpos : (0:ℝ) < x := by linarith
  have hx2 : (2:ℝ) ≤ x := by linarith
  have hxne : (x:ℝ) ≠ 0 := ne_of_gt hxpos
  have hlog1 : (1:ℝ) < Real.log x := by
    have hexp : Real.exp 1 < x := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      linarith [hx]
    exact (Real.lt_log_iff_exp_lt hxpos).mpr hexp
  have hlogpos : (0:ℝ) < Real.log x := by linarith
  have hlog2sq : (1:ℝ) < (Real.log x) ^ 2 := by
    have h := pow_lt_pow_left₀ hlog1 (by norm_num : (0:ℝ) ≤ 1) (two_ne_zero)
    simpa using h
  set δ : ℝ := (122.75 * (Real.log x) ^ 2) / (2 * x) with hδ
  have hδpos : (0:ℝ) < δ := by
    rw [hδ]
    apply div_pos
    · exact mul_pos (by norm_num) (pow_pos hlogpos 2)
    · linarith
  have hδx : (2.0001:ℝ) / δ ≤ x := by
    rw [div_le_iff₀ hδpos]
    have hdx : x * δ = 122.75 * (Real.log x) ^ 2 / 2 := by
      rw [hδ]
      field_simp
    rw [hdx]
    have h2 : (122.75:ℝ) * 1 < 122.75 * (Real.log x) ^ 2 :=
      mul_lt_mul_of_pos_left hlog2sq (by norm_num)
    linarith
  -- Upper bound from (i), on the sub-interval.
  have hUp : selbergIntegralThetaSub x δ (1 / 10 ^ 13 : ℝ) ≤
      2.5571 * δ * (Real.log (2.0001 / δ)) ^ 2 * x ^ 2 := by
    apply hJ x δ (1 / 10 ^ 13 : ℝ)
    · have h10 : (10:ℝ) ^ 13 ≤ 11 * 10 ^ 17 := by norm_num
      linarith
    · exact hδpos
    · exact hδ13
    · exact le_refl _
    · norm_num
  -- Lower bound from (ii).
  have hLow : δ ^ 2 * x ^ 3 / 3 * (1 / 8 - (1 / 10 ^ 13 : ℝ) ^ 3) <
      selbergIntegralThetaSub x δ (1 / 10 ^ 13 : ℝ) := by
    apply hLB x (122.75 * (Real.log x) ^ 2) δ (1 / 10 ^ 13 : ℝ)
    · exact hx2
    · have h1 : (1:ℝ) < 122.75 * (Real.log x) ^ 2 := by
        have h2 := mul_lt_mul_of_pos_left hlog2sq (by norm_num : (0:ℝ) < 122.75)
        linarith
      linarith
    · exact h_le_x hx
    · norm_num
    · norm_num
    · exact hδpos
    · rw [hδ]
    · exact hno
  -- Combine: compare the two bounds.
  have hlogδ : Real.log (2.0001 / δ) ≤ Real.log x :=
    (Real.log_le_log_iff (div_pos (by norm_num) hδpos) hxpos).mpr hδx
  have hlogδpos : (0:ℝ) < Real.log (2.0001 / δ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hδpos]
    linarith [hδ13]
  have hlogδsq : (Real.log (2.0001 / δ)) ^ 2 ≤ (Real.log x) ^ 2 :=
    pow_le_pow_left₀ hlogδpos.le hlogδ 2
  have h1 : δ ^ 2 * x ^ 3 / 3 * (1 / 8 - (1 / 10 ^ 13 : ℝ) ^ 3) <
      2.5571 * δ * (Real.log x) ^ 2 * x ^ 2 := by
    have hle : 2.5571 * δ * (Real.log (2.0001 / δ)) ^ 2 * x ^ 2 ≤
        2.5571 * δ * (Real.log x) ^ 2 * x ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hlogδsq (by positivity : (0:ℝ) ≤ 2.5571 * δ)
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ x ^ 2)
      exact h3
    linarith [hLow, hUp, hle]
  -- Divide by `δ * x ^ 2`: `δ * x * (1/8 - a³) / 3 < 2.5571 * log²x`.
  have h2 : δ * x * (1 / 8 - (1 / 10 ^ 13 : ℝ) ^ 3) / 3 < 2.5571 * (Real.log x) ^ 2 := by
    have h1' : (δ * x * (1 / 8 - (1 / 10 ^ 13 : ℝ) ^ 3) / 3) * (δ * x ^ 2) <
        (2.5571 * (Real.log x) ^ 2) * (δ * x ^ 2) := by
      have e1 : δ ^ 2 * x ^ 3 / 3 * (1 / 8 - (1 / 10 ^ 13 : ℝ) ^ 3)
          = (δ * x * (1 / 8 - (1 / 10 ^ 13 : ℝ) ^ 3) / 3) * (δ * x ^ 2) := by ring
      have e2 : 2.5571 * δ * (Real.log x) ^ 2 * x ^ 2
          = (2.5571 * (Real.log x) ^ 2) * (δ * x ^ 2) := by ring
      rw [e1, e2] at h1
      exact h1
    exact lt_of_mul_lt_mul_right h1' (le_of_lt (show (0:ℝ) < δ * x ^ 2 by positivity))
  -- Substitute `δ * x = 122.75 * log²x / 2` and divide by `log²x`.
  have hdx : δ * x = 122.75 * (Real.log x) ^ 2 / 2 := by
    rw [hδ]
    field_simp
  rw [hdx] at h2
  have h4 : (122.75 * (1 / 8 - (1 / 10 ^ 13 : ℝ) ^ 3) / 6) * (Real.log x) ^ 2 <
      2.5571 * (Real.log x) ^ 2 := by
    have h3' : (122.75 * (Real.log x) ^ 2 / 2) * (1 / 8 - (1 / 10 ^ 13 : ℝ) ^ 3) / 3
        = (122.75 * (1 / 8 - (1 / 10 ^ 13 : ℝ) ^ 3) / 6) * (Real.log x) ^ 2 := by ring
    rw [h3'] at h2
    exact h2
  have h5 : 2.5571 * (Real.log x) ^ 2 <
      (122.75 * (1 / 8 - (1 / 10 ^ 13 : ℝ) ^ 3) / 6) * (Real.log x) ^ 2 :=
    mul_lt_mul_of_pos_right constant_122_75.1 (by positivity : (0:ℝ) < (Real.log x) ^ 2)
  linarith [h4, h5]

/-- Conditional assembly (Chirre–Hagen §5, via Cully–Hugill–Dudek §4):
assuming (i) the Selberg sub-interval bound, (ii) the no-Goldbach lower
bound, and (iii) Goldbach verified to `4·10¹⁸` — plus the range condition
`δ ≤ 10⁻¹³` for large `x` — every `x ≥ 2` has a Goldbach number in
`(x, x + 123 log²x]`. This is the largest provable fragment: the three
hypotheses are the analytic/computational inputs, and the range condition
is the one numerical log estimate with no short Mathlib proof.
NOT the unconditional theorem: do not present it as such. -/
theorem goldbach_of_selberg
    (hJ : SelbergSubBound) (hLB : NoGoldbachLowerBound)
    (hV : GoldbachVerifiedTo (4 * 10 ^ 18))
    (hδ13 : ∀ x : ℝ, 11 * 10 ^ 17 ≤ x →
      (122.75 * (Real.log x) ^ 2) / (2 * x) ≤ 1 / 10 ^ 13) :
    ∀ x : ℝ, 2 ≤ x →
      ∃ n : ℕ, x < n ∧ (n : ℝ) ≤ x + 123 * (Real.log x) ^ 2 ∧ GoldbachNumber n := by
  intro x hx
  by_cases hx0 : x < 11 * 10 ^ 17
  · obtain ⟨n, _hn_even, hn_gt, hn_le, hn_gold⟩ := small_x_goldbach hV hx hx0
    refine ⟨n, hn_gt, ?_, hn_gold⟩
    have h2 : (2:ℝ) ≤ 123 * (Real.log x) ^ 2 := by
      have hlog2 : (0.6931471803:ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hlogx : Real.log 2 ≤ Real.log x :=
        (Real.log_le_log_iff (by norm_num) (by linarith)).mpr hx
      have hlt : (0.6931471803:ℝ) < Real.log x := lt_of_lt_of_le hlog2 hlogx
      have hsq : (0.6931471803:ℝ) ^ 2 < (Real.log x) ^ 2 :=
        pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)
      nlinarith [hsq]
    linarith [hn_le, h2]
  · push_neg at hx0
    by_contra hcon
    push_neg at hcon
    exact assembly_contradiction hJ hLB hx0 (hδ13 x hx0) (fun n hn1 hn2 => hcon n hn1 (by
      have hnn : (0:ℝ) ≤ (Real.log x) ^ 2 := sq_nonneg _
      linarith [hn2, hnn]))
