import Mathlib

/-!
# A103990: Reduced numerators of the hypercube line-picking integrand sqrt(Pi)*I(n,0).

Source: https://oeis.org/A103990
Credit: @science-prince

For a positive integer `n`, the expected distance between two independent uniform random points
in the unit `n`-dimensional hypercube `[0, 1]^n` can be written via Michael Trott's algorithm
(Eric Weisstein, MathWorld, Hypercube Line Picking, `HypercubeLinePicking.nb`) as
`∫_0^∞ I(n, x) dx`, where `I(n, x)` is obtained from
`(1 / √π) * (x^(-2) - x^(-2 - 2n) * (-1 + exp(-x^2) + √π * x * erf(x))^n)`
by repeatedly integrating by parts any term `a(x) * x^m` with `m < -1` and non-constant `a(x)`
via `a(x) * x^m ↦ -(1 / (m + 1)) * x^(m + 1) * a'(x)` until a fixed point is reached, and then
subtracting the Laurent principal part (all terms of degree `≤ -1` in `x` as `x → 0`).

Writing `g(x) = √π * erf(x)` (so `g'(x) = 2 * exp(-x^2)` and `g(x) = 2x + O(x^3)` as `x → 0`),
every term in `√π * I(n, x)` has the form `c * x^m * exp(-k * x^2) * g(x)^j` with `c ∈ ℚ`, and
each integration-by-parts step maps `(m, k, j)` (for `m < -1` and `k > 0 ∨ j > 0`) linearly to
`(2k / (m + 1)) * (m + 2, k, j) - (2j / (m + 1)) * (m + 1, k + 1, j - 1)`. At the fixed point,
subtracting the Laurent principal part and taking `x → 0` evaluates `(0, k, 0)` to `1`,
`(-1, k, 1)` to `2`, and all other terminal monomials to `0`.

OEIS A103990 (`a(n)`) and A103991 (`b(n)`) are the reduced numerators and reduced denominators
of `√π * I(n, 0)` for `n ≥ 1`. Gerald McGarvey (Aug 11 2009) conjectured that
`a(n) / b(n) = (2 / 3) * (n^3 - n^2 + 2 * n + 1) / (2 * n + 1)` for all `n ≥ 1`.
-/

namespace OMA.S_oeis_a103990

/-- The limit as `x → 0` (after subtracting the Laurent principal part of degree `≤ -1`) of
the result of applying Michael Trott's repeated integration-by-parts reduction to the monomial
`x^m * exp(-k * x^2) * (√π * erf(x))^j`. -/
def evalTerm (m : ℤ) (k j : ℕ) : ℚ :=
  if m < -1 ∧ (0 < k ∨ 0 < j) then
    let term1 : ℚ :=
      if 0 < k then
        ((2 * k : ℤ) : ℚ) / ((m + 1 : ℤ) : ℚ) * evalTerm (m + 2) k j
      else 0
    let term2 : ℚ :=
      if 0 < j then
        (-(2 * j : ℤ) : ℚ) / ((m + 1 : ℤ) : ℚ) * evalTerm (m + 1) (k + 1) (j - 1)
      else 0
    term1 + term2
  else if m = 0 ∧ j = 0 then
    1
  else if m = -1 ∧ j = 1 then
    2
  else
    0
termination_by (-1 - m).toNat
decreasing_by all_goals omega

/-- The rational value `√π * I(n, 0)` of the hypercube line-picking integrand at `x = 0`
defined by Michael Trott's algorithm for dimension `n ≥ 1`. -/
def sqrtPiI0 (n : ℕ) : ℚ :=
  evalTerm (-2) 0 0 -
    ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1 - b),
      ((n.choose b * (n - b).choose c : ℕ) : ℚ) *
        ((-1 : ℚ) ^ (n - b - c)) *
        evalTerm ((c : ℤ) - 2 * (n : ℤ) - 2) b c

/-- OEIS A103990: reduced numerator of `√π * I(n, 0)`. -/
def a (n : ℕ) : ℤ := (sqrtPiI0 n).num

/-- OEIS A103991: reduced denominator of `√π * I(n, 0)`. -/
def b (n : ℕ) : ℕ := (sqrtPiI0 n).den

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (a n : ℚ) / (b n : ℚ) =
        (2 / 3 : ℚ) * ((n : ℚ) ^ 3 - (n : ℚ) ^ 2 + 2 * (n : ℚ) + 1) / (2 * (n : ℚ) + 1) := by
  sorry

end OMA.S_oeis_a103990
