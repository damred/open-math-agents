import Mathlib

/-!
# A230059: Conjectural number of irreducible zeta values of weight 2*n+1 and depth three.

Source: https://oeis.org/A230059
Credit: @vivanpoddar

The sequence (offset 1) begins 0, 0, 0, 0, 1, 2, 2, 4, 5, 6, 8, 10, 11, 14, 16, 18, 21, 24, 26, 30, ...
Its terms are the values predicted by the Broadhurst-Kreimer conjecture, and the entry records
three conjectural descriptions of the sequence:
  (F1) Conjecturally, a(n) = [((n-1)^2-1)/12] for n > 1.
  (F2) Conjecturally, g.f.: x^5*(1+x-x^2)/((1-x)*(1-x^2)*(1-x^3)).
  (F3) Conjecturally, a(n) = if(n<5, 0, (1/2)*(-2*a(n-3) - 4*a(n-2) - 4*a(n-1) + n^2 - 5*n + 2)).
       (Jean-Francois Alcover, Feb 23 2019)

Reading: formula (F1) is used as the definition (the bracket is the floor, and a(0) = a(1) = 0),
and the theorem states that the conjectural generating function (F2) and the conjectural
recurrence (F3) describe this same sequence. The recurrence is stated for n >= 5 in the
division-free form 2*a(n) = -2*a(n-3) - 4*a(n-2) - 4*a(n-1) + n^2 - 5*n + 2.

Numerical check (Python): (F1) reproduces all 29 terms of the DATA section; (F2) and (F3) agree
with (F1) for all n < 300.
-/

namespace OMA.S_oeis_a230059

open PowerSeries

/-- A230059 by formula (F1): `a(n) = floor(((n-1)^2-1)/12)` for `n > 1`, and `0` for `n ≤ 1`. -/
def a (n : ℕ) : ℤ := if n ≤ 1 then 0 else (((n : ℤ) - 1) ^ 2 - 1) / 12

/-- The conjectural generating function (F2) and the conjectural recurrence (F3) of the entry
agree with formula (F1). -/
theorem main :
    (PowerSeries.mk a * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3)) =
      (X ^ 5 * (1 + X - X ^ 2) : PowerSeries ℤ)) ∧
    ∀ n : ℕ, 5 ≤ n →
      2 * a n = -2 * a (n - 3) - 4 * a (n - 2) - 4 * a (n - 1) + (n : ℤ) ^ 2 - 5 * n + 2 := by
  sorry

end OMA.S_oeis_a230059
