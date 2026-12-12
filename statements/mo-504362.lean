import Mathlib

/-!
# Quantitative lower bounds for convolution of mean-zero Lipschitz functions

Source <https://mathoverflow.net/questions/504362>

The functions are real and integrable, have unit L¹ norm and zero integral,
and are extended by zero off the closed unit interval. The Lipschitz bounds
apply on the interval, allowing jumps of the extensions at its endpoints.
The convolution is the Lebesgue convolution on ℝ.

The quantitative lower-bound question is phrased as a computable positive
dyadic bound uniform in both functions. Natural Lipschitz bounds suffice
because real bounds can be rounded up. The computable function takes the
two bounds as input and returns the exponent of the reciprocal power of two.
Keeping the first bound fixed also bounds the infimum over the second function.
-/

namespace OMA.S_mo_504362

open MeasureTheory
open scoped NNReal

def admissible (L : ℕ) (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ Function.support f ⊆ Set.Icc (0 : ℝ) 1 ∧
    LipschitzOnWith (L : ℝ≥0) f (Set.Icc (0 : ℝ) 1) ∧
    (∫ x, ‖f x‖) = 1 ∧ (∫ x, f x) = 0

theorem main :
    ∃ exponent : ℕ × ℕ → ℕ, Computable exponent ∧
      ∀ (Lf Lg : ℕ) (f g : ℝ → ℝ), admissible Lf f → admissible Lg g →
        1 / (2 : ℝ) ^ exponent (Lf, Lg) ≤
          ∫ t, ‖convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume t‖ := by sorry

end OMA.S_mo_504362
