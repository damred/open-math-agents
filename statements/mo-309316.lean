import Mathlib

/-!
# Do independent row variances determine a limiting singular-value law?

Source: https://mathoverflow.net/questions/309316 (Neuromath, CC BY-SA)
Credit: @damred

We state a negative answer: the stated conditions need not even give
convergence in probability of the empirical singular-value distribution
to a deterministic law. We use the usual Marchenko–Pastur normalization
and aspect ratio one. The question explicitly allows a choice of laws.
The variances are iid uniform on [1,2], and even *all* entries are
independent conditional on the variances.

For row i choose a positive integer amplitude aᵢ = r i + 1. Given Vᵢ = v,
the row's entries are iid: a uniform sign times aᵢ √v with probability
1/aᵢ² and zero otherwise. The first conjunct checks these moments. The
amplitudes depend on the row, never on the matrix size: the finite product
spaces below give the consistent square restrictions of a single array.
The question does not require the standardized entry laws to agree between
rows. This does not address the stronger common-law or Lindeberg hypotheses.

A single bounded continuous test function on normalized singular values
whose averages do not tend in probability to any constant suffices.
-/

namespace OMA.S_mo_309316

open MeasureTheory Matrix Filter Topology
open scoped ENNReal
noncomputable section

def sign (b : Bool) : ℝ := if b then 1 else -1

def entry (a : ℕ) (v : ℝ) (b : Bool) (z : Fin ((a + 1) ^ 2)) : ℝ :=
  if z.val = 0 then sign b * ((a : ℝ) + 1) * Real.sqrt v else 0

abbrev Signs (n : ℕ) := Fin n × Fin n → Bool

abbrev Marks (r : ℕ → ℕ) (n : ℕ) :=
  (p : Fin n × Fin n) → Fin ((r p.1 + 1) ^ 2)

def sample (r : ℕ → ℕ) (n : ℕ) (v : Fin n → ℝ)
    (b : Signs n) (z : Marks r n) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => entry (r i) (v i) (b (i,j)) (z (i,j))

/-- Uniform counting on each full array of marks or signs is precisely
independent uniform sampling in every coordinate. -/
def law (r : ℕ → ℕ) (n : ℕ) :
    Measure ((Fin n → ℝ) × Signs n × Marks r n) :=
  (volume.restrict (Set.Icc (1 : Fin n → ℝ) 2)).prod
    ((PMF.uniformOfFintype (Signs n)).toMeasure.prod
      (PMF.uniformOfFintype (Marks r n)).toMeasure)

/-- The normalized singular values are square roots of the eigenvalues
of the Gram matrix divided by n. -/
def statistic {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∑ j, φ (Real.sqrt ((isHermitian_conjTranspose_mul_self X).eigenvalues j / n))) / n

def bad (r : ℕ → ℕ) (φ : ℝ → ℝ) (c ε : ℝ) (n : ℕ) : ℝ≥0∞ :=
  law r n {ω | ε ≤ |statistic (sample r n ω.1 ω.2.1 ω.2.2) φ - c|}

theorem main : ∃ r : ℕ → ℕ,
    (∀ i : ℕ, ∀ v ∈ Set.Icc (1 : ℝ) 2,
      let a := r i
      (∑ b : Bool, ∑ z : Fin ((a + 1) ^ 2), entry a v b z) = 0 ∧
      (∑ b : Bool, ∑ z : Fin ((a + 1) ^ 2), (entry a v b z) ^ 2) /
        (2 * ((a : ℝ) + 1) ^ 2) = v) ∧
    ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ t, |φ t| ≤ 1) ∧
      ∀ c : ℝ, ∃ ε : ℝ, 0 < ε ∧
        ¬ Tendsto (bad r φ c ε) atTop (𝓝 0) := by
  sorry

end
end OMA.S_mo_309316
