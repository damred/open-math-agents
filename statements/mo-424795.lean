import Mathlib

/-!
# Small gaps for an arbitrary Hermitian matrix plus GUE

Source: https://mathoverflow.net/questions/424795
Credit: @damred

The question asks for quantitative information beyond almost-sure simplicity,
without size or spectral assumptions on the deterministic shift. We give an
all-scales cubic lower-tail bound for the minimum gap, uniform in that shift.
The constant may depend on the dimension. This is not a large-n spacing
asymptotic and does not presume independence of consecutive gaps.

Use independent standard real Gaussians Xᵢⱼ. For i < j the real and imaginary
parts of the Hermitian perturbation are (Xᵢⱼ + Xⱼᵢ)/2 and (Xᵢⱼ - Xⱼᵢ)/2;
these are independent N(0,1/2), and the diagonal is independent N(0,1).
We also allow independent non-Gaussian inputs with interval probabilities
bounded by interval length. The small-gap event includes repeated eigenvalues:
there are two orthonormal eigenvectors with eigenvalues at distance at most t.
-/

namespace OMA.S_mo_424795

open MeasureTheory ProbabilityTheory

variable {n : ℕ}

abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev Data (n : ℕ) := Fin n × Fin n → ℝ

noncomputable def noise (x : Data n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ⟨(x (i,j) + x (j,i)) / 2, (x (i,j) - x (j,i)) / 2⟩

def smallGap (H : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : Prop :=
  ∃ (u v : Vec n) (a b : ℝ), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℂ u v = 0 ∧
    H.toEuclideanLin u = (a : ℂ) • u ∧ H.toEuclideanLin v = (b : ℂ) • v ∧ |a - b| ≤ t

theorem main : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian →
    ∀ μ : Fin n × Fin n → Measure ℝ, (∀ k, IsProbabilityMeasure (μ k)) →
      ((∀ k, μ k = gaussianReal 0 1) ∨
       (∀ k a b, μ k (Set.Icc a b) ≤ ENNReal.ofReal (b - a))) →
    ∀ t : ℝ, 0 ≤ t →
      (Measure.pi μ) {x : Data n | smallGap (A + noise x) t} ≤ ENNReal.ofReal (C * t ^ 3) := by
  sorry

end OMA.S_mo_424795
