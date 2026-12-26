import OMAReductions.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R2

-- Credit: @amp2600
-- Credit: @damred
-- Bound the off-diagonal Gram entry by adding the coordinatewise
-- inequalities obtained from the square of a difference.
theorem OMA.solution : OMA.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R2.H2 := by
  intro n d x y hx hy
  have pair (a b : ℕ) : 2 * (a * b) ≤ a * a + b * b := by
    have h : (2 : ℤ) * ((a : ℤ) * b) ≤ (a : ℤ) * a + (b : ℤ) * b := by
      nlinarith only [sq_nonneg ((a : ℤ) - b)]
    exact_mod_cast h
  have h : (∑ i, 2 * (x i * y i)) ≤ ∑ i, (x i * x i + y i * y i) :=
    Finset.sum_le_sum (fun i _ => pair (x i) (y i))
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  omega
