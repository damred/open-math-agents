import OMAReductions.R_oeis_a256963_R1_H3_R1_H2_R1

-- Credit: @damred
-- Sources: https://oeis.org/A256963 and https://oeis.org/A005210
open Finset
open scoped Classical

private theorem centeredBound {T : Type} [Fintype T] [Nonempty T]
    (w q : T → ℝ) (hw : ∑ p, w p = 0) (hq : ∑ p, q p = 1) :
    (∑ p, w p * q p)^2 ≤ (∑ p, (w p)^2) *
      ((∑ p, (q p)^2) - 1 / (Fintype.card T : ℝ)) := by
  let c := 1 / (Fintype.card T : ℝ)
  have hc : (Fintype.card T : ℝ) ≠ 0 := by positivity
  have he : (∑ p, w p * (q p - c)) = ∑ p, w p * q p := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw, zero_mul, sub_zero]
  have hv : (∑ p, (q p - c)^2) = (∑ p, (q p)^2) - c := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      hq, sum_const, card_univ, nsmul_eq_mul]
    dsimp [c]
    field_simp
    ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ w (fun p => q p - c)
  rw [he, hv] at h
  exact h

theorem OMA.solution : OMA.R_oeis_a256963_R1_H3_R1_H2_R1.H1 := by
  intro d X w hw n hn
  let T := (Fin d → Bool) × Bool
  let q : T → ℝ := fun p => (∑ i ∈ range n, if X i = p then (1:ℝ) else 0) / n
  have avg (u : T → ℝ) :
      (∑ p, u p * q p) = (∑ i ∈ range n, u (X i)) / (n:ℝ) := by
    simp only [q, ← mul_div_assoc, mul_sum, ← Finset.sum_div]
    rw [sum_comm]
    apply congrArg (fun z : ℝ => z / (n:ℝ))
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (X i)]
    · rw [if_pos rfl, mul_one]
    · intro p _ hp
      rw [if_neg (Ne.symm hp), mul_zero]
    · simp
  have hq : ∑ p, q p = 1 := by
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simpa [div_self hn'] using avg (fun _ => 1)
  have h := centeredBound w q hw hq
  rw [avg w] at h
  exact h
