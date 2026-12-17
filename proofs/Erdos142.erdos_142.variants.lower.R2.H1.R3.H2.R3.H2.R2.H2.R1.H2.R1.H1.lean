import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1_H2_R1


open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro c ε hc he
  have ht : 0 < log 3 := log_pos (by norm_num)
  have hevent := (isLittleO_log_rpow_atTop he).bound
    (by positivity : 0 < c * (log 3) ^ ε / 3)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hevent, eventually_gt_atTop 1] with m hm h1
  have h : (1:ℝ) < m := by exact_mod_cast h1
  have hp : (0:ℝ) < m := by linarith
  have hl := log_pos h
  simp only [Real.norm_eq_abs, abs_of_pos hl, abs_of_pos (rpow_pos_of_pos hp ε)] at hm
  have hu : 3 * log m ≤ c * log ((3:ℝ)^m)^ε := by
    rw [log_pow, mul_rpow hp.le ht.le]
    linarith
  rw [neg_mul, exp_neg, one_div]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  calc
    (m:ℝ) * log m ^ 2 ≤ m * (m:ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le (by linarith [log_le_sub_one_of_pos hp]) _) hp.le
    _ = exp (3 * log m) := by
      rw [show (3:ℝ) = ((3:ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log hp]
      ring
    _ ≤ _ := exp_le_exp.mpr hu
