import OMAReductions.R_oeis_a237203_R1_H2_R2_H1_R1

-- Source: https://oeis.org/A237203 (Zhi-Wei Sun)
-- Credit: @damred

theorem OMA.solution : OMA.R_oeis_a237203_R1_H2_R2_H1_R1.H1 := by
  intro m j hm hj
  let r := Nat.log 2 (4 * m)
  have hr : 0 < r := Nat.log_pos (by decide : 1 < 2) (by omega)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hm' : 0 < ((2 * m : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * m by omega)
  have hpow : (2 : ℝ) ^ r ≤ 2 * ((2 * m : ℕ) : ℝ) := by
    have h : 2 ^ r ≤ 4 * m := Nat.pow_log_le_self 2 (by omega)
    rw [show 4 * m = 2 * (2 * m) by omega] at h
    exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hd : (2 / 3 : ℝ) * (r : ℝ) < Real.log (2 * ((2 * m : ℕ) : ℝ)) := by
    have htwo : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [mul_comm (r : ℝ)] at hlog
    exact (mul_lt_mul_of_pos_right htwo hr').trans_le hlog
  have hj' : (9 : ℝ) * (j : ℝ) ^ 2 ≤ ((2 * m : ℕ) : ℝ) * (r : ℝ) ^ 2 := by
    exact_mod_cast hj
  have hs : 3 * (j : ℝ) ≤ Real.sqrt (2 * m : ℕ) * (r : ℝ) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hm'.le]
    rw [show (3 : ℝ) ^ 2 = 9 by norm_num]
    exact hj'
  calc
    ((2 * j : ℕ) : ℝ) = 2 / 3 * (3 * (j : ℝ)) := by push_cast; ring
    _ ≤ 2 / 3 * (Real.sqrt (2 * m : ℕ) * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = Real.sqrt (2 * m : ℕ) * (2 / 3 * (r : ℝ)) := by ring
    _ < _ := mul_lt_mul_of_pos_left hd (Real.sqrt_pos.2 hm')
