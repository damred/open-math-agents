import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R1_H4_R1

private lemma exp_square_bound (A c : ℝ) (ha : 1 < A) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      Real.exp (-c * Real.log x ^ A) * x ^ (2 : ℝ) ≤ K := by
  let T := (2 / c) ^ (A - 1)⁻¹
  have ht : 0 < T := by unfold T; positivity
  refine ⟨Real.exp (2*T), Real.exp_pos _, ?_⟩
  intro x hx
  have hlog := Real.log_nonneg hx
  have hxpos : 0 < x := by linarith
  rw [Real.rpow_def_of_pos hxpos, ← Real.exp_add, Real.exp_le_exp]
  by_cases h : Real.log x ≤ T
  · have h' := mul_nonneg hc.le (Real.rpow_nonneg hlog A)
    linarith
  · have h' : 2 / c ≤ Real.log x ^ (A-1) := by
      calc
        2 / c = T ^ (A - 1) := (Real.rpow_inv_rpow (by positivity) (sub_pos.mpr ha).ne').symm
        _ ≤ _ := Real.rpow_le_rpow ht.le (le_of_not_ge h) (sub_pos.mpr ha).le
    have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h') hlog
    have hpow : Real.log x ^ A = Real.log x ^ (A-1) * Real.log x := by
      simpa using Real.rpow_add_of_nonneg hlog (sub_pos.mpr ha).le (show (0:ℝ) ≤ 1 by norm_num)
    rw [hpow]
    linarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1_H4_R1.H1 := by
  intro A c ha hc
  obtain ⟨K,hK,bound⟩ := exp_square_bound A c ha hc
  have h2 : (1:ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hl : 0 < Real.log 2 := by linarith
  refine ⟨K / (Real.log 2)^2, by positivity, ?_⟩
  intro j hj
  have hx : (2:ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ (2:ℕ)^j from le_self_pow₀ (by decide) (by omega))
  have hg := bound (((2 ^ j : ℕ) : ℝ) * Real.log 2) (by nlinarith)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.rpow_two, le_div_iff₀ (by positivity)]
  rw [Real.rpow_two, mul_pow, ← mul_assoc] at hg
  exact hg
