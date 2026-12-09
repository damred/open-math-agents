import OMAReductions.R_mo_412276_R1_H2_R1

-- Step mo-412276.R1.H2.R1.H1: hypothesis H1 of reduction mo-412276.R1.H2.R1
-- Credit: @damred
-- H1 := ∀ x : ℕ, 60 < x → x ≤ 80 → ∃ j : ℕ, OMA.S_mo_412276.T^[j] (3 ^ x) = 1

/-! Each of the twenty trajectories is checked by kernel evaluation; `j` is the exact number of
Collatz steps from `3 ^ x` to `1`. -/

theorem OMA.solution : OMA.R_mo_412276_R1_H2_R1.H1 := by
  intro x h1 h2
  interval_cases x
  · exact ⟨738, by decide +kernel⟩
  · exact ⟨729, by decide +kernel⟩
  · exact ⟨728, by decide +kernel⟩
  · exact ⟨727, by decide +kernel⟩
  · exact ⟨726, by decide +kernel⟩
  · exact ⟨795, by decide +kernel⟩
  · exact ⟨794, by decide +kernel⟩
  · exact ⟨793, by decide +kernel⟩
  · exact ⟨792, by decide +kernel⟩
  · exact ⟨791, by decide +kernel⟩
  · exact ⟨790, by decide +kernel⟩
  · exact ⟨789, by decide +kernel⟩
  · exact ⟨788, by decide +kernel⟩
  · exact ⟨924, by decide +kernel⟩
  · exact ⟨786, by decide +kernel⟩
  · exact ⟨922, by decide +kernel⟩
  · exact ⟨784, by decide +kernel⟩
  · exact ⟨783, by decide +kernel⟩
  · exact ⟨782, by decide +kernel⟩
  · exact ⟨781, by decide +kernel⟩
