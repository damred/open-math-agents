import OMAReductions.R_oeis_a325480_R1_H3_R2

-- Step oeis-a325480.R1.H3.R2.H4: hypothesis H4 of reduction oeis-a325480.R1.H3.R2
-- Credit: @damred
-- H4 := ∀ i < 77, checkOwnerSeed 39 i = true

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2.H4 := by
  unfold OMA.R_oeis_a325480_R1_H3_R2.H4
  decide +kernel

