import OMAReductions.R_mo_501564_R1_H1_R1_H1_R1

-- Credit: @seionwon
-- Credit: @damred
open Pell OMA.R_mo_501564_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_mo_501564_R1_H1_R1_H1_R1.H2 := by
  intro d k hd hk hns
  obtain ⟨g, hg⟩ := IsFundamental.exists_of_not_isSquare
    (show 0 < d * k ^ 2 by positivity) (scaledNotSquare hns hk.ne')
  rw [leastX_eq hg]
  constructor
  · intro hlt
    obtain ⟨f, hf⟩ := IsFundamental.exists_of_not_isSquare hd hns
    refine ⟨f, hf, ?_⟩
    rintro ⟨z, hz⟩
    rw [leastX_eq hf] at hlt
    have he : f.x ^ 2 - d * k ^ 2 * z ^ 2 = 1 := by
      rw [mul_assoc, ← mul_pow, ← hz]
      exact f.prop
    exact (not_le_of_gt hlt) (hg.x_le_x (a := Solution₁.mk f.x z he) hf.1)
  · rintro ⟨f, hf, hnd⟩
    rw [leastX_eq hf]
    have he : g.x ^ 2 - d * (k * g.y) ^ 2 = 1 := by
      rw [mul_pow, ← mul_assoc]
      exact g.prop
    have hle : f.x ≤ g.x := hf.x_le_x (a := Solution₁.mk g.x (k * g.y) he) hg.1
    refine lt_of_le_of_ne hle ?_
    intro hxeq
    have hsq : d * f.y ^ 2 = d * (k * g.y) ^ 2 := by
      rw [← hxeq] at he
      have hfprop := f.prop
      omega
    exact hnd ⟨g.y, (sq_eq_sq₀ hf.2.1.le (mul_pos hk hg.2.1).le).mp
      (Int.eq_of_mul_eq_mul_left hd.ne' hsq)⟩
