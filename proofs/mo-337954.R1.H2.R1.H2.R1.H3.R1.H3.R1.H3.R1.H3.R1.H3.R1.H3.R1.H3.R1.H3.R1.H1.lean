import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Credit: @damred
-- Source: https://mathoverflow.net/questions/337954
-- After clearing denominators the only extra factor is 12^4.
-- It is coprime to d, so divisibility of the cubic also gives d ∣ L.
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro r t hr h
  let d := 36 * r + 1
  let u := 108 * t + 1
  let L := t * ((9 * r + 1)^2 + 81 * (9 * r + 1) * t + 2187 * t^2) + 2 * r^2
  change d ∣ 9 * u^3 - 1 at h
  change 81 * ((4*r - 1)^2 + 256*(L/d)) = (d + 6*u)^2 + 4*((9*u^3 - 1)/d)
  have hc : Nat.Coprime d 12 := by
    change Nat.gcd d 12 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec, show d % 12 = 1 by dsimp [d]; omega]
    decide
  have hc' : Nat.Coprime d 20736 := Nat.Coprime.pow_right 4 hc
  have ident : 81 * (4*r - 1)^2 * d + 20736 * L =
      (d + 6*u)^2 * d + 4 * (9*u^3 - 1) := by
    dsimp [d, u, L]
    have h₁ : 1 ≤ 4*r := by omega
    have h₂ : 1 ≤ 9 * (108*t + 1)^3 := by
      exact Nat.succ_le_of_lt (by positivity)
    zify [h₁, h₂]
    ring
  have hL : d ∣ L := by
    apply hc'.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_left d (81 * (4*r - 1)^2))).mpr
    rw [ident]
    exact Nat.dvd_add (Nat.dvd_mul_left _ _) (dvd_mul_of_dvd_right h _)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < d by dsimp [d]; omega)
  calc
    _ = 81 * (4*r - 1)^2 * d + 20736 * (L/d*d) := by ring
    _ = (d + 6*u)^2 * d + 4 * (9*u^3 - 1) := by
      rw [Nat.div_mul_cancel hL, ident]
    _ = (d + 6*u)^2 * d + 4 * ((9*u^3 - 1)/d*d) := by rw [Nat.div_mul_cancel h]
    _ = _ := by ring
