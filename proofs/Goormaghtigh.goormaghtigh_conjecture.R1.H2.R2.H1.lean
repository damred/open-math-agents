import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H2_R2

-- Credit: @damred

/-!
The four-digit case needs no elliptic-curve machinery. Subtracting y²+y
leaves a product of two coprime factors equal to y³. If they are a³ and b³,
their difference must be 2ab+1, too small even for consecutive cubes.
-/

namespace FourDigits

private lemma impossible {d y : ℕ} (hy : 4 ≤ y)
    (h : d * (d + 2*y + 1) = y^3) : False := by
  have cop : d.Coprime (d + 2*y + 1) := by
    refine Nat.coprime_of_dvd fun p hp hd he => ?_
    have hpy : p ∣ y := hp.dvd_of_dvd_pow (h ▸ dvd_mul_of_dvd_left hd (d + 2*y + 1))
    have h0 : p ∣ d + 2*y := dvd_add hd (dvd_mul_of_dvd_right hpy 2)
    exact hp.not_dvd_one ((Nat.dvd_add_right h0).mp he)
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd d (d + 2*y + 1)) from
      by rw [Nat.isUnit_iff]; exact cop.gcd_eq_one) h
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd (d + 2*y + 1) d) from
      by rw [Nat.isUnit_iff]; exact cop.symm.gcd_eq_one)
    ((mul_comm ..).trans h)
  have hab : a * b = y := by
    apply Nat.pow_left_injective (by decide : 3 ≠ 0)
    change (a * b)^3 = y^3
    rw [mul_pow, ← ha, ← hb, h]
  have hlt : a < b := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 3
    omega
  have gap := Nat.mul_le_mul_right (b^2 + a*b + a^2) hlt
  nlinarith [Nat.mul_le_mul_right b hlt]

end FourDigits

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H2_R2.H1 := by
  intro x y hy _ hxy h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy.le
  exact (FourDigits.impossible (d := d) hy (by nlinarith)).elim
