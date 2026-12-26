import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

-- Credit: @bigdegenenergy
-- Credit: @damred
-- Put s = k(X-Y)-1 and D = kp-A. The first equation forces s ≤ 6
-- and X(ks-2D) = s(s-2). Except at s = 2 this bounds X by 24.

private theorem short_gap (s b c X : ℕ) (hs : 1 ≤ s) (h : s ≠ 2)
    (he : b*X + 2*s = c*X + s*s) : X+2*s ≤ s*s ∨ X+s*s ≤ 2*s := by
  rcases Nat.lt_trichotomy b c with hl | heq | hg
  · have hm := Nat.mul_le_mul_right X (show b+1 ≤ c from hl)
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  · subst b
    have hh : s*s = 2*s := by omega
    exact (h (Nat.eq_of_mul_eq_mul_right hs hh)).elim
  · have hm := Nat.mul_le_mul_right X (show c+1 ≤ b from hg)
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro A k X Y p q hA hk hp hXY ht hkA hAk hY hAX hAY
  let s := k*(X-Y)-1
  let D := k*p-A
  have hs : 1 ≤ s := by unfold s; omega
  have he : s+1 = k*(X-Y) := by unfold s; omega
  have hks : k ≤ s+1 := by
    rw [he]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1 ≤ X-Y by omega)
  have hd : D+A = k*p := by unfold D; omega
  have hb : D ≤ 3*k := by omega
  have hx : s+(k*Y+1) = k*X := by
    rw [Nat.mul_sub] at he
    omega
  have hx' : k*X+2 = 2*p+s := by omega
  have hD : D*X = p*s := by
    have h : D*X + A*X = p*s + A*X := by
      rw [← Nat.add_mul, hd, hAX, ← Nat.mul_add, hx, Nat.mul_assoc, Nat.mul_left_comm k p]
    exact Nat.add_right_cancel h
  have hAs : A*s+2*D = 2*D*p := by
    have hh : (D+A)*s + 2*D = (2*p+s)*D := by
      rw [hd, ← hx', Nat.add_mul, Nat.mul_assoc k X D, Nat.mul_comm X D, hD, Nat.mul_assoc]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm D s, Nat.mul_right_comm 2 p D] at hh
    omega
  have hs6 : s ≤ 6 := by
    have ht' := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p hb)
    rw [← Nat.mul_assoc, Nat.mul_assoc 3] at ht'
    by_cases h : s ≤ 6
    · exact h
    · have hlow := Nat.mul_le_mul_right (s-6) (show 257 ≤ A by omega)
      rw [Nat.mul_sub A s 6] at hlow
      omega
  have heq : k*s*X + 2*s = 2*D*X + s*s := by
    rw [Nat.mul_right_comm k s X, ← Nat.add_mul, hx', Nat.add_mul,
      Nat.mul_assoc 2 p s, ← hD, Nat.mul_assoc 2 D X]
  by_cases h2 : s = 2
  · have hx2 : k*X = 2*p := by omega
    have hdk : D = k := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < X by omega)
      rw [hD, h2, Nat.mul_comm p 2, hx2]
    have hsum : q*(2*p+1) + k*Y + 4*p = p*(2*p+1) := by
      have hk' : A+k = k*p := by omega
      rw [← hx2, ← hAY, ← Nat.add_mul, hk', Nat.mul_right_comm k p Y, ← Nat.add_mul]
      rw [show k*Y+4 = k*X+1 by omega, Nat.mul_comm (k*X+1) p]
    by_cases hq : q+3 ≤ p
    · have hm := Nat.mul_le_mul_right (2*p+1) hq
      rw [Nat.add_mul] at hm
      omega
    · have hm := Nat.mul_le_mul_right (2*p+1) (show p ≤ q+2 by omega)
      rw [Nat.add_mul] at hm
      omega
  have hshort := short_gap s (k*s) (2*D) X hs h2 heq
  have hX : X ≤ 24 := by
    have hsq := Nat.mul_le_mul_left s hs6
    omega
  have hk5 : 5 ≤ k := by
    apply Nat.le_of_not_gt
    intro h
    have h1 := Nat.mul_le_mul (show k ≤ 4 by omega) (show Y ≤ 23 by omega)
    have h3 := Nat.mul_le_mul_right p (show k ≤ 4 by omega)
    omega
  have he1 : X-Y = 1 := by
    by_cases h : X-Y = 1
    · exact h
    · have hm := Nat.mul_le_mul hk5 (show 2 ≤ X-Y by omega)
      omega
  rw [he1, Nat.mul_one] at he
  have hX12 : 12 ≤ X := by
    have h1 := Nat.mul_le_mul_right p (show k ≤ 7 by omega)
    have h3 := Nat.mul_le_mul_right Y (show k ≤ 7 by omega)
    omega
  have h7 : k = 7 := by
    have cases : k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases cases with h5 | h6 | h7
    · rw [show s = 4 by omega] at hshort
      omega
    · rw [h6] at hY
      omega
    · exact h7
  rw [h7, show s = 6 by omega] at heq
  have hd' : 2*D ≤ 40 := by
    by_cases hl : 42 ≤ 2*D
    · have hm := Nat.mul_le_mul_right X hl
      omega
    · omega
  have hm := Nat.mul_le_mul_right X hd'
  have h12 : X = 12 := by omega
  have h11 : Y = 11 := by omega
  rw [h7, h11] at hY
  have h40 : p = 40 := by omega
  rw [h7, h11, h12, h40] at hAX
  rw [h7, h11, h12] at hAY
  omega
