import OMAReductions.R_oeis_a230121_R3_H1_R1_H4_R2

/-!
Credit: @damred
Put a = r-2s and D = m s². Start with a Pythagorean quadruple
(X,Y,Z,T) satisfying Y-X = 3D and T-Z = D. Then the translates
(X-1,Y,Z+1,T+1) and (X,Y-1,Z-2,T-2) give triangular identities.
The lower bound excludes the single obstruction m = s = a = 1
for the first translate.
-/

open OMA.R_oeis_a230121_R3_H1_R1_H4_R2

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a230121_R3_H1_R1_H4_R2.H1 := by
  intro n r s hn hs hr hd
  obtain ⟨a,ha⟩ : ∃ a, r = 2*s+a := ⟨r-2*s, by omega⟩
  have ha0 : 0 < a := by omega
  obtain ⟨m,hm⟩ : ∃ m, n = (r*r+r*s+s*s)*m ∨ n+3 = (r*r+r*s+s*s)*m := by
    rcases hd with ⟨m,h⟩ | ⟨m,h⟩
    · exact ⟨m,Or.inl h⟩
    · exact ⟨m,Or.inr h⟩
  have hm0 : 0 < m := by
    cases m with
    | zero => simp only [Nat.mul_zero] at hm; omega
    | succ => omega
  let D := m*s*s
  let X := m*s*a
  let Y := X+3*D
  let Z := Y+m*(a+s)*(a+s)
  let T := Z+D
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos hm0 hs) hs
  have hX : 2 ≤ X := by
    have hmX : m ≤ X := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl m) hs) ha0
    have hsX : s ≤ X := by
      simpa only [Nat.one_mul,Nat.mul_one] using Nat.mul_le_mul (Nat.mul_le_mul hm0 (Nat.le_refl s)) ha0
    have haX : a ≤ X := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul (Nat.mul_le_mul hm0 hs) (Nat.le_refl a)
    by_cases h : 2 ≤ X
    · exact h
    · have h₁ : m = 1 := by omega
      have h₂ : s = 1 := by omega
      have h₃ : r = 3 := by omega
      rw [h₁,h₂,h₃] at hm
      omega
  have hY : X < Y := by unfold Y; omega
  have hZ : Y < Z := Nat.lt_add_of_pos_right (Nat.mul_pos
    (Nat.mul_pos hm0 (Nat.add_pos_left ha0 s)) (Nat.add_pos_left ha0 s))
  have hT : Z < T := by unfold T; omega
  have hsum : X+Y+Z = (r*r+r*s+s*s)*m := by
    rw [ha]
    unfold Z Y X D
    grind only
  have hnorm : X*X+Y*Y+Z*Z = T*T := by
    unfold T Z Y X D
    grind only
  have hlin : Y+3*Z = X+3*T := by unfold T Y; omega
  rcases hm with hm | hm
  · obtain ⟨x,hx⟩ : ∃ x, X = x+1 := ⟨X-1, by omega⟩
    refine ⟨x,Y,Z+1,T+1,by omega,by omega,by omega,by omega,halves _ _ _ _ ?_⟩
    rw [hx] at hnorm hlin
    grind only
  · obtain ⟨y,hy⟩ : ∃ y, Y = y+1 := ⟨Y-1, by omega⟩
    obtain ⟨z,hz⟩ : ∃ z, Z = z+2 := ⟨Z-2, by omega⟩
    obtain ⟨t,ht⟩ : ∃ t, T = t+2 := ⟨T-2, by omega⟩
    refine ⟨X,y,z,t,by omega,by omega,by omega,by omega,halves _ _ _ _ ?_⟩
    rw [hy,hz,ht] at hnorm hlin
    grind only
