import OMAReductions.R_oeis_a230121_R3_H1_R1_H4_R2

/-!
Credit: @damred
Put D = t-z and Y = X+bD. In the first family x = X-1, y = Y.
In the second x = X, y = Y-1, up to ordering. In either case
z+X+Y = n+1. The quadratic condition is obtained by dividing the
triangular identity by D, using e X² = m a² D.
For b = 2j+1 and e = 1 this recovers the family in
OMA.R_oeis_a230121_R3.quadratic_families with a in place of r.
Taking e = 2 also accommodates even b.
-/

open OMA.R_oeis_a230121_R3_H1_R1_H4_R2

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a230121_R3_H1_R1_H4_R2.H3 := by
  intro n b e m a s he _ D X Y Q hx hz hq
  have he0 : 0 < e := by omega
  have hxy : X ≤ Y := Nat.le_add_right _ _
  obtain ⟨z,hsum⟩ : ∃ z, X+Y+z = n+1 := ⟨n+1-(X+Y), by omega⟩
  have hyz : Y ≤ z := by omega
  have scale : e*(X*X) = m*a*a*D := by unfold X D; grind only
  let L := 2*(b+2)*X+(b*b+2*b)*D
  have expand : e*(2*(X*X)+L*D) = Q*D := by
    change e*(2*(X*X)+L*D) = (2*m*a*a + e*L)*D
    calc
      _ = 2*(e*(X*X))+e*L*D := by grind only
      _ = _ := by rw [scale]; grind only
  rcases hq with hq | hq
  · have h : 2*(X*X)+L*D+b*D = (2*n+3+D)*D := by
      apply Nat.eq_of_mul_eq_mul_left he0
      calc
        _ = e*(2*(X*X)+L*D)+e*b*D := by grind only
        _ = (Q+e*b)*D := by rw [expand]; grind only
        _ = _ := by rw [hq]; grind only
    obtain ⟨x,xe⟩ : ∃ x, X = x+1 := ⟨X-1, by omega⟩
    refine ⟨x,Y,z,z+D,by omega,by omega,hyz,by omega,halves _ _ _ _ ?_⟩
    unfold L at h
    unfold Y at hsum ⊢
    rw [xe] at h hsum ⊢
    grind only
  · have h : 2*(X*X)+L*D = (2*n+3+D+b)*D := by
      apply Nat.eq_of_mul_eq_mul_left he0
      rw [expand,hq,Nat.mul_assoc]
    obtain ⟨y,ye⟩ : ∃ y, Y = y+1 := ⟨Y-1, by omega⟩
    have ht : X*(X+1)/2 + y*(y+1)/2 + z*(z+1)/2 = (z+D)*(z+D+1)/2 := by
      apply halves
      unfold L at h
      unfold Y at ye hsum
      grind only
    rcases Nat.le_total X y with hle | hle
    · exact ⟨X,y,z,z+D,by omega,hle,by omega,by omega,ht⟩
    · exact ⟨y,X,z,z+D,by omega,hle,by omega,by omega,by omega⟩
