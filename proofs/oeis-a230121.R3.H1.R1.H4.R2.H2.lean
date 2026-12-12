import OMAReductions.R_oeis_a230121_R3_H1_R1_H4_R2

/-!
Credit: @damred
For Q(a,b) = a²+ab+b² use the product of a+bω and the conjugate of
c+dω, where ω² = ω-1. If both pairs have slope in [1,2], the new
second coordinate is at most bd and the first is at least 3bd.
-/

namespace NormProduct

theorem ordered (a b c d : ℕ) (hb : 0 < b) (ha : b ≤ a) (hd : 0 < d)
    (hc : d ≤ c) (hu : c ≤ 2*d) (hlt : a*d < b*c) :
    ∃ r s : ℕ, 0 < s ∧ 2*s < r ∧ r*r+r*s+s*s = (a*a+a*b+b*b)*(c*c+c*d+d*d) := by
  obtain ⟨s,hs⟩ : ∃ s, b*c = a*d+s := ⟨b*c-a*d, by omega⟩
  refine ⟨a*c+a*d+b*d,s,by omega,?_,?_⟩
  · have h₁ := Nat.mul_le_mul ha hc
    have h₂ := Nat.mul_le_mul_right d ha
    have h₃ := Nat.mul_le_mul_left b hu
    have h₄ : b*(2*d) = 2*(b*d) := by grind only
    have h₅ := Nat.mul_pos hb hd
    omega
  · grind only

end NormProduct

theorem OMA.solution : OMA.R_oeis_a230121_R3_H1_R1_H4_R2.H2 := by
  intro a b c d hb ha hd hc hne
  by_cases h : 2*b < a
  · exact ⟨a,b,hb,h,Nat.dvd_mul_right _ _⟩
  by_cases g : 2*d < c
  · exact ⟨c,d,hd,g,Nat.dvd_mul_left _ _⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨r,s,hs,hr,he⟩ := NormProduct.ordered a b c d hb ha hd hc (by omega) hlt
    exact ⟨r,s,hs,hr,he ▸ Nat.dvd_refl _⟩
  · have hlt : c*b < d*a := by rw [Nat.mul_comm c, Nat.mul_comm d]; exact hgt
    obtain ⟨r,s,hs,hr,he⟩ := NormProduct.ordered c d a b hd hc hb ha (by omega) hlt
    refine ⟨r,s,hs,hr,?_⟩
    rw [he,Nat.mul_comm (c*c+c*d+d*d)]
    exact Nat.dvd_refl _
