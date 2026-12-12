import OMAReductions.R_oeis_a230121_R3_H1_R1

/-!
Four consecutive divisibility tests for A230121.
Credit: @damred

With d = t-z, the triangular identity becomes
 (x+y+2d+1)² + (y-x)² = 4dn + 6d² + 6d + 1.
The choices y-x = 3d ± 1 give the outer shifts n and n+3.
Writing a divisor as Q(r,s) = r²+rs+s², take d = m s², where m is
the cofactor. H1 constructs the witnesses. H2 multiplies two factors
using conjugation to enter the sector r > 2s.

For the inner shifts n+1 and n+2 we prove the construction below.
The witness pattern is from @RiverMint78, here extended to composite
norms and equal parameters with cofactor times r*s at least two.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a230121.R2.H1.lean (via LTS Wiki)

H3 only needs the exceptional inputs where neither outer shift admits
two nonparallel factors and neither inner shift admits the indicated norm.
-/

namespace OMA.R_oeis_a230121_R3_H1_R1_H4_R2

def H1 : Prop :=
  ∀ n r s : ℕ, 13 < n → 0 < s → 2*s < r →
    (r*r+r*s+s*s ∣ n ∨ r*r+r*s+s*s ∣ n+3) →
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2

def H2 : Prop :=
  ∀ a b c d : ℕ, 0 < b → b ≤ a → 0 < d → d ≤ c → a*d ≠ b*c →
    ∃ r s : ℕ, 0 < s ∧ 2*s < r ∧ r*r+r*s+s*s ∣ (a*a+a*b+b*b)*(c*c+c*d+d*d)

def H3 : Prop := ∀ n k : ℕ, 70 ≤ k → (k % 15 = 4 ∨ k % 15 = 10) →
    k*(k+1) = 2*(n+3) → (4*n+13).Prime →
    (k % 13 = 1 ∨ k % 13 = 6 ∨ k % 13 = 11) →
    (k % 19 = 0 ∨ k % 19 = 4 ∨ k % 19 = 5 ∨ k % 19 = 8 ∨ k % 19 = 9 ∨
      k % 19 = 10 ∨ k % 19 = 13 ∨ k % 19 = 14 ∨ k % 19 = 18) →
    (k % 31 = 4 ∨ k % 31 = 5 ∨ k % 31 = 10 ∨ k % 31 = 11 ∨ k % 31 = 14 ∨
      k % 31 = 16 ∨ k % 31 = 19 ∨ k % 31 = 20 ∨ k % 31 = 25 ∨ k % 31 = 26) →
    (k % 35 = 0 ∨ k % 35 = 5 ∨ k % 35 = 15 ∨ k % 35 = 19 ∨ k % 35 = 29) →
    (∀ r s m : ℕ, 0 < r → r ≤ s → 2 ≤ m*r*s →
      ¬ (n+1 = m*(r*r+3*r*s+s*s) ∨ n+2 = m*(r*r+3*r*s+s*s))) →
    (∀ r s : ℕ, 0 < s → (r*r+r*s+s*s ∣ n ∨ r*r+r*s+s*s ∣ n+3) → r ≤ 2*s) →
    (∀ a b c d : ℕ, 0 < b → b ≤ a → 0 < d → d ≤ c →
      let q := (a*a+a*b+b*b)*(c*c+c*d+d*d)
      (q ∣ n ∨ q ∣ n+3) → a*d = b*c) →
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2

open OMA.R_oeis_a230121_R3_H1_R1

theorem halves (x y z t : ℕ)
    (h : x*(x+1)+y*(y+1)+z*(z+1) = t*(t+1)) :
    x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  have hx := twiceTri x
  have hy := twiceTri y
  have hz := twiceTri z
  have ht := twiceTri t
  omega

set_option maxHeartbeats 1500000 in
theorem innerShifts (n r s m : ℕ) (hr : 0 < r) (hrs : r ≤ s) (hm : 2 ≤ m*r*s)
    (hn : n+1 = m*(r*r+3*r*s+s*s) ∨ n+2 = m*(r*r+3*r*s+s*s)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  let X := m*r*s
  let Y := X + m*r*r
  let Z := X + m*s*s
  let T := Y + m*s*s
  have hX : 2 ≤ X := hm
  have hY : X < Y := Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos
    (show 0 < m by cases m <;> simp_all [X]) hr) hr)
  have hZ : Y ≤ Z := Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left m hrs) hrs) X
  have hT : Z ≤ T := Nat.add_le_add_right (Nat.le_of_lt hY) _
  have hsum : X+Y+Z = m*(r*r+3*r*s+s*s) := by unfold Y Z X; grind only
  have hnorm : X*X+Y*Y+Z*Z = T*T := by unfold T Y Z X; grind only
  have hlin : Y+Z = X+T := by unfold T Y Z; omega
  rcases hn with hn | hn
  · obtain ⟨x,hx⟩ : ∃ x, X = x+1 := ⟨X-1, by omega⟩
    refine ⟨x,Y,Z,T,by omega,by omega,hZ,by omega,halves _ _ _ _ ?_⟩
    rw [hx] at hnorm hlin
    grind only
  · obtain ⟨y,hy⟩ : ∃ y, Y = y+1 := ⟨Y-1, by omega⟩
    obtain ⟨z,hz⟩ : ∃ z, Z = z+1 := ⟨Z-1, by omega⟩
    obtain ⟨t,ht⟩ : ∃ t, T = t+1 := ⟨T-1, by omega⟩
    refine ⟨X,y,z,t,by omega,by omega,by omega,by omega,halves _ _ _ _ ?_⟩
    rw [hy,hz,ht] at hnorm hlin
    grind only

theorem main : H1 → H2 → H3 → OMA.R_oeis_a230121_R3_H1_R1.H4 := by
  intro outer compose residual n k hk h15 he hp h13 h19 h31 h35
  have hn : 13 < n := by
    clear h15 hp h13 h19 h31 h35
    have hb : 70*71 ≤ k*(k+1) := Nat.mul_le_mul hk (Nat.succ_le_succ hk)
    rw [he] at hb
    omega
  by_cases hit : ∃ r s m : ℕ, 0 < r ∧ r ≤ s ∧ 2 ≤ m*r*s ∧
      (n+1 = m*(r*r+3*r*s+s*s) ∨ n+2 = m*(r*r+3*r*s+s*s))
  · obtain ⟨r,s,m,hr,hrs,hm,hd⟩ := hit
    exact innerShifts n r s m hr hrs hm hd
  by_cases good : ∃ r s : ℕ, 0 < s ∧ 2*s < r ∧
      (r*r+r*s+s*s ∣ n ∨ r*r+r*s+s*s ∣ n+3)
  · obtain ⟨r,s,hs,hr,hd⟩ := good
    exact outer n r s hn hs hr hd
  apply residual n k hk h15 he hp h13 h19 h31 h35
  · exact fun r s m hr hrs hm h => hit ⟨r,s,m,hr,hrs,hm,h⟩
  · intro r s hs hd
    exact Nat.le_of_not_gt (fun h => good ⟨r,s,hs,h,hd⟩)
  · intro a b c d hb ha hd hc q hq
    apply Classical.byContradiction
    intro hne
    obtain ⟨r,s,hs,hr,div⟩ := compose a b c d hb ha hd hc hne
    exact good ⟨r,s,hs,hr,hq.imp (Nat.dvd_trans div) (Nat.dvd_trans div)⟩

end OMA.R_oeis_a230121_R3_H1_R1_H4_R2
