import OMAReductions.R_oeis_a283269_R2

-- Problem: oeis-a283269.R2.H1
-- Credit: @damred

namespace OMA.A283269Form

private def form (a b c x y : ℤ) := a*x^2 + b*x*y + c*y^2

/-- Shear to center the middle coefficient, then swap if the leading
coefficient decreases. The discriminant stays equal to −35. -/
private theorem classify_bound (n : ℕ) (a b c x y : ℤ)
    (ha : 0 < a) (hn : a.toNat = n) (hd : b^2 + 35 = 4*a*c) :
    (∃ u v : ℤ, form a b c x y = form 1 1 9 u v) ∨
      (∃ u v : ℤ, form a b c x y = form 3 1 3 u v) := by
  induction n using Nat.strong_induction_on generalizing a b c x y with
  | h n ih =>
    let q := (a-b) / (2*a)
    let B := b + 2*a*q
    let C := a*q^2 + b*q + c
    have hm := Int.emod_add_mul_ediv (a-b) (2*a)
    have hml := Int.emod_nonneg (a-b) (by omega : 2*a ≠ 0)
    have hmh := Int.emod_lt_of_pos (a-b) (by omega : 0 < 2*a)
    have hBl : -a < B := by dsimp [B, q]; linarith
    have hBu : B ≤ a := by dsimp [B, q]; linarith
    have hD : B^2 + 35 = 4*a*C := by
      dsimp [B, C]
      linear_combination hd
    have hC : 0 < C := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*a by omega) h
      nlinarith [sq_nonneg B]
    have hF : form a b c x y = form a B C (x-q*y) y := by
      unfold form
      dsimp only [B, C]
      ring
    by_cases hlt : C < a
    · have hmeasure : C.toNat < n := by omega
      rw [hF, show form a B C (x-q*y) y = form C B a y (x-q*y) by unfold form; ring]
      exact ih C.toNat hmeasure C B a y (x-q*y) hC rfl (by nlinarith only [hD])
    have hB2 : B^2 ≤ a^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ a-B by omega) (show 0 ≤ a+B by omega)]
    have hac : a^2 ≤ a*C := by
      nlinarith only [mul_nonneg ha.le (show 0 ≤ C-a by omega)]
    have hsmall : a ≤ 3 := by
      by_contra! hs
      have h16 : 16 ≤ a^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ a-4 by omega) (show 0 ≤ a+4 by omega)]
      nlinarith only [h16, hB2, hac, hD]
    have possibilities : (a = 1 ∧ (B = 1 ∨ B = -1) ∧ C = 9) ∨
        (a = 3 ∧ (B = 1 ∨ B = -1) ∧ C = 3) := by
      clear hF ih hB2 hac
      interval_cases a <;> interval_cases B <;> norm_num at hD ⊢ <;> omega
    rw [hF]
    rcases possibilities with ⟨rfl, hb, hc⟩ | ⟨rfl, hb, hc⟩
    · left
      rcases hb with hb | hb
      · exact ⟨x-q*y, y, by rw [hb, hc]⟩
      · exact ⟨x-q*y, -y, by rw [hb, hc]; unfold form; ring⟩
    · right
      rcases hb with hb | hb
      · exact ⟨x-q*y, y, by rw [hb, hc]⟩
      · exact ⟨x-q*y, -y, by rw [hb, hc]; unfold form; ring⟩

private theorem principal_mod (u v : ℤ) :
    form 1 1 9 u v % 5 ≠ 2 ∧ form 1 1 9 u v % 5 ≠ 3 := by
  have he : 4 * form 1 1 9 u v = (2*u+v)^2 + 35*v^2 := by unfold form; ring
  have hm := congrArg (· % (5 : ℤ)) he
  rw [Int.mul_emod, Int.add_emod, pow_two (2*u+v), Int.mul_emod (2*u+v), Int.mul_emod 35] at hm
  norm_num at hm
  have h0 := Int.emod_nonneg (2*u+v) (by decide : (5:ℤ) ≠ 0)
  have h5 := Int.emod_lt_of_pos (2*u+v) (by decide : (0:ℤ) < 5)
  constructor <;> intro hc <;> rw [hc] at hm <;>
    interval_cases h : (2*u+v)%5 <;> norm_num at hm

theorem solve : OMA.R_oeis_a283269_R2.H1 := by
  intro a ha hres hex
  obtain ⟨b, t, ht⟩ := hex
  let A : ℤ := a
  have hOdd : A % 2 = 1 := by dsimp [A]; exact_mod_cast (Nat.odd_iff.mp ha)
  have hA : 0 < A := by
    have hnon : 0 ≤ A := by positivity
    omega
  let k := 1-b%2
  let B := b + A*k
  have hB : B%2 = 1 := by
    dsimp [B, k]
    rw [Int.add_emod, Int.mul_emod, hOdd]
    omega
  have hdivA : A ∣ B^2+35 := by
    refine ⟨t + 2*b*k + A*k^2, ?_⟩
    dsimp only [B]
    change b^2+35 = A*t at ht
    linear_combination ht
  have hdiv4 : (4 : ℤ) ∣ B^2+35 := by
    let l := B/2
    have h : B = 2*l+1 := by dsimp [l]; omega
    exact ⟨l^2 + l + 9, by linear_combination (B+2*l+1)*h⟩
  have hcop : IsCoprime (4:ℤ) A := by
    let l := A/2
    refine ⟨l^2, 2-A, ?_⟩
    have h : A = 2*l+1 := by dsimp [l]; omega
    linear_combination (2-A-(2*l+1))*h
  obtain ⟨c, hc⟩ := hcop.mul_dvd hdiv4 hdivA
  have hF : form A B c 1 0 = A := by simp [form]
  rcases classify_bound A.toNat A B c 1 0 hA rfl hc with ⟨u, v, hu⟩ | ⟨u, v, hu⟩
  · rw [hF] at hu
    have hv := principal_mod u v
    rw [← hu] at hv
    have hr : A%5 = 2 ∨ A%5 = 3 := by
      rcases hres with h | h
      · left; dsimp [A]; exact_mod_cast h
      · right; dsimp [A]; exact_mod_cast h
    exact False.elim (hr.elim hv.1 hv.2)
  · rw [hF] at hu
    exact ⟨u, v, by simpa [A, form] using hu⟩

end OMA.A283269Form

theorem OMA.solution : OMA.R_oeis_a283269_R2.H1 := OMA.A283269Form.solve
