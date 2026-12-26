import OMAReductions.R_mo_509588_R1_H1_R1

-- Credit: @bigdegenenergy
-- Credit: @damred
-- Count only positive exponents below j. Their y coordinates are units
-- modulo r, so the slopes all lie in the affine chart with r elements.
theorem OMA.solution : OMA.R_mo_509588_R1_H1_R1.H3 := by
  intro d a j r hr h
  letI : Fact r.Prime := ⟨hr⟩
  let f : Fin (j - 1) → ZMod r := fun i =>
    ((a ^ (i.val + 1)).x : ZMod r) / ((a ^ (i.val + 1)).y : ZMod r)
  have hy (i : Fin (j - 1)) : ((a ^ (i.val + 1)).y : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h _ (by omega) (by omega)
  have sep (i k : Fin (j - 1)) (hik : i < k) : f i ≠ f k := by
    intro he
    dsimp only [f] at he
    have hc := (div_eq_div_iff (hy i) (hy k)).mp he
    apply h (k.val - i.val) (by omega) (by omega)
    have hp : a ^ (k.val - i.val) = a ^ (k.val + 1) * (a ^ (i.val + 1))⁻¹ := by
      apply eq_mul_inv_iff_mul_eq.mpr
      rw [← pow_add, show k.val - i.val + (i.val + 1) = k.val + 1 by omega]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hp, Pell.Solution₁.y_mul,
      Pell.Solution₁.x_inv, Pell.Solution₁.y_inv]
    push_cast
    linear_combination hc
  have inj : Function.Injective f := by
    intro i k he
    rcases lt_trichotomy i k with hlt | heq | hgt
    · exact (sep i k hlt he).elim
    · exact heq
    · exact (sep k i hgt he.symm).elim
  have hcard := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin, ZMod.card] at hcard
  omega
