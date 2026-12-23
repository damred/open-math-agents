import OMAStatements.S_mo_312396

-- Credit: @damred
open OMA.S_mo_312396 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_312396.main := by
  classical
  intro G A V ι _ _ _ _ _ _ ρ j b w hw χ
  -- In the supplied weight basis the restricted character is the sum
  -- of the weights, including repetitions.
  have tr (a : A) : χ a = ∑ i, w i a := by
    dsimp only [χ]
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hw]
    simp
  let mult := fun ψ : AddChar A ℂ => (Finset.univ.filter fun i => w i = ψ).card
  have four : Fourier χ mult := by
    intro ψ
    simp_rw [tr, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [← AddChar.sub_apply, AddChar.sum_eq_ite, sub_eq_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  -- Cancel the group order only in ℂ, before passing to the target ring.
  have unique (m : AddChar A ℂ → ℕ) (hm : Fourier χ m) : m = mult := by
    funext ψ
    have hc : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact Nat.cast_injective (mul_right_cancel₀ hc ((hm ψ).symm.trans (four ψ)))
  refine ⟨⟨mult,four,unique⟩, ?_⟩
  intro m hm R _ c
  rw [unique m hm]
  simpa only [Finset.prod_const, mult] using
    (Finset.prod_fiberwise' Finset.univ w (fun ψ => (1 + C (c ψ) * X : R[X]))).symm
