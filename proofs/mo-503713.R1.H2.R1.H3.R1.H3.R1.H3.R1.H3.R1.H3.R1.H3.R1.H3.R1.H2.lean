import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Credit: @bigdegenenergy
-- Credit: @damred

open Finset

-- A product of |s| - 2 linear factors has zero top divided difference on s.
private theorem diff_zero {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (u : ι → ℚ) (v : κ → ℚ) (hu : Function.Injective u)
    (t : Finset κ) (s : Finset ι) (hc : t.card + 2 = s.card) :
    ∑ k ∈ s, (∏ j ∈ t, (u k - v j)) / (∏ l ∈ s.erase k, (u k - u l)) = 0 := by
  induction t using Finset.induction_on generalizing s with
  | empty =>
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by simpa using hc.symm)
    have hy : ({x, y} : Finset ι).erase y = {x} := by
      rw [erase_insert_of_ne hxy, erase_singleton, insert_empty_eq]
    simp [hxy, hy]
    rw [← neg_sub (u x) (u y), inv_neg, add_neg_cancel]
  | @insert j t hj ih =>
    rw [card_insert_of_notMem hj] at hc
    let W := fun k => (∏ b ∈ t, (u k - v b)) / (∏ l ∈ s.erase k, (u k - u l))
    have step (x : ι) (hx : x ∈ s) : ∑ k ∈ s, (u k - u x) * W k = 0 := by
      rw [← sum_erase_add _ _ hx, sub_self, zero_mul, add_zero]
      refine Eq.trans (sum_congr rfl ?_) (ih (s.erase x) (by rw [card_erase_of_mem hx]; omega))
      intro k hk
      have h := (mem_erase.mp hk).1
      unfold W
      rw [← mul_prod_erase _ (fun l => u k - u l) (mem_erase.mpr ⟨h.symm, hx⟩ : x ∈ s.erase k),
        erase_right_comm, ← mul_div_assoc, mul_div_mul_left _ _ (sub_ne_zero.mpr (hu.ne h))]
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
    have hW : ∑ k ∈ s, W k = 0 := by
      apply (mul_eq_zero.mp (show (u y - u x) * ∑ k ∈ s, W k = 0 from ?_)).resolve_left
        (sub_ne_zero.mpr (hu.ne hxy.symm))
      rw [mul_sum, ← sub_self (0 : ℚ)]
      nth_rw 1 [← step x hx]
      nth_rw 1 [← step y hy]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    calc
      _ = ∑ k ∈ s, ((u k - u x) * W k + (u x - v j) * W k) := by
        refine sum_congr rfl fun k _ => ?_
        rw [prod_insert hj, mul_div_assoc]
        change (u k - v j) * W k = _
        ring
      _ = _ := by rw [sum_add_distrib, step x hx, ← mul_sum, hW, mul_zero, add_zero]

private theorem vanish {n : ℕ} (hn : 0 < n) (u : Fin (n+1) → ℚ) (v : Fin n → ℚ)
    (hu : Function.Injective u) (i : Fin n) :
    ∑ k : Fin (n+1), (∏ j ∈ univ.erase i, (u k - v j)) /
      ∏ l ∈ univ.erase k, (u k - u l) = 0 := by
  apply diff_zero u v hu (univ.erase i) univ
  rw [card_erase_of_mem (mem_univ i), card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  omega

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n hn r a hnode hdis hrow i
  let u := fun k => (r k : ℚ)
  let v := fun j => (a j : ℚ)
  let z := fun k => ((r k * (r k + 1) : ℤ) : ℚ)
  have hz : Function.Injective z := by
    intro k l e
    exact hnode (Int.cast_injective e)
  have hu : Function.Injective u := by
    intro k l e
    have e' : r k = r l := Int.cast_injective e
    apply hnode
    simp only [e']
  have zero := vanish hn u v hu i
  have negzero := congrArg Neg.neg zero
  rw [← Finset.sum_neg_distrib, neg_zero] at negzero
  refine Eq.trans (Finset.sum_congr rfl ?_) negzero
  intro k _
  have gap (l : Fin (n+1)) :
      z k - z l = (u k - u l) * (u k + u l + 1) := by
    simp only [z, u, Int.cast_mul, Int.cast_add, Int.cast_one]
    ring
  have hs : (∏ l ∈ univ.erase k, (u k + u l + 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun l hl h => ?_
    have e := gap l
    rw [h, mul_zero] at e
    exact (mem_erase.mp hl).1 (hz (sub_eq_zero.mp e)).symm
  have hd : u k - v i ≠ 0 :=
    sub_ne_zero.mpr fun e => hdis i k (Int.cast_injective e.symm)
  have row : (∏ j, (u k - v j)) * (∏ l ∈ univ.erase k, (u k + u l + 1)) = z k ^ n := by
    simpa only [u, v, z, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_sub, Int.cast_add,
      Int.cast_one] using congrArg (Int.cast (R := ℚ)) (hrow k)
  change z k ^ n / (∏ l ∈ univ.erase k, (z k - z l)) / (v i - u k) = _
  simp_rw [gap]
  rw [Finset.prod_mul_distrib, ← row, mul_div_mul_right _ _ hs,
    ← mul_prod_erase _ (fun j => u k - v j) (mem_univ i), ← neg_sub (u k) (v i),
    div_neg, mul_div_assoc, mul_div_cancel_left₀ _ hd]
