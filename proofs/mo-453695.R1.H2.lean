import OMAReductions.R_mo_453695_R1
import Mathlib

open PowerSeries Finset OMA.S_mo_453695

namespace OMA.Sol453695

lemma D_eq : catalanInt ^ 2 * X + 1 = catalanInt := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ))
    PowerSeries.catalanSeries_sq_mul_X_add_one
  rw [map_add, map_mul, map_pow, map_X, map_one] at h
  exact h

lemma one_sub_mul : (1 - X * catalanInt) * catalanInt = 1 := by
  linear_combination -D_eq

lemma coeff_D (k : ℕ) : coeff k catalanInt = (catalan k : ℤ) := by
  unfold catalanInt
  rw [coeff_map, PowerSeries.catalanSeries_coeff]
  rfl

lemma coeff_zero_pow (q : ℕ) : coeff 0 (catalanInt ^ q) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, coeff_D]
  simp

lemma KL (j m : ℕ) : coeff m (catalanInt ^ (j + 1)) =
    ∑ d ∈ range (m + 1), ((j + d).choose j : ℤ) * coeff (m - d) (catalanInt ^ d) := by
  have hy : HasSubst (X * catalanInt : ℤ⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have h1 := congrArg (substAlgHom hy) (mk_add_choose_mul_one_sub_pow_eq_one (S := ℤ) (d := j))
  rw [map_mul, map_pow, map_sub, map_one, substAlgHom_X] at h1
  have h2 : substAlgHom hy (mk fun n => ((j + n).choose j : ℤ)) = catalanInt ^ (j + 1) := by
    calc substAlgHom hy (mk fun n => ((j + n).choose j : ℤ))
        = substAlgHom hy (mk fun n => ((j + n).choose j : ℤ)) *
            ((1 - X * catalanInt) * catalanInt) ^ (j + 1) := by
          rw [one_sub_mul, one_pow, mul_one]
      _ = (substAlgHom hy (mk fun n => ((j + n).choose j : ℤ)) *
            (1 - X * catalanInt) ^ (j + 1)) * catalanInt ^ (j + 1) := by
          rw [mul_pow, mul_assoc]
      _ = catalanInt ^ (j + 1) := by rw [h1, one_mul]
  rw [← h2, coe_substAlgHom, coeff_subst' hy]
  rw [finsum_eq_sum_of_support_subset _ (s := range (m + 1)) ?_]
  · apply sum_congr rfl
    intro d hd
    rw [mem_range] at hd
    rw [coeff_mk, mul_pow, coeff_X_pow_mul', if_pos (by omega), smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [coe_range, Set.mem_Iio]
    by_contra hlt
    apply hd
    rw [mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero]

lemma main1 : OMA.R_mo_453695_R1.H1 := by
  intro L hL
  obtain ⟨hdiag, hrec⟩ := hL
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j
    cases n with
    | zero => rw [zero_add, hdiag j, coeff_zero_pow, Nat.cast_one]
    | succ n =>
      have e : n + 1 + j = n + j + 1 := by omega
      rw [e, hrec n j, KL j (n + 1), sum_range_succ' _ (n + 1)]
      have h0 : ((j + 0).choose j : ℤ) * coeff (n + 1 - 0) (catalanInt ^ 0) = 0 := by
        rw [pow_zero, coeff_one, if_neg (by omega), mul_zero]
      rw [h0, add_zero]
      push_cast
      apply sum_congr rfl
      intro p hp
      rw [mem_range] at hp
      have := ih (n - p) (by omega) p
      rw [show n - p + p = n by omega] at this
      rw [this]
      congr 1
      norm_cast
      exact Nat.choose_symm_of_eq_add (by omega)

end OMA.Sol453695

theorem OMA.solution : OMA.R_mo_453695_R1.H2 := by
  intro L hL n
  have h := OMA.Sol453695.main1 L hL (n + 1) 0
  have hr := hL.2 n 0
  rw [show n + 0 + 1 = n + 1 + 0 by omega] at hr
  rw [hr, pow_one, OMA.Sol453695.coeff_D] at h
  simp only [zero_add, Nat.choose_self, one_mul] at h
  exact_mod_cast h
