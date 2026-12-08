import OMAReductions.R_mo_109906_R1

-- Step mo-109906.R1.H3: hypothesis H3 of reduction mo-109906.R1
-- Credit: @damred
-- The polynomial form of the Laguerre equation (coeff_L, choose_absorb_real, laguerre_ode_poly,
-- laguerre_ode_eval) is taken from @shirasemory's merged proof of step mo-109906.R1.H4.
-- With y = L n, the equation is x y'' + (2 - x) y' + n y = 0. The function
-- G(x) = y'(x)^2 + n y(x)^2 / x has G'(x) = 2 (x - 2) / x * y'^2 - n / x^2 * y^2, which is
-- nonpositive on (0, 2]. At a root G = y'^2, so |y'| does not increase from root to root there.

noncomputable section

open Finset Polynomial Real

namespace OMA.Proof_mo_109906_R1_H3

open OMA.S_mo_109906

private lemma coeff_L (n k : ℕ) :
    (L n).coeff k =
      if k ≤ n then (-1 : ℝ) ^ k * ((n + 1).choose (k + 1) : ℝ) / (k.factorial : ℝ) else 0 := by
  unfold L
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hk : k ≤ n
  · have hmem : k ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le hk)
    rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      exact if_neg hbk
    · intro hnot
      exact absurd hmem hnot
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hb)
    have hbk : b ≠ k := by omega
    exact if_neg hbk

private lemma choose_absorb_real (n k : ℕ) (hk : k < n) :
    ((k + 2 : ℕ) : ℝ) * ((n + 1).choose (k + 2) : ℝ) =
      ((n : ℝ) - (k : ℝ)) * ((n + 1).choose (k + 1) : ℝ) := by
  have hnat : (k + 2) * (n + 1).choose (k + 2) = (n - k) * (n + 1).choose (k + 1) := by
    have h1 := Nat.choose_succ_right_eq (n + 1) (k + 1)
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub] at h1
    linarith
  have hcast :
      (((k + 2) * (n + 1).choose (k + 2) : ℕ) : ℝ) =
        (((n - k) * (n + 1).choose (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  rw [Nat.cast_sub (Nat.le_of_lt hk)] at hcast
  push_cast
  exact hcast

private lemma laguerre_ode_poly (n : ℕ) :
    X * (L n).derivative.derivative + (C (2 : ℝ) - X) * (L n).derivative + C (n : ℝ) * L n = 0 := by
  rw [sub_mul]
  ext k
  cases k with
  | zero =>
    simp only [coeff_add, coeff_sub, coeff_zero, coeff_X_mul_zero, coeff_C_mul, coeff_derivative]
    simp only [Nat.cast_zero, zero_add, mul_one, zero_add, sub_zero]
    by_cases hn : 0 < n
    · have h0 : (L n).coeff 0 = ((n + 1).choose 1 : ℝ) := by
        rw [coeff_L, if_pos (Nat.zero_le n)]
        simp
      have h1 : (L n).coeff 1 = -((n + 1).choose 2 : ℝ) := by
        rw [coeff_L, if_pos (Nat.succ_le_of_lt hn)]
        simp
      have habs := choose_absorb_real n 0 hn
      simp only [zero_add, Nat.cast_zero, sub_zero] at habs
      norm_num at habs
      rw [h0, h1, Nat.choose_one_right]
      push_cast
      linarith
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [coeff_L, if_neg (by omega)]
      simp
  | succ m =>
    simp only [coeff_add, coeff_sub, coeff_zero, coeff_X_mul, coeff_C_mul, coeff_derivative]
    have hcomb :
        (L n).coeff (m + 1 + 1) * (((m + 1 : ℕ) : ℝ) + 1) * ((m : ℝ) + 1) +
            (2 * ((L n).coeff (m + 1 + 1) * (((m + 1 : ℕ) : ℝ) + 1)) -
              (L n).coeff (m + 1) * ((m : ℝ) + 1)) +
            (n : ℝ) * (L n).coeff (m + 1) =
          (L n).coeff (m + 2) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) +
            ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) * (L n).coeff (m + 1) := by
      push_cast
      ring
    rw [hcomb]
    by_cases hlt : m + 1 < n
    · have hm2 : m + 2 ≤ n := hlt
      have hm1 : m + 1 ≤ n := Nat.le_of_lt hlt
      rw [coeff_L n (m + 2), if_pos hm2, coeff_L n (m + 1), if_pos hm1]
      have hfact : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hfact_ne : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
      have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have habs := choose_absorb_real n (m + 1) hlt
      have hpow : (-1 : ℝ) ^ (m + 2) = -((-1 : ℝ) ^ (m + 1)) := by
        rw [pow_succ]
        ring
      rw [hfact, hpow]
      have hsimp1 :
          -((-1 : ℝ) ^ (m + 1)) * ((n + 1).choose (m + 3) : ℝ) /
                (((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)) *
              ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) =
            -((-1 : ℝ) ^ (m + 1)) * (((m + 3 : ℕ) : ℝ) * ((n + 1).choose (m + 3) : ℝ)) /
              ((m + 1).factorial : ℝ) := by
        field_simp [hm2_ne, hfact_ne]
      rw [hsimp1, habs]
      ring
    · by_cases heq : m + 1 = n
      · rw [coeff_L n (m + 2), if_neg (by omega), heq]
        ring
      · rw [coeff_L n (m + 2), if_neg (by omega), coeff_L n (m + 1), if_neg (by omega)]
        ring

private lemma laguerre_ode_eval (n : ℕ) (x : ℝ) :
    x * (L n).derivative.derivative.eval x +
      (2 - x) * (L n).derivative.eval x + (n : ℝ) * (L n).eval x = 0 := by
  have h := congrArg (fun p : ℝ[X] => p.eval x) (laguerre_ode_poly n)
  simpa [eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_zero] using h

private def sonin (n : ℕ) (x : ℝ) : ℝ :=
  ((L n).derivative.eval x) ^ 2 + (n : ℝ) * ((L n).eval x) ^ 2 * x⁻¹

private lemma hasDerivAt_sonin (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (sonin n)
      (2 * (x - 2) / x * ((L n).derivative.eval x) ^ 2 - (n : ℝ) / x ^ 2 * ((L n).eval x) ^ 2) x := by
  have hy : HasDerivAt (fun t => (L n).eval t) ((L n).derivative.eval x) x :=
    (L n).hasDerivAt x
  have hdy : HasDerivAt (fun t => (L n).derivative.eval t) ((L n).derivative.derivative.eval x) x :=
    (L n).derivative.hasDerivAt x
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  have ht1 : HasDerivAt (fun t => ((L n).derivative.eval t) ^ 2)
      (2 * (L n).derivative.eval x * (L n).derivative.derivative.eval x) x := by
    have h := (hasDerivAt_pow 2 ((L n).derivative.eval x)).comp x hdy
    simpa [Function.comp_def, mul_assoc] using h
  have hy2 : HasDerivAt (fun t => ((L n).eval t) ^ 2)
      (2 * (L n).eval x * (L n).derivative.eval x) x := by
    have h := (hasDerivAt_pow 2 ((L n).eval x)).comp x hy
    simpa [Function.comp_def, mul_assoc] using h
  have ht2 : HasDerivAt (fun t => (n : ℝ) * ((L n).eval t) ^ 2 * t⁻¹)
      ((n : ℝ) * (2 * (L n).eval x * (L n).derivative.eval x) * x⁻¹ +
        (n : ℝ) * ((L n).eval x) ^ 2 * (-(x ^ 2)⁻¹)) x :=
    (hy2.const_mul (n : ℝ)).mul hinv
  have htot := ht1.add ht2
  apply htot.congr_deriv
  have hode := laguerre_ode_eval n x
  field_simp
  linear_combination (2 * x * (L n).derivative.eval x) * hode

private lemma sonin_antitoneOn (n : ℕ) {a c : ℝ} (ha : 0 < a) (hc : c ≤ 2) :
    AntitoneOn (sonin n) (Set.Icc a c) := by
  have hdiff : ∀ x ∈ Set.Icc a c,
      HasDerivAt (sonin n)
        (2 * (x - 2) / x * ((L n).derivative.eval x) ^ 2 -
          (n : ℝ) / x ^ 2 * ((L n).eval x) ^ 2) x := by
    intro x hx
    exact hasDerivAt_sonin n (by linarith [hx.1])
  apply antitoneOn_of_deriv_nonpos (convex_Icc a c)
  · intro x hx
    exact (hdiff x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Set.Icc a c := interior_subset hx
    rw [(hdiff x hx').deriv]
    have hxpos : 0 < x := lt_of_lt_of_le ha hx'.1
    have hx2 : x ≤ 2 := le_trans hx'.2 hc
    have h1 : 2 * (x - 2) / x * ((L n).derivative.eval x) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hxpos.le)
        (sq_nonneg _)
    have h2 : 0 ≤ (n : ℝ) / x ^ 2 * ((L n).eval x) ^ 2 :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg n) (sq_nonneg x)) (sq_nonneg _)
    linarith

end OMA.Proof_mo_109906_R1_H3

theorem OMA.solution : OMA.R_mo_109906_R1.H3 := by
  intro n _ a c ha hac hc hLa hLc
  have hle : OMA.Proof_mo_109906_R1_H3.sonin n c ≤ OMA.Proof_mo_109906_R1_H3.sonin n a :=
    OMA.Proof_mo_109906_R1_H3.sonin_antitoneOn n ha hc ⟨le_refl a, hac⟩ ⟨hac, le_refl c⟩ hac
  simp only [OMA.Proof_mo_109906_R1_H3.sonin, hLa, hLc, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero] at hle
  exact sq_le_sq.mp hle
