import OMAReductions.R_mo_468040_R2_H3_R1

/-!
Direct proof of the lower unsigned regular-root fine-grid mass.
Original problem: vidyarthi, MathOverflow 468040. Statement @lightsmite; reduction @snowmanonice; prior merged pair-square/edge product ideas @damred (R3).
Use the exact finite Fourier reciprocal-square energy, symmetric Gaussian displacements, opposite-offset paired chords, and finite Jensen. Disjoint root permutations provide k! independent cluster families. No unmerged reduction or new hypothesis.
-/
open scoped BigOperators
open Real Finset
namespace Astra2.GaussianMass


section
open Finset MeasureTheory Real Set intervalIntegral
theorem log_lower {u : ℝ} (hu : 0 ≤ u) (hhalf : u ≤ 1/2) :
    -u-2*u^2 ≤ Real.log (1-u) := by
  have hp : 0 < 1-u := by linarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hp)
  -- Use an explicit common denominator to avoid cancelling a sign.
  have he : (1-u)*(1-(1-u)⁻¹) = -u := by
    rw [mul_sub,mul_one,mul_inv_cancel₀ hp.ne']
    ring
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [he]
  nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-2*u by linarith)]

theorem exp_loss {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1/2) :
    Real.exp (-2*u) ≤ 1-u := by
  rw [← Real.exp_log (show 0 < 1-u by linarith), Real.exp_le_exp]
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1-u by linarith)
  refine le_trans ?_ h
  apply (mul_le_mul_iff_right₀ (show 0 < 1-u by linarith)).mp
  have hp : 0 < 1-u := by linarith
  have hq : (1-u)*(1-(1-u)⁻¹) = -u := by
    rw [mul_sub,mul_one,mul_inv_cancel₀ hp.ne']
    ring
  rw [hq]
  nlinarith [mul_nonneg hu (show 0 ≤ 1-2*u by linarith)]

theorem fourth_gauss (x : ℝ) :
    x^4 * Real.exp (-x^2) ≤ 8*Real.exp (-(1/2:ℝ)*x^2) := by
  have h : (x^2/2)^2/2 ≤ Real.exp (x^2/2) := by
    exact (Real.pow_div_factorial_le_exp (x^2/2) (by positivity) 2)
  have he : x^4 ≤ 8*Real.exp (x^2/2) := by nlinarith
  calc
    _ ≤ (8*Real.exp (x^2/2))*Real.exp (-x^2) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem gauss_antitone {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    AntitoneOn (fun x : ℝ => Real.exp (-b*(s*x)^2)) (Ici 0) := by
  intro x hx y hy hxy
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ s*x := mul_nonneg hs hx
  have h2 : s*x ≤ s*y := mul_le_mul_of_nonneg_left hxy hs
  have hsq := pow_le_pow_left₀ h1 h2 2
  nlinarith [mul_nonneg hb (sub_nonneg.mpr hsq)]

theorem rectangle_lower {b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (L : ℕ) :
    (∫ x in (0:ℝ)..s*L, Real.exp (-b*x^2)) ≤
      s*∑ i ∈ range L, Real.exp (-b*(s*i)^2) := by
  have hn := gauss_antitone hb hs.le
  have hanti : AntitoneOn (fun x : ℝ => Real.exp (-b*(s*x)^2))
      (Set.Icc 0 (0+(L:ℝ))) := hn.mono fun _ h => h.1
  have H := hanti.integral_le_sum
  simp only [zero_add] at H
  have he := intervalIntegral.integral_comp_mul_left (f := fun x : ℝ => Real.exp (-b*x^2))
    (a := 0) (b := L) hs.ne'
  rw [mul_zero] at he
  rw [he] at H
  change s⁻¹ * (∫ x in (0:ℝ)..s*L, Real.exp (-b*x^2)) ≤ _ at H
  have hh := mul_le_mul_of_nonneg_left H hs.le
  rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hh
  exact hh

theorem rectangle_upper {b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (L : ℕ) :
    s*∑ i ∈ range L, Real.exp (-b*(s*(i+1))^2) ≤
      ∫ x in (0:ℝ)..s*L, Real.exp (-b*x^2) := by
  have hn := gauss_antitone hb hs.le
  have hanti : AntitoneOn (fun x : ℝ => Real.exp (-b*(s*x)^2))
      (Set.Icc 0 (0+(L:ℝ))) := hn.mono fun _ h => h.1
  have H := hanti.sum_le_integral
  simp only [zero_add,Nat.cast_add,Nat.cast_one] at H
  have he := intervalIntegral.integral_comp_mul_left (f := fun x : ℝ => Real.exp (-b*x^2))
    (a := 0) (b := L) hs.ne'
  rw [mul_zero] at he
  rw [he] at H
  change _ ≤ s⁻¹ * (∫ x in (0:ℝ)..s*L, Real.exp (-b*x^2)) at H
  simpa [div_eq_mul_inv,mul_comm] using (le_div_iff₀ hs).mp (by simpa [div_eq_mul_inv,mul_comm] using H)

theorem half_gauss_one : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x^2) = Real.sqrt Real.pi/2 := by
  simpa using integral_gaussian_Ioi 1

theorem half_gauss_half : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1/2:ℝ)*x^2) = Real.sqrt (2*Real.pi)/2 := by
  convert integral_gaussian_Ioi (1/2) using 2; ring

theorem gauss_half_tail {T : ℝ} (hT : 0 < T) :
    ∫ x in Set.Ioi T, Real.exp (-x^2) ≤ (8/T^4)*(Real.sqrt (2*Real.pi)/2) := by
  have int1 : Integrable (fun x : ℝ => Real.exp (-x^2)) := by
    simpa using (integrable_exp_neg_mul_sq (show 0 < (1:ℝ) by norm_num))
  have int2 : Integrable (fun x : ℝ => Real.exp (-(1/2:ℝ)*x^2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hk : 0 ≤ 8/T^4 := by positivity
  have H : (∫ x in Set.Ioi T, Real.exp (-x^2)) ≤
      ∫ x in Set.Ioi T, (8/T^4)*Real.exp (-(1/2:ℝ)*x^2) := by
    apply MeasureTheory.setIntegral_mono_on int1.integrableOn
      (int2.const_mul (8/T^4)).integrableOn measurableSet_Ioi
    intro x hx
    have hh : T^4 ≤ x^4 := pow_le_pow_left₀ hT.le hx.le 4
    have h := fourth_gauss x
    have htt := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-x^2)).le
    apply (mul_le_mul_iff_right₀ (show 0 < T^4 by positivity)).mp
    rw [← mul_assoc,mul_comm (T^4) (8/T^4),div_mul_cancel₀ _ (pow_ne_zero _ hT.ne')]
    exact htt.trans h
  rw [MeasureTheory.integral_const_mul] at H
  refine H.trans (mul_le_mul_of_nonneg_left ?_ hk)
  rw [← half_gauss_half]
  apply MeasureTheory.setIntegral_mono_set int2.integrableOn
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  exact Filter.Eventually.of_forall (fun x hx => hT.trans hx)

noncomputable def gaussSum (s : ℝ) (L : ℕ) : ℝ :=
    1+2*∑ i ∈ range L, Real.exp (-(s*(i+1))^2)

theorem gaussSum_pos (s : ℝ) (L : ℕ) : 0 < gaussSum s L := by
  unfold gaussSum
  positivity

theorem gauss_rect (s : ℝ) (L : ℕ) (hs : 0<s) :
    2*(∫ x in (0:ℝ)..s*L, Real.exp (-x^2)) ≤ s*gaussSum s L+s := by
  have H := rectangle_lower (b:=1) (by norm_num) hs L
  simp only [neg_one_mul] at H
  let f := fun i : ℕ => Real.exp (-(s*i)^2)
  have he : ∑ i ∈ range (L+1), f i = 1+∑ i ∈ range L, f (i+1) := by
    rw [sum_range_succ']
    simp [f,add_comm]
  rw [sum_range_succ] at he
  have hp : 0 ≤ f L := (Real.exp_pos _).le
  have hsum : ∑ i ∈ range L, f i ≤ 1+∑ i ∈ range L,f (i+1) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum hs.le
  unfold gaussSum
  simp only [f,Nat.cast_add,Nat.cast_one] at hmul
  linarith

theorem sub_tail_half {b T : ℝ} (hb : 0<b) (hT : 0≤T) :
    (∫ x in 0..T, Real.exp (-b*x^2)) =
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-b*x^2)) -
       ∫ x in Set.Ioi T, Real.exp (-b*x^2) := by
  exact (intervalIntegral.integral_Ioi_sub_Ioi (integrable_exp_neg_mul_sq hb).integrableOn hT).symm

theorem gauss_upper_half (s : ℝ) (L : ℕ) (hs : 0<s) :
    s*(1+2*∑ i ∈ range L, Real.exp (-(1/2:ℝ)*(s*(i+1))^2))
       ≤ s+Real.sqrt (2*π) := by
  have h := rectangle_upper (b:=1/2) (by norm_num) hs L
  rw [sub_tail_half (by norm_num) (by positivity),half_gauss_half] at h
  have ht : 0 ≤ ∫ x in Set.Ioi (s*L), Real.exp (-(1/2:ℝ)*x^2) :=
    MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
  linarith

theorem sqrt_two_bound : Real.sqrt (2*π) ≤ (3/2)*Real.sqrt π := by
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)),Real.sqrt_nonneg 2]

theorem gaussSum_lower (s N : ℝ) (L : ℕ) (hs : 0<s) (hN : 2000 ≤ N)
    (hsN : s ≤ 1/N) (hT : 0 < s*L) (hsize : N ≤ 16*(s*L)^4) :
    s*gaussSum s L ≥ Real.sqrt π * (1-1000/N) := by
  have hN0 : 0<N := by linarith
  have hN1 : 0 ≤ 1/N := by positivity
  have htail := gauss_half_tail hT
  have hh : 8/(s*L)^4 ≤ 128/N := by
    apply (div_le_div_iff₀ (by positivity) hN0).mpr
    nlinarith
  have hlim := mul_le_mul_of_nonneg_right hh (show 0≤Real.sqrt (2*π)/2 by positivity)
  have hh2 := mul_le_mul_of_nonneg_left sqrt_two_bound (show 0≤128/N by positivity)
  have htail' : (∫ x in Set.Ioi (s*L), Real.exp (-x^2)) ≤ (200/N)*(Real.sqrt π/2) := by
    have h3 := htail.trans hlim
    refine h3.trans ?_
    calc
      _ = (128/N/2)*Real.sqrt (2*π) := by ring
      _ ≤ (128/N/2)*(3/2*Real.sqrt π) :=
        mul_le_mul_of_nonneg_left sqrt_two_bound (by positivity)
      _ = (192/N)*(Real.sqrt π/2) := by field_simp <;> norm_num
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (div_le_div_iff_of_pos_right hN0).mpr (by norm_num)
  have hr := gauss_rect s L hs
  have hi := sub_tail_half (b:=1) (by norm_num) hT.le
  simp only [neg_one_mul] at hi
  rw [hi,half_gauss_one] at hr
  have hp : 1 ≤ Real.sqrt π := by
    nlinarith [Real.pi_gt_three,Real.sq_sqrt Real.pi_pos.le,Real.sqrt_nonneg π]
  have hmul := mul_le_mul_of_nonneg_right hp hN1
  have hmul2 : Real.sqrt π*(1-1000/N) ≤ Real.sqrt π-(200/N)*Real.sqrt π - s := by
    have H : 1/N ≤ (800/N)*Real.sqrt π := by
      calc
        _ ≤ (1/N)*Real.sqrt π := by simpa [mul_comm] using hmul
        _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hN0).mpr (by norm_num)) (Real.sqrt_nonneg π)
    have he : Real.sqrt π-(200/N)*Real.sqrt π-s-Real.sqrt π*(1-1000/N) = (800/N)*Real.sqrt π-s := by ring
    apply sub_nonneg.mp
    rw [he]
    exact sub_nonneg.mpr (hsN.trans H)
  linarith

theorem gaussSum_exp_lower (s N : ℝ) (L : ℕ) (hs : 0<s) (hN : 2000 ≤ N)
    (hsN : s ≤ 1/N) (hT : 0 < s*L) (hsize : N ≤ 16*(s*L)^4) :
    gaussSum s L ≥ (Real.sqrt π/s)*Real.exp (-2000/N) := by
  have H := gaussSum_lower s N L hs hN hsN hT hsize
  have hu : 0 ≤ 1000/N := by positivity
  have hh : 1000/N ≤ 1/2 := by apply (div_le_iff₀ (by positivity : 0<N)).mpr; linarith
  have he := exp_loss hu hh
  have ht := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg π)
  apply (mul_le_mul_iff_right₀ hs).mp
  have hleft : s*(Real.sqrt π/s*Real.exp (-2000/N)) =
      Real.sqrt π*Real.exp (-2000/N) := by field_simp
  rw [hleft]
  have e : -2*(1000/N) = -2000/N := by ring
  rw [e] at ht
  simpa [mul_comm] using ht.trans H

theorem gaussSum_half_bound (s N : ℝ) (L : ℕ) (hs : 0<s) (hN : 2000 ≤ N)
    (hsN : s ≤ 1/N) (hT : 0 < s*L) (hsize : N ≤ 16*(s*L)^4) :
    (1/2:ℝ) ≤ s*gaussSum s L := by
  have H := gaussSum_lower s N L hs hN hsN hT hsize
  have hp : 1 ≤ Real.sqrt π := by
    nlinarith [Real.pi_gt_three,Real.sq_sqrt Real.pi_pos.le,Real.sqrt_nonneg π]
  have h : 0≤1-1000/N := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity : 0<N)).mpr
    linarith
  have h' : (1/2:ℝ)≤1-1000/N := by
    have := (div_le_iff₀ (by positivity : 0<N)).mpr (by linarith : 1000≤(1/2:ℝ)*N)
    linarith
  exact h'.trans (by simpa using (mul_le_mul_of_nonneg_right hp h).trans H)

theorem gaussian_fourth_moment_raw (s N : ℝ) (L : ℕ) (hs : 0<s) (hN : 2000 ≤ N)
    (hsN : s ≤ 1/N) (hT : 0 < s*L) (hsize : N ≤ 16*(s*L)^4) :
    (2*∑ i ∈ range L, (s*(i+1))^4*Real.exp (-(s*(i+1))^2)) ≤
      64*gaussSum s L := by
  have H := gaussSum_half_bound s N L hs hN hsN hT hsize
  have H2 := gauss_upper_half s L hs
  have he : ∑ i ∈ range L, (s*(i+1))^4*Real.exp (-(s*(i+1))^2) ≤
      ∑ i ∈ range L, 8*Real.exp (-(1/2:ℝ)*(s*(i+1))^2) :=
    sum_le_sum (fun i _ => fourth_gauss _)
  rw [← mul_sum] at he
  have hh := mul_le_mul_of_nonneg_left he hs.le
  have hs1 : s≤1 := hsN.trans (by apply (div_le_iff₀ (by positivity : 0<N)).mpr; linarith)
  have hp : Real.sqrt (2*π) ≤ 3 := by
    nlinarith [Real.pi_lt_four,Real.sq_sqrt (by positivity : 0≤2*π), Real.sqrt_nonneg (2*π)]
  apply (mul_le_mul_iff_right₀ hs).mp
  nlinarith [H,H2,hh,hs1,hp]



end

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (Complex.I*(x:ℂ))

theorem phase_norm (x : ℝ) : ‖phase x‖=1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re]

theorem phase_zero : phase 0=1 := by simp [phase]
theorem phase_add (x y : ℝ) : phase (x+y)=phase x*phase y := by
  unfold phase
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

theorem phase_neg (x : ℝ) : phase (-x)=(phase x)⁻¹ := by
  simp [phase,Complex.exp_neg]

theorem phase_sub (x y : ℝ) : phase (x-y)=phase x*(phase y)⁻¹ := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

theorem phase_chord (x y : ℝ) : ‖phase x-phase y‖=‖phase (x-y)-1‖ := by
  have hp : phase y ≠ 0 := by intro h; simpa [h] using phase_norm y
  have he : phase x-phase y=phase y*(phase (x-y)-1) := by
    rw [phase_sub]
    field_simp
  rw [he,norm_mul,phase_norm,one_mul]

theorem star_unit_inv {z : ℂ} (hz : ‖z‖=1) : star z=z⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm,hz]
  norm_num

theorem norm_sq_unit_sub {z : ℂ} (hz : ‖z‖=1) :
    (((‖1-z‖^2:ℝ):ℂ))=2-z-z⁻¹ := by
  rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,← Complex.star_def,star_sub,star_one,star_unit_inv hz]
  have h0 : z≠0 := by intro h; simpa [h] using hz
  field_simp
  ring

theorem doubleChord {z v : ℂ} (hz : ‖z‖=1) (hv : ‖v‖=1) :
    ‖1-z*v‖*‖1-z*v⁻¹‖=|‖1-z‖^2-‖1-v‖^2| := by
  have hz0 : z≠0 := by intro h; simpa [h] using hz
  have hv0 : v≠0 := by intro h; simpa [h] using hv
  have h : (1-z*v)*(1-z*v⁻¹)=z*((((‖1-v‖^2-‖1-z‖^2:ℝ)):ℂ)) := by
    rw [Complex.ofReal_sub,norm_sq_unit_sub hv,norm_sq_unit_sub hz]
    field_simp
    ring
  have hh := congrArg norm h
  simp only [norm_mul,hz,one_mul,Complex.norm_real,Real.norm_eq_abs] at hh
  simpa [abs_sub_comm] using hh

theorem phaseChordBound (x : ℝ) : ‖1-phase x‖≤|x| := by
  rw [norm_sub_rev]
  simpa [phase,Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x))

theorem log_lower_chord {u : ℝ} (hu : 0 ≤ u) (hhalf : u ≤ 1/2) :
    -u-2*u^2 ≤ Real.log (1-u) := by
  have hp : 0 < 1-u := by linarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hp)
  have he : (1-u)*(1-(1-u)⁻¹) = -u := by
    rw [mul_sub,mul_one,mul_inv_cancel₀ hp.ne']
    ring
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [he]
  nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-2*u by linarith)]

theorem logDoubleChord {z : ℂ} (hz : ‖z‖=1) (hz1 : z≠1) (x : ℝ)
    (hx : x^2≤ ‖1-z‖^2/2) :
    (Real.log ‖1-z*phase x‖+Real.log ‖1-z*phase (-x)‖)/2 ≥
      Real.log ‖1-z‖ - x^2/(2*‖1-z‖^2) - x^4/(‖1-z‖^2)^2 := by
  let R:=‖1-z‖^2
  let E:=‖1-phase x‖^2
  have hR : 0<R := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz1.symm))
  have hE : 0≤E := sq_nonneg _
  have hEx : E≤x^2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (phaseChordBound x) 2
    simpa [E,sq_abs] using this
  have hER : E≤R/2 := hEx.trans hx
  have hp := doubleChord hz (phase_norm x)
  rw [← phase_neg] at hp
  change ‖1-z*phase x‖*‖1-z*phase (-x)‖=|R-E| at hp
  rw [abs_of_pos (by linarith : 0<R-E)] at hp
  have hpositive : 0<‖1-z*phase x‖*‖1-z*phase (-x)‖ := by rw [hp];linarith
  have h1 : 0<‖1-z*phase x‖ := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg (1-z*phase (-x)))
    linarith
  have h2 : 0<‖1-z*phase (-x)‖ := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg (1-z*phase x)) h
    linarith
  rw [← Real.log_mul h1.ne' h2.ne',hp]
  have hdec : R-E=R*(1-E/R) := by field_simp
  have hdiv : E/R ≤ 1/2 := (div_le_iff₀ hR).mpr (by linarith)
  have hdec0 : 1-E/R ≠ 0 := by linarith
  rw [hdec,Real.log_mul hR.ne' hdec0]
  have he2 : 0≤E/R := by positivity
  have heh : E/R≤1/2 := (div_le_iff₀ hR).mpr (by linarith)
  have hlog := log_lower_chord he2 heh
  have hq : E/R ≤ x^2/R := div_le_div_of_nonneg_right hEx hR.le
  have hq2 := pow_le_pow_left₀ he2 hq 2
  have H : Real.log R = 2*Real.log ‖1-z‖ := by
    unfold R
    rw [Real.log_pow]
    norm_num
  rw [H]
  have eq1 : x^2/(2*R)=x^2/R/2 := by ring
  have eq2 : x^4/R^2=(x^2/R)^2 := by rw [div_pow]; ring
  change _ ≥ Real.log ‖1-z‖ - x^2/(2*R)-x^4/R^2
  rw [eq1,eq2]
  linarith

theorem rootPhaseChordLower (k : ℕ) (hk : 1<k) (i j : Fin k) (hij : i≠j) :
    4/(k:ℝ) ≤ ‖phase (2*π*i.val/k)-phase (2*π*j.val/k)‖ := by
  have hk0 : 0<(k:ℝ) := by positivity
  have hcase (a b : Fin k) (hab : a<b) :
      4/(k:ℝ) ≤ ‖phase (2*π*a.val/k)-phase (2*π*b.val/k)‖ := by
    have hdiff : 1≤(b.val:ℝ)-a.val := by
      have hh : (a.val:ℝ)+1≤b.val := by exact_mod_cast (show a.val+1≤b.val by omega)
      linarith
    have hdiff2 : (b.val:ℝ)-a.val ≤ k-1 := by
      have hb : (b.val:ℝ)+1≤k := by exact_mod_cast (show b.val+1≤k by omega)
      have ha : 0≤(a.val:ℝ) := by positivity
      linarith
    let x := π*((b.val:ℝ)-a.val)/k
    have hxl : π/k≤x := by
      unfold x
      exact div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hdiff Real.pi_pos.le) hk0.le
    have hxu : x≤π-π/k := by
      unfold x
      apply (div_le_iff₀ hk0).mpr
      have h := mul_le_mul_of_nonneg_left hdiff2 Real.pi_pos.le
      have he : (π-π/(k:ℝ))*(k:ℝ)=π*((k:ℝ)-1) := by field_simp
      rw [he]
      exact h
    have h0 : 0≤x := (by positivity : 0≤π/(k:ℝ)).trans hxl
    have hpi : x≤π := by linarith [show 0≤π/(k:ℝ) by positivity]
    have hsin : 2/(k:ℝ)≤Real.sin x := by
      by_cases h : x≤π/2
      · have hb := Real.mul_le_sin h0 h
        have hprod := mul_le_mul_of_nonneg_left hxl (show 0≤2/π by positivity)
        have eq : (2/π)*(π/k)=2/k := by field_simp <;> ring
        rw [eq] at hprod
        exact hprod.trans hb
      · have hb := Real.mul_le_sin (show 0≤π-x by linarith) (show π-x≤π/2 by linarith)
        rw [Real.sin_pi_sub] at hb
        have hprod := mul_le_mul_of_nonneg_left (show π/k≤π-x by linarith) (show 0≤2/π by positivity)
        have eq : (2/π)*(π/k)=2/k := by field_simp <;> ring
        rw [eq] at hprod
        exact hprod.trans hb
    rw [norm_sub_rev,phase_chord]
    unfold phase
    rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
    have he : (2*π*(b.val:ℝ)/k-2*π*a.val/k)/2=x := by unfold x; ring
    rw [he,abs_of_nonneg (by have := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi; positivity : 0≤2*Real.sin x)]
    rw [show (4:ℝ)/k=2*(2/(k:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left hsin (by norm_num)
  rcases lt_or_gt_of_ne hij with h|h
  · exact hcase _ _ h
  · rw [norm_sub_rev]
    exact hcase _ _ h


open scoped BigOperators
open Finset


noncomputable def expectation {I : Type*} [Fintype I] (w : I → ℝ) (f : I → ℝ) : ℝ :=
  ∑ i, w i * f i

noncomputable def productWeight {V I : Type*} [Fintype V] (w : I → ℝ) (x : V → I) : ℝ :=
  ∏ v, w (x v)

theorem productWeight_total {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (w : I → ℝ) (hw : ∑ i, w i = 1) :
    ∑ x : V → I, productWeight w x = 1 := by
  classical
  unfold productWeight
  rw [← Fintype.prod_sum]
  simp [hw]

theorem expectation_const {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∑ i, w i = 1) (c : ℝ) :
    expectation w (fun _ => c) = c := by
  unfold expectation
  rw [← sum_mul,hw,one_mul]

theorem expectation_add {I : Type*} [Fintype I] (w f g : I → ℝ) :
    expectation w (fun x => f x + g x) = expectation w f + expectation w g := by
  simp [expectation,mul_add,sum_add_distrib]

theorem expectation_sub {I : Type*} [Fintype I] (w f g : I → ℝ) :
    expectation w (fun x => f x - g x) = expectation w f - expectation w g := by
  simp [expectation,mul_sub,sum_sub_distrib]

theorem expectation_mul_const {I : Type*} [Fintype I] (w f : I → ℝ) (c : ℝ) :
    expectation w (fun x => c*f x) = c*expectation w f := by
  unfold expectation
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem expectation_sum {I J : Type*} [Fintype I] (w : I → ℝ) (f : J → I → ℝ) (s : Finset J) :
    expectation w (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, expectation w (f j) := by
  unfold expectation
  simp_rw [mul_sum]
  rw [sum_comm]

theorem expectation_mono {I : Type*} [Fintype I] {w f g : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    expectation w f ≤ expectation w g := by
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem expectation_jensen_exp {I : Type*} [Fintype I] (w f : I → ℝ)
    (hw : ∑ i, w i = 1) (hn : ∀ i, 0 ≤ w i) :
    Real.exp (expectation w f) ≤ expectation w (fun i => Real.exp (f i)) := by
  let c := expectation w f
  have H : expectation w (fun i => f i-c+1) = 1 := by
    rw [expectation_add,expectation_sub,expectation_const _ hw,expectation_const _ hw]
    dsimp [c]
    ring
  have h : expectation w (fun i => f i-c+1) ≤ expectation w (fun i => Real.exp (f i-c)) :=
    expectation_mono hn (fun i => Real.add_one_le_exp (f i-c))
  rw [H] at h
  have he : expectation w (fun i => Real.exp (f i)) =
      Real.exp c * expectation w (fun i => Real.exp (f i-c)) := by
    rw [← expectation_mul_const]
    apply congrArg (expectation w)
    funext i
    rw [← Real.exp_add]
    congr 1; ring
  rw [he]
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos c).le
  simpa [c] using this

theorem productExpectation_site {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (w g : I → ℝ) (hw : ∑ i, w i = 1) (v : V) :
    expectation (productWeight w) (fun x => g (x v)) = expectation w g := by
  classical
  let h := fun j : V => fun i : I => w i * if j=v then g i else 1
  have hg (x : V → I) : (∏ j, h j (x j)) = productWeight w x * g (x v) := by
    unfold h productWeight
    rw [prod_mul_distrib]
    simp
  have hc : ∏ j : V, ∑ i : I, h j i = expectation w g := by
    calc
      _ = ∑ i : I, h v i := by
        apply Finset.prod_eq_single v
        · intro j _ hj
          simp [h,hj,hw]
        · simp
      _ = _ := by simp [h,expectation]
  rw [Fintype.prod_sum] at hc
  simp_rw [hg] at hc
  exact hc

theorem productExpectation_two {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (w g h : I → ℝ) (hw : ∑ i, w i = 1) {v u : V} (hvu : v ≠ u) :
    expectation (productWeight w) (fun x => g (x v)*h (x u)) =
      expectation w g * expectation w h := by
  classical
  let a := fun j : V => fun i : I => w i*((if j=v then g i else 1)*(if j=u then h i else 1))
  have hg (x : V → I) : (∏ j, a j (x j)) = productWeight w x * (g (x v)*h (x u)) := by
    unfold a productWeight
    rw [prod_mul_distrib,prod_mul_distrib]
    simp
  have he : ∏ j : V, ∑ i : I, a j i =
      (∏ j : V, if j=v then expectation w g else 1) *
      (∏ j : V, if j=u then expectation w h else 1) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    by_cases hj : j=v
    · subst j
      simp [a,hvu,expectation]
    by_cases hj2 : j=u
    · subst j
      simp [a,hvu.symm,expectation]
    simp [a,hj,hj2,hw]
  rw [Fintype.prod_sum] at he
  simp_rw [hg] at he
  simpa [expectation] using he


theorem fourth_difference (x y : ℝ) : (x-y)^4 ≤ 8*(x^4+y^4) := by
  have h : (x-y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x+y)]
  have hs := pow_le_pow_left₀ (sq_nonneg (x-y)) h 2
  nlinarith [sq_nonneg (x^2-y^2)]

theorem expectation_square_diff {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (w t : I → ℝ) (hw : ∑ i,w i=1) (hm : expectation w t=0)
    {v u : V} (hne : v≠u) :
    expectation (productWeight w) (fun x => (t (x v)-t (x u))^2) =
      2*expectation w (fun a => (t a)^2) := by
  have he : (fun x : V→I => (t (x v)-t (x u))^2) =
      (fun x => (t (x v))^2+(t (x u))^2 - 2*(t (x v)*t (x u))) := by
    funext x
    ring
  rw [he,expectation_sub,expectation_add,expectation_mul_const,
    productExpectation_site w (fun a => (t a)^2) hw v,
    productExpectation_site w (fun a => (t a)^2) hw u,
    productExpectation_two w t t hw hne,hm]
  ring

theorem expectation_fourth_diff {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (w t : I → ℝ) (hw : ∑ i,w i=1) (hn : ∀ i,0≤w i) (v u : V) :
    expectation (productWeight w) (fun x => (t (x v)-t (x u))^4) ≤
      16*expectation w (fun a => (t a)^4) := by
  have h := expectation_mono (w:=productWeight w)
    (fun x => prod_nonneg fun i _ => hn _) (fun x => fourth_difference (t (x v)) (t (x u)))
  rw [expectation_mul_const,expectation_add,
    productExpectation_site w (fun a => (t a)^4) hw v,
    productExpectation_site w (fun a => (t a)^4) hw u] at h
  linarith

theorem expectation_rev {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (w : I → ℝ) (e : I ≃ I) (hw : ∀ i,w (e i)=w i) (f : (V→I)→ℝ) :
    expectation (productWeight w) (fun x => f (fun v => e (x v))) =
      expectation (productWeight w) f := by
  classical
  let E : (V→I) ≃ (V→I) := Equiv.arrowCongr (Equiv.refl V) e
  have hh (x : V→I) : productWeight w (E x) = productWeight w x := by
    unfold productWeight
    apply prod_congr rfl
    intro v _
    exact hw (x v)
  unfold expectation
  calc
    _ = ∑ x : V→I, productWeight w (E x)*f (E x) := by
      apply sum_congr rfl
      intro x _
      rw [hh]
      rfl
    _ = _ := Equiv.sum_comp E (fun x => productWeight w x*f x)

theorem gaussian_log_lower {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (E : Finset (V×V)) (R : V×V → ℝ)
    (w t : I → ℝ) (e : I≃I)
    (hw : ∑ i,w i=1) (hn : ∀ i,0≤w i)
    (hrev : ∀ i,w (e i)=w i) (hm : expectation w t=0)
    (hr : ∀ p∈E,0<R p) (hedge : ∀ p∈E,p.1≠p.2)
    (W : (V→I)→ℝ) (W0 : ℝ)
    (hpair : ∀ x : V→I,
      (Real.log (W x)+Real.log (W (fun v => e (x v))))/2 ≥
        Real.log W0 -
          ∑ p∈E, ((t (x p.1)-t (x p.2))^2/(2*R p) +
                   (t (x p.1)-t (x p.2))^4/(R p)^2)) :
    expectation (productWeight w) (fun x => Real.log (W x)) ≥
      Real.log W0 -
      (expectation w (fun a => (t a)^2))*(∑ p∈E,(R p)⁻¹) -
      16*(expectation w (fun a => (t a)^4))*(∑ p∈E,((R p)^2)⁻¹) := by
  let P := productWeight (V:=V) w
  have hP : ∑ x : V→I,P x=1 := productWeight_total w hw
  have hpos : ∀ x,0≤P x := fun x => prod_nonneg fun i _ => hn _
  have h := expectation_mono hpos hpair
  have hmean : expectation P (fun x => (Real.log (W x)+Real.log (W (fun v => e (x v))))/2) =
      expectation P (fun x => Real.log (W x)) := by
    have H (x : V→I) : (Real.log (W x)+Real.log (W (fun v => e (x v))))/2 =
      (1/2:ℝ)*(Real.log (W x)+Real.log (W (fun v => e (x v)))) := by ring
    simp_rw [H,expectation_mul_const,expectation_add]
    change (1/2:ℝ)*(expectation (productWeight w) (fun x => Real.log (W x)) +
      expectation (productWeight w) (fun x => Real.log (W (fun v => e (x v))))) = _
    have hr : expectation (productWeight w) (fun x : V→I => Real.log (W (fun v => e (x v)))) =
        expectation (productWeight w) (fun x : V→I => Real.log (W x)) := expectation_rev (V:=V) w e hrev (fun x => Real.log (W x))
    rw [hr]
    change (1/2:ℝ)*(_+_) = expectation (productWeight w) _
    ring
  rw [hmean,expectation_sub,expectation_const _ hP,expectation_sum] at h
  have hterm (p : V×V) (hp : p∈E) :
      expectation P (fun x => (t (x p.1)-t (x p.2))^2/(2*R p) +
        (t (x p.1)-t (x p.2))^4/(R p)^2) ≤
        expectation w (fun a => (t a)^2)*(R p)⁻¹+
        16*expectation w (fun a => (t a)^4)*((R p)^2)⁻¹ := by
    have hq (x : V→I) : (t (x p.1)-t (x p.2))^2/(2*R p) =
      (2*R p)⁻¹*(t (x p.1)-t (x p.2))^2 := by rw [div_eq_mul_inv,mul_comm]
    have h4 (x : V→I) : (t (x p.1)-t (x p.2))^4/(R p)^2 =
      ((R p)^2)⁻¹*(t (x p.1)-t (x p.2))^4 := by rw [div_eq_mul_inv,mul_comm]
    simp_rw [hq,h4,expectation_add,expectation_mul_const]
    rw [expectation_square_diff w t hw hm (hedge p hp)]
    have hh := mul_le_mul_of_nonneg_left (expectation_fourth_diff w t hw hn p.1 p.2)
      (by positivity : 0≤((R p)^2)⁻¹)
    have hR : R p≠0 := (hr p hp).ne'
    have hq' : (2*R p)⁻¹*(2*expectation w (fun a => (t a)^2)) =
        expectation w (fun a => (t a)^2)*(R p)⁻¹ := by field_simp
    rw [hq']
    linarith
  have hs := sum_le_sum hterm
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
  linarith

theorem gaussian_mass_from_log {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (w t : I→ℝ) (A G W0 C : ℝ) (hG : 0<G) (h0 : 0<W0)
    (hw : ∑ i,w i=1) (hn : ∀ i,0≤w i)
    (hg : ∀ i,w i = Real.exp (-A*(t i)^2)/G)
    (W : (V→I)→ℝ) (hW : ∀ x,0<W x)
    (hlog : Real.log W0 - C ≤
      expectation (productWeight w) (fun x => Real.log (W x)) +
        A*(Fintype.card V:ℝ)*expectation w (fun i => (t i)^2)) :
    W0*G^(Fintype.card V)*Real.exp (-C) ≤ ∑ x : V→I,W x := by
  let F := fun x : V→I => Real.log (W x)+A*∑ v,(t (x v))^2
  have hw0 : ∑ x : V→I, productWeight w x=1 := productWeight_total w hw
  have hp : ∀ x : V→I,0≤productWeight w x := fun x => prod_nonneg fun v _ => hn _
  have hJ := expectation_jensen_exp (productWeight w) F hw0 hp
  have he : expectation (productWeight w) F =
      expectation (productWeight w) (fun x => Real.log (W x)) +
        A*(Fintype.card V:ℝ)*expectation w (fun i => (t i)^2) := by
    unfold F
    rw [expectation_add,expectation_mul_const,expectation_sum]
    simp_rw [productExpectation_site w (fun i => (t i)^2) hw]
    simp
    ring
  rw [he] at hJ
  have hE := (Real.exp_le_exp.mpr hlog).trans hJ
  have hprod (x : V→I) : productWeight w x =
      Real.exp (-(A*∑ v, (t (x v))^2))/G^(Fintype.card V) := by
    unfold productWeight
    simp_rw [hg]
    rw [prod_div_distrib,prod_const,← Real.exp_sum,← mul_sum,← neg_mul,card_univ]
  have hmass : expectation (productWeight w) (fun x => Real.exp (F x)) =
      (∑ x : V→I,W x)/G^(Fintype.card V) := by
    unfold expectation
    rw [sum_div]
    apply sum_congr rfl
    intro x _
    rw [hprod]
    dsimp [F]
    rw [Real.exp_add,Real.exp_log (hW x)]
    have e : Real.exp (-(A*∑ v,(t (x v))^2))*Real.exp (A*∑ v,(t (x v))^2)=1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    calc
      _ = W x*((Real.exp (-(A*∑ v,(t (x v))^2))*Real.exp (A*∑ v,(t (x v))^2))/G^(Fintype.card V)) := by ring
      _ = _ := by rw [e]; ring
  rw [hmass,Real.exp_sub,Real.exp_log h0] at hE
  have hh := (le_div_iff₀ (pow_pos hG _)).mp hE
  rw [div_eq_mul_inv,← Real.exp_neg] at hh
  simpa [mul_assoc,mul_comm,mul_left_comm] using hh



theorem chord_shift_pair (a b u v : ℝ)
    (hbase : 0<‖phase a-phase b‖)
    (hclose : (u-v)^2≤‖phase a-phase b‖^2/2) :
    0<‖phase (a+u)-phase (b+v)‖ ∧
    0<‖phase (a-u)-phase (b-v)‖ ∧
    (Real.log ‖phase (a+u)-phase (b+v)‖+Real.log ‖phase (a-u)-phase (b-v)‖)/2 ≥
      Real.log ‖phase a-phase b‖ -
      (u-v)^2/(2*‖phase a-phase b‖^2) -
      (u-v)^4/(‖phase a-phase b‖^2)^2 := by
  let z := phase (a-b)
  let d := u-v
  have eb : ‖phase a-phase b‖=‖1-z‖ := by rw [phase_chord,norm_sub_rev]
  have e1 : ‖phase (a+u)-phase (b+v)‖=‖1-z*phase d‖ := by
    rw [phase_chord,norm_sub_rev]
    unfold z d
    rw [← phase_add]
    congr 2
    ring
  have e2 : ‖phase (a-u)-phase (b-v)‖=‖1-z*phase (-d)‖ := by
    rw [phase_chord,norm_sub_rev]
    unfold z d
    rw [← phase_add]
    congr 2
    ring
  have hz : ‖z‖=1 := phase_norm _
  have hz1 : z≠1 := by intro h; rw [eb,h,sub_self,norm_zero] at hbase; linarith
  have H := doubleChord hz (phase_norm d)
  rw [← phase_neg] at H
  rw [eb] at hbase hclose
  have hx : ‖1-phase d‖^2≤d^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (phaseChordBound d) 2
  have hD : 0<‖1-z‖^2-‖1-phase d‖^2 := by nlinarith
  rw [abs_of_pos hD] at H
  have hp : 0<‖1-z*phase d‖*‖1-z*phase (-d)‖ := by rw [H]; exact hD
  have ha : 0<‖1-z*phase d‖ := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _))) hp
  have hb : 0<‖1-z*phase (-d)‖ := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h)) hp
  rw [eb,e1,e2]
  exact ⟨ha,hb,logDoubleChord hz hz1 d hclose⟩

noncomputable def chordProduct {V I : Type*} (E : Finset (V×V)) (a : V→ℝ) (t : I→ℝ)
    (x : V→I) : ℝ :=
  ∏ p∈E,‖phase (a p.1+t (x p.1))-phase (a p.2+t (x p.2))‖

noncomputable def chordSquare {V : Type*} (a : V→ℝ) (p : V×V) : ℝ :=
  ‖phase (a p.1)-phase (a p.2)‖^2

theorem chord_product_logs {V I : Type*} (E : Finset (V×V)) (a : V→ℝ) (t : I→ℝ)
    (rev : I≃I) (hrev : ∀ i,t (rev i)= -t i)
    (hbase : ∀ p∈E,0<‖phase (a p.1)-phase (a p.2)‖)
    (hsmall : ∀ p∈E,∀ i j,(t i-t j)^2≤chordSquare a p/2)
    (W0 : ℝ) (hW0 : Real.log W0=∑ p∈E,Real.log ‖phase (a p.1)-phase (a p.2)‖) :
    (∀ x,0<chordProduct E a t x) ∧
    ∀ x : V→I,
      (Real.log (chordProduct E a t x)+Real.log (chordProduct E a t (fun v => rev (x v))))/2 ≥
        Real.log W0 -
          ∑ p∈E, ((t (x p.1)-t (x p.2))^2/(2*chordSquare a p) +
                   (t (x p.1)-t (x p.2))^4/(chordSquare a p)^2) := by
  have hpos (x : V→I) (p : V×V) (hp : p∈E) :
      0<‖phase (a p.1+t (x p.1))-phase (a p.2+t (x p.2))‖ :=
    (chord_shift_pair _ _ _ _ (hbase p hp) (hsmall p hp _ _)).1
  constructor
  · intro x
    exact prod_pos (hpos x)
  · intro x
    unfold chordProduct
    rw [Real.log_prod (fun p hp => (hpos x p hp).ne'),
      Real.log_prod (fun p hp => (hpos (fun v => rev (x v)) p hp).ne')]
    rw [hW0]
    simp_rw [hrev,← sub_eq_add_neg]
    have H (p : V×V) (hp : p∈E) :=
      (chord_shift_pair (a p.1) (a p.2) (t (x p.1)) (t (x p.2)) (hbase p hp) (hsmall p hp _ _)).2.2
    have hh := sum_le_sum H
    simp only [sum_sub_distrib,← sum_div,sum_add_distrib] at hh
    unfold chordSquare
    rw [sum_add_distrib]
    linarith

theorem chord_expected_log {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (E : Finset (V×V)) (a : V→ℝ) (w t : I→ℝ) (rev : I≃I)
    (hwt : ∑ i,w i=1) (hwn : ∀ i,0≤w i) (hwr : ∀ i,w (rev i)=w i)
    (hm : expectation w t=0) (hrt : ∀ i,t (rev i)= -t i)
    (hbase : ∀ p∈E,0<‖phase (a p.1)-phase (a p.2)‖)
    (hsmall : ∀ p∈E,∀ i j,(t i-t j)^2≤chordSquare a p/2)
    (hedge : ∀ p∈E,p.1≠p.2)
    (W0 : ℝ) (hW0 : Real.log W0=∑ p∈E,Real.log ‖phase (a p.1)-phase (a p.2)‖) :
    (∀ x,0<chordProduct E a t x) ∧
    expectation (productWeight w) (fun x => Real.log (chordProduct E a t x)) ≥
      Real.log W0 -
      expectation w (fun i => (t i)^2)*(∑ p∈E,(chordSquare a p)⁻¹) -
      16*expectation w (fun i => (t i)^4)*(∑ p∈E,((chordSquare a p)^2)⁻¹) := by
  have H := chord_product_logs E a t rev hrt hbase hsmall W0 hW0
  exact ⟨H.1,gaussian_log_lower E (chordSquare a) w t rev hwt hwn hwr hm
    (fun p hp => sq_pos_of_pos (hbase p hp)) hedge (chordProduct E a t) W0 H.2⟩



theorem weighted_geom (z : ℂ) (N : ℕ) :
    (1-z)*(∑ r ∈ range N, (r:ℂ)*z^r) =
      z*(∑ r ∈ range N, z^r) - (N:ℂ)*z^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ,Nat.cast_succ,pow_succ,mul_add,mul_add,ih]
    ring

theorem powerConjUnit (z : ℂ) (hz : ‖z‖=1) : star z * z = 1 := by
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm,hz]
  norm_num

theorem fourierOrth {k : ℕ} (hk : 0 < k) {w : ℂ} (hw : IsPrimitiveRoot w k)
    (hu : ‖w‖=1) (i j : Fin k) :
    (∑ d : Fin k, w^(d.val*i.val) * star (w^(d.val*j.val))) =
      if i=j then (k:ℂ) else 0 := by
  classical
  let q := w^i.val * star (w^j.val)
  have he (d : Fin k) : w^(d.val*i.val)*star (w^(d.val*j.val)) = q^d.val := by
    calc
      _ = (w^i.val)^d.val * star ((w^j.val)^d.val) := by
        rw [← pow_mul,← pow_mul,Nat.mul_comm i.val d.val,Nat.mul_comm j.val d.val]
      _ = _ := by rw [star_pow]; unfold q; rw [mul_pow]
  simp_rw [he]
  have huj : ‖w^j.val‖=1 := by simp [norm_pow,hu]
  by_cases hh : i=j
  · subst j
    have hq : q=1 := by
      change w^i.val * star (w^i.val) = 1
      rw [mul_comm]
      exact powerConjUnit _ huj
    simp [hq]
  · have hq : q≠1 := by
      intro h
      have hh' : w^i.val=w^j.val := by
        calc
          _ = (w^i.val*star (w^j.val))*w^j.val := by rw [mul_assoc,powerConjUnit _ huj,mul_one]
          _ = _ := by change q*w^j.val = _; rw [h,one_mul]
      exact hh (Fin.ext (hw.pow_inj i.isLt j.isLt hh'))
    have hqk : q^k=1 := by
      change (w^i.val * star (w^j.val))^k=1
      rw [mul_pow,← star_pow,← pow_mul,← pow_mul,Nat.mul_comm i.val k,Nat.mul_comm j.val k,
        pow_mul,pow_mul,hw.pow_eq_one]
      simp
    rw [if_neg hh,Fin.sum_univ_eq_sum_range]
    exact (mul_eq_zero.mp (show (∑ d ∈ range k, q^d)*(q-1)=0 by rw [geom_sum_mul,hqk,sub_self])).resolve_right (sub_ne_zero.mpr hq)

theorem parsevalFinite {k : ℕ} (hk : 0 < k) {w : ℂ} (hw : IsPrimitiveRoot w k)
    (hu : ‖w‖=1) (a : Fin k → ℂ) :
    (∑ d : Fin k, (‖∑ i : Fin k, a i*w^(d.val*i.val)‖^2 : ℝ)) =
      (k:ℝ)*∑ i : Fin k, ‖a i‖^2 := by
  classical
  have H (d : Fin k) :
      (((‖∑ i : Fin k, a i*w^(d.val*i.val)‖^2 : ℝ):ℂ)) =
        ∑ i : Fin k, ∑ j : Fin k,
          (a i*star (a j))*(w^(d.val*i.val)*star (w^(d.val*j.val))) := by
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    simp only [← Complex.star_def,star_sum,star_mul,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have h : (∑ d : Fin k, (((‖∑ i : Fin k, a i*w^(d.val*i.val)‖^2 : ℝ):ℂ))) =
      ∑ i : Fin k, ∑ j : Fin k, (a i*star (a j)) *
        ∑ d : Fin k, w^(d.val*i.val)*star (w^(d.val*j.val)) := by
    simp_rw [H]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
  simp_rw [fourierOrth hk hw hu] at h
  have h2 : (∑ i : Fin k, ∑ j : Fin k, (a i*star (a j)) *
       (if i=j then (k:ℂ) else 0)) = (k:ℂ)*∑ i : Fin k, (((‖a i‖^2 : ℝ):ℂ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    calc
      _ = (a i*star (a i))*(k:ℂ) := by
        rw [sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      _ = _ := by
        rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,← Complex.star_def]
        ring
  rw [h2] at h
  exact_mod_cast h

theorem id_sum_real (k : ℕ) : ∑ i ∈ range k, (i:ℝ) = (k:ℝ)*(k-1)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

theorem sq_sum_real (k : ℕ) : ∑ i ∈ range k, (i:ℝ)^2 = (k:ℝ)*(k-1)*(2*k-1)/6 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

theorem rootSingleEnergy {k : ℕ} (hk : 1<k) [NeZero k] {w : ℂ}
    (hw : IsPrimitiveRoot w k) (hu : ‖w‖=1) :
    ∑ d ∈ (univ.erase (0 : Fin k)), (‖1-w^d.val‖^2)⁻¹ = ((k:ℝ)^2-1)/12 := by
  classical
  let S := fun d : Fin k => ∑ i : Fin k, (i.val:ℂ)*w^(d.val*i.val)
  have hc : ∀ d ∈ (univ.erase (0:Fin k)),
      ‖S d‖^2 = (k:ℝ)^2*(‖1-w^d.val‖^2)⁻¹ := by
    intro d hd
    have hd0 := (mem_erase.mp hd).1
    let z := w^d.val
    have hz : z≠1 := by
      intro h
      have hh : w^d.val=w^(0:ℕ) := by simpa [z] using h
      exact hd0 (Fin.ext (hw.pow_inj d.isLt (by omega) hh))
    have hzk : z^k=1 := by
      unfold z
      rw [← pow_mul,Nat.mul_comm,pow_mul,hw.pow_eq_one,one_pow]
    have hg : ∑ i ∈ range k, z^i=0 := by
      apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hz)
      rw [geom_sum_mul,hzk,sub_self]
    have he := weighted_geom z k
    rw [hg,hzk,mul_zero,mul_one,zero_sub] at he
    have hS : S d=∑ r ∈ range k, (r:ℂ)*z^r := by
      simpa only [S,z,← pow_mul] using
        (Fin.sum_univ_eq_sum_range (fun r : ℕ => (r:ℂ)*z^r) k)
    rw [← hS] at he
    have hn := congrArg norm he
    simp only [norm_mul,norm_neg,Complex.norm_natCast] at hn
    have hp : ‖1-z‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.symm)
    change ‖S d‖^2=(k:ℝ)^2*(‖1-z‖^2)⁻¹
    rw [← hn,mul_pow]
    field_simp
  have hp := parsevalFinite (show 0<k by omega) hw hu (fun i => (i.val:ℂ))
  change (∑ d:Fin k, ‖S d‖^2) = (k:ℝ)*∑ i:Fin k, ‖(i.val:ℂ)‖^2 at hp
  have hsq : ∑ i:Fin k, ‖(i.val:ℂ)‖^2 = (k:ℝ)*(k-1)*(2*k-1)/6 := by
    simp only [Complex.norm_natCast]
    exact (Fin.sum_univ_eq_sum_range (fun r : ℕ => (r:ℝ)^2) k).trans (sq_sum_real k)
  rw [hsq] at hp
  have h0 : ‖S 0‖^2 = ((k:ℝ)*(k-1)/2)^2 := by
    have he : S 0 = ((∑ i ∈ range k, (i:ℝ)):ℂ) := by
      have hf : S 0 = ∑ r ∈ range k, (r:ℂ) := by
        simpa only [S,Fin.val_zero,zero_mul,pow_zero,mul_one] using
          (Fin.sum_univ_eq_sum_range (fun r : ℕ => (r:ℂ)) k)
      rw [hf]
      simpa only [Complex.ofReal_sum,Complex.ofReal_natCast]
    have he2 : (∑ i ∈ range k, (i:ℝ)) = (k:ℝ)*(k-1)/2 := id_sum_real k
    have he3 : S 0 = Complex.ofReal ((k:ℝ)*(k-1)/2) := by
      rw [he]
      simpa only [Complex.ofReal_sum,Complex.ofReal_natCast] using congrArg Complex.ofReal he2
    rw [he3,Complex.norm_real,Real.norm_eq_abs]
    have hk1 : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
    have hp : 0≤(k:ℝ)*(k-1)/2 := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk1)) (by norm_num)
    rw [abs_of_nonneg hp]
  have he := sum_erase_add (s:=univ) (a:=0) (f:=fun d:Fin k => ‖S d‖^2) (mem_univ (0:Fin k))
  rw [← he,h0] at hp
  have H : ∑ d ∈ univ.erase (0:Fin k), ‖S d‖^2 =
      (k:ℝ)^2 * ∑ d ∈ univ.erase (0:Fin k), (‖1-w^d.val‖^2)⁻¹ := by
    rw [mul_sum]
    exact sum_congr rfl hc
  rw [H] at hp
  have hk0 : (k:ℝ)≠0 := by positivity
  apply (mul_left_cancel₀ (pow_ne_zero 2 hk0))
  nlinarith [hp]


theorem root_pow_add_fin {k : ℕ} [NeZero k] {w : ℂ} (hw : IsPrimitiveRoot w k) (i j : Fin k) :
    w^(i+j).val = w^i.val*w^j.val := by
  rw [Fin.val_add_eq_ite,← pow_add]
  split_ifs with h
  · have H : i.val+j.val-k+k=i.val+j.val := Nat.sub_add_cancel h
    conv_rhs => rw [← H,pow_add,hw.pow_eq_one,mul_one]
  · rfl

theorem rootRowTransform {k : ℕ} [NeZero k] {w : ℂ} (hw : IsPrimitiveRoot w k) (hu : ‖w‖=1)
    (i : Fin k) (g : ℝ→ℝ) :
    (∑ j : Fin k,g ‖w^i.val-w^j.val‖) = ∑ d : Fin k,g ‖1-w^d.val‖ := by
  have H := Equiv.sum_comp (Equiv.addLeft i) (fun j : Fin k => g ‖w^i.val-w^j.val‖)
  rw [← H]
  apply sum_congr rfl
  intro d _
  change g ‖w^i.val-w^(i+d).val‖ = _
  rw [root_pow_add_fin hw]
  rw [show w^i.val-w^i.val*w^d.val=w^i.val*(1-w^d.val) by ring]
  rw [norm_mul,norm_pow,hu,one_pow,one_mul]

theorem symmetric_pair_sum {I : Type*} [Fintype I] [LinearOrder I] [LocallyFiniteOrderTop I]
    (f : I→I→ℝ) (hd : ∀ i,f i i=0) (hs : ∀ i j,f i j=f j i) :
    (∑ i,∑ j,f i j)=2*∑ i,∑ j∈Ioi i,f i j := by
  classical
  have H : ∀ i j, f i j = (if i < j then f i j else 0)+(if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij|hij|hij
    · simp [hij,not_lt.mpr hij.le]
    · subst j; simp [hd]
    · simp [hij,not_lt.mpr hij.le]
  have e : (∑ i,∑ j,f i j) =
      (∑ i,∑ j,if i < j then f i j else 0) +
      (∑ i,∑ j,if j < i then f i j else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun j _ => H i j)
  rw [e]
  have he : (∑ i,∑ j,if j < i then f i j else 0) = ∑ i,∑ j,if i < j then f i j else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs j i]
  rw [he,← two_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← filter_lt_eq_Ioi, sum_filter]

theorem rootPermEnergy {k : ℕ} [NeZero k] (hk : 1<k) {w : ℂ}
    (hw : IsPrimitiveRoot w k) (hu : ‖w‖=1) (p : Equiv.Perm (Fin k)) :
    ∑ i : Fin k, ∑ j∈Ioi i, (‖w^(p i).val-w^(p j).val‖^2)⁻¹ = (k:ℝ)*((k:ℝ)^2-1)/24 := by
  let f := fun i j : Fin k => (‖w^(p i).val-w^(p j).val‖^2)⁻¹
  have hh := symmetric_pair_sum f (by intro i; simp [f]) (by intro i j; unfold f; rw [norm_sub_rev (w^(p i).val) (w^(p j).val)])
  have row (i : Fin k) : ∑ j : Fin k,f i j = ((k:ℝ)^2-1)/12 := by
    unfold f
    rw [Equiv.sum_comp p (fun j : Fin k => (‖w^(p i).val-w^j.val‖^2)⁻¹)]
    have H := rootRowTransform hw hu (p i) (fun x => (x^2)⁻¹)
    rw [H]
    have he := sum_erase_add (s:=univ) (a:=(0:Fin k)) (f:=fun d => (‖1-w^d.val‖^2)⁻¹) (mem_univ _)
    rw [show (‖1-w^(0:Fin k).val‖^2)⁻¹=0 by simp,add_zero] at he
    rw [← he]
    exact rootSingleEnergy hk hw hu
  simp_rw [row] at hh
  simp at hh
  change ∑ i,∑ j∈Ioi i,f i j = _
  nlinarith [hh]

theorem rootSingleProd (k : ℕ) [NeZero k] (hk : 1<k) {w : ℂ} (hw : IsPrimitiveRoot w k) :
    (∏ d∈univ.erase (0:Fin k),‖1-w^d.val‖) = (k:ℝ) := by
  have e : univ.erase (0:Fin k)=Ioi 0 := by
    ext x; simp [Fin.pos_iff_ne_zero]
  rw [e]
  obtain ⟨m,rfl⟩ : ∃ m,k=m+1 := ⟨k-1,by omega⟩
  rw [Fin.prod_Ioi_zero]
  change (∏ j : Fin m, ‖1-w^(j.val+1)‖) = ((m+1:ℕ):ℝ)
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => ‖1-w^(j+1)‖) m,← norm_prod,hw.prod_one_sub_pow_eq_order]
  have he : (m:ℂ)+1=Complex.ofReal ((m:ℝ)+1) := by norm_num
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  push_cast
  ring

theorem rootPermLog {k : ℕ} [NeZero k] (hk : 1<k) {w : ℂ}
    (hw : IsPrimitiveRoot w k) (hu : ‖w‖=1) (p : Equiv.Perm (Fin k)) :
    ∑ i : Fin k,∑ j∈Ioi i,Real.log ‖w^(p i).val-w^(p j).val‖ = (k:ℝ)*Real.log k/2 := by
  let f := fun i j : Fin k => Real.log ‖w^(p i).val-w^(p j).val‖
  have hh := symmetric_pair_sum f (by intro i; simp [f]) (by intro i j; unfold f; rw [norm_sub_rev (w^(p i).val) (w^(p j).val)])
  have row (i : Fin k) : ∑ j : Fin k,f i j = Real.log k := by
    unfold f
    rw [Equiv.sum_comp p (fun j : Fin k => Real.log ‖w^(p i).val-w^j.val‖)]
    rw [rootRowTransform hw hu (p i) Real.log]
    have he := sum_erase_add (s:=univ) (a:=(0:Fin k)) (f:=fun d => Real.log ‖1-w^d.val‖) (mem_univ _)
    rw [show Real.log ‖1-w^(0:Fin k).val‖=0 by simp,add_zero] at he
    rw [← he,← Real.log_prod]
    · rw [rootSingleProd k hk hw]
    · intro d hd
      have hh : w^d.val≠1 := by
        intro h
        have h0 : w^d.val=w^(0:ℕ) := by simpa using h
        have h1 := hw.pow_inj d.isLt (by omega : 0<k) h0
        exact (mem_erase.mp hd).1 (Fin.ext h1)
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hh.symm)
  simp_rw [row] at hh
  simp at hh
  change ∑ i,∑ j∈Ioi i,f i j = _
  nlinarith [hh]




/- Source for the four lemmas below: @damred's merged
https://github.com/lefttosolve2/open-math-agents/blob/5537beb81ff67f3e6ec2ab39b62df4934a957d41/reductions/mo-468040.R3.lean
(Apache-2.0), preserving the exact pair-square and pair-degree argument. -/
theorem pair_degrees {k : ℕ} {M : Type} [CommMonoid M] (x : Fin k → M) :
    (∏ i, ∏ j ∈ Finset.Ioi i, (x i*x j)) = (∏ i, x i)^(k-1) := by
  classical
  have hr : (∏ i, ∏ j ∈ Finset.Ioi i, x j) = ∏ j, (x j)^(j.val) := by
    calc _ = ∏ i, ∏ j, if i<j then x j else 1 := by
              apply Finset.prod_congr rfl
              intro i _
              rw [←Finset.prod_filter]; congr 1
              ext j; simp
         _ = ∏ j, ∏ i, if i<j then x j else 1 := Finset.prod_comm
         _ = _ := by
              apply Finset.prod_congr rfl
              intro j _
              rw [←Finset.prod_filter]
              have hh : Finset.univ.filter (fun i : Fin k => i<j) = Finset.Iio j := by ext i; simp
              simp [hh,Fin.card_Iio]
  simp_rw [Finset.prod_mul_distrib]
  rw [hr, ← Finset.prod_mul_distrib,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Finset.prod_const,Fin.card_Ioi,←pow_add]
  congr 1
  omega

theorem circle_conj_self (x : ℂ) (hx : ‖x‖ = 1) : star x*x=1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hx]
  norm_num

theorem chord_sq (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (x-y)^2 = (-((‖x-y‖ : ℝ):ℂ)^2)*(x*y) := by
  have hu : star (x-y)*(x*y) = -(x-y) := by
    rw [star_sub]; calc _ = (star x*x)*y - (star y*y)*x := by ring
                          _ = _ := by rw [circle_conj_self _ hx,circle_conj_self _ hy];ring
  have h : ((‖x-y‖:ℝ):ℂ)^2 = star (x-y)*(x-y) := by
    rw [←Complex.ofReal_pow,Complex.sq_norm, Complex.star_def,Complex.normSq_eq_conj_mul_self]
  rw [h]
  symm
  calc _ = (-(star (x-y)*(x*y)))*(x-y) := by ring
       _ = _ := by rw [hu]; ring

theorem pair_square :
  let pairQ (m : ℕ) (x y : Fin (2*m) → ℂ) : ℂ :=
    (∏ a, ∏ b, (x a-y b)) / ((∏ a, x a)^m*(∏ b, y b)^m)
  let pairW (m : ℕ) (x y : Fin (2*m) → ℂ) : ℝ :=
    ∏ a, ∏ b, ‖x a-y b‖
  ∀ (m : ℕ) (x y : Fin (2*m) → ℂ) (hx : ∀ a, ‖x a‖=1) (hy : ∀ b, ‖y b‖=1), (pairQ m x y)^2 = ((pairW m x y : ℝ):ℂ)^2 := by
  intro pairQ pairW m x y hx hy
  classical
  have x0 : ∀ a, x a ≠ 0 := fun a h => by simpa [h] using hx a
  have y0 : ∀ b, y b ≠ 0 := fun b h => by simpa [h] using hy b
  have hX : (∏ a, x a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => x0 a
  have hY : (∏ b, y b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => y0 b
  have hh (a b : Fin (2*m)) : (x a-y b)^2 =
          (((‖x a-y b‖ : ℝ):ℂ)^2)*((-1)*(x a*y b)) := by
     rw [chord_sq _ _ (hx a) (hy b)]; ring
  have hn : (-1:ℂ)^(2*m)=1 := by rw [pow_mul]; norm_num
  have hprod : (∏ a, ∏ b, ((-1:ℂ)*(x a*y b))) =
      ((∏ a, x a)^m*(∏ b, y b)^m)^2 := by
    simp_rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,hn,one_mul]
    rw [← Finset.prod_pow, mul_pow,←pow_mul,←pow_mul,Nat.mul_comm m 2]
    simp [Finset.prod_pow]
  unfold pairQ pairW
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ hX) (pow_ne_zero _ hY)))]
  rw [←hprod]
  push_cast
  simp_rw [←Finset.prod_pow]
  simp_rw [hh]
  simp only [Finset.prod_mul_distrib]

abbrev GV (k n : ℕ) := Fin k ×ₗ Fin n

def gv {k n : ℕ} (i : Fin k) (a : Fin n) : GV k n := toLex (i,a)

def gp {k n : ℕ} (v : GV k n) : Fin k := (ofLex v).1

def gEdges (k n : ℕ) : Finset (GV k n × GV k n) :=
    univ.filter (fun e => gp e.1 < gp e.2)

theorem gv_part {k n : ℕ} (i : Fin k) (a : Fin n) : gp (gv i a)=i := rfl

theorem prodGV {k n : ℕ} {M : Type*} [CommMonoid M] (f : GV k n→M) :
    (∏ v,f v)= ∏ i,∏ a,f (gv i a) := by
  have hh := Equiv.prod_comp (toLex : Fin k × Fin n ≃ GV k n) f
  simpa [Fintype.prod_prod_type,gv] using hh.symm

theorem sumGV {k n : ℕ} (f : GV k n→ℝ) :
    (∑ v,f v)=∑ i,∑ a,f (gv i a) := by
  exact congrArg Multiplicative.toAdd (prodGV (fun v => Multiplicative.ofAdd (f v)))

theorem prodGEdges {k n : ℕ} {M : Type*} [CommMonoid M] (f : GV k n→GV k n→M) :
    ∏ e∈gEdges k n,f e.1 e.2 = ∏ i,∏ j∈Ioi i,∏ a,∏ b,f (gv i a) (gv j b) := by
  classical
  unfold gEdges
  rw [prod_filter,Fintype.prod_prod_type,prodGV]
  apply prod_congr rfl
  intro i _
  change (∏ a,∏ y:GV k n,if gp (gv i a) < gp y then f (gv i a) y else 1) = _
  simp_rw [prodGV (k:=k) (n:=n) (fun y => if _ then _ else _),gv_part]
  rw [prod_comm,←filter_lt_eq_Ioi (a:=i),prod_filter]
  apply prod_congr rfl
  intro j _
  by_cases h : i < j <;> simp [h]

theorem sumGEdges {k n : ℕ} (f : GV k n→GV k n→ℝ) :
    ∑ e∈gEdges k n,f e.1 e.2 = ∑ i,∑ j∈Ioi i,∑ a,∑ b,f (gv i a) (gv j b) := by
  have h := prodGEdges (fun u v => Multiplicative.ofAdd (f u v))
  simpa only [toAdd_prod,toAdd_ofAdd] using congrArg Multiplicative.toAdd h

theorem sumGEdges_part {k n : ℕ} (f : Fin k→Fin k→ℝ) :
    ∑ e∈gEdges k n, f (gp e.1) (gp e.2) = (n:ℝ)^2*∑ i,∑ j∈Ioi i,f i j := by
  rw [sumGEdges (fun u v : GV k n => f (gp u) (gp v))]
  simp only [gv_part,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [← mul_assoc,← mul_sum]
  ring

theorem gEdges_ne {k n : ℕ} (e : GV k n × GV k n) (he : e∈gEdges k n) :
    e.1≠e.2 := by
  intro h; have h' := (mem_filter.mp he).2
  rw [h] at h'; exact lt_irrefl _ h'

theorem gEdges_part_ne {k n : ℕ} (e : GV k n × GV k n) (he : e∈gEdges k n) :
    gp e.1≠gp e.2 := (mem_filter.mp he).2.ne

theorem gv_card (k n : ℕ) : Fintype.card (GV k n)=k*n := by
  rw [Fintype.card_congr (ofLex : GV k n ≃ Fin k × Fin n)]
  simp

theorem weight_root_inverse {M d : ℕ} {z : ℂ} (hd : d≤M) (hz : z^M=1) :
    z^(M-d)=(z^d)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_add,Nat.sub_add_cancel hd,hz]

noncomputable def gaussPairQ (m : ℕ) (u v : Fin (2*m)→ℂ) : ℂ :=
  (∏ a,∏ b,(u a-v b))/((∏ a,u a)^m*(∏ b,v b)^m)

noncomputable def gaussPairW (m : ℕ) (u v : Fin (2*m)→ℂ) : ℝ :=
  ∏ a,∏ b,‖u a-v b‖

theorem graphQuadrand_even (k m M : ℕ) (q : GV k (2*m)→ℂ)
    (hd : (k-1)*m≤M) (hper : ∀ v,q v^M=1) :
    (∏ e∈gEdges k (2*m),(q e.1-q e.2))*(∏ v,q v^(M-(k-1)*m)) =
    ∏ i,∏ j∈Ioi i,gaussPairQ m (fun a => q (gv i a)) (fun b => q (gv j b)) := by
  let X := fun i : Fin k => ∏ a,q (gv i a)
  rw [prodGEdges (fun u v : GV k (2*m) => q u-q v),prodGV]
  unfold gaussPairQ
  simp_rw [prod_div_distrib]
  change _ = (∏ i,∏ j∈Ioi i,∏ a,∏ b,(q (gv i a)-q (gv j b))) /
      (∏ i,∏ j∈Ioi i,(X i)^m*(X j)^m)
  rw [pair_degrees (fun i => (X i)^m),div_eq_mul_inv]
  congr 1
  simp_rw [weight_root_inverse hd (hper _),prod_inv_distrib,prod_pow]
  change ((∏ i,X i)^((k-1)*m))⁻¹ = (((∏ i,X i)^m)^(k-1))⁻¹
  rw [←pow_mul,Nat.mul_comm m]

theorem graphRealMass_even (k m M : ℕ) (q : GV k (2*m)→ℂ) (hq : ∀ v,‖q v‖=1)
    (hd : (k-1)*m≤M) (hper : ∀ v,q v^M=1) :
    |((∏ e∈gEdges k (2*m),(q e.1-q e.2))*(∏ v,q v^(M-(k-1)*m))).re| =
      ∏ e∈gEdges k (2*m),‖q e.1-q e.2‖ := by
  rw [graphQuadrand_even k m M q hd hper,prodGEdges (fun u v : GV k (2*m) => ‖q u-q v‖)]
  let W := ∏ i:Fin k,∏ j∈Ioi i,gaussPairW m (fun a => q (gv i a)) (fun b => q (gv j b))
  let Q := ∏ i:Fin k,∏ j∈Ioi i,gaussPairQ m (fun a => q (gv i a)) (fun b => q (gv j b))
  change |Q.re|=W
  have hsq : Q^2=(W:ℂ)^2 := by
    unfold Q W
    push_cast
    simp_rw [← prod_pow]
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    have h := pair_square m (fun a => q (gv i a)) (fun b => q (gv j b))
      (fun a => hq _) (fun b => hq _)
    change (gaussPairQ m (fun a => q (gv i a)) (fun b => q (gv j b)))^2 =
      (Complex.ofReal (gaussPairW m (fun a => q (gv i a)) (fun b => q (gv j b))))^2 at h
    exact h
  have hW : 0≤W := by unfold W gaussPairW; positivity
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
  · rw [h,Complex.ofReal_re,abs_of_nonneg hW]
  · rw [h,Complex.neg_re,Complex.ofReal_re,abs_neg,abs_of_nonneg hW]

abbrev Offset (L : ℕ) := Option (Bool × Fin L)

def offsetInt {L : ℕ} : Offset L → ℤ
  | none => 0
  | some (true,i) => (i.val:ℤ)+1
  | some (false,i) => -((i.val:ℤ)+1)

def offRev (L : ℕ) : Offset L ≃ Offset L where
  toFun := Option.map (fun p => (!p.1,p.2))
  invFun := Option.map (fun p => (!p.1,p.2))
  left_inv := by rintro (_|⟨b,i⟩) <;> simp
  right_inv := by rintro (_|⟨b,i⟩) <;> simp

theorem offset_reverse (L : ℕ) (u : Offset L) :
    offsetInt (offRev L u) = -offsetInt u := by
  rcases u with _|⟨b,i⟩
  · simp [offRev,offsetInt]
  · cases b <;> simp [offRev,offsetInt]

theorem offset_bound (L : ℕ) (u : Offset L) : |offsetInt u| ≤ (L:ℤ) := by
  cases u with
  | none => simp [offsetInt]
  | some p =>
    rcases p with ⟨b,i⟩
    have := i.isLt
    cases b
    · change |-((i.val:ℤ)+1)|≤(L:ℤ)
      rw [abs_neg,abs_of_nonneg (by positivity)]
      omega
    · change |(i.val:ℤ)+1|≤(L:ℤ)
      rw [abs_of_nonneg (by positivity)]
      omega

theorem offset_injective (L : ℕ) : Function.Injective (@offsetInt L) := by
  rintro (_|⟨b,i⟩) (_|⟨c,j⟩) h
  · rfl
  · cases c <;> simp [offsetInt] at h <;> omega
  · cases b <;> simp [offsetInt] at h <;> omega
  · cases b <;> cases c <;> simp [offsetInt] at h ⊢
    all_goals first | omega | exact Fin.ext (by omega)

theorem offset_even_sum (L : ℕ) (f : ℤ→ℝ) (hf : ∀ i,f (-i)=f i) :
    ∑ u : Offset L, f (offsetInt u) = f 0 + 2*∑ i∈range L, f ((i:ℤ)+1) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [offsetInt,hf]
  have h := Fin.sum_univ_eq_sum_range (fun i : ℕ => f ((i:ℤ)+1)) L
  rw [h]
  ring

theorem offset_odd_sum (L : ℕ) (f : ℤ→ℝ) (hf : ∀ i,f (-i)= -f i) :
    ∑ u : Offset L, f (offsetInt u)=0 := by
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [offsetInt,hf,sum_neg_distrib]
  have h := hf 0
  simp at h
  linarith

theorem offset_real_bound (L : ℕ) (u : Offset L) :
    |(offsetInt u:ℝ)| ≤ (L:ℝ) := by exact_mod_cast offset_bound L u

theorem gaussian_normalizer (s : ℝ) (L : ℕ) :
    (∑ u : Offset L,Real.exp (-(s*(offsetInt u:ℝ))^2))=gaussSum s L := by
  unfold gaussSum
  rw [offset_even_sum L (fun i => Real.exp (-(s*(i:ℝ))^2))]
  · simp only [Int.cast_zero,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      neg_zero,Real.exp_zero,Int.cast_add,Int.cast_natCast,Int.cast_one]
  · intro i
    simp only [Int.cast_neg,mul_neg,even_two,Even.neg_pow]

noncomputable def offsetWeight (s : ℝ) (L : ℕ) (u : Offset L) : ℝ :=
  Real.exp (-(s*(offsetInt u:ℝ))^2)/gaussSum s L

theorem offset_weight_total (s : ℝ) (L : ℕ) : ∑ u : Offset L,offsetWeight s L u = 1 := by
  simp only [offsetWeight,← sum_div,gaussian_normalizer]
  exact div_self (gaussSum_pos s L).ne'

theorem offset_weight_rev (s : ℝ) (L : ℕ) (u : Offset L) :
    offsetWeight s L (offRev L u)=offsetWeight s L u := by
  simp [offsetWeight,offset_reverse,mul_neg]

theorem offset_weight_nonneg (s : ℝ) (L : ℕ) (u : Offset L) :
    0≤offsetWeight s L u := by unfold offsetWeight; exact div_nonneg (Real.exp_pos _).le (gaussSum_pos s L).le

theorem offset_mean_zero (s h : ℝ) (L : ℕ) :
    ∑ u : Offset L,offsetWeight s L u * (h*(offsetInt u:ℝ)) = 0 := by
  unfold offsetWeight
  exact offset_odd_sum L (fun i => Real.exp (-(s*(i:ℝ))^2)/gaussSum s L*(h*(i:ℝ))) (by intro i; simp [mul_neg])

theorem offset_scaled_fourth (s : ℝ) (L : ℕ) :
    (∑ u : Offset L, Real.exp (-(s*(offsetInt u:ℝ))^2)*(s*(offsetInt u:ℝ))^4) =
      2*∑ i ∈ range L, (s*(i+1))^4*Real.exp (-(s*(i+1))^2) := by
  rw [offset_even_sum L (fun i => Real.exp (-(s*(i:ℝ))^2)*(s*(i:ℝ))^4)]
  · simp [mul_comm,Int.cast_add,Int.cast_natCast,Int.cast_one]
  · intro i
    simp [Int.cast_neg,mul_neg]
    ring

theorem offset_fourth_moment (s h A : ℝ) (L : ℕ) (hA : 0<A) (hs : s=Real.sqrt A*h)
    (hraw : (2*∑ i ∈ range L, (s*(i+1))^4*Real.exp (-(s*(i+1))^2))≤64*gaussSum s L) :
    (∑ u : Offset L,offsetWeight s L u*(h*(offsetInt u:ℝ))^4) ≤ 64/A^2 := by
  have H := (div_le_iff₀ (gaussSum_pos s L)).mpr hraw
  rw [← offset_scaled_fourth,sum_div] at H
  have he (u : Offset L) :
      Real.exp (-(s*(offsetInt u:ℝ))^2)*(s*(offsetInt u:ℝ))^4/gaussSum s L =
        A^2*(offsetWeight s L u*(h*(offsetInt u:ℝ))^4) := by
    have hsq := Real.sq_sqrt hA.le
    have hfour : (Real.sqrt A)^4=A^2 := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,hsq]
    have hp : (s*(offsetInt u:ℝ))^4=A^2*(h*(offsetInt u:ℝ))^4 := by
      rw [hs,mul_assoc,mul_pow,hfour]
    rw [hp,offsetWeight]
    ring
  simp_rw [he,← mul_sum] at H
  exact (le_div_iff₀ (by positivity : 0<A^2)).mpr (by simpa [mul_comm] using H)


def gridResidue (M : ℕ) (hM : 0<M) (a : ℤ) : Fin M :=
  ⟨(a % (M:ℤ)).toNat,by
    have H := Int.emod_lt_of_pos a (show 0<(M:ℤ) by exact_mod_cast hM)
    have H0 := Int.emod_nonneg a (show (M:ℤ)≠0 by exact_mod_cast hM.ne')
    omega⟩

theorem gridResidue_cast (M : ℕ) (hM : 0<M) (a : ℤ) :
    ((gridResidue M hM a).val:ℤ) = a%(M:ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg a (by exact_mod_cast hM.ne'))

theorem phase_nat_mul (x : ℝ) (a : ℕ) : phase ((a:ℝ)*x)=(phase x)^a := by
  induction a with
  | zero => simp [phase_zero]
  | succ a ih =>
    rw [Nat.cast_succ,add_mul,one_mul,phase_add,ih,pow_succ]

theorem phase_int_period (a : ℤ) : phase (2*π*(a:ℝ))=1 := by
  unfold phase
  have he : Complex.I * ((2*π*(a:ℝ):ℝ):ℂ) = (a:ℂ)*(2*Real.pi*Complex.I) := by push_cast; ring
  rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]

theorem phase_grid_residue (M : ℕ) (hM : 0<M) (a : ℤ) :
    phase ((2*π/M)*(gridResidue M hM a).val) =
      phase ((2*π/M)*(a:ℝ)) := by
  have HM : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
  have H := Int.emod_add_mul_ediv a (M:ℤ)
  have he : ((a%(M:ℤ):ℤ):ℝ)+(M:ℝ)*((a/(M:ℤ):ℤ):ℝ)=(a:ℝ) := by exact_mod_cast H
  have e : (2*π/M)*(a:ℝ) =
      (2*π/M)*((a%(M:ℤ):ℤ):ℝ)+2*π*((a/(M:ℤ):ℤ):ℝ) := by
    rw [← he]; field_simp
  rw [e,phase_add,phase_int_period,mul_one]
  have hr := congrArg (fun n : ℤ => (n:ℝ)) (gridResidue_cast M hM a)
  push_cast at hr
  rw [hr]

theorem small_mul_zero (q a : ℤ) (hq : 0<q)
    (hsmall : -q < q*a ∧ q*a < q) : a=0 := by
  by_contra hh
  have ha : a≤-1 ∨ 1≤a := by omega
  rcases ha with ha|ha
  · have H := mul_le_mul_of_nonneg_left ha hq.le
    linarith [hsmall.1]
  · have H := mul_le_mul_of_nonneg_left ha hq.le
    linarith [hsmall.2]

theorem raw_residue_inj (k Q M L : ℕ) (hk : 0<k) (hQ : 0<Q) (hM : 0<M)
    (hMQ : M=k*Q) (hLQ : 2*L<Q)
    (i j : Fin k) (a b : Offset L)
    (he : gridResidue M hM ((i.val:ℤ)*Q+offsetInt a)=
      gridResidue M hM ((j.val:ℤ)*Q+offsetInt b)) :
    i=j ∧ a=b := by
  let c := (i.val:ℤ)*Q+offsetInt a
  let d := (j.val:ℤ)*Q+offsetInt b
  let z := c/(M:ℤ)-d/(M:ℤ)
  have he' : c%(M:ℤ)=d%(M:ℤ) := by
    change gridResidue M hM c=gridResidue M hM d at he
    simpa only [gridResidue_cast] using congrArg (fun x : Fin M => (x.val:ℤ)) he
  have H1 := Int.emod_add_mul_ediv c (M:ℤ)
  have H2 := Int.emod_add_mul_ediv d (M:ℤ)
  have H : c-d=(M:ℤ)*z := by unfold z; linarith
  have hm : (M:ℤ)=(k:ℤ)*Q := by exact_mod_cast hMQ
  rw [hm] at H
  let e := (k:ℤ)*z-((i.val:ℤ)-j.val)
  have H' : offsetInt a-offsetInt b=(Q:ℤ)*e := by
    unfold c d at H
    unfold e
    linarith only [H]
  have h2L : (2:ℤ)*L<Q := by exact_mod_cast hLQ
  have ha := abs_le.mp (offset_bound L a)
  have hb := abs_le.mp (offset_bound L b)
  have hz : e=0 := small_mul_zero (Q:ℤ) e (by exact_mod_cast hQ) ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  have hab : offsetInt a=offsetInt b := by rw [hz,mul_zero] at H'; linarith
  have h : (i.val:ℤ)-j.val=(k:ℤ)*z := by unfold e at hz; linarith
  have hi : (i.val:ℤ)<k := by exact_mod_cast i.isLt
  have hj : (j.val:ℤ)<k := by exact_mod_cast j.isLt
  have hi0 : 0≤(i.val:ℤ) := by positivity
  have hj0 : 0≤(j.val:ℤ) := by positivity
  have hz' : z=0 := small_mul_zero (k:ℤ) z (by exact_mod_cast hk) ⟨by linarith,by linarith⟩
  rw [hz',mul_zero] at h
  exact ⟨Fin.ext (by omega),offset_injective L hab⟩

def gaussCluster (k n M Q L : ℕ) (hM : 0<M)
    (c : Equiv.Perm (Fin k) × (GV k n→Offset L)) : GV k n→Fin M :=
  fun v => gridResidue M hM (((c.1 (gp v)).val:ℤ)*Q+offsetInt (c.2 v))

theorem gaussCluster_inj (k n M Q L : ℕ) (hk : 0<k) (hn : 0<n)
    (hQ : 0<Q) (hM : 0<M) (hMQ : M=k*Q) (hLQ : 2*L<Q) :
    Function.Injective (gaussCluster k n M Q L hM) := by
  intro a b hab
  have h (v : GV k n) : a.1 (gp v)=b.1 (gp v) ∧ a.2 v=b.2 v :=
    raw_residue_inj k Q M L hk hQ hM hMQ hLQ _ _ _ _ (congrFun hab v)
  apply Prod.ext
  · apply Equiv.ext
    intro i
    exact (h (gv i ⟨0,hn⟩)).1
  · funext v
    exact (h v).2

theorem cluster_phase (k n M Q L : ℕ) (hk : 0<k) (hQ : 0<Q) (hM : 0<M)
    (hMQ : M=k*Q)
    (c : Equiv.Perm (Fin k) × (GV k n→Offset L)) (v : GV k n) :
    (phase (2*π/M))^(gaussCluster k n M Q L hM c v).val =
      phase (2*π*(c.1 (gp v)).val/k+(2*π/M)*(offsetInt (c.2 v):ℝ)) := by
  rw [← phase_nat_mul,mul_comm ((gaussCluster k n M Q L hM c v).val:ℝ) (2*π/M)]
  unfold gaussCluster
  rw [phase_grid_residue]
  congr 1
  push_cast
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have hq0 : (Q:ℝ)≠0 := by exact_mod_cast hQ.ne'
  have hm : (M:ℝ)=(k:ℝ)*Q := by exact_mod_cast hMQ
  rw [hm]
  field_simp

theorem root_phase_primitive (k : ℕ) (hk : 0<k) : IsPrimitiveRoot (phase (2*π/k)) k := by
  have hp := Complex.isPrimitiveRoot_exp_of_coprime 1 k hk.ne' (Nat.coprime_one_left k)
  convert hp using 2
  unfold phase
  push_cast
  ring

theorem root_phase_pow (k : ℕ) (i : Fin k) :
    (phase (2*π/k))^i.val=phase (2*π*i.val/k) := by
  rw [← phase_nat_mul]
  congr 1
  ring



theorem gaussian_parameters (k N M : ℝ) (hk : 4≤k) (hN : 10^8≤N)
    (hM : k^2*N^2≤M) :
    let A := N*(k^2-1)/24
    let h := 2*π/M
    let T := Real.sqrt (Real.sqrt N)
    let s := Real.sqrt A*h
    let L := ⌊T/s⌋₊
    0<A ∧ 0<h ∧ 0<s ∧ s≤1/N ∧ 0<s*L ∧ N≤16*(s*L)^4 ∧
      h*L≤1/(2*k) ∧ (2*(L:ℝ)) < M/k := by
  dsimp only
  let A := N*(k^2-1)/24
  let h := 2*π/M
  let T := Real.sqrt (Real.sqrt N)
  let s := Real.sqrt A*h
  let L := ⌊T/s⌋₊
  change 0<A ∧ 0<h ∧ 0<s ∧ s≤1/N ∧ 0<s*L ∧ N≤16*(s*L)^4 ∧
    h*L≤1/(2*k) ∧ (2*(L:ℝ)) < M/k
  have hk0 : 0<k := by linarith
  have hN0 : 0<N := by linarith
  have hM0 : 0<M := lt_of_lt_of_le (by positivity) hM
  have hA0 : 0<A := by unfold A; exact div_pos (mul_pos hN0 (by nlinarith)) (by norm_num)
  have hh0 : 0<h := by unfold h; positivity
  have hs0 : 0<s := by unfold s; positivity
  have hT0 : 0<T := by unfold T; positivity
  have hT2 : T^2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg N)
  have hTN : T^4 = N := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,hT2,Real.sq_sqrt hN0.le]
  have hT100 : 100≤T := by
    by_contra! hh
    have H := pow_lt_pow_left₀ hh (show 0≤T by positivity) (show (4:ℕ)≠0 by decide)
    norm_num [hTN] at H
    linarith
  have hTbig : T≥2 := by linarith
  have hAupper : A ≤ (k*T^2)^2 := by
    have he : (k*T^2)^2 = k^2*N := by rw [mul_pow,← pow_mul]; norm_num [hTN]
    rw [he]
    unfold A
    nlinarith [mul_nonneg hN0.le (sq_nonneg k)]
  have hsAupper : Real.sqrt A≤k*T^2 := by
    have hs := Real.sq_sqrt hA0.le
    nlinarith [Real.sqrt_nonneg A,show 0≤k*T^2 by positivity]
  have hAlo : N*k^2/32≤A := by
    have hk2 : 4≤k^2 := by nlinarith
    unfold A
    nlinarith [mul_nonneg hN0.le (show 0≤k^2-4 by linarith)]
  have ht2 : 128≤T^2 := by nlinarith
  have hAsqlo : (2*k*T)^2≤A := by
    apply le_trans _ hAlo
    rw [← hTN]
    have H := mul_nonneg (show 0≤k^2*T^2 by positivity) (show 0≤T^2-128 by linarith)
    nlinarith
  have hsAlo : 2*k*T≤Real.sqrt A := by
    have H := Real.sq_sqrt hA0.le
    nlinarith [Real.sqrt_nonneg A,show 0≤2*k*T by positivity]
  have hsN : s≤1/N := by
    unfold s h
    apply (le_div_iff₀ hN0).mpr
    rw [mul_assoc,div_mul_eq_mul_div,← mul_div_assoc]
    apply (div_le_iff₀ hM0).mpr
    have h1 := mul_le_mul_of_nonneg_right hsAupper (show 0≤2*π*N by positivity)
    have h2 := mul_le_mul_of_nonneg_left (show 2*π*N≤8*N by nlinarith [mul_nonneg (show 0≤4-π by linarith [Real.pi_lt_four]) hN0.le]) (show 0≤k*T^2 by positivity)
    have h3 : k*T^2*(8*N) ≤ k^2*N^2 := by
      have hh : 8≤k*T^2 := by nlinarith [mul_nonneg (show 0≤k-4 by linarith) (show 0≤T^2 by positivity)]
      have hh' := mul_le_mul_of_nonneg_left hh (show 0≤k*T^2*N by positivity)
      rw [← hTN] at *
      nlinarith
    exact (by nlinarith : Real.sqrt A*(2*π*N)≤k*T^2*(8*N)).trans (h3.trans (by simpa using hM))
  have hs1 : s≤1 := hsN.trans (by apply (div_le_iff₀ hN0).mpr; linarith)
  have hfloor1 : (L:ℝ)≤T/s := Nat.floor_le (by positivity)
  have hfloor2 : T/s < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have hLf : s*L≤T := by
    have H := (le_div_iff₀ hs0).mp hfloor1
    nlinarith
  have hLl : T/2 ≤ s*L := by
    have H := (div_lt_iff₀ hs0).mp hfloor2
    nlinarith
  have hSL0 : 0<s*L := by linarith
  have hsize : N≤16*(s*L)^4 := by
    have H := pow_le_pow_left₀ (by positivity : 0≤T/2) hLl 4
    calc
      N = 16*(T/2)^4 := by rw [← hTN]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H (by norm_num)
  have hOff : h*L≤1/(2*k) := by
    apply (le_div_iff₀ (by positivity : 0<2*k)).mpr
    have H := mul_le_mul_of_nonneg_right hsAlo (show 0≤h*L by positivity)
    have hT2' := mul_le_mul_of_nonneg_right hLf (show 0≤T by positivity)
    change Real.sqrt A*h*L≤T at hLf
    have hh : (h*L)*(2*k)*T≤T := by
      calc
        _ = (2*k*T)*(h*L) := by ring
        _ ≤ _ := H
        _ = s*L := by unfold s; ring
        _ ≤ _ := hLf
    exact (mul_le_mul_iff_right₀ hT0).mp (by simpa [mul_comm] using hh)
  have hdis : 2*(L:ℝ)<M/k := by
    apply (lt_div_iff₀ hk0).mpr
    have H := (le_div_iff₀ (by positivity : 0<2*k)).mp hOff
    unfold h at H
    have H' : (2*(L:ℝ)*k)*π≤M/2 := by
      apply (le_div_iff₀ (by norm_num : 0<(2:ℝ))).mpr
      have H1 : (2*(L:ℝ)*k*π*2)/M≤1 := by
        have e : (2*(L:ℝ)*k*π*2)/M=(2*π/M)*(L:ℝ)*(2*k) := by ring
        rw [e]
        exact H
      simpa using (div_le_iff₀ hM0).mp H1
    have hp : (1:ℝ)<π := by linarith [Real.pi_gt_three]
    have H'' := mul_le_mul_of_nonneg_left hp.le (show 0≤2*(L:ℝ)*k by positivity)
    linarith
  exact ⟨hA0,hh0,hs0,hsN,hSL0,hsize,hOff,hdis⟩

noncomputable def gaussAngles {k n : ℕ} (p : Equiv.Perm (Fin k)) (v : GV k n) : ℝ :=
  2*π*(p (gp v)).val/k

theorem edge_spacing {k n : ℕ} (hk : 1<k) (p : Equiv.Perm (Fin k))
    (e : GV k n × GV k n) (he : e∈gEdges k n) :
    4/(k:ℝ) ≤ ‖phase (gaussAngles p e.1)-phase (gaussAngles p e.2)‖ := by
  exact rootPhaseChordLower k hk _ _ (fun h => gEdges_part_ne e he (p.injective h))

theorem edge_base_pos {k n : ℕ} (hk : 1<k) (p : Equiv.Perm (Fin k))
    (e : GV k n × GV k n) (he : e∈gEdges k n) :
    0<‖phase (gaussAngles p e.1)-phase (gaussAngles p e.2)‖ := by
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  exact lt_of_lt_of_le (by positivity) (edge_spacing hk p e he)

theorem edge_energy {k n : ℕ} [NeZero k] (hk : 1<k) (p : Equiv.Perm (Fin k)) :
    ∑ e∈gEdges k n,(chordSquare (gaussAngles p) e)⁻¹ = (k:ℝ)*n*((n:ℝ)*((k:ℝ)^2-1)/24) := by
  let w := phase (2*π/k)
  have he (v : GV k n) : phase (gaussAngles p v)=w^(p (gp v)).val := (root_phase_pow k _).symm
  simp_rw [chordSquare,he]
  rw [sumGEdges_part (fun i j => (‖w^(p i).val-w^(p j).val‖^2)⁻¹),
    rootPermEnergy hk (root_phase_primitive k (by omega)) (phase_norm _) p]
  ring

theorem edge_log_base {k n : ℕ} [NeZero k] (hk : 1<k) (hn : Even n) (p : Equiv.Perm (Fin k)) :
    Real.log ((k:ℝ)^(k*n^2/2)) =
      ∑ e∈gEdges k n,Real.log ‖phase (gaussAngles p e.1)-phase (gaussAngles p e.2)‖ := by
  let w := phase (2*π/k)
  have he (v : GV k n) : phase (gaussAngles p v)=w^(p (gp v)).val := (root_phase_pow k _).symm
  simp_rw [he]
  rw [sumGEdges_part (fun i j => Real.log ‖w^(p i).val-w^(p j).val‖),
    rootPermLog hk (root_phase_primitive k (by omega)) (phase_norm _) p,Real.log_pow]
  have hdiv : 2∣k*n^2 := by
    obtain ⟨m,hm⟩ := hn
    use k*m*n
    rw [pow_two]
    nth_rewrite 1 [hm]
    ring
  rw [Nat.cast_div hdiv (by norm_num : (2:ℝ)≠0)]
  push_cast
  ring

theorem edge_quartic_energy {k n : ℕ} [NeZero k] (hk : 1<k) (p : Equiv.Perm (Fin k)) :
    ∑ e∈gEdges k n,((chordSquare (gaussAngles p) e)^2)⁻¹ ≤
      ((k:ℝ)^2/16)*((k:ℝ)*n*((n:ℝ)*((k:ℝ)^2-1)/24)) := by
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  rw [← edge_energy (n:=n) hk p,mul_sum]
  apply sum_le_sum
  intro e he
  let R := chordSquare (gaussAngles p) e
  have hp : 0<R := sq_pos_of_pos (edge_base_pos hk p e he)
  have H := pow_le_pow_left₀ (show 0≤4/(k:ℝ) by positivity) (edge_spacing hk p e he) 2
  change (4/(k:ℝ))^2≤R at H
  have H' : (16:ℝ)/(k:ℝ)^2≤R := by norm_num [div_pow] at H ⊢; exact H
  have H'' : (R)⁻¹≤(k:ℝ)^2/16 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hp).mpr
    have h := (div_le_iff₀ (by positivity : 0<(k:ℝ)^2)).mp H'
    nlinarith
  change (R^2)⁻¹≤((k:ℝ)^2/16)*R⁻¹
  rw [← inv_pow,pow_two]
  exact mul_le_mul_of_nonneg_right H'' (inv_nonneg.mpr hp.le)

theorem offsets_edge_small {k n : ℕ} (hk : 1<k) (p : Equiv.Perm (Fin k))
    (u v : ℝ) (hu : |u|≤1/(2*(k:ℝ))) (hv : |v|≤1/(2*(k:ℝ))) (e : GV k n×GV k n) (he : e∈gEdges k n) :
    (u-v)^2≤chordSquare (gaussAngles p) e/2 := by
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hbound : |u-v|≤1/(k:ℝ) := by
    calc
      _ ≤ |u|+|v| := abs_sub _ _
      _ ≤ 1/(2*(k:ℝ))+1/(2*(k:ℝ)) := add_le_add hu hv
      _ = _ := by ring
  have H := pow_le_pow_left₀ (abs_nonneg _) hbound 2
  rw [sq_abs] at H
  have H2 := pow_le_pow_left₀ (show 0≤4/(k:ℝ) by positivity) (edge_spacing hk p e he) 2
  change (4/(k:ℝ))^2≤chordSquare (gaussAngles p) e at H2
  have e' : (4/(k:ℝ))^2=16*(1/(k:ℝ))^2 := by ring
  rw [e'] at H2
  nlinarith [sq_nonneg (1/(k:ℝ))]



theorem quartic_cost (k N A E4 S2 : ℝ) (hk : 4≤k) (hN : 0<N)
    (hA : A=N*(k^2-1)/24) (hE4 : 0≤E4) (hS2 : 0≤S2)
    (h4 : E4≤64/A^2) (h2 : S2≤(k^2/16)*(k*N*A)) :
    16*E4*S2≤10000*k := by
  have hk0 : 0<k := by linarith
  have hk2 : 0<k^2-1 := by nlinarith
  have hA0 : 0<A := by rw [hA]; positivity
  calc
    _ ≤ 16*(64/A^2)*((k^2/16)*(k*N*A)) := by
      have hh := mul_le_mul h4 h2 hS2 (by positivity : 0≤64/A^2)
      nlinarith
    _ = 64*k^3*N/A := by field_simp
    _ = 1536*k^3/(k^2-1) := by rw [hA]; field_simp; ring
    _ ≤ 3072*k := by
      apply (div_le_iff₀ hk2).mpr
      have hh := mul_nonneg hk0.le (show 0≤k^2-2 by nlinarith)
      nlinarith
    _ ≤ _ := by linarith

theorem scale_normalization (k N M : ℝ) (hk : 4≤k) (hN : 0<N) (hM : 0<M) :
    M/(2*π*k)*Real.sqrt (24*π*k^2/(N*(k^2-1))) =
      Real.sqrt π/(Real.sqrt (N*(k^2-1)/24)*(2*π/M)) := by
  have hk0 : 0<k := by linarith
  have hk2 : 0<k^2-1 := by nlinarith
  let A := N*(k^2-1)/24
  change _=Real.sqrt π/(Real.sqrt A*(2*π/M))
  have hA : 0<A := by unfold A; positivity
  have e : 24*π*k^2/(N*(k^2-1))=k^2*(π/A) := by unfold A; field_simp
  rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos hk0,
    Real.sqrt_div Real.pi_pos.le]
  field_simp

theorem mass_normalization (k n : ℕ) (hn : 0<n) (G Z B : ℝ)
    (hG : 0<G) (hZ : 0≤Z) (hB : 0≤B)
    (hlower : Z*Real.exp (-2000/(n:ℝ))≤G) :
    B*Real.exp (-200000*(k:ℝ))*Z^(k*n) ≤
      B*G^(k*n)*Real.exp (-10000*(k:ℝ)) := by
  have hpow := pow_le_pow_left₀ (mul_nonneg hZ (Real.exp_pos _).le) hlower (k*n)
  rw [mul_pow,← Real.exp_nat_mul] at hpow
  have e : ((k*n:ℕ):ℝ)*(-2000/(n:ℝ)) = -2000*(k:ℝ) := by
    push_cast
    field_simp
  rw [e] at hpow
  have hh : Real.exp (-200000*(k:ℝ))≤Real.exp (-12000*(k:ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [show 0≤(k:ℝ) by positivity])
  calc
    _ ≤ B*Real.exp (-12000*(k:ℝ))*Z^(k*n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hB) (by positivity)
    _ = B*(Z^(k*n)*Real.exp (-2000*(k:ℝ)))*Real.exp (-10000*(k:ℝ)) := by
      rw [show -12000*(k:ℝ)= -2000*(k:ℝ)+ -10000*(k:ℝ) by ring,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB) (Real.exp_pos _).le

theorem finite_injective_mass {I J : Type*} [Fintype I] [Fintype J] (g : I→J)
    (hg : Function.Injective g) (f : J→ℝ) (hf : ∀ y,0≤f y) :
    ∑ i,f (g i)≤∑ j,f j := by
  classical
  calc
    _ = ∑ j∈univ.image g, f j := (sum_image (fun _ _ _ _ h => hg h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hf j)

theorem permutation_mass_bound {k : ℕ} {I : Type*} [Fintype I]
    (W : Equiv.Perm (Fin k) × I→ℝ) (B : ℝ)
    (h : ∀ p : Equiv.Perm (Fin k), B≤∑ x : I,W (p,x)) :
    (k.factorial:ℝ)*B ≤ ∑ c,W c := by
  rw [Fintype.sum_prod_type]
  have H := sum_le_sum (fun p (_ : p∈univ) => h p)
  simpa [Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] using H


theorem graphRealMass {k n M : ℕ} (q : GV k n→ℂ) (hq : ∀ v,‖q v‖=1)
    (he : Even n) (hd : (k-1)*n/2≤M) (hper : ∀ v,q v^M=1) :
    |((∏ e∈gEdges k n,(q e.1-q e.2))*(∏ v,q v^(M-(k-1)*n/2))).re| =
      ∏ e∈gEdges k n,‖q e.1-q e.2‖ := by
  obtain ⟨m,hm⟩ := he
  have hn : n=2*m := by omega
  clear hm
  subst n
  have hd' : (k-1)*(2*m)/2=(k-1)*m := by
    rw [show (k-1)*(2*m)=((k-1)*m)*2 by ring]
    simp
  rw [hd'] at hd ⊢
  exact graphRealMass_even k m M q hq hd hper

theorem lower_unsigned_mass_core (k n : ℕ) (hk : 4≤k) (hn : 4≤n) (he : Even n)
    (size : 10^40≤n) :
    let M := (k*n)^2+k*n
    let z := phase (2*π/M)
    let F := fun x : GV k n→Fin M =>
      |((∏ e∈gEdges k n,(z^(x e.1).val-z^(x e.2).val)) *
           (∏ v,(z^(x v).val)^(M-(k-1)*n/2))).re|
    let B := (k.factorial:ℝ)*(k:ℝ)^(k*n^2/2)
    let Z := (M:ℝ)/(2*π*k)*Real.sqrt (24*π*(k:ℝ)^2/(n*((k:ℝ)^2-1)))
    B*Real.exp (-200000*(k:ℝ))*Z^(k*n)≤∑ x,F x := by
  dsimp only
  have pk : 0<k := by omega
  have pn : 0<n := by omega
  have hk1 : 1<k := by omega
  letI : NeZero k := ⟨pk.ne'⟩
  let M := (k*n)^2+k*n
  let Q := n*(k*n+1)
  have hM : 0<M := by unfold M; positivity
  have hQ : 0<Q := by unfold Q; positivity
  have hMQ : M=k*Q := by unfold M Q; ring
  let h := 2*π/(M:ℝ)
  let A := (n:ℝ)*((k:ℝ)^2-1)/24
  let T := Real.sqrt (Real.sqrt (n:ℝ))
  let s := Real.sqrt A*h
  let L := ⌊T/s⌋₊
  let z := phase h
  let F := fun x : GV k n→Fin M =>
      |((∏ e∈gEdges k n,(z^(x e.1).val-z^(x e.2).val)) *
           (∏ v,(z^(x v).val)^(M-(k-1)*n/2))).re|
  let B0 := (k:ℝ)^(k*n^2/2)
  let Z := (M:ℝ)/(2*π*k)*Real.sqrt (24*π*(k:ℝ)^2/(n*((k:ℝ)^2-1)))
  change (k.factorial:ℝ)*B0*Real.exp (-200000*(k:ℝ))*Z^(k*n)≤∑ x,F x
  have hkR : 4≤(k:ℝ) := by exact_mod_cast hk
  have hnR : 0<(n:ℝ) := by exact_mod_cast pn
  have hMR : 0<(M:ℝ) := by exact_mod_cast hM
  have hNR : (10:ℝ)^8≤(n:ℝ) := by exact_mod_cast (show 10^8≤n by omega)
  have hn2000 : 2000≤(n:ℝ) := by linarith
  have hDom : (k:ℝ)^2*(n:ℝ)^2≤(M:ℝ) := by
    unfold M
    push_cast
    nlinarith [mul_nonneg (show 0≤(k:ℝ) by positivity) (show 0≤(n:ℝ) by positivity)]
  have HP := gaussian_parameters (k:ℝ) (n:ℝ) (M:ℝ) hkR hNR hDom
  change 0<A ∧ 0<h ∧ 0<s ∧ s≤1/(n:ℝ) ∧ 0<s*L ∧ (n:ℝ)≤16*(s*L)^4 ∧
    h*L≤1/(2*(k:ℝ)) ∧ (2*(L:ℝ))<(M:ℝ)/k at HP
  obtain ⟨hA,hh,hs,hsN,hSL,hsize,hOff,hsep⟩ := HP
  have hLQ : 2*L<Q := by
    have H : (M:ℝ)/k=(Q:ℝ) := by
      rw [hMQ]; push_cast
      field_simp
    rw [H] at hsep
    exact_mod_cast hsep
  have hZ : Z=Real.sqrt π/s := scale_normalization (k:ℝ) (n:ℝ) (M:ℝ) hkR hnR hMR
  have hZ0 : 0≤Z := by rw [hZ]; positivity
  have hB : 0<B0 := by unfold B0; positivity
  let G := gaussSum s L
  let w := offsetWeight s L
  let t := fun i : Offset L => h*(offsetInt i:ℝ)
  let rev := offRev L
  have hG0 : 0<G := gaussSum_pos s L
  have hGlo : Z*Real.exp (-2000/(n:ℝ))≤G := by
    rw [hZ]
    exact gaussSum_exp_lower s (n:ℝ) L hs hn2000 hsN hSL hsize
  have hw : ∑ i,w i=1 := offset_weight_total s L
  have hwn : ∀ i,0≤w i := offset_weight_nonneg s L
  have hwr : ∀ i,w (rev i)=w i := offset_weight_rev s L
  have hm : expectation w t=0 := offset_mean_zero s h L
  have htr : ∀ i,t (rev i)= -t i := by
    intro i
    unfold t rev
    rw [offset_reverse,Int.cast_neg,mul_neg]
  have h4 : expectation w (fun i => (t i)^4)≤64/A^2 :=
    offset_fourth_moment s h A L hA rfl (gaussian_fourth_moment_raw s (n:ℝ) L hs hn2000 hsN hSL hsize)
  have h4n : 0≤expectation w (fun i => (t i)^4) := by
    unfold expectation
    exact sum_nonneg (fun i _ => mul_nonneg (hwn i) (by positivity))
  have hg (i : Offset L) : w i=Real.exp (-A*(t i)^2)/G := by
    unfold w offsetWeight t G s
    rw [mul_assoc,mul_pow,Real.sq_sqrt hA.le]
    ring_nf
  have htbound (i : Offset L) : |t i|≤1/(2*(k:ℝ)) := by
    unfold t
    rw [abs_mul,abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left (offset_real_bound L i) hh.le).trans hOff
  let C := B0*Real.exp (-200000*(k:ℝ))*Z^(k*n)
  have hC (p : Equiv.Perm (Fin k)) :
      C≤∑ x : GV k n→Offset L,chordProduct (gEdges k n) (gaussAngles p) t x := by
    let E := gEdges k n
    let a : GV k n→ℝ := gaussAngles p
    have Data := chord_expected_log E a w t rev hw hwn hwr hm htr
      (fun e he => edge_base_pos hk1 p e he)
      (fun e he i j => offsets_edge_small hk1 p (t i) (t j) (htbound i) (htbound j) e he)
      (fun e he => gEdges_ne e he) B0 (edge_log_base (n:=n) hk1 he p)
    have hE1 : ∑ e∈E,(chordSquare a e)⁻¹ = (k:ℝ)*n*A := edge_energy (n:=n) hk1 p
    have hE2 : ∑ e∈E,((chordSquare a e)^2)⁻¹ ≤ ((k:ℝ)^2/16)*((k:ℝ)*n*A) :=
      edge_quartic_energy (n:=n) hk1 p
    have hE2n : 0≤∑ e∈E,((chordSquare a e)^2)⁻¹ := by
      exact sum_nonneg fun e _ => by positivity
    have hcost := quartic_cost (k:ℝ) (n:ℝ) A (expectation w (fun i => (t i)^4))
      (∑ e∈E,((chordSquare a e)^2)⁻¹) hkR hnR rfl h4n hE2n h4 hE2
    have hlog : Real.log B0-10000*(k:ℝ) ≤
        expectation (productWeight w) (fun x : GV k n→Offset L => Real.log (chordProduct E a t x))+
          A*(Fintype.card (GV k n):ℝ)*expectation w (fun i => (t i)^2) := by
      have hh := Data.2
      rw [hE1] at hh
      rw [gv_card]
      push_cast
      nlinarith
    have hmass := gaussian_mass_from_log w t A G B0 (10000*(k:ℝ)) hG0 hB hw hwn hg
      (chordProduct E a t) Data.1 hlog
    rw [gv_card,← neg_mul] at hmass
    exact (mass_normalization k n pn G Z B0 hG0 hZ0 hB.le hGlo).trans hmass
  have hd : (k-1)*n/2≤M := by
    have h1 := Nat.mul_le_mul_right n (Nat.sub_le k 1)
    have h2 : (k-1)*n/2≤(k-1)*n := Nat.div_le_self _ _
    unfold M
    omega
  have hz : IsPrimitiveRoot z M := root_phase_primitive M hM
  let cl := gaussCluster k n M Q L hM
  have hinj : Function.Injective cl := gaussCluster_inj k n M Q L pk pn hQ hM hMQ hLQ
  have hCF (c : Equiv.Perm (Fin k) × (GV k n→Offset L)) :
      F (cl c)=chordProduct (gEdges k n) (gaussAngles c.1) t c.2 := by
    let q := fun v : GV k n => z^(cl c v).val
    have hq : ∀ v,‖q v‖=1 := by intro v; unfold q z; rw [norm_pow,phase_norm,one_pow]
    have hper : ∀ v,q v^M=1 := by
      intro v
      unfold q
      rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    change |((∏ e∈gEdges k n,(q e.1-q e.2))*(∏ v,q v^(M-(k-1)*n/2))).re|=_
    rw [graphRealMass q hq he hd hper]
    unfold chordProduct
    apply prod_congr rfl
    intro e _
    have hph (v : GV k n) : q v=phase (gaussAngles c.1 v+t (c.2 v)) :=
      cluster_phase k n M Q L pk hQ hM hMQ c v
    rw [hph e.1,hph e.2]
  have hTot := finite_injective_mass cl hinj F (fun y => abs_nonneg _)
  have hpTot := permutation_mass_bound (fun c : Equiv.Perm (Fin k) × (GV k n→Offset L) =>
    chordProduct (gEdges k n) (gaussAngles c.1) t c.2) C hC
  simp_rw [hCF] at hTot
  calc
    _ = (k.factorial:ℝ)*C := by unfold C; ring
    _ ≤ _ := hpTot.trans hTot



open Classical in
theorem registered_edge_set (k n : ℕ) :
    (univ : Finset (GV k n × GV k n)).filter
      (fun p => p.1 < p.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj p.1 p.2) = gEdges k n := by
  classical
  ext e
  unfold gEdges
  simp only [mem_filter,mem_univ,true_and]
  rcases e with ⟨u,v⟩
  obtain ⟨⟨i,a⟩,rfl⟩ := (toLex : Fin k × Fin n ≃ GV k n).surjective u
  obtain ⟨⟨j,b⟩,rfl⟩ := (toLex : Fin k × Fin n ≃ GV k n).surjective v
  change (toLex (i,a) < toLex (j,b) ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj (toLex (i,a)) (toLex (j,b))) ↔ i < j
  simp only [Prod.Lex.toLex_lt_toLex,OMA.S_mo_468040.completeMultipartite,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h,hn,hne⟩
    change i≠j ∨ j≠i at hne
    rcases h with h|⟨h,_⟩
    · exact h
    · rcases hne with h'|h' <;> simp_all
  · intro hij
    exact ⟨Or.inl hij,fun H => hij.ne (congrArg (fun v : GV k n => (ofLex v).1) H),Or.inl hij.ne⟩

theorem registered_lower_mass : OMA.R_mo_468040_R2_H3_R1.H2 := by
  classical
  intro k n hk hn he size width
  have H := lower_unsigned_mass_core k n hk hn he size
  dsimp only at H ⊢
  simp only [OMA.S_mo_468040.graphPolynomial, MvPolynomial.eval₂_prod,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, registered_edge_set] 
  simpa only [phase] using H

end Astra2.GaussianMass

theorem OMA.solution : OMA.R_mo_468040_R2_H3_R1.H2 :=
  Astra2.GaussianMass.registered_lower_mass
