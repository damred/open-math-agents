import OMAStatements.S_mo_504362

/-!
Quantitative convolution bound by two successive Laplace witnesses.

Use a high power of a quadratic kernel in exp(-x/D) centered at a point
where |f| is at least one. Its integral against a damped f is large in
absolute value. One expansion of the quadratic changes the Laplace
parameter by at most 2/D. Iterating finds a large Laplace transform
in any prescribed short interval. Apply the result first to f and then
to g inside a neighborhood where the first witness stays large.
-/

open OMA.S_mo_504362 MeasureTheory Real
open scoped NNReal Pointwise

namespace ConvBounds

noncomputable def damp (s x : ℝ) : ℝ := Real.exp (-(s * x))

noncomputable def lap (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x, damp s x * f x

lemma damp_pos (s x : ℝ) : 0 < damp s x := Real.exp_pos _

lemma damp_le {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) : damp s x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hx))

lemma damp_ge {s x : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hx : x ≤ 1) :
    1 / 4 ≤ damp s x := by
  have h : s * x ≤ 1 := (mul_le_of_le_one_right hs hx).trans hs'
  unfold damp
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _)
    ((Real.exp_le_exp.mpr h).trans (by linarith [Real.exp_one_lt_d9]))

lemma damp_add (s t x : ℝ) : damp (s+t) x = damp s x * damp t x := by
  simp only [damp, add_mul, neg_add, Real.exp_add]

lemma damp_diff {x y s : ℝ} :
    damp s y * (s * (y - x)) ≤ damp s x - damp s y ∧
    damp s x - damp s y ≤ damp s x * (s * (y - x)) := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s * (y-x)))
    (damp_pos s y).le
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s * (x-y)))
    (damp_pos s x).le
  unfold damp at *
  rw [← Real.exp_add, show -(s*y) + s*(y-x) = -(s*x) by ring] at h₁
  rw [← Real.exp_add, show -(s*x) + s*(x-y) = -(s*y) by ring] at h₂
  constructor <;> linarith

lemma damp_int {f : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hf : Integrable f)
    (hsup : ∀ x, f x ≠ 0 → 0 ≤ x) : Integrable (fun x => damp s x * f x) := by
  refine hf.norm.mono' ((show Continuous (damp s) by unfold damp; fun_prop).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : f x = 0
  · simp [hx]
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (damp_pos _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (damp_le hs (hsup x hx))

lemma lap_shift {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    |lap f s| ≤ |lap f t| + (t-s) := by
  have hsup := fun x (hx : f x ≠ 0) => (hf.2.1 hx).1
  have i₁ := damp_int hs hf.1 hsup
  have i₂ := damp_int (hs.trans ht) hf.1 hsup
  have b : |lap f s - lap f t| ≤ t-s := by
    unfold lap
    rw [← integral_sub i₁ i₂, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h := integral_mono (i₁.sub i₂).norm (hf.1.norm.const_mul (t-s))
    refine le_trans (h ?_) (by rw [integral_const_mul, hf.2.2.2.1, mul_one])
    intro x
    change ‖damp s x * f x - damp t x * f x‖ ≤ (t-s)*‖f x‖
    by_cases hx : f x = 0
    · simp [hx]
    obtain ⟨hx0, hx1⟩ := hf.2.1 hx
    rw [← sub_mul, norm_mul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hst := mul_nonneg (sub_nonneg.mpr ht) hx0
    have hu := damp_add s (t-s) x
    rw [add_sub_cancel] at hu
    rw [hu, ← mul_one_sub, abs_of_nonneg (mul_nonneg (damp_pos _ _).le
      (sub_nonneg.mpr (damp_le (sub_nonneg.mpr ht) hx0)))]
    refine (mul_le_of_le_one_left (sub_nonneg.mpr (damp_le (sub_nonneg.mpr ht) hx0))
      (damp_le hs hx0)).trans ?_
    unfold damp
    linarith [Real.add_one_le_exp (-((t-s)*x)), mul_le_of_le_one_right (sub_nonneg.mpr ht) hx1]
  linarith [abs_sub_abs_le_abs_sub (lap f s) (lap f t)]

lemma product_bound {L M : ℕ} {f g : ℝ → ℝ} (hf : admissible L f)
    (hg : admissible M g) {s : ℝ} (hs : 0 ≤ s) :
    |lap f s| * |lap g s| ≤
      ∫ x, ‖convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume x‖ := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  let h := convolution f g B volume
  have i₁ := damp_int hs hf.1 (fun _ hx => (hf.2.1 hx).1)
  have i₂ := damp_int hs hg.1 (fun _ hx => (hg.2.1 hx).1)
  have ih : Integrable h := hf.1.integrable_convolution B hg.1
  have hsup : ∀ x, h x ≠ 0 → 0 ≤ x := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      support_convolution_subset (f:=f) (g:=g) (μ:=volume) B hx
    exact add_nonneg (hf.2.1 ha).1 (hg.2.1 hb).1
  have eq : lap f s * lap g s = lap h s := by
    change B (lap f s) (lap g s) = _
    unfold lap
    rw [← integral_convolution B i₁ i₂]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only [h]
    rw [convolution_def, convolution_def, ← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    change damp s y * f y * (damp s (x-y) * g (x-y)) = damp s x * (f y * g (x-y))
    have he : damp s y * damp s (x-y) = damp s x := by
      unfold damp
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_mul_mul_comm, he]
  rw [← abs_mul, eq, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (damp_int hs ih hsup).norm ih.norm
  intro x
  change ‖damp s x * h x‖ ≤ ‖h x‖
  by_cases hx : h x = 0
  · simp [hx]
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (damp_pos _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (damp_le hs (hsup x hx))

noncomputable def kernel (D a x : ℝ) : ℝ := 1 - (D * (damp (1/D) x - damp (1/D) a)) ^ 2

noncomputable def moment (f : ℝ → ℝ) (D a s : ℝ) (n : ℕ) : ℝ :=
  ∫ x, (damp s x * kernel D a x ^ n) * f x

/-- The rescaled exponential coordinate distorts distances by at most a factor of four. -/
lemma slope {D x y : ℝ} (hD : 1 ≤ D)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (h : x ≤ y) :
    (y - x) / 4 ≤ D * (damp (1/D) x - damp (1/D) y) ∧
    D * (damp (1/D) x - damp (1/D) y) ≤ y - x := by
  have hD0 : 0 < D := by linarith
  have hp : 0 ≤ 1/D := by positivity
  have hu : 1/D ≤ 1 := (div_le_iff₀ hD0).mpr (by linarith)
  have hz : 0 ≤ 1/D * (y-x) := mul_nonneg hp (sub_nonneg.mpr h)
  obtain ⟨hl,hr⟩ := damp_diff (x:=x) (y:=y) (s:=1/D)
  constructor
  · calc
      _ = D * ((1/4) * (1/D * (y-x))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (damp_ge hp hu hy.2) hz).trans hl) hD0.le
  · calc
      _ ≤ D * (1/D * (y-x)) := mul_le_mul_of_nonneg_left
        (hr.trans (mul_le_of_le_one_left hz (damp_le hp hx.1))) hD0.le
      _ = _ := by field_simp

lemma kernel_bounds {D a x : ℝ} (hD : 1 ≤ D)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ kernel D a x ∧ kernel D a x ≤ 1 ∧
    1 - |x-a| ^ 2 ≤ kernel D a x ∧ kernel D a x ≤ 1 - (|x-a|/4) ^ 2 := by
  have h : |x-a| / 4 ≤ |D * (damp (1/D) x - damp (1/D) a)| ∧
      |D * (damp (1/D) x - damp (1/D) a)| ≤ |x-a| := by
    rcases le_total x a with h|h
    · obtain ⟨hl,hr⟩ := slope hD hx ha h
      rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (by linarith : 0 ≤ D * (damp (1/D) x - damp (1/D) a))]
      constructor <;> linarith
    · obtain ⟨hl,hr⟩ := slope hD ha hx h
      rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonpos (by linarith : D * (damp (1/D) x - damp (1/D) a) ≤ 0)]
      constructor <;> linarith
  have hu := pow_le_pow_left₀ (abs_nonneg _) h.2 2
  have hl := pow_le_pow_left₀ (by positivity) h.1 2
  rw [sq_abs] at hu hl
  have hx1 : |x-a| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, ha.2], by linarith [hx.2, ha.1]⟩
  unfold kernel
  refine ⟨?_, sub_le_self _ (sq_nonneg _), ?_, ?_⟩
  · linarith [pow_le_pow_left₀ (abs_nonneg _) hx1 2]
  · linarith
  · linarith

lemma moment_int {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    {D a s : ℝ} (hD : 1 ≤ D) (ha : a ∈ Set.Icc (0:ℝ) 1) (hs : 0 ≤ s) (n : ℕ) :
    Integrable (fun x => (damp s x * kernel D a x ^ n) * f x) := by
  have hc : Continuous (fun x => damp s x * kernel D a x ^ n) := by
    unfold kernel damp
    fun_prop
  refine hf.1.norm.mono' (hc.aestronglyMeasurable.mul hf.1.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : f x = 0
  · simp [hx]
  have h := hf.2.1 hx
  obtain ⟨h0,h1,_⟩ := kernel_bounds hD ha h
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (damp_pos _ _).le (pow_nonneg h0 n))]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_right (damp_pos _ _).le (pow_le_one₀ h0 h1)).trans (damp_le hs h.1))

lemma peak {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f) :
    ∃ a ∈ Set.Icc (0:ℝ) 1, 1 ≤ |f a| := by
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    hf.2.2.1.continuousOn.norm
  refine ⟨a,ha,?_⟩
  have b : (fun x => ‖f x‖) ≤ (Set.Icc (0:ℝ) 1).indicator (fun _ => ‖f a‖) := by
    intro x
    by_cases h : x ∈ Set.Icc (0:ℝ) 1
    · rw [Set.indicator_of_mem h]; exact hm h
    · have h0 : f x = 0 := Classical.byContradiction fun hn => h (hf.2.1 hn)
      simp [Set.indicator_of_notMem h,h0]
  have hi : Integrable ((Set.Icc (0:ℝ) 1).indicator (fun _ => ‖f a‖)) :=
    (integrableOn_const (by simp : volume (Set.Icc (0:ℝ) 1) ≠ ⊤)).integrable_indicator measurableSet_Icc
  have hi' := integral_mono hf.1.norm hi b
  rw [hf.2.2.2.1, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc, smul_eq_mul] at hi'
  simpa using hi'

lemma moment_step {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    {D a s : ℝ} (hD : 1 ≤ D) (ha : a ∈ Set.Icc (0:ℝ) 1) (hs : 0 ≤ s) (n : ℕ) :
    moment f D a s (n+1) =
      moment f D a s n - D^2 * (moment f D a (s+1/D+1/D) n -
        2 * damp (1/D) a * moment f D a (s+1/D) n +
        damp (1/D) a ^ 2 * moment f D a s n) := by
  have hp : 0 < D := by linarith
  have i₀ := moment_int hf hD ha hs n
  have i₁ := moment_int hf hD ha (show 0 ≤ s+1/D by positivity) n
  have i₂ := moment_int hf hD ha (show 0 ≤ s+1/D+1/D by positivity) n
  have i₃ := ((i₂.sub' (i₁.const_mul (2 * damp (1/D) a))).add
      (i₀.const_mul (damp (1/D) a ^ 2))).const_mul (D^2)
  simp only [Pi.add_apply] at i₃
  unfold moment
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i₂ (i₁.const_mul _),
    ← integral_add (i₂.sub' (i₁.const_mul _)) (i₀.const_mul _),
    ← integral_const_mul, ← integral_sub i₀ i₃]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only [kernel]
  rw [damp_add, damp_add, pow_succ _ n]
  ring

lemma combine (u v w D z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |u - D^2 * (w - 2*z*v + z^2*u)| ≤ (1+4*D^2) * max |u| (max |v| |w|) := by
  let m := max |u| (max |v| |w|)
  have a : |u| ≤ m := le_max_left _ _
  have b : |v| ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have c : |w| ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have h₁ : |2*z*v| ≤ 2*m := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*z)]
    exact mul_le_mul (by linarith) b (abs_nonneg _) (by norm_num)
  have h₂ : |z^2*u| ≤ m := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg z)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz hz')).trans a
  have e : |w - 2*z*v + z^2*u| ≤ 4*m := by
    linarith [abs_add_le (w-2*z*v) (z^2*u), abs_sub w (2*z*v)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg D)]
  change _ ≤ (1+4*D^2)*m
  linarith [mul_le_mul_of_nonneg_left e (sq_nonneg D)]

/-- Each expansion costs at most 1 + 4 D² in amplitude and 2 / D in frequency. -/
lemma witness {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    {D a s : ℝ} (hD : 1 ≤ D) (ha : a ∈ Set.Icc (0:ℝ) 1) (hs : 0 ≤ s) (n : ℕ) :
    ∃ t : ℝ, s ≤ t ∧ t ≤ s + 2*n*(1/D) ∧
      |moment f D a s n| ≤ (1+4*D^2)^n * |lap f t| := by
  have hp : 0 < D := by linarith
  have hd : 0 ≤ 1/D := by positivity
  induction n generalizing s with
  | zero => exact ⟨s,le_rfl,by simp,by simp [moment,lap]⟩
  | succ n ih =>
    let m := fun t => |moment f D a t n|
    have step : ∃ t, s ≤ t ∧ t ≤ s + 2*(1/D) ∧
        |moment f D a s (n+1)| ≤ (1+4*D^2)*m t := by
      rw [moment_step hf hD ha hs n]
      have h := combine (moment f D a s n) (moment f D a (s+1/D) n)
        (moment f D a (s+1/D+1/D) n) D (damp (1/D) a) (damp_pos _ _).le (damp_le hd ha.1)
      change _ ≤ (1+4*D^2)*max (m s) (max (m (s+1/D)) (m (s+1/D+1/D))) at h
      rcases le_total (max (m (s+1/D)) (m (s+1/D+1/D))) (m s) with h₁|h₁
      · rw [max_eq_left h₁] at h
        exact ⟨s,le_rfl,by linarith,h⟩
      rw [max_eq_right h₁] at h
      rcases le_total (m (s+1/D+1/D)) (m (s+1/D)) with h₂|h₂
      · rw [max_eq_left h₂] at h
        exact ⟨s+1/D,by linarith,by linarith,h⟩
      rw [max_eq_right h₂] at h
      exact ⟨s+1/D+1/D,by linarith,by linarith,h⟩
    obtain ⟨b,hb,hb',h⟩ := step
    obtain ⟨t,ht,ht',hw⟩ := ih (hs.trans hb)
    refine ⟨t,hb.trans ht,by push_cast; linarith, h.trans ?_⟩
    rw [pow_succ' (1+4*D^2) n, mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (by positivity)

/-- On a one-sided interval of length r/8 the integrand is positive and large.
Negative contributions are confined to distances greater than r. -/
lemma mass {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    {D a s r : ℝ} (hD : 1 ≤ D) (ha : a ∈ Set.Icc (0:ℝ) 1) (hs : 0 ≤ s)
    (hs' : s ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) (hL : (L:ℝ)*r ≤ 1/2)
    (hfa : 1 ≤ f a) (n : ℕ) :
    r/64 * (1-(r/8)^2)^n ≤ moment f D a s n + (1-(r/4)^2)^n := by
  let A := 1-(r/8)^2
  let B := 1-(r/4)^2
  have ha0 : 0 ≤ A := by unfold A; nlinarith
  have hb0 : 0 ≤ B := by unfold B; nlinarith
  let b := min a (1-r/8)
  let J := Set.Icc b (b+r/8)
  have hb : 0 ≤ b ∧ b ≤ a ∧ a ≤ b+r/8 ∧ b+r/8 ≤ 1 := by
    unfold b
    obtain ⟨hl,hu⟩ := ha
    rcases le_total a (1-r/8) with h|h
    · rw [min_eq_left h]; refine ⟨hl,le_rfl,by linarith,by linarith⟩
    rw [min_eq_right h]; exact ⟨by linarith,h,by linarith,by linarith⟩
  have hJ : ∀ x ∈ J, x ∈ Set.Icc (0:ℝ) 1 ∧ |x-a| ≤ r/8 := by
    intro x hx
    obtain ⟨hl,hu⟩ := hx
    exact ⟨⟨hb.1.trans hl,hu.trans hb.2.2.2⟩,abs_le.mpr
      ⟨by linarith [hb.2.2.1],by linarith [hb.2.1]⟩⟩
  have near : ∀ x ∈ Set.Icc (0:ℝ) 1, |x-a| ≤ r → 1/2 ≤ f x := by
    intro x hx h
    have hl := hf.2.2.1.dist_le_mul x hx a ha
    simp only [Real.dist_eq, NNReal.coe_natCast] at hl
    linarith [(abs_le.mp hl).1, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  have i₁ := moment_int hf hD ha hs n
  have i₂ := hf.1.norm.const_mul (B^n)
  have i₀ : Integrable (J.indicator (fun _ => A^n/8)) :=
    (integrableOn_const (by simp [J] : volume J ≠ ⊤)).integrable_indicator measurableSet_Icc
  have hi : ∫ x, J.indicator (fun _ => A^n/8) x ≤
      ∫ x, damp s x * kernel D a x ^ n * f x + B^n * ‖f x‖ := by
    apply integral_mono i₀ (i₁.add i₂)
    intro x
    change J.indicator (fun _ => A^n/8) x ≤
      damp s x * kernel D a x ^ n * f x + B^n * ‖f x‖
    have he := mul_nonneg (pow_nonneg hb0 n) (norm_nonneg (f x))
    by_cases hj : x ∈ J
    · rw [Set.indicator_of_mem hj]
      obtain ⟨hx,hx'⟩ := hJ x hj
      have hk : A ≤ kernel D a x :=
        (sub_le_sub_left (pow_le_pow_left₀ (abs_nonneg _) hx' 2) 1).trans
          (kernel_bounds hD ha hx).2.2.1
      have hfx := near x hx (by linarith)
      refine le_trans ?_ (le_add_of_nonneg_right he)
      calc
        _ = 1/4 * A^n * (1/2) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul (damp_ge hs hs' hx.2)
          (pow_le_pow_left₀ ha0 hk n) (pow_nonneg ha0 n) (damp_pos _ _).le) hfx
          (by norm_num) (mul_nonneg (damp_pos _ _).le (pow_nonneg (ha0.trans hk) n))
    rw [Set.indicator_of_notMem hj]
    by_cases hz : f x = 0
    · simp [hz]
    have hx := hf.2.1 hz
    obtain ⟨hk,_,_,hb'⟩ := kernel_bounds hD ha hx
    have hpos := mul_nonneg (damp_pos s x).le (pow_nonneg hk n)
    by_cases hc : |x-a| ≤ r
    · exact add_nonneg (mul_nonneg hpos (by linarith [near x hx hc])) he
    have hu : kernel D a x ≤ B := hb'.trans (sub_le_sub_left
      (pow_le_pow_left₀ (by positivity) (by linarith : r/4 ≤ |x-a|/4) 2) 1)
    have hcoeff := (mul_le_of_le_one_left (pow_nonneg hk n) (damp_le hs hx.1)).trans
      (pow_le_pow_left₀ hk hu n)
    have hnorm := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (f x))
    rw [Real.norm_eq_abs] at hnorm ⊢
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs (f x)) hpos]
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,smul_eq_mul,
    integral_add i₁ i₂, integral_const_mul,hf.2.2.2.1,mul_one] at hi
  rw [max_eq_left (by linarith : 0 ≤ b+r/8-b)] at hi
  change _ ≤ moment f D a s n + B^n at hi
  change r/64 * A^n ≤ _
  linarith

def degree (m : ℕ) := 16384*m^3

def cost (m d : ℕ) := 128*m*2^(degree m)*(1+4*d^2)^(degree m)

lemma cost_pos {m : ℕ} (hm : 1 ≤ m) (d : ℕ) : 0 < cost m d := by
  unfold cost
  positivity

/-- Bernoulli’s inequality absorbs the distant tail into half of the local contribution. -/
lemma tail_bound {m : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hrm : r * m = 1) :
    (1-(r/4)^2)^(degree m) ≤ r/128 * (1-(r/8)^2)^(degree m) := by
  let B := 1-(r/4)^2
  have hb : 0 ≤ B := by unfold B; nlinarith
  have hc : (1+r^2/64)*B ≤ 1-(r/8)^2 := by
    unfold B
    nlinarith [sq_nonneg (r^2)]
  have he : 128*(m:ℝ) ≤ (1+r^2/64)^(degree m) := by
    apply le_trans _ (one_add_mul_le_pow (by nlinarith : (-2:ℝ) ≤ r^2/64) (degree m))
    unfold degree
    push_cast
    have hh : (m:ℝ)^3 * r^2 = m := by
      calc
        _ = (r*m)^2 * m := by ring
        _ = _ := by rw [hrm]; ring
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hp := pow_le_pow_left₀ (mul_nonneg (by positivity) hb) hc (degree m)
  rw [mul_pow] at hp
  have h := (mul_le_mul_of_nonneg_right he (pow_nonneg hb (degree m))).trans hp
  calc
    _ = r/128 * (128*m * B^(degree m)) := by
      change B^degree m = _
      rw [← mul_assoc, show r/128 * (128*m) = 1 by linarith,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

lemma high_moment {L m : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    {D a s : ℝ} (hD : 1 ≤ D) (ha : a ∈ Set.Icc (0:ℝ) 1) (hs : 0 ≤ s)
    (hs' : s ≤ 1) (hm : 1 ≤ m) (hL : 2*L ≤ m) (hfa : 1 ≤ |f a|) :
    (1/(m:ℝ))/128 * (1/2)^degree m ≤ |moment f D a s (degree m)| := by
  let r := 1/(m:ℝ)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_iff₀ hm0).mpr (by linarith)
  have hrm : r * m = 1 := div_mul_cancel₀ _ hm0.ne'
  have hl : (L:ℝ)*r ≤ 1/2 := by
    have h : (2:ℝ)*L ≤ m := by exact_mod_cast hL
    linarith [mul_le_mul_of_nonneg_right h hr.le]
  have hb := tail_bound hr hr' hrm
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (by nlinarith : 1/2 ≤ 1-(r/8)^2) (degree m)) (by positivity : 0 ≤ r/128)
  change r/128 * _ ≤ _
  rcases le_total 0 (f a) with h|h
  · rw [abs_of_nonneg h] at hfa
    have hi := mass hf hD ha hs hs' hr hr' hl hfa (degree m)
    linarith [le_abs_self (moment f D a s (degree m))]
  · rw [abs_of_nonpos h] at hfa
    have hneg : admissible L (-f) := by
      refine ⟨hf.1.neg, ?_, hf.2.2.1.neg, ?_, ?_⟩
      · simpa only [Function.support_neg] using hf.2.1
      · simpa using hf.2.2.2.1
      · simp [integral_neg,hf.2.2.2.2]
    have hi := mass hneg hD ha hs hs' hr hr' hl hfa (degree m)
    have hme : moment (-f) D a s (degree m) = -moment f D a s (degree m) := by
      simp only [moment,Pi.neg_apply,mul_neg,integral_neg]
    rw [hme] at hi
    linarith [neg_le_abs (moment f D a s (degree m))]

lemma find_lap {L m d : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hm : 1 ≤ m) (hL : 2*L ≤ m)
    (hd : 1 ≤ d) :
    ∃ t : ℝ, s ≤ t ∧ t ≤ s + 2*(degree m:ℝ)*(1/(d:ℝ)) ∧
      1 / (cost m d:ℝ) ≤ |lap f t| := by
  obtain ⟨a,ha,hfa⟩ := peak hf
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨t,ht,ht',hw⟩ := witness hf hd' ha hs (degree m)
  refine ⟨t,ht,ht',?_⟩
  have h := (high_moment hf hd' ha hs hs' hm hL hfa).trans hw
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold cost
  push_cast
  rw [div_pow] at h
  rw [one_pow] at h
  field_simp at h ⊢
  linarith

def width (m : ℕ) := 2 * degree m + 1

def bits (m e : ℕ) := 128*m + degree m + (3+2*e)*degree m

/-- An explicit polynomial exponent of degree nine, far from optimized. -/
def bound (m : ℕ) :=
  let w := width m
  let b := bits m w
  1 + b + bits m (1+b+w)

lemma cost_bound {m d e : ℕ} (h : d ≤ 2^e) : cost m d ≤ 2^bits m e := by
  have hd : 1+4*d^2 ≤ 2^(3+2*e) := by
    have hu : d^2 ≤ (2^e)^2 := Nat.pow_le_pow_left h 2
    rw [pow_add, Nat.mul_comm 2 e, pow_mul]
    have hp : 0 < (2^e)^2 := by positivity
    omega
  unfold cost bits
  rw [pow_add, pow_add, pow_mul 2 (3+2*e) (degree m)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=128*m)).le)
    (Nat.pow_le_pow_left hd _)

lemma total_bound (m : ℕ) :
    2 * cost m (width m) * cost m (2*cost m (width m)*width m) ≤ 2^(bound m) := by
  have hw : width m ≤ 2^width m := Nat.lt_two_pow_self.le
  have h₁ := cost_bound (m:=m) hw
  have h₂ : 2*cost m (width m)*width m ≤ 2^(1+bits m (width m)+width m) := by
    rw [pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h₁) hw
  change _ ≤ 2^(1+bits m (width m)+bits m (1+bits m (width m)+width m))
  rw [pow_add,pow_add,pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h₁) (cost_bound h₂)

lemma bound_computable : Computable (fun p : ℕ × ℕ => bound (2*(p.1+p.2+1))) := by
  have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  apply Primrec.to_comp
  have hm : Primrec (fun p : ℕ × ℕ => 2*(p.1+p.2+1)) :=
    Primrec.nat_mul.comp (.const 2) (Primrec.nat_add.comp (Primrec.nat_add.comp .fst .snd) (.const 1))
  have hn : Primrec (fun p : ℕ × ℕ => degree (2*(p.1+p.2+1))) :=
    Primrec.nat_mul.comp (.const 16384) (hp.comp hm (.const 3))
  have hw : Primrec (fun p : ℕ × ℕ => width (2*(p.1+p.2+1))) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) hn) (.const 1)
  have hb : ∀ {e : ℕ × ℕ → ℕ}, Primrec e →
      Primrec (fun p : ℕ × ℕ => bits (2*(p.1+p.2+1)) (e p)) := by
    intro e he
    exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 128) hm) hn)
      (Primrec.nat_mul.comp (Primrec.nat_add.comp (.const 3) (Primrec.nat_mul.comp (.const 2) he)) hn)
  have h := Primrec.nat_add.comp (.const 1) (hb hw)
  exact Primrec.nat_add.comp h (hb (Primrec.nat_add.comp h hw))

/-- Refine the second grid to keep the first transform above half of its witness bound. -/
lemma lower {L M : ℕ} {f g : ℝ → ℝ} (hf : admissible L f) (hg : admissible M g) :
    1 / (2 : ℝ) ^ bound (2*(L+M+1)) ≤
      ∫ x, ‖convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume x‖ := by
  let m := 2*(L+M+1)
  have hm : 1 ≤ m := by unfold m; omega
  let d := width m
  have hd : 1 ≤ d := by unfold d width; omega
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hd'' : 2*(degree m:ℝ) ≤ d := by unfold d width; push_cast; linarith
  let u := cost m d
  have hu : 0 < u := cost_pos hm d
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  let e := 2*u*d
  have he : 0 < e := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hu) hd
  let v := cost m e
  have hv : 0 < (v:ℝ) := by exact_mod_cast cost_pos hm e
  obtain ⟨s,hs,hs',hsf⟩ := find_lap hf le_rfl zero_le_one hm (by unfold m; omega) hd
  have hs₁ : s ≤ 1 := by
    refine hs'.trans ?_
    field_simp
    linarith
  obtain ⟨t,ht,ht',htg⟩ := find_lap hg hs hs₁ hm (by unfold m; omega) he
  have ht₁ : t-s ≤ 1/(2*(u:ℝ)) := by
    have h : 2*(degree m:ℝ)*(1/(e:ℝ)) ≤ 1/(2*(u:ℝ)) := by
      unfold e
      push_cast
      field_simp
      linarith
    linarith
  have htf : 1/(2*(u:ℝ)) ≤ |lap f t| := by
    change 1/(u:ℝ) ≤ _ at hsf
    have h : 1/(u:ℝ) = 2 * (1/(2*(u:ℝ))) := by field_simp
    linarith [lap_shift hf hs ht]
  have htot : 2*(u:ℝ)*v ≤ 2^bound m := by
    exact_mod_cast total_bound m
  refine le_trans ?_ (product_bound hf hg (hs.trans ht))
  calc
    _ ≤ 1/(2*(u:ℝ)*v) := one_div_le_one_div_of_le (mul_pos (mul_pos zero_lt_two hu') hv) htot
    _ = 1/(2*(u:ℝ)) * (1/(v:ℝ)) := by ring
    _ ≤ _ := mul_le_mul htf htg (one_div_pos.mpr hv).le (abs_nonneg _)

end ConvBounds

theorem OMA.solution : type_of% @OMA.S_mo_504362.main := by
  refine ⟨_,ConvBounds.bound_computable,?_⟩
  intro L M f g hf hg
  exact ConvBounds.lower hf hg
