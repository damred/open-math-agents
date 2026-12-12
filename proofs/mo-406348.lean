import OMAStatements.S_mo_406348

-- Credit: @damred
-- MO 406348: an analytic metric on S³ with uniform scalar curvature.

noncomputable section
namespace UniformCurvature
open OMA.S_mo_406348 Set Real MeasureTheory

/-! The two polar angles and squared radius parametrize the regular part. -/

theorem compact_sphere : IsCompact sphere3 := by
  let L := Icc (-1:ℝ) 1
  have hc : IsCompact L := isCompact_Icc
  apply ((hc.prod hc).prod (hc.prod hc)).of_isClosed_subset
  · exact isClosed_eq (by unfold radiusSq; fun_prop) continuous_const
  rintro ⟨⟨x,y⟩,u,v⟩ h
  change x^2 + y^2 + (u^2 + v^2) = 1 at h
  simp only [mem_prod, L,mem_Icc]
  constructor <;> constructor <;> constructor <;> nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg u,sq_nonneg v]

theorem hopf_radius {t : ℝ} (ht : 0 < t) (a b : ℝ) : radiusSq (hopf t a b) = t := by
  simp only [hopf,radiusSq,mul_pow, Real.sq_sqrt ht.le, ← mul_add,Real.cos_sq_add_sin_sq,mul_one]

theorem hopf_mem {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (a b : ℝ) : hopf t a b ∈ sphere3 := by
  unfold sphere3
  simp only [mem_ofPred_eq,hopf_radius ht.1]
  simp only [hopf,mul_pow,Real.sq_sqrt (sub_nonneg.mpr ht.2.le), ← mul_add,Real.cos_sq_add_sin_sq,
    mul_one,add_sub_cancel]

def angle (x : ℝ × ℝ) := Complex.arg ⟨x.1,x.2⟩

theorem angle_mem (x : ℝ × ℝ) : angle x ∈ Ioc (-π) π :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

theorem angle_inv {t a : ℝ} (ht : 0 < t) (ha : a ∈ Ioc (-π) π) :
    angle (√t * cos a, √t * sin a) = a := by
  have e : (⟨√t * cos a, √t * sin a⟩ : ℂ) =
      (√t:ℝ) * (Complex.cos a + Complex.sin a * Complex.I) := by
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold angle
  dsimp
  rw [e,Complex.arg_real_mul _ (Real.sqrt_pos.mpr ht),Complex.arg_cos_add_sin_mul_I ha]

theorem polar_inv {t : ℝ} (ht : 0 < t) (x : ℝ × ℝ) (e : x.1^2 + x.2^2 = t) :
    (√t * cos (angle x), √t * sin (angle x)) = x := by
  let z : ℂ := ⟨x.1,x.2⟩
  have h : ‖z‖ = √t := by
    rw [Complex.norm_def,Complex.normSq_apply]
    simp only [z, ← sq,e]
  have hz : z ≠ 0 := norm_pos_iff.mp (by rw [h];exact Real.sqrt_pos.mpr ht)
  change (√t * cos z.arg, √t * sin z.arg) = x
  rw [Complex.cos_arg hz,Complex.sin_arg, ← h, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz),
    mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

theorem chart_bij : BijOn (fun p : ℝ × ℝ × ℝ => hopf p.1 p.2.1 p.2.2) coords regular := by
  let inv (x : V) := (radiusSq x,angle x.1,angle x.2)
  have hl : LeftInvOn inv (fun p : ℝ × ℝ × ℝ => hopf p.1 p.2.1 p.2.2) coords := by
    rintro ⟨t,a,b⟩ ⟨ht,ha,hb⟩
    change (radiusSq (hopf t a b),angle (hopf t a b).1,angle (hopf t a b).2) = (t,a,b)
    rw [hopf_radius ht.1]
    exact Prod.ext rfl (Prod.ext (angle_inv ht.1 ha) (angle_inv (sub_pos.mpr ht.2) hb))
  refine ⟨?_,hl.injOn,?_⟩
  · intro p hp
    exact ⟨hopf_mem hp.1 _ _,by rw [hopf_radius hp.1.1];exact hp.1⟩
  · rintro x ⟨hx,ht⟩
    refine ⟨inv x,⟨ht,angle_mem _,angle_mem _⟩,?_⟩
    change radiusSq x + (x.2.1^2 + x.2.2^2) = 1 at hx
    exact Prod.ext (polar_inv ht.1 x.1 rfl) (polar_inv (sub_pos.mpr ht.2) x.2 (by linarith))

/-! A globally analytic tensor; restriction to the sphere is positive definite. -/

def tensor (x v w : V) :=
  v.1.1*w.1.1 + v.1.2*w.1.2 + ((1+radiusSq x)/4)*(v.2.1*w.2.1 + v.2.2*w.2.2)
  - ((1-radiusSq x)/(4*(1+radiusSq x))) *
    ((x.1.1*v.1.1+x.1.2*v.1.2)*(x.1.1*w.1.1+x.1.2*w.1.2))


theorem global : AnalyticMetric tensor := by
  constructor
  · intro p _
    unfold tensor radiusSq
    apply ContDiffAt.analyticAt
    fun_prop (disch := positivity)
  intro x hx
  refine ⟨by intros;unfold tensor;ring,?_,?_,?_⟩
  · intros; simp only [tensor,Prod.fst_add,Prod.snd_add]; ring
  · intros; simp only [tensor,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
  intro v hv
  have pos : 0 < v.1.1^2 + v.1.2^2 + v.2.1^2 + v.2.2^2 := by
    by_contra! h
    apply hv
    ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> nlinarith [sq_nonneg v.1.1,
      sq_nonneg v.1.2,sq_nonneg v.2.1,sq_nonneg v.2.2]
  have h0 : 0 ≤ radiusSq x := by unfold radiusSq;positivity
  have h1 : radiusSq x ≤ 1 := by
    change radiusSq x + (x.2.1^2+x.2.2^2) = 1 at hx
    nlinarith
  have cs : (x.1.1*v.1.1+x.1.2*v.1.2)^2 ≤ v.1.1^2+v.1.2^2 := by
    have e := mul_le_mul_of_nonneg_right h1 (show 0 ≤ v.1.1^2+v.1.2^2 by positivity)
    unfold radiusSq at e
    nlinarith only [e,sq_nonneg (x.1.1*v.1.2-x.1.2*v.1.1)]
  have he : (1-radiusSq x)/(4*(1+radiusSq x)) ≤ 1/4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold tensor
  nlinarith only [pos,sq_nonneg v.1.1,sq_nonneg v.1.2,cs,
    mul_le_mul_of_nonneg_right he (sq_nonneg (x.1.1*v.1.1+x.1.2*v.1.2)),
    mul_nonneg h0 (sq_nonneg v.2.1),mul_nonneg h0 (sq_nonneg v.2.2)]

/-! Pull back the tensor along the actual coordinate derivatives. -/

def vel (a r s : ℝ) : ℝ × ℝ :=
  (r*cos a-s*sin a,r*sin a+s*cos a)

theorem vel_dot (a r s u v : ℝ) :
    (vel a r s).1 * (vel a u v).1 + (vel a r s).2 * (vel a u v).2 = r*u+s*v := by
  simp only [vel]
  linear_combination (r*u+s*v) * Real.cos_sq_add_sin_sq a

theorem vel_radial (a r s t : ℝ) :
    √t * cos a * (vel a r s).1 + √t * sin a * (vel a r s).2 = √t * r := by
  simpa [vel] using vel_dot a (√t) 0 r s

theorem components {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (a b : ℝ) :
    basis t a b = ![(vel a (1/(2*√t)) 0, vel b (-1/(2*√(1-t))) 0),
      (vel a 0 (√t),vel b 0 0),(vel a 0 0,vel b 0 (√(1-t)))] := by
  have da := (hasDerivAt_id' t).sqrt ht.1.ne'
  have db := ((hasDerivAt_id' t).const_sub 1).sqrt (sub_pos.mpr ht.2).ne'
  have h0 := ((da.mul_const (cos a)).prodMk (da.mul_const (sin a))).prodMk
    ((db.mul_const (cos b)).prodMk (db.mul_const (sin b)))
  have h1 := (((Real.hasDerivAt_cos a).const_mul (√t)).prodMk
    ((Real.hasDerivAt_sin a).const_mul (√t))).prodMk
    (hasDerivAt_const a (√(1-t)*cos b,√(1-t)*sin b))
  have h2 := (hasDerivAt_const b (√t*cos a,√t*sin a)).prodMk
    (((Real.hasDerivAt_cos b).const_mul (√(1-t))).prodMk
    ((Real.hasDerivAt_sin b).const_mul (√(1-t))))
  funext i
  fin_cases i
  · simpa [basis,hopf,vel] using h0.deriv
  · simpa [basis,hopf,vel, show ((0,0) : ℝ × ℝ) = 0 from rfl] using h1.deriv
  · simpa [basis,hopf,vel, show ((0,0) : ℝ × ℝ) = 0 from rfl] using h2.deriv

def coeff : Diag := ![fun t => 1/(4*t*(1-t^2)),fun t => t,fun t => (1-t^2)/4]

theorem tensor_components {t : ℝ} (ht : 0 < t) (a b r s u v i j k l : ℝ) :
    tensor (hopf t a b) (vel a r s,vel b u v) (vel a i j,vel b k l) =
    r*i+s*j + ((1+t)/4)*(u*k+v*l) - ((1-t)/(4*(1+t))) * (t*(r*i)) := by
  simp only [tensor,hopf_radius ht,vel_dot]
  simp only [hopf,vel_radial]
  rw [mul_mul_mul_comm (√t) r (√t) i, ← sq, Real.sq_sqrt ht.le]

theorem diag : DiagonalChart tensor coeff := by
  intro t ht
  have h0 := ht.1
  have h1 := sub_pos.mpr ht.2
  have h2 : 0 < 1-t^2 := by nlinarith
  constructor
  · intro i
    fin_cases i <;> simp [coeff,abs_of_pos h0] <;> first | positivity | assumption | linarith
  intro a b i j
  rw [components ht]
  fin_cases i <;> fin_cases j <;> simp [tensor_components h0,coeff, ← sq, Real.sq_sqrt h0.le,
    Real.sq_sqrt h1.le]
  all_goals field_simp
  all_goals try simp only [Real.sq_sqrt h0.le,Real.sq_sqrt h1.le]
  all_goals ring

/-! The connection in the regular chart, then the Ricci contraction. -/

def connection (t : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  let A := (3*t^2-1)/(2*t*(1-t^2))
  let B := -2*t*(1-t^2)
  let C := t^2*(1-t^2)
  let D := 1/(2*t)
  let E := -t/(1-t^2)
  ![![![A,0,0],![0,B,0],![0,0,C]],
    ![![0,D,0],![D,0,0],![0,0,0]],
    ![![0,0,E],![0,0,0],![E,0,0]]]

set_option maxHeartbeats 800000 in
theorem conn {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (k i j : Fin 3) :
    gamma coeff k i j t = connection t k i j := by
  have h0 := ht.1
  have h2 : 0 < 1-t^2 := by nlinarith [ht.2]
  have z := hasDerivAt_id' t
  have w := (z.fun_pow 2).const_sub 1
  have d0 : deriv (coeff 0) t = (3*t^2-1)/(4*t^2*(1-t^2)^2) := by
    have e := (hasDerivAt_const t (1:ℝ)).fun_div ((z.const_mul 4).mul w)
      (by change 4*t*(1-t^2) ≠ 0; positivity)
    rw [show deriv (coeff 0) t = _ from e.deriv]
    simp
    field_simp
    ring
  have d1 : deriv (coeff 1) t = 1 := z.deriv
  have d2 : deriv (coeff 2) t = -t/2 := by
    rw [show deriv (coeff 2) t = _ from (w.div_const 4).deriv]
    norm_num
    ring
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [gamma,part,connection,d0,d1,d2]
  all_goals simp [coeff]
  all_goals field_simp
  all_goals ring

theorem conn_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (k i j : Fin 3) :
    deriv (gamma coeff k i j) t = deriv (fun s => connection s k i j) t := by
  apply Filter.EventuallyEq.deriv_eq
  exact (isOpen_Ioo.eventually_mem ht).mono (fun _ hx => conn hx k i j)

theorem db {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    deriv (gamma coeff 0 1 1) t = 6*t^2-2 := by
  rw [conn_deriv ht]
  have z := hasDerivAt_id' t
  have e := (z.const_mul (-2)).mul ((z.fun_pow 2).const_sub 1)
  exact e.deriv.trans (by simp;ring)

theorem dc {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    deriv (gamma coeff 0 2 2) t = 2*t-4*t^3 := by
  rw [conn_deriv ht]
  have z := (hasDerivAt_id' t).fun_pow 2
  exact (z.mul (z.const_sub 1)).deriv.trans (by simp;ring)

theorem dd {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    deriv (gamma coeff 1 1 0) t = -1/(2*t^2) := by
  rw [conn_deriv ht]
  have h0 := ht.1
  have e := (hasDerivAt_const t (1:ℝ)).fun_div ((hasDerivAt_id' t).const_mul 2)
    (by change 2*t ≠ 0;positivity)
  exact e.deriv.trans (by simp; field_simp)

theorem de {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    deriv (gamma coeff 2 2 0) t = -(1+t^2)/(1-t^2)^2 := by
  rw [conn_deriv ht]
  have z := hasDerivAt_id' t
  have e := z.neg.fun_div ((z.fun_pow 2).const_sub 1)
    (by change 1-t^2 ≠ 0; nlinarith [ht.1,ht.2])
  exact e.deriv.trans (by simp;ring)

set_option maxHeartbeats 1200000 in
theorem curvature {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : scalar coeff t = 20*t := by
  have h0 := ht.1
  have h2 : 0 < 1-t^2 := by nlinarith [ht.2]
  simp [scalar,Fin.sum_univ_succ,part,conn ht,db ht,dc ht,dd ht,de ht,connection]
  simp [coeff]
  field_simp
  ring

/-! Riemannian volume and the pushforward on arbitrary Borel sets. -/

def curv (x : V) := 20*radiusSq x

theorem dens {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    √(coeff 0 t * coeff 1 t * coeff 2 t) = 1/4 := by
  have h0 := ht.1
  have h2 : 0 < 1-t^2 := by nlinarith [ht.2]
  apply (Real.sqrt_eq_iff_eq_sq (by
    change 0 ≤ 1/(4*t*(1-t^2)) * t * ((1-t^2)/4); positivity) (by norm_num)).mpr
  change 1/(4*t*(1-t^2)) * t * ((1-t^2)/4) = _
  field_simp

theorem vol_eq (A : Set V) (T : Set ℝ) (hT : MeasurableSet T)
    (test : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a b, hopf t a b ∈ A ↔ t ∈ T) :
    vol coeff A = volume.real (Ioo (0:ℝ) 1 ∩ T) * π^2 := by
  calc
    _ = ∫ t in Ioo (0:ℝ) 1, T.indicator (fun _ => π^2) t := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp only [dens ht]
      by_cases h : t ∈ T
      · simp only [indicator_of_mem h, indicator_of_mem ((test t ht _ _).mpr h),
          setIntegral_const,smul_eq_mul,Real.volume_real_Ioc]
        rw [max_eq_left (by linarith [Real.pi_pos] : 0 ≤ π - -π)]
        ring
      · have out (a b : ℝ) : hopf t a b ∉ A := mt (test t ht a b).mp h
        simp [indicator_of_notMem h,indicator_of_notMem (out _ _)]
    _ = _ := by rw [setIntegral_indicator hT,setIntegral_const,smul_eq_mul]

theorem total : vol coeff sphere3 = π^2 := by
  rw [vol_eq sphere3 univ MeasurableSet.univ (fun _ ht a b => iff_of_true (hopf_mem ht a b)
    (mem_univ _))]
  norm_num [Real.volume_real_Ioo]

theorem law (S : Set ℝ) (hS : MeasurableSet S) :
    vol coeff (curv ⁻¹' S) / vol coeff sphere3 =
      volume.real (Ioo (0:ℝ) 20 ∩ S) / (20-0) := by
  let T := (fun x : ℝ => 20*x) ⁻¹' S
  have hT : MeasurableSet T := hS.preimage (by fun_prop)
  have he : Ioo (0:ℝ) 1 ∩ T = (fun x => 20*x) ⁻¹' (Ioo (0:ℝ) 20 ∩ S) := by
    ext x
    simp only [T,mem_inter_iff,mem_Ioo,mem_preimage]
    exact and_congr_left' (by constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith)
  rw [vol_eq _ T hT (by intro t ht a b; simp only [T,mem_preimage,curv,hopf_radius ht.1]),total,
    mul_div_cancel_right₀ _ (pow_ne_zero _ Real.pi_pos.ne'),he,measureReal_def,
    Real.volume_preimage_mul_left (by norm_num : (20:ℝ) ≠ 0),ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (abs_nonneg _),measureReal_def]
  norm_num
  ring

end UniformCurvature
end

open OMA.S_mo_406348 UniformCurvature

theorem OMA.solution : type_of% @OMA.S_mo_406348.main := by
  refine ⟨compact_sphere, chart_bij,tensor,coeff,curv,0,20,global,diag,?_,?_,by norm_num,?_,law⟩
  · intro x _
    apply ContDiffAt.analyticAt
    unfold curv radiusSq
    fun_prop
  · intro x hx
    exact (curvature hx.2).symm
  · rw [total]
    positivity
