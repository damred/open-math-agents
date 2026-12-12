import OMAStatements.S_mo_425441

/-!
The proposed uniform estimate fails in every positive dimension.

Take the indicator of the open unit ball and a compactly supported C¹
vector field equal to the identity there. Integration by parts bounds
its variation for the stated test-function definition. The kernel then
reduces to the inverse n-th power of the distance on the unit ball.
Each dyadic shell over the half-ball contributes the same positive
lower bound, independently of scale.

Related one-dimensional estimates: Iosif Pinelis, MathOverflow 425400.
The construction here uses an integrable vector field in any dimension.
-/

open OMA.S_mo_425441 MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace ContDiff

namespace BVTest

variable {n : ℕ}

noncomputable def partialAt (h : Euclidean n → ℝ) (i : Fin n) (x : Euclidean n) : ℝ :=
  fderiv ℝ h x (EuclideanSpace.single i 1)

lemma partial_cont {h : Euclidean n → ℝ} (hh : ContDiff ℝ 1 h) (i : Fin n) :
    Continuous (partialAt h i) :=
  (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma partial_compact {h : Euclidean n → ℝ} (hh : HasCompactSupport h) (i : Fin n) :
    HasCompactSupport (partialAt h i) :=
  (hh.fderiv ℝ).comp_left (g:=fun t : Euclidean n →L[ℝ] ℝ => t (EuclideanSpace.single i 1)) (by simp)

lemma coord {h : Euclidean n → Euclidean n} (hh : ContDiff ℝ 1 h) (i : Fin n) :
    ContDiff ℝ 1 (fun x => h x i) :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp hh

lemma coord_compact {h : Euclidean n → Euclidean n} (hh : HasCompactSupport h) (i : Fin n) :
    HasCompactSupport (fun x => h x i) :=
  hh.comp_left (g:=EuclideanSpace.proj i) (map_zero _)

lemma partial_coord {h : Euclidean n → Euclidean n} (hh : ContDiff ℝ 1 h)
    (i : Fin n) (x : Euclidean n) :
    partialAt (fun y => h y i) i x = (fderiv ℝ h x (EuclideanSpace.single i 1)) i := by
  have he := ((EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp x
    ((hh.differentiable one_ne_zero) x).hasFDerivAt).fderiv
  unfold partialAt
  exact congrArg (fun u : Euclidean n →L[ℝ] ℝ => u (EuclideanSpace.single i 1)) he

lemma term_integrable {u v : Euclidean n → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (cu : HasCompactSupport u) (i : Fin n) :
    Integrable (fun x => u x * partialAt v i x) :=
  (hu.continuous.mul (partial_cont hv i)).integrable_of_hasCompactSupport cu.mul_right

lemma term_bound {u v : Euclidean n → ℝ} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (cu : HasCompactSupport u)
    (hb : ∀ x, ‖v x‖ ≤ 1) (i : Fin n) :
    (∫ x, u x * partialAt v i x) ≤ ∫ x, ‖partialAt u i x‖ := by
  have hc := partial_compact cu i
  have hd := partial_cont hu i
  have h₁ : Integrable (fun x => partialAt u i x * v x) :=
    (hd.mul hv.continuous).integrable_of_hasCompactSupport hc.mul_right
  have h₂ : Integrable (fun x => u x * v x) :=
    (hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport cu.mul_right
  have he : (∫ x, u x * partialAt v i x) = -∫ x, partialAt u i x * v x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ (term_integrable hu hv cu i)
      h₂ (fun x _ => hu.differentiable one_ne_zero x) (fun x _ => hv.differentiable one_ne_zero x)
  rw [he, ← integral_neg]
  refine integral_mono h₁.neg (hd.integrable_of_hasCompactSupport hc).norm ?_
  intro x
  change -(partialAt u i x * v x) ≤ _
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb x)

/-- Integrate the coordinate derivatives by parts and use the pointwise test bound. -/
lemma variation_finite {g : Euclidean n → Euclidean n}
    (hg : ContDiff ℝ 1 g) (cg : HasCompactSupport g) : totalVariation g < ⊤ := by
  let c := ∑ i : Fin n, ∑ j : Fin n, ∫ x, ‖partialAt (fun y => g y i) j x‖
  refine lt_of_le_of_lt (b:=ENNReal.ofReal c) (sSup_le ?_) ENNReal.ofReal_lt_top
  rintro _ ⟨φ,hφ,hp,rfl⟩
  apply ENNReal.ofReal_le_ofReal
  have hφ' : ∀ i, ContDiff ℝ 1 (φ i) := fun i => (hφ i).1.of_le (by exact_mod_cast le_top)
  have he : ∀ x i, g x i * divergence (φ i) x =
      ∑ j, g x i * partialAt (fun y => φ i y j) j x := by
    intro x i
    simp only [divergence,Finset.mul_sum,partial_coord (hφ' i)]
  have hi := fun (i j : Fin n) => term_integrable (coord hg i) (coord (hφ' i) j) (coord_compact cg i) j
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_le_sum
  intro j _
  apply term_bound (coord hg i) (coord (hφ' i) j) (coord_compact cg i)
  intro x
  refine (PiLp.norm_apply_le (φ i x) j).trans ?_
  have hsq := (Finset.single_le_sum (f:=fun k => ‖φ k x‖^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans (hp x)
  nlinarith

abbrev Pairs (n : ℕ) := Euclidean n × Euclidean n

noncomputable def pairsVolume (n : ℕ) : Measure (Pairs n) :=
  (volume : Measure (Euclidean n)).prod volume

def cylinder (n : ℕ) (r : ℝ) : Set (Pairs n) :=
  {p | p.1 ∈ ball 0 (1/2) ∧ ‖p.1 - p.2‖ < r}

def shell (n : ℕ) (r : ℝ) : Set (Pairs n) :=
  cylinder n r \ cylinder n (r/2)

noncomputable def mass (n : ℕ) : ℝ :=
  volume.real (ball (0 : Euclidean n) 1) * volume.real (ball (0 : Euclidean n) (1/2))

lemma mass_pos (n : ℕ) : 0 < mass n := by
  unfold mass Measure.real
  exact mul_pos
    (ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne)
    (ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne)

lemma cylinder_measurable (n : ℕ) (r : ℝ) : MeasurableSet (cylinder n r) :=
  (measurableSet_ball.preimage measurable_fst).inter
    (measurableSet_lt (measurable_fst.sub measurable_snd).norm measurable_const)

lemma shell_measurable (n : ℕ) (r : ℝ) : MeasurableSet (shell n r) :=
  (cylinder_measurable _ _).diff (cylinder_measurable _ _)

lemma cylinder_volume {r : ℝ} (n : ℕ) (hr : 0 < r) :
    pairsVolume n (cylinder n r) = ENNReal.ofReal (r^n) *
      volume (ball (0 : Euclidean n) 1) * volume (ball (0 : Euclidean n) (1/2)) := by
  have he : (fun x : Euclidean n => volume (Prod.mk x ⁻¹' cylinder n r)) =
      (ball (0:Euclidean n) (1/2)).indicator
        (fun _ => ENNReal.ofReal (r^n) * volume (ball (0 : Euclidean n) 1)) := by
    funext x
    by_cases h : x ∈ ball (0:Euclidean n) (1/2)
    · rw [indicator_of_mem h]
      have hset : Prod.mk x ⁻¹' cylinder n r = ball x r := by
        ext y
        change (x ∈ ball (0:Euclidean n) (1/2) ∧ ‖x-y‖ < r) ↔ _
        rw [and_iff_right h, mem_ball, dist_eq_norm, norm_sub_rev]
      rw [hset, Measure.addHaar_ball_of_pos volume x hr]
      simp [Euclidean]
    · rw [indicator_of_notMem h]
      have hset : Prod.mk x ⁻¹' cylinder n r = ∅ := by
        ext y
        exact iff_of_false (fun hy => h hy.1) (notMem_empty _)
      rw [hset,measure_empty]
  unfold pairsVolume
  rw [Measure.prod_apply (cylinder_measurable _ _), he, lintegral_indicator measurableSet_ball,
    setLIntegral_const]

lemma cylinder_real {r : ℝ} (n : ℕ) (hr : 0 < r) :
    (pairsVolume n).real (cylinder n r) = r^n * mass n := by
  unfold Measure.real
  rw [cylinder_volume n hr, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le n),mul_assoc]
  rfl

lemma shell_real {r : ℝ} (n : ℕ) (hr : 0 < r) :
    (pairsVolume n).real (shell n r) = r^n * (1-(1/2:ℝ)^n) * mass n := by
  have hs : cylinder n (r/2) ⊆ cylinder n r :=
    fun _ hp => ⟨hp.1,lt_trans hp.2 (by linarith)⟩
  have ht : pairsVolume n (cylinder n r) ≠ ⊤ := by
    rw [cylinder_volume n hr]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
      measure_ball_lt_top.ne
  unfold shell
  rw [measureReal_sdiff hs (cylinder_measurable _ _) ht,cylinder_real n hr,
    cylinder_real n (half_pos hr),show r/2 = r*(1/2) by ring,mul_pow]
  ring

def annulus (n : ℕ) (r : ℝ) : Set (Pairs n) :=
  {p | r ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ 1 / 2}

def window (n : ℕ) (r : ℝ) : Set (Pairs n) :=
  annulus n r ∩ (ball 0 1 ×ˢ ball 0 1)

noncomputable def weight (p : Pairs n) : ℝ := 1 / ‖p.1 - p.2‖ ^ n

noncomputable def energy (n : ℕ) (r : ℝ) : ℝ := ∫ p in window n r, weight p ∂pairsVolume n

lemma annulus_measurable (n : ℕ) (r : ℝ) : MeasurableSet (annulus n r) :=
  (measurableSet_le measurable_const (measurable_fst.sub measurable_snd).norm).inter
    (measurableSet_le (measurable_fst.sub measurable_snd).norm measurable_const)

lemma window_measurable (n : ℕ) (r : ℝ) : MeasurableSet (window n r) :=
  (annulus_measurable _ _).inter (measurableSet_ball.prod measurableSet_ball)

lemma window_finite (n : ℕ) (r : ℝ) : pairsVolume n (window n r) ≠ ⊤ := by
  apply ne_of_lt
  refine lt_of_le_of_lt (measure_mono inter_subset_right) ?_
  unfold pairsVolume
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top

lemma window_integrable {r : ℝ} (n : ℕ) (hr : 0 < r) :
    IntegrableOn weight (window n r) (pairsVolume n) := by
  have hi : IntegrableOn (fun _ => 1/r^n) (window n r) (pairsVolume n) :=
    integrableOn_const (window_finite _ _)
  have hc : Measurable (weight (n:=n)) := by unfold weight; fun_prop
  refine hi.mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=pairsVolume n) (window_measurable n r)] with p hp
  simp only [weight,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/‖p.1-p.2‖^n)]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr.le hp.1.1 n)

lemma shell_subset {r : ℝ} (n : ℕ) (hr : r ≤ 1/2) :
    shell n r ⊆ window n (r/2) := by
  rintro ⟨x,y⟩ ⟨⟨hx,hd⟩,hout⟩
  have h₁ : ‖x‖ < 1/2 := by simpa [mem_ball] using hx
  have h₂ : ‖x-y‖ < r := hd
  refine ⟨⟨le_of_not_gt (fun h => hout ⟨hx,h⟩),h₂.le.trans hr⟩,?_,?_⟩
  · rw [mem_ball,dist_zero_right]; dsimp; linarith
  · rw [mem_ball,dist_zero_right]; dsimp
    linarith [norm_sub_le x (x-y),show ‖x-(x-y)‖ = ‖y‖ by simp]

/-- The shell volume scales as r^n, cancelling the lower bound r^(-n) for the kernel. -/
lemma shell_lower {r : ℝ} (n : ℕ) (hr : 0 < r) (hr' : r ≤ 1/2) :
    (1-(1/2:ℝ)^n)*mass n ≤ ∫ p in shell n r, weight p ∂pairsVolume n := by
  have hs := shell_subset n hr'
  have ht := ne_of_lt (lt_of_le_of_lt (measure_mono (μ:=pairsVolume n) hs)
    (lt_top_iff_ne_top.mpr (window_finite n _)))
  calc
    _ = ∫ _ in shell n r, 1/r^n ∂pairsVolume n := by
      rw [setIntegral_const, shell_real n hr,smul_eq_mul]
      field_simp
    _ ≤ _ := by
      apply setIntegral_mono_on (integrableOn_const ht)
        ((window_integrable n (half_pos hr)).mono_set hs) (shell_measurable _ _)
      intro p hp
      have hh := lt_of_lt_of_le (half_pos hr) (hs hp).1.1
      exact one_div_le_one_div_of_le (pow_pos hh n)
        (pow_le_pow_left₀ hh.le hp.1.2.le n)

lemma energy_step {r : ℝ} (n : ℕ) (hr : 0 < r) (hr' : r ≤ 1/2) :
    energy n r + (1-(1/2:ℝ)^n)*mass n ≤ energy n (r/2) := by
  have hs := shell_subset n hr'
  have hi := window_integrable n (half_pos hr)
  have hd : Disjoint (window n r) (shell n r) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt.mpr hx.1.1) hy.1.2
  have hu : window n r ∪ shell n r ⊆ window n (r/2) := by
    refine union_subset ?_ hs
    exact fun x hx => ⟨⟨(half_le_self hr.le).trans hx.1.1,hx.1.2⟩,hx.2⟩
  unfold energy
  refine (add_le_add_right (shell_lower n hr hr') _).trans ?_
  rw [← setIntegral_union hd (shell_measurable _ _) (window_integrable n hr) (hi.mono_set hs)]
  apply setIntegral_mono_set hi
  · exact Filter.Eventually.of_forall fun p => show 0 ≤ weight p by unfold weight; positivity
  · exact Filter.Eventually.of_forall fun _ h => hu h

lemma energy_unbounded (hn : 0 < n) (K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ K < energy n r := by
  let c := (1-(1/2:ℝ)^n)*mass n
  have hc : 0 < c := mul_pos
    (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')) (mass_pos n)
  have aux : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ k*c ≤ energy n r := by
    intro k
    induction k with
    | zero =>
      refine ⟨1/2,by norm_num,le_rfl,?_⟩
      rw [Nat.cast_zero,zero_mul]
      apply integral_nonneg
      intro p
      unfold weight
      positivity
    | succ k ih =>
      obtain ⟨r, hr,hr',he⟩ := ih
      refine ⟨r/2,half_pos hr,(half_le_self hr.le).trans hr',?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left he c).trans (energy_step n hr hr')
  obtain ⟨k,hk⟩ := exists_nat_gt (K/c)
  obtain ⟨r,hr,hr',he⟩ := aux k
  exact ⟨r,hr,hr',((div_lt_iff₀ hc).mp hk).trans_le he⟩

noncomputable def test (x : Euclidean n) : ℝ := (ball (0 : Euclidean n) 1).indicator (fun _ => 1) x

lemma test_measurable (n : ℕ) : Measurable (test (n:=n)) :=
  measurable_const.indicator measurableSet_ball

lemma test_compact (n : ℕ) : HasCompactSupport (test (n:=n)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Euclidean n) 1) ?_
  intro x hx
  exact indicator_of_notMem (fun h => hx (ball_subset_closedBall h)) _

lemma test_bound (x : Euclidean n) : |test x| ≤ 1 := by
  unfold test
  by_cases hx : x ∈ ball (0:Euclidean n) 1 <;> simp [hx]

lemma test_eq {r : ℝ} (hr : 0 < r) {g : Euclidean n → Euclidean n}
    (hg : ∀ x ∈ ball (0:Euclidean n) 1, g x = x) :
    truncatedIntegral r test g = energy n r := by
  let A := ball (0:Euclidean n) 1
  unfold energy window
  rw [← setIntegral_indicator (measurableSet_ball.prod measurableSet_ball)]
  apply setIntegral_congr_fun (annulus_measurable n r)
  intro p hp
  dsimp only
  have hd : 0 < ‖p.1 - p.2‖ := hr.trans_le hp.1
  by_cases h : p ∈ A ×ˢ A
  · rw [indicator_of_mem h,hg _ h.1,hg _ h.2,real_inner_self_eq_norm_sq]
    have h₁ : test p.1 = 1 := indicator_of_mem h.1 _
    have h₂ : test p.2 = 1 := indicator_of_mem h.2 _
    rw [h₁,h₂,one_mul,one_mul,pow_add]
    unfold weight
    field_simp
  · rw [indicator_of_notMem h]
    by_cases h₁ : p.1 ∈ A
    · have h₂ : test p.2 = 0 := indicator_of_notMem (fun hp₂ => h ⟨h₁,hp₂⟩) _
      rw [h₂,mul_zero,zero_mul]
    have h₀ : test p.1 = 0 := indicator_of_notMem h₁ _
    rw [h₀,zero_mul,zero_mul]

/-- One fixed pair of admissible functions defeats every constant in this dimension. -/
lemma failure (hn : 0 < n) :
    ∃ g : Euclidean n → Euclidean n, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      Integrable g ∧ totalVariation g < ⊤ ∧
      ∀ C : ℝ, ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧
        C * (totalVariation g).toReal < |truncatedIntegral r test g| := by
  let b : ContDiffBump (0:Euclidean n) := ⟨1,2,by norm_num,by norm_num⟩
  let g : Euclidean n → Euclidean n := fun x => b x • x
  have hb : ContDiff ℝ 1 b := b.contDiff (n:=1)
  have hg : ContDiff ℝ 1 g := hb.smul contDiff_id
  have cg : HasCompactSupport g := b.hasCompactSupport.smul_right (f':=id)
  have he : ∀ x ∈ ball (0:Euclidean n) 1, g x = x := by
    intro x hx
    unfold g
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hx),one_smul]
  refine ⟨g,hg,cg,hg.continuous.integrable_of_hasCompactSupport cg,variation_finite hg cg,?_⟩
  intro C
  obtain ⟨r, hr,hr',hu⟩ := energy_unbounded hn (C*(totalVariation g).toReal)
  refine ⟨r,hr,hr',?_⟩
  rw [test_eq hr he]
  exact hu.trans_le (le_abs_self _)

end BVTest

open BVTest

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425441.main) := by
  intro h
  obtain ⟨C,_,hc⟩ := h 2 (by decide)
  obtain ⟨g,_,_,hi,ht,hfail⟩ := failure (n:=2) (by decide)
  obtain ⟨r,hr,hr',hn⟩ := hfail C
  exact hn.not_ge (hc test g (test_measurable 2) (test_compact 2)
    (Filter.Eventually.of_forall test_bound) hi ht r hr hr')
