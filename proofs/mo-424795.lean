import OMAStatements.S_mo_424795

/-!
For a fixed orthonormal pair of eigenvectors, select a row i and a linear
combination w vanishing at i. Choose j where w is nonzero. On a small patch
the w's have uniformly nonzero mutual inner products. Compare two samples
on this patch, freezing all independent inputs except (i,i), (i,j), (j,i).
Testing the difference on w,w' controls the displacement of the eigenvalues;
testing on w,u' and then u,u' controls the remaining three real inputs.
This gives a box of side O(t) on each fiber. A finite cover suffices.
-/

open OMA.S_mo_424795 MeasureTheory ProbabilityTheory Set Matrix
open scoped ComplexConjugate Topology
noncomputable section
namespace Gap424795

variable {n : ℕ}

abbrev Frame (n : ℕ) := Vec n × Vec n
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def frames (n : ℕ) : Set (Frame n) :=
  {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ inner ℂ p.1 p.2 = 0}

theorem frames_closed (n : ℕ) : IsClosed (frames n) := by
  exact (isClosed_eq continuous_fst.norm continuous_const).inter
    ((isClosed_eq continuous_snd.norm continuous_const).inter
      (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const))

theorem frames_compact (n : ℕ) : IsCompact (frames n) := by
  apply (isCompact_closedBall (0 : Frame n) 1).of_isClosed_subset (frames_closed n)
  rintro p ⟨hu,hv,_⟩
  simp [Metric.mem_closedBall, Prod.norm_def, hu, hv]

def w (i : Fin n) (p : Frame n) : Vec n := p.1 i • p.2 - p.2 i • p.1

theorem w_zero (i : Fin n) (p : Frame n) : w i p i = 0 := by
  simp [w, mul_comm]

theorem w_le (i : Fin n) {p : Frame n} (hp : p ∈ frames n) : ‖w i p‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, hp.1, hp.2.1, mul_one, mul_one]
  exact (add_le_add (PiLp.norm_apply_le p.1 i) (PiLp.norm_apply_le p.2 i)).trans
    (by rw [hp.1, hp.2.1]; norm_num)

structure Patch (n : ℕ) where
  i : Fin n
  j : Fin n
  ne : i ≠ j
  d : ℝ
  pos : 0 < d
  U : Set (Frame n)
  cl : IsClosed U
  good : ∀ p ∈ U, ∀ q ∈ U,
    d ≤ ‖p.1 i‖ ∧ d ≤ ‖w i p j‖ ∧ d ≤ ‖inner ℂ (w i p) (w i q)‖

theorem cover (n : ℕ) : ∃ T : Finset (Patch n), frames n ⊆ ⋃ P ∈ T, P.U := by
  suffices h : frames n ⊆ ⋃ P : Patch n, interior P.U by
    obtain ⟨T,ht⟩ := (frames_compact n).elim_finite_subcover _ (fun _ => isOpen_interior) h
    exact ⟨T, ht.trans (iUnion₂_mono fun _ _ => interior_subset)⟩
  rintro p ⟨hu,hv,ho⟩
  obtain ⟨i,hi⟩ : ∃ i, p.1 i ≠ 0 := by
    by_contra! h
    have hz : p.1 = 0 := by ext k; exact h k
    simp [hz] at hu
  have hw : w i p ≠ 0 := by
    intro he
    have h := congrArg (fun z => inner ℂ p.2 z) he
    have hn : inner ℂ p.2 p.1 = 0 := by rw [inner_eq_zero_symm]; exact ho
    simp [w, hn, inner_self_eq_norm_sq_to_K, hv, hi] at h
  obtain ⟨j,hj⟩ : ∃ j, w i p j ≠ 0 := by
    by_contra! h
    exact hw (by ext k; exact h k)
  have hij : i ≠ j := by rintro rfl; exact hj (w_zero i p)
  have hww : inner ℂ (w i p) (w i p) ≠ 0 := by simpa using hw
  obtain ⟨d,hd,hd'⟩ := exists_between
    (show (0:ℝ) < min ‖p.1 i‖ (min ‖w i p j‖ ‖inner ℂ (w i p) (w i p)‖) by
      exact lt_min (norm_pos_iff.mpr hi) (lt_min (norm_pos_iff.mpr hj) (norm_pos_iff.mpr hww)))
  let V : Set (Frame n × Frame n) := {z | d < ‖z.1.1 i‖ ∧ d < ‖w i z.1 j‖ ∧
    d < ‖inner ℂ (w i z.1) (w i z.2)‖}
  have hwc : Continuous (w i) := by unfold w; fun_prop
  have hop : IsOpen V := by
    unfold V
    simp only [Set.ofPred_and]
    apply IsOpen.inter
    · apply isOpen_lt <;> fun_prop
    apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (hop.mem_nhds (show (p,p) ∈ V from by simpa [V,lt_min_iff] using hd'))
  let P : Patch n := ⟨i,j,hij,d,hd,Metric.closedBall p (r/2),Metric.isClosed_closedBall,by
    intro x hx y hy
    have hxy := hr' (show (x,y) ∈ Metric.ball (p,p) r from by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_le_of_lt hx (by linarith : r/2 < r),
        lt_of_le_of_lt hy (by linarith : r/2 < r)⟩)
    exact ⟨hxy.1.le, hxy.2.1.le, hxy.2.2.le⟩⟩
  exact mem_iUnion.mpr ⟨P, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (by positivity : 0 < r/2))⟩

def near (H : Mat n) (x : Vec n) (a t : ℝ) : Prop :=
  ‖x‖ ≤ 2 ∧ ‖H.toEuclideanLin x - (a : ℂ) • x‖ ≤ t

def onPatch (P : Patch n) (H : Mat n) (t : ℝ) : Prop :=
  ∃ (p : Frame n) (a b : ℝ), p ∈ frames n ∧ p ∈ P.U ∧
    H.toEuclideanLin p.1 = (a : ℂ) • p.1 ∧ H.toEuclideanLin p.2 = (b : ℂ) • p.2 ∧ |a-b| ≤ t

theorem near_pair {P : Patch n} {H : Mat n} {t : ℝ} (h : onPatch P H t) :
    ∃ (p : Frame n) (a : ℝ), p ∈ P.U ∧ p ∈ frames n ∧ near H p.1 a t ∧ near H (w P.i p) a t := by
  obtain ⟨p,a,b,hp,hU,hu,hv,ht⟩ := h
  refine ⟨p,a,hU,hp,⟨by rw [hp.1];norm_num,by simpa [hu] using (abs_nonneg _).trans ht⟩,
    w_le _ hp,?_⟩
  have he : H.toEuclideanLin (w P.i p) - (a : ℂ) • w P.i p =
      (p.1 P.i * ((b : ℂ) - a)) • p.2 := by
    rw [w, map_sub, map_smul, map_smul, hu, hv, smul_sub, smul_comm (a:ℂ) (p.2 P.i),
      smul_comm (a:ℂ) (p.1 P.i), sub_sub_sub_cancel_right, ← smul_sub, ← sub_smul, mul_smul]
  rw [he, norm_smul, hp.2.1, mul_one, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((PiLp.norm_apply_le p.1 P.i).trans hp.1.le)).trans ht

theorem comparison {H K : Mat n} {x y : Vec n} {a b t : ℝ} (hH : H.IsHermitian)
    (hx : near H x a t) (hy : near K y b t) :
    ‖inner ℂ x ((H - K).toEuclideanLin y) - ((a:ℂ) - b) * inner ℂ x y‖ ≤ 4*t := by
  let e := H.toEuclideanLin x - (a : ℂ) • x
  let f := K.toEuclideanLin y - (b : ℂ) • y
  have h : inner ℂ x ((H - K).toEuclideanLin y) - ((a:ℂ) - b) * inner ℂ x y =
      inner ℂ e y - inner ℂ x f := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right,
      ← isSymmetric_toEuclideanLin_iff.mpr hH x y]
    simp only [e,f, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    ring
  rw [h]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_)
  have ht := (norm_nonneg _).trans hx.2
  exact (add_le_add (mul_le_mul hx.2 hy.1 (norm_nonneg _) ht)
    (mul_le_mul hx.1 hy.2 (norm_nonneg _) (by norm_num))).trans (by linarith)

theorem basic_bound {H K : Mat n} {x y : Vec n} {a b t : ℝ} (hH : H.IsHermitian)
    (hx : near H x a t) (hy : near K y b t) :
    ‖inner ℂ x ((H - K).toEuclideanLin y)‖ ≤ 4*t + |a-b| * 4 := by
  apply (norm_le_norm_sub_add _ (((a:ℂ) - b) * inner ℂ x y)).trans
  refine add_le_add (comparison hH hx hy) ?_
  rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    ((mul_le_mul hx.1 hy.1 (norm_nonneg _) (by norm_num)).trans (by norm_num))) (abs_nonneg _)

theorem noiseHermitian (x : Data n) : (noise x).IsHermitian := by
  ext i j
  apply Complex.ext <;> simp [noise] <;> ring

def coords (P : Patch n) : Finset (Fin n × Fin n) :=
  {(P.i,P.i), (P.i,P.j), (P.j,P.i)}

theorem three (P : Patch n) : (coords P).card = 3 := by
  simp [coords, P.ne, Ne.symm P.ne]

theorem single_inner (i j : Fin n) (c : ℂ) (x y : Vec n) :
    inner ℂ x ((Matrix.single i j c).toEuclideanLin y) = c * y j * star (x i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.single_mulVec]
  exact single_dotProduct (star x.ofLp) (c * y j) i

theorem expand {P : Patch n} {r s : Data n} (hs : ∀ k ∉ coords P, r k = s k)
    (A : Mat n) (x y : Vec n) :
    let D := A + noise r - (A + noise s)
    inner ℂ x (D.toEuclideanLin y) =
      D P.i P.i * y P.i * star (x P.i) + D P.i P.j * y P.j * star (x P.i) +
      D P.j P.i * y P.i * star (x P.j) := by
  intro D
  have eq : D = Matrix.single P.i P.i (D P.i P.i) + Matrix.single P.i P.j (D P.i P.j) +
      Matrix.single P.j P.i (D P.j P.i) := by
    ext a b
    by_cases he : (a,b) ∈ coords P
    · simp [coords] at he
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [P.ne, Ne.symm P.ne]
    have he' : (b,a) ∉ coords P := by simp only [coords, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he ⊢; tauto
    have hz : D a b = 0 := by simp [D,noise,hs _ he,hs _ he']
    rw [hz]
    simp only [coords, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
    simp [Matrix.single_apply, eq_comm (a := P.i) (b := a), eq_comm (a := P.j) (b := a),
      eq_comm (a := P.i) (b := b), eq_comm (a := P.j) (b := b)]
    split_ifs <;> first | rfl | solve | simp | tauto
  conv_lhs => rw [eq]
  simp only [map_add, LinearMap.add_apply, inner_add_right, single_inner]

def c₁ (P : Patch n) := 4 + 16/P.d
def c₂ (P : Patch n) := c₁ P / (P.d * P.d)
def c₃ (P : Patch n) := (c₁ P + 2*c₂ P) / (P.d * P.d)
def radius (P : Patch n) := c₃ P + 2*c₂ P

theorem radius_pos (P : Patch n) : 0 < radius P := by
  have := P.pos
  unfold radius c₃ c₂ c₁
  positivity

theorem divide {d K r : ℝ} {a b c : ℂ} (hd : 0 < d) (hb : d ≤ ‖b‖) (hc : d ≤ ‖c‖)
    (h : ‖a * b * star c‖ ≤ K * r) : ‖a‖ ≤ (K / (d * d)) * r := by
  rw [norm_mul, norm_mul, norm_star, mul_assoc] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hb hc hd.le (norm_nonneg _)) (norm_nonneg _)).trans h

theorem allNear {P : Patch n} {A : Mat n} (hA : A.IsHermitian) {r s : Data n} {t : ℝ}
    (hr : onPatch P (A + noise r) t) (hs : onPatch P (A + noise s) t)
    (hf : ∀ k ∉ coords P, r k = s k) :
    ∀ k ∈ coords P, |r k - s k| ≤ radius P * t := by
  obtain ⟨p,a,hp,fp,hx,hw⟩ := near_pair hr
  obtain ⟨q,b,hq,fq,hy,hz⟩ := near_pair hs
  have hH := hA.add (noiseHermitian r)
  have ht := (norm_nonneg _).trans hx.2
  obtain ⟨hi,hj,hip⟩ := P.good p hp q hq
  have hq' := (P.good q hq p hp).1
  let D := A + noise r - (A + noise s)
  have hab : |a - b| * P.d ≤ 4*t := by
    have hc := comparison hH hw hz
    rw [expand hf A] at hc
    simp only [w_zero, star_zero, mul_zero, zero_add, zero_mul, zero_sub, norm_neg, norm_mul,
      ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs] at hc
    exact (mul_le_mul_of_nonneg_left hip (abs_nonneg _)).trans hc
  have hb : 4*t + |a-b| * 4 ≤ c₁ P * t := by
    have hd := P.pos
    unfold c₁
    rw [add_mul, add_le_add_iff_left, div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
  have off : ‖D P.j P.i‖ ≤ c₂ P * t := by
    have h := (basic_bound hH hw hy).trans hb
    rw [expand hf A] at h
    simp only [w_zero, star_zero, mul_zero, zero_add] at h
    exact divide P.pos hq' hj h
  have off' : ‖D P.i P.j‖ ≤ c₂ P * t := by
    have hD : D.IsHermitian := hH.sub (hA.add (noiseHermitian s))
    rwa [← hD.apply, norm_star]
  have diag : ‖D P.i P.i‖ ≤ c₃ P * t := by
    have h := (basic_bound hH hx hy).trans hb
    rw [expand hf A] at h
    have ho : ∀ k l, ‖D k l‖ ≤ c₂ P * t →
        ‖D k l * q.1 l * star (p.1 k)‖ ≤ c₂ P * t := by
      intro k l he
      simp only [norm_mul,norm_star]
      exact (mul_le_of_le_one_right (by positivity) ((PiLp.norm_apply_le _ _).trans fp.1.le)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) ((PiLp.norm_apply_le _ _).trans fq.1.le)).trans he)
    apply divide P.pos hq' hi
    have hb' : ∀ x y z : ℂ, ‖x‖ ≤ ‖x+y+z‖ + ‖y‖ + ‖z‖ := by
      intro x y z
      have hxy := norm_sub_le (x+y+z) z
      have hx' := norm_sub_le (x+y) y
      rw [add_sub_cancel_right] at hxy hx'
      linarith
    refine (hb' _ (D P.i P.j * q.1 P.j * star (p.1 P.i))
      (D P.j P.i * q.1 P.i * star (p.1 P.j))).trans ?_
    exact (add_le_add (add_le_add h (ho _ _ off')) (ho _ _ off)).trans (by linarith)
  have realPart : ∀ i j, |r (i,j) - s (i,j)| ≤ 2 * ‖D i j‖ := by
    intro i j
    have he : r (i,j) - s (i,j) = (D i j).re + (D i j).im := by
      simp [D,noise]
      ring
    rw [he,two_mul]
    exact (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _))
  have di : |r (P.i,P.i) - s (P.i,P.i)| ≤ ‖D P.i P.i‖ := by
    simpa [D,noise] using Complex.abs_re_le_norm (D P.i P.i)
  have h₂ : 0 ≤ c₂ P * t := (norm_nonneg _).trans off
  have h₃ : 0 ≤ c₃ P * t := (norm_nonneg _).trans diag
  intro k hk
  simp only [coords,Finset.mem_insert,Finset.mem_singleton] at hk
  unfold radius
  rcases hk with rfl | rfl | rfl
  · linarith
  · exact (realPart _ _).trans (by linarith)
  · exact (realPart _ _).trans (by linarith)

theorem gaussianBound (a b : ℝ) :
    gaussianReal 0 1 (Icc a b) ≤ ENNReal.ofReal (b - a) := by
  rw [gaussianReal_apply _ one_ne_zero]
  have h : ∀ x : ℝ, gaussianPDF 0 1 x ≤ 1 := by
    intro x
    rw [gaussianPDF, ENNReal.ofReal_le_one, gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one]
    exact mul_le_one₀ (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])))
      (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x-0)]))
  exact (lintegral_mono (μ := volume.restrict (Icc a b)) h).trans (by simp)

theorem slice {I : Type} [Fintype I] (μ : I → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hm : ∀ k a b, μ k (Icc a b) ≤ ENNReal.ofReal (b - a))
    (J : Finset I) (hJ : J.card = 3) {R : ℝ} (hR : 0 ≤ R)
    {S : Set (I → ℝ)} (hS : MeasurableSet S)
    (hs : ∀ r ∈ S, ∀ s ∈ S, (∀ k ∉ J, r k = s k) → ∀ k ∈ J, |r k - s k| ≤ R) :
    Measure.pi μ S ≤ ENNReal.ofReal ((2*R)^3) := by
  classical
  let p := fun i : I => i ∈ J
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) p
  let m := Measure.pi (fun i : Subtype p => μ i)
  let ν := Measure.pi (fun i : {i // ¬p i} => μ i)
  have he : MeasurePreserving e.symm (m.prod ν) (Measure.pi μ) :=
    by
      convert (measurePreserving_piEquivPiSubtypeProd μ p).symm using 1
      unfold m ν
      congr 2
      exact Subsingleton.elim _ _
  rw [← he.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm (e.symm.measurable hS)]
  refine le_trans (b := ∫⁻ _y, ENNReal.ofReal ((2*R)^3) ∂ν) (lintegral_mono ?_) (by simp [ν])
  intro y
  let T := {x : Subtype p → ℝ | e.symm (x,y) ∈ S}
  change m T ≤ _
  rcases T.eq_empty_or_nonempty with h|⟨z,hz⟩
  · simp [h]
  let box := fun i : Subtype p => Icc (z i - R) (z i + R)
  have sub : T ⊆ Set.pi univ box := by
    intro x hx i _
    have same : ∀ k ∉ J, e.symm (x,y) k = e.symm (z,y) k := by
      intro k hk
      have hh := congrArg (fun u => u.2 ⟨k,hk⟩)
        (e.apply_symm_apply (x,y))
      have hh' := congrArg (fun u => u.2 ⟨k,hk⟩)
        (e.apply_symm_apply (z,y))
      exact hh.trans hh'.symm
    have hh := hs _ hx _ hz same i i.property
    have cx : e.symm (x,y) i = x i := congrArg (fun u => u.1 i) (e.apply_symm_apply (x,y))
    have cz : e.symm (z,y) i = z i := congrArg (fun u => u.1 i) (e.apply_symm_apply (z,y))
    rw [cx,cz,abs_le] at hh
    exact ⟨by linarith, by linarith⟩
  apply (measure_mono sub).trans
  unfold m
  rw [Measure.pi_pi]
  apply le_trans (b := ∏ _i : Subtype p, ENNReal.ofReal (2*R))
  · apply Finset.prod_le_prod'
    intro i _
    exact (hm _ _ _).trans (by rw [show z i + R - (z i - R) = 2*R by ring])
  · have hc : Fintype.card (Subtype p) = 3 := by simpa [p] using hJ
    simp [hc, ENNReal.ofReal_pow (by positivity : 0 ≤ 2*R)]

theorem noise_cont (n : ℕ) : Continuous (noise (n := n)) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun x : Data n => Complex.mk ((x (i,j) + x (j,i)) / 2)
    ((x (i,j) - x (j,i)) / 2))
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

theorem action_cont (n : ℕ) :
    Continuous (fun z : Mat n × Vec n => z.1.toEuclideanLin z.2) := by
  have h : Continuous (fun z : Mat n × Vec n => z.1 *ᵥ z.2.ofLp) :=
    continuous_fst.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  exact (PiLp.continuous_toLp 2 _).comp h

set_option maxHeartbeats 350000 in
theorem onPatch_measurable (P : Patch n) (A : Mat n) (t : ℝ) :
    MeasurableSet {r : Data n | onPatch P (A + noise r) t} := by
  let S : Set (Data n × Frame n × ℝ × ℝ) := {z |
    z.2.1 ∈ frames n ∧ z.2.1 ∈ P.U ∧
      (A + noise z.1).toEuclideanLin z.2.1.1 = (z.2.2.1 : ℂ) • z.2.1.1 ∧
      (A + noise z.1).toEuclideanLin z.2.1.2 = (z.2.2.2 : ℂ) • z.2.1.2 ∧
      |z.2.2.1-z.2.2.2| ≤ t}
  have hS : IsClosed S := by
    unfold S
    simp only [Set.ofPred_and]
    apply IsClosed.inter ((frames_closed n).preimage (continuous_fst.comp continuous_snd))
    apply IsClosed.inter (P.cl.preimage (continuous_fst.comp continuous_snd))
    have hm : Continuous (fun z : Data n × Frame n × ℝ × ℝ => A + noise z.1) :=
      continuous_const.add ((noise_cont n).comp continuous_fst)
    apply IsClosed.inter
    · apply isClosed_eq
      · have hc := (action_cont n).comp (hm.prodMk (continuous_fst.comp
          (continuous_fst.comp continuous_snd)))
        exact hc
      · fun_prop
    apply IsClosed.inter
    · apply isClosed_eq
      · have hc := (action_cont n).comp (hm.prodMk (continuous_snd.comp
          (continuous_fst.comp continuous_snd)))
        exact hc
      · fun_prop
    apply isClosed_le <;> fun_prop
  have hproj : Prod.fst '' S = {r : Data n | onPatch P (A + noise r) t} := by
    ext r
    simp [S,onPatch,Set.mem_image]
  obtain ⟨K,hK,he⟩ :=
    (isSigmaCompact_univ.of_isClosed_subset hS (subset_univ _)).image continuous_fst
  rw [← hproj, ← he]
  exact MeasurableSet.iUnion fun m => (hK m).isClosed.measurableSet

end Gap424795
end

open Gap424795

theorem OMA.solution : type_of% @OMA.S_mo_424795.main := by
  intro n
  obtain ⟨T, hT⟩ := cover n
  have hnn : ∀ P : Patch n, 0 ≤ (2 * radius P)^3 :=
    fun P => pow_nonneg (mul_nonneg (by norm_num) (radius_pos P).le) _
  have hs : 0 ≤ ∑ P ∈ T, (2 * radius P)^3 := Finset.sum_nonneg fun P _ => hnn P
  refine ⟨(∑ P ∈ T, (2 * radius P)^3) + 1, by linarith, ?_⟩
  intro A hA μ hμ hsmall t ht
  let _ : ∀ k, IsProbabilityMeasure (μ k) := hμ
  have hm : ∀ k a b, μ k (Icc a b) ≤ ENNReal.ofReal (b - a) := by
    rcases hsmall with h | h
    · intro k a b
      rw [h k]
      exact gaussianBound a b
    · exact h
  let S := fun P : Patch n => {x : Data n | onPatch P (A + noise x) t}
  have sub : {x : Data n | smallGap (A + noise x) t} ⊆ ⋃ P ∈ T, S P := by
    rintro x ⟨u,v,a,b,hu,hv,ho,h₁,h₂,he⟩
    have h : (u,v) ∈ frames n := ⟨hu,hv,ho⟩
    obtain ⟨P,hP,hU⟩ := mem_iUnion₂.mp (hT h)
    exact mem_iUnion₂.mpr ⟨P,hP,(u,v),a,b,h,hU,h₁,h₂,he⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le T S).trans ?_)
  apply le_trans (b := ∑ P ∈ T, ENNReal.ofReal ((2 * radius P)^3 * t^3))
  · apply Finset.sum_le_sum
    intro P _
    rw [← mul_pow, mul_assoc]
    exact slice μ hm (coords P) (three P) (mul_nonneg (radius_pos P).le ht)
      (onPatch_measurable P A t) (fun _ hr _ hs => allNear hA hr hs)
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun P _ => mul_nonneg (hnn P) (pow_nonneg ht _)),
        ← Finset.sum_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht _))
