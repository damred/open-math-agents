import OMAStatements.S_mo_414317

-- Credit: @damred
-- MO 414317, (2)(a): maximizing average centralness at fixed diameter.

noncomputable section
namespace Centralness
open Set MeasureTheory OMA.S_mo_414317

/-! A planar Brunn–Minkowski estimate via horizontal slices of normalized lengths. -/

theorem span_le {A : Set ℝ} (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    {c L : ℝ} (hc : 0 < c) (h : ∀ x ∈ A, ∀ y ∈ A, c * (x-y) ≤ L) :
    c * volume.real A ≤ L := by
  have hh : sSup A ≤ L / c + sInf A := by
    refine csSup_le hn fun x hx => sub_le_iff_le_add'.mp ?_
    apply le_csInf hn
    intro y hy
    exact sub_le_comm.mp ((le_div_iff₀' hc).mpr (h x hx y hy))
  have sub : A ⊆ Icc (sInf A) (sSup A) :=
    fun _ hx => ⟨csInf_le hb.bddBelow hx,le_csSup hb.bddAbove hx⟩
  have w := measureReal_mono (μ := volume) sub isCompact_Icc.measure_lt_top.ne
  rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr (csInf_le_csSup hn hb.bddBelow hb.bddAbove))] at w
  exact (le_div_iff₀' hc).mp (by linarith)

theorem line {A B C : Set ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ba : Bornology.IsBounded A) (bb : Bornology.IsBounded B) (bc : Bornology.IsBounded C)
    (na : A.Nonempty) (nb : B.Nonempty) (cc : Convex ℝ C)
    (h : ∀ x ∈ A, ∀ y ∈ B, a*x+b*y ∈ C) :
    a * volume.real A + b * volume.real B ≤ volume.real C := by
  apply le_sub_iff_add_le.mp
  apply span_le ba na ha
  intro x hx z hz
  apply le_sub_comm.mp
  apply span_le bb nb hb
  intro y hy w hw
  have t := measureReal_mono (μ := volume) (cc.ordConnected.out (h z hz w hw) (h x hx y hy))
    (bc.measure_lt_top.ne)
  rw [Real.volume_real_Icc] at t
  linarith [le_max_left (a*x+b*y-(a*z+b*w)) 0]

def sl (K : Set Plane) (x : ℝ) : Set ℝ := Prod.mk x ⁻¹' K
def width (K : Set Plane) (x : ℝ) : ℝ := volume.real (sl K x)
def peak (K : Set Plane) := sSup (range (width K))

theorem sl_bdd {K : Set Plane} (hc : IsCompact K) (x : ℝ) : Bornology.IsBounded (sl K x) :=
  (hc.image continuous_snd).isBounded.subset (fun y hy => ⟨(x,y),hy,rfl⟩)

theorem sl_cv {K : Set Plane} (hc : Convex ℝ K) (x : ℝ) : Convex ℝ (sl K x) := by
  intro y hy z hz a b ha hb e
  have h := hc (show (x,y) ∈ K from hy) (show (x,z) ∈ K from hz) ha hb e
  change (a • x + b • x, a • y + b • z) ∈ K at h
  rw [Convex.combo_self e] at h
  exact h

theorem sl_ne {K : Set Plane} {x : ℝ} (h : 0 < width K x) : (sl K x).Nonempty := by
  by_contra! h0
  simp [width,h0] at h

theorem peak_bdd {K : Set Plane} (hc : IsCompact K) : BddAbove (range (width K)) := by
  refine ⟨volume.real (Prod.snd '' K),?_⟩
  rintro _ ⟨x,rfl⟩
  exact measureReal_mono (show sl K x ⊆ Prod.snd '' K from fun y hy => ⟨(x,y),hy,rfl⟩)
    (hc.image continuous_snd).measure_lt_top.ne

theorem slices {K : Set Plane} (hc : IsCompact K) :
    Integrable (width K) ∧ (∫ x, width K x) = volume.real K := by
  have e : volume K = ∫⁻ x, volume (sl K x) := Measure.prod_apply hc.measurableSet
  have m : Measurable (fun x => volume (sl K x)) := measurable_measure_prodMk_left hc.measurableSet
  exact ⟨integrable_toReal_of_lintegral_ne_top m.aemeasurable (e ▸ hc.measure_lt_top.ne),
    (integral_toReal m.aemeasurable (.of_forall fun x => (sl_bdd hc x).measure_lt_top)).trans
      (congrArg ENNReal.toReal e.symm)⟩

theorem peak_pos {K : Set Plane} (hc : IsCompact K) (h : 0 < volume.real K) : 0 < peak K := by
  by_contra! h0
  apply h.not_ge
  rw [← (slices hc).2]
  exact integral_nonpos fun x => (le_csSup (peak_bdd hc) (mem_range_self x)).trans h0

theorem width_le {A B C : Set Plane} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ca : IsCompact A) (cb : IsCompact B) (cc : IsCompact C) (vc : Convex ℝ C)
    (h : ∀ p ∈ A, ∀ q ∈ B, a • p + b • q ∈ C)
    {x y : ℝ} (hx : 0 < width A x) (hy : 0 < width B y) :
    a * width A x + b * width B y ≤ width C (a*x+b*y) :=
  line ha hb (sl_bdd ca _) (sl_bdd cb _) (sl_bdd cc _) (sl_ne hx) (sl_ne hy)
    (sl_cv vc _) (fun u hu v hv => h (x,u) hu (y,v) hv)


def level (K : Set Plane) (m t : ℝ) := {x : ℝ | t < width K x / m}
def size (K : Set Plane) (m t : ℝ) := volume.real (level K m t)

theorem level_pos {K : Set Plane} {m t x : ℝ} (hm : 0 < m) (ht : 0 ≤ t)
    (hx : x ∈ level K m t) : 0 < width K x :=
  lt_of_le_of_lt (mul_nonneg ht hm.le) ((lt_div_iff₀ hm).mp hx)

theorem level_bdd {K : Set Plane} {m t : ℝ} (hc : IsCompact K) (hm : 0 < m) (ht : 0 ≤ t) :
    Bornology.IsBounded (level K m t) := by
  refine (hc.image continuous_fst).isBounded.subset fun x hx => ?_
  obtain ⟨y,hy⟩ := sl_ne (level_pos hm ht hx)
  exact ⟨(x,y),hy,rfl⟩

theorem level_ne {K : Set Plane} {t : ℝ} (hm : 0 < peak K) (ht : t < 1) :
    (level K (peak K) t).Nonempty := by
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_lt_csSup (range_nonempty (width K)) (show t * peak K < peak K from
    mul_lt_of_lt_one_left hm ht)
  exact ⟨x,(lt_div_iff₀ hm).mpr hx⟩

theorem level_add {A B C : Set Plane} {a b u v t x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ca : IsCompact A) (cb : IsCompact B) (cc : IsCompact C) (vc : Convex ℝ C)
    (h : ∀ p ∈ A, ∀ q ∈ B, a • p + b • q ∈ C)
    (hu : 0 < u) (hv : 0 < v) (ht : 0 ≤ t)
    (hx : x ∈ level A u t) (hy : y ∈ level B v t) :
    a*x+b*y ∈ level C (a*u+b*v) t := by
  apply (lt_div_iff₀ (show 0 < a*u+b*v by positivity)).mpr
  apply lt_of_lt_of_le _ (width_le ha hb ca cb cc vc h (level_pos hu ht hx) (level_pos hv ht hy))
  nlinarith [mul_lt_mul_of_pos_left ((lt_div_iff₀ hu).mp hx) ha,
    mul_lt_mul_of_pos_left ((lt_div_iff₀ hv).mp hy) hb]

theorem level_cv {K : Set Plane} {m t : ℝ} (hc : IsCompact K) (vc : Convex ℝ K)
    (hm : 0 < m) (ht : 0 ≤ t) : Convex ℝ (level K m t) := by
  intro x hx y hy a b ha hb e
  rcases ha.eq_or_lt with rfl|ha
  · simpa [show b = 1 by linarith] using hy
  rcases hb.eq_or_lt with rfl|hb
  · simpa [show a = 1 by linarith] using hx
  have h := level_add ha hb hc hc hc vc (fun p hp q hq => vc hp hq ha.le hb.le e) hm hm ht hx hy
  rw [← add_mul,e,one_mul] at h
  exact h

theorem size_antitone {K : Set Plane} {m : ℝ} (hc : IsCompact K) (hm : 0 < m) :
    AntitoneOn (size K m) (Ici 0) := by
  intro x hx y _ hxy
  exact measureReal_mono (fun _ hz => lt_of_le_of_lt hxy hz)
    (level_bdd hc hm hx).measure_lt_top.ne

theorem size_integrable {K : Set Plane} {m : ℝ} (hc : IsCompact K) (hm : 0 < m) :
    IntegrableOn (size K m) (Ioc 0 1) :=
  (((size_antitone hc hm).mono Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mono_set
    Ioc_subset_Icc_self

theorem size_eq {K : Set Plane} (hc : IsCompact K) {m : ℝ} (hm : 0 < m) :
    volume.real K / m = ∫ t in Ioi (0 : ℝ), size K m t := by
  rw [← (slices hc).2, ← integral_div]
  exact ((slices hc).1.div_const _).integral_eq_integral_meas_lt
    (.of_forall fun _ => div_nonneg measureReal_nonneg hm.le)

theorem size_on_unit {K : Set Plane} (hc : IsCompact K) (hm : 0 < peak K) :
    volume.real K / peak K = ∫ t in Ioc (0 : ℝ) 1, size K (peak K) t := by
  rw [size_eq hc hm]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro t ht
  have h : 1 < t := not_le.mp fun e => ht.2 ⟨ht.1,e⟩
  have a : level K (peak K) t = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    exact h.not_ge ((show t < width K x / peak K from hx).le.trans
      ((div_le_one hm).mpr (le_csSup (peak_bdd hc) (mem_range_self x))))
  simp [size,a]

theorem cavalieri {A B C : Set Plane} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ca : IsCompact A) (cb : IsCompact B) (cc : IsCompact C) (vc : Convex ℝ C)
    (h : ∀ p ∈ A, ∀ q ∈ B, a • p + b • q ∈ C)
    (hu : 0 < peak A) (hv : 0 < peak B) :
    a * (volume.real A / peak A) + b * (volume.real B / peak B) ≤
      volume.real C / (a * peak A + b * peak B) := by
  let m := a * peak A + b * peak B
  have hm : 0 < m := by unfold m; positivity
  have f := size_integrable ca hu
  have g := size_integrable cb hv
  rw [size_on_unit ca hu,size_on_unit cb hv,size_eq cc hm,← integral_const_mul,← integral_const_mul,
    ← integral_add (f.const_mul a) (g.const_mul b)]
  have q : IntegrableOn (size C m) (Ioi 0) := by
    let r := max 1 (peak C / m)
    have integ : IntegrableOn (size C m) (Ioc 0 r) :=
      (((size_antitone cc hm).mono Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    refine (integ.union (show IntegrableOn (size C m) (Ioi r) from ?_)).mono_set ?_
    · apply (integrableOn_zero (μ := volume) (s := Ioi r)).congr_fun _ measurableSet_Ioi
      intro t ht
      have z : level C m t = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        exact (show r < t from ht).not_ge ((show t < width C x / m from hx).le.trans
          ((div_le_div_of_nonneg_right (le_csSup (peak_bdd cc) (mem_range_self x)) hm.le).trans (le_max_right _ _)))
      simp [size,z]
    · intro t ht
      exact (le_or_gt t r).elim (fun h => Or.inl ⟨ht,h⟩) Or.inr
  · refine le_trans (setIntegral_mono_on ((f.const_mul a).add (g.const_mul b))
      (size_integrable cc hm) measurableSet_Ioc ?_) (setIntegral_mono_set q
      (.of_forall fun _ => measureReal_nonneg) (.of_forall fun _ h => h.1))
    intro t ht
    rcases ht.2.eq_or_lt with rfl|hlt
    · have h0 (K : Set Plane) (ck : IsCompact K) (hk : 0 < peak K) : size K (peak K) 1 = 0 := by
        have e : level K (peak K) 1 = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
          (not_lt.mpr ((div_le_one hk).mpr (le_csSup (peak_bdd ck) (mem_range_self x)))) hx
        simp [size,e]
      rw [h0 A ca hu,h0 B cb hv,mul_zero,mul_zero,zero_add]
      exact measureReal_nonneg
    exact line ha hb (level_bdd ca hu ht.1.le) (level_bdd cb hv ht.1.le)
      (level_bdd cc hm ht.1.le) (level_ne hu hlt) (level_ne hv hlt)
      (level_cv cc vc hm ht.1.le) (fun _ hx _ hy => level_add ha hb ca cb cc vc h hu hv ht.1.le hx hy)

theorem bm {A B C : Set Plane} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ca : IsCompact A) (cb : IsCompact B) (cc : IsCompact C) (vc : Convex ℝ C)
    (h : ∀ p ∈ A, ∀ q ∈ B, a • p + b • q ∈ C)
    (va : 0 < volume.real A) (vb : volume.real B = 1) :
    (a * Real.sqrt (volume.real A) + b)^2 ≤ volume.real C := by
  have hu := peak_pos ca va
  have hv := peak_pos cb (show 0 < volume.real B by rw [vb];norm_num)
  have hc := (le_div_iff₀ (show 0 < a * peak A + b * peak B by positivity)).mp
    (cavalieri ha hb ca cb cc vc h hu hv)
  rw [vb] at hc
  refine le_trans ?_ hc
  rw [← Real.sq_sqrt va.le,Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp
  nlinarith only [mul_nonneg (mul_pos ha hb).le
    (sq_nonneg (peak A - Real.sqrt (volume.real A) * peak B))]

open scoped Pointwise

theorem scaled_area (K : Set Plane) (r : ℝ) : volume.real (r • K) = r^2 * volume.real K := by
  rw [measureReal_def,Measure.addHaar_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  simp [Plane,Module.finrank_prod,measureReal_def,abs_of_nonneg (sq_nonneg r)]

theorem reflected_area (K : Set Plane) : volume.real (-K) = volume.real K := by
  simpa using scaled_area K (-1)


variable {K : Set Plane} {D : ℝ}

/-! Centralness superlevel regions and the equality case. -/

theorem all_closed {X : Type} [TopologicalSpace X] (hc : IsCompact K)
    (F : X → Plane → Plane) (hf : ∀ q, Continuous (fun x => F x q)) :
    IsClosed {x | ∀ q ∈ K, F x q ∈ K} := by
  simp_rw [ofPred_forall]
  exact isClosed_iInter fun q => isClosed_iInter fun _ => hc.isClosed.preimage (hf q)

theorem compact_region (hc : IsCompact K) (t : ℝ) : IsCompact (centralRegion K t) :=
  hc.inter_right (all_closed hc (fun p q => (1+t) • p - t • q) (by intro; fun_prop))

def profile (t : ℝ) := ((1-t)/(1+t))^2

theorem upper (h : Feasible D K) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    volume.real (centralRegion K t) ≤ profile t := by
  obtain ⟨hc,vc,hk,_⟩ := h
  by_cases hv : 0 < volume.real (centralRegion K t)
  · have hp := ht.1
    have e := bm (show 0 < 1+t by linarith) hp (compact_region hc t) hc.neg hc vc
      (fun p h₁ q h₂ => by
        have h₃ := h₁.2 (-q) h₂
        simpa [sub_eq_add_neg] using h₃) hv ((reflected_area K).trans hk)
    rw [hk] at e
    have hs := Real.sqrt_nonneg (volume.real (centralRegion K t))
    have hb : Real.sqrt (volume.real (centralRegion K t)) ≤ (1-t)/(1+t) := by
      apply (le_div_iff₀' (by linarith : 0 < 1+t)).mpr
      nlinarith
    exact (Real.sq_sqrt hv.le).symm.trans_le (pow_le_pow_left₀ hs hb 2)
  exact (not_lt.mp hv).trans (sq_nonneg _)

theorem symmetric_profile (h : Feasible D K) {c : Plane} (hc : SymmetricAbout K c)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : volume.real (centralRegion K t) = profile t := by
  refine le_antisymm (upper h ht) ?_
  let r := (1-t)/(1+t)
  let v := (1-r) • c
  have ht0 := ht.1
  have ht1 := ht.2
  have hp : 0 < 1+t := by linarith
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr ht1) hp.le
  have hr' : r ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hc' : c ∈ K := by
    obtain ⟨p,hp,_⟩ := h.2.2.2.2
    have hx := h.2.1 hp (hc p hp) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    convert hx using 1
    module
  have inc : (fun z => z + v) '' (r • K) ⊆ centralRegion K t := by
    rintro _ ⟨z,⟨p,hpK,rfl⟩,rfl⟩
    refine ⟨h.2.1 hpK hc' hr (sub_nonneg.mpr hr') (by ring),?_⟩
    intro q hq
    have e : (1+t) • (r • p + v) - t • q = (1-t) • p + t • ((2:ℝ) • c - q) := by
      unfold v
      rw [smul_add,smul_smul,smul_smul,show (1+t)*r=1-t from mul_div_cancel₀ _ hp.ne',
        show (1+t)*(1-r)=2*t by rw [mul_sub,mul_one,show (1+t)*r=1-t from mul_div_cancel₀ _ hp.ne']; ring]
      module
    rw [e]
    exact h.2.1 hpK (hc q hq) (sub_nonneg.mpr ht1) ht0.le (by ring)
  have cmp := measureReal_mono (μ := volume) inc (compact_region h.1 t).measure_lt_top.ne
  have eq : volume.real ((fun z => z + v) '' (r • K)) = volume.real (r • K) := by
    rw [measureReal_def,image_add_right,measure_preimage_add_right]
    rfl
  rw [eq,scaled_area,h.2.2.1,mul_one] at cmp
  exact cmp

theorem profile_integrable : IntegrableOn profile (Ioc 0 1) := by
  have h : ContinuousOn profile (Icc 0 1) := by
    unfold profile
    exact (continuousOn_const.sub continuousOn_id |>.div (continuousOn_const.add continuousOn_id)
      (fun _ hx => by dsimp;linarith [hx.1])).pow 2
  exact (h.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem region_integrable (h : Feasible D K) :
    IntegrableOn (fun t => volume.real (centralRegion K t)) (Ioc 0 1) := by
  have anti : AntitoneOn (fun t => volume.real (centralRegion K t)) (Icc (0:ℝ) 1) := by
    intro t ht u _ hu
    apply measureReal_mono _ (compact_region h.1 t).measure_lt_top.ne
    intro p hp
    refine ⟨hp.1,fun q hq => ?_⟩
    rcases (ht.1.trans hu).eq_or_lt with h0|h0
    · have : t = 0 := by linarith [ht.1]
      simpa [this] using hp.1
    have hl := div_nonneg ht.1 h0.le
    have hr := sub_nonneg.mpr ((div_le_one h0).mpr hu)
    have x := h.2.1 (hp.2 q hq) hp.1 hl hr (by ring)
    rw [smul_sub,smul_smul,smul_smul,div_mul_cancel₀ _ h0.ne',
      show t/u * (1+u) = t/u + t by rw [mul_add,mul_one,div_mul_cancel₀ _ h0.ne']] at x
    convert x using 1
    module
  exact (anti.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self

def optimum := ∫ t in Ioc (0:ℝ) 1, profile t

theorem avg_le (h : Feasible D K) : average K ≤ optimum :=
  setIntegral_mono_on (region_integrable h) profile_integrable measurableSet_Ioc (fun _ ht => upper h ht)

theorem avg_eq (h : Feasible D K) {c : Plane} (hc : SymmetricAbout K c) :
    average K = optimum :=
  setIntegral_congr_fun measurableSet_Ioc (fun _ ht => symmetric_profile h hc ht)


theorem symmetric_of_eq (h : Feasible D K) (e : average K = optimum) :
    ∃ c : Plane, SymmetricAbout K c := by
  let S := (Icc (0:ℝ) 1 ×ˢ K) ∩
    {u : ℝ × Plane | ∀ q ∈ K, (1+u.1) • u.2 - u.1 • q ∈ K}
  have cs : IsCompact S := (isCompact_Icc.prod h.1).inter_right
    (all_closed h.1 (fun (u : ℝ × Plane) q => (1+u.1) • u.2 - u.1 • q) (by intro;fun_prop))
  obtain ⟨p,hp,_⟩ := h.2.2.2.2
  have n : (0,p) ∈ S := ⟨⟨⟨le_rfl,zero_le_one⟩,hp⟩,fun _ _ => by simpa using hp⟩
  obtain ⟨⟨m,c⟩,⟨⟨⟨hm,h1⟩,_⟩,hc⟩,maximal⟩ := cs.exists_isMaxOn ⟨_,n⟩ continuous_fst.continuousOn
  change (0:ℝ) ≤ m at hm
  change m ≤ 1 at h1
  rcases h1.eq_or_lt with rfl|hlt
  · exact ⟨c,fun q hq => by simpa [one_add_one_eq_two] using hc q hq⟩
  have agree : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), volume.real (centralRegion K t) = profile t :=
    (integral_eq_iff_of_ae_le (region_integrable h) profile_integrable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun _ ht => upper h ht))).mp e
  have van : volume (Ioo m 1) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioc).mp agree))
    intro t ht E
    have ht0 : 0 < t := hm.trans_lt ht.1
    have eq := E ⟨ht0,ht.2.le⟩
    have empty : centralRegion K t = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun x hx => ht.1.not_ge
        (maximal (show (t,x) ∈ S from ⟨⟨⟨ht0.le,ht.2.le⟩,hx.1⟩,hx.2⟩))
    have pos : 0 < profile t := by
      unfold profile
      have := sub_pos.mpr ht.2
      positivity
    rw [← eq,empty] at pos
    simp at pos
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at van
  linarith

/-! Any feasible diameter is realized by a centrally symmetric ellipse.
The midpoint differences lie in the disk of half that diameter. -/

def disk (D : ℝ) : Set Plane := {x | 4*(x.1^2+x.2^2) ≤ D}

theorem disk_compact (D : ℝ) : IsCompact (disk D) := by
  let I := Icc (-(D+1)) (D+1)
  apply (isCompact_Icc.prod isCompact_Icc : IsCompact (I ×ˢ I)).of_isClosed_subset
  · exact isClosed_le (by fun_prop) continuous_const
  intro x hx
  change 4*(x.1^2+x.2^2) ≤ D at hx
  change (-(D+1) ≤ x.1 ∧ x.1 ≤ D+1) ∧ (-(D+1) ≤ x.2 ∧ x.2 ≤ D+1)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith [sq_nonneg (x.1+1),sq_nonneg (x.1-1),sq_nonneg (x.2+1),sq_nonneg (x.2-1)]

theorem disk_convex (D : ℝ) : Convex ℝ (disk D) := by
  intro p hp q hq a b ha hb e
  have aux (x y : ℝ) : (a*x + b*y)^2 ≤ a*x^2+b*y^2 := by
    have z := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))
    rw [show b = 1-a by linarith] at z ⊢
    nlinarith
  change 4*(p.1^2+p.2^2) ≤ D at hp
  change 4*(q.1^2+q.2^2) ≤ D at hq
  change 4*((a*p.1+b*q.1)^2+(a*p.2+b*q.2)^2) ≤ D
  nlinarith [aux p.1 q.1,aux p.2 q.2,mul_le_mul_of_nonneg_left hp ha,
    mul_le_mul_of_nonneg_left hq hb,congrArg (fun x => x*D) e]

theorem disk_area (h : Feasible D K) : 1 ≤ volume.real (disk D) := by
  have hx : 0 < volume.real K := by rw [h.2.2.1];norm_num
  have hc : ∀ p ∈ K, ∀ q ∈ -K, (1/2:ℝ) • p + (1/2:ℝ) • q ∈ disk D := by
    intro p hp q hq
    have a := h.2.2.2.1 p hp (-q) hq
    simp only [sqDist, Prod.fst_neg,Prod.snd_neg] at a
    change 4*((1/2*p.1+1/2*q.1)^2+(1/2*p.2+1/2*q.2)^2) ≤ D
    linarith
  have t := bm (by norm_num) (by norm_num) h.1 h.1.neg (disk_compact D) (disk_convex D) hc hx
    ((reflected_area K).trans h.2.2.1)
  norm_num [h.2.2.1] at t
  exact t

def squash (r : ℝ) : Plane →ₗ[ℝ] Plane :=
  LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (r • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))

theorem exists_peer (h : Feasible D K) : ∃ L, Feasible D L ∧ SymmetricAbout L 0 := by
  let r := (volume.real (disk D))⁻¹
  have hv := disk_area h
  have hr : 0 < r := inv_pos.mpr (by linarith)
  have hl : r ≤ 1 := inv_le_one_of_one_le₀ hv
  obtain ⟨x,hx,y,hy,hd⟩ := h.2.2.2.2
  have d0 : 0 ≤ D := hd ▸ (by unfold sqDist; positivity : 0 ≤ sqDist x y)
  refine ⟨squash r '' disk D,⟨(disk_compact D).image (squash r).continuous_of_finiteDimensional,
    (disk_convex D).linear_image _,?_,?_,?_⟩,?_⟩
  · have det : LinearMap.det (squash r) = r := by
      rw [squash,LinearMap.det_prodMap,LinearMap.det_smul]
      simp
    rw [measureReal_def,Measure.addHaar_image_linearMap,det,abs_of_pos hr,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le]
    exact inv_mul_cancel₀ (show volume.real (disk D) ≠ 0 by linarith)
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    change 4*(p.1^2+p.2^2) ≤ D at hp
    change 4*(q.1^2+q.2^2) ≤ D at hq
    change (p.1-q.1)^2 + (r*p.2-r*q.2)^2 ≤ D
    rw [← mul_sub,mul_pow]
    have z := mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le hl (n:=2)) (sq_nonneg (p.2-q.2))
    nlinarith [sq_nonneg (p.1+q.1),sq_nonneg (p.2+q.2)]
  · let p : Plane := (Real.sqrt D / 2,0)
    have hp : p ∈ disk D := by
      change 4*((Real.sqrt D / 2)^2+0^2) ≤ D
      nlinarith [Real.sq_sqrt d0]
    have hn : -p ∈ disk D := by simpa [disk] using hp
    refine ⟨_,mem_image_of_mem _ hp,_,mem_image_of_mem _ hn,?_⟩
    change (Real.sqrt D / 2 - -(Real.sqrt D / 2))^2 + (r*0-r*(-0))^2 = D
    nlinarith [Real.sq_sqrt d0]
  · rintro _ ⟨p,hp,rfl⟩
    refine ⟨-p,by simpa [disk] using hp,?_⟩
    simp

end Centralness
end

open OMA.S_mo_414317 Centralness

theorem OMA.solution : type_of% @OMA.S_mo_414317.main := by
  intro D K h
  constructor
  · intro mx
    obtain ⟨L,hL,s⟩ := exists_peer h
    exact symmetric_of_eq h (le_antisymm (avg_le h) ((avg_eq hL s).symm.trans_le (mx L hL)))
  · rintro ⟨c,hc⟩ L hL
    exact (avg_le hL).trans_eq (avg_eq h hc).symm
