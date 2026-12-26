import OMAReductions.R_topp_2_quadratic_kinetic_voronoi_R1

-- Credit: @damred
-- Source: https://topp.openproblem.net/p2

open OMA.S_topp_2_quadratic_kinetic_voronoi
open Filter Set Topology

noncomputable section

namespace KineticCut

variable {n : ℕ}

def xy (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

def bis (a b : Pt) (u : ℝ) : Pt :=
  xy ((a 0 + b 0) / 2 + u * (b 1 - a 1)) ((a 1 + b 1) / 2 - u * (b 0 - a 0))

def gap (a b p : Pt) : ℝ := dist p b ^ 2 - dist p a ^ 2

def A (M : Motion n) (i j k : Fin n) (t : ℝ) : ℝ :=
  2 * orient (M.pos i t) (M.pos j t) (M.pos k t)

def B (M : Motion n) (i j k : Fin n) (t : ℝ) : ℝ :=
  gap (M.pos i t) (M.pos k t) (bis (M.pos i t) (M.pos j t) 0)

def D (M : Motion n) (i j k : Fin n) (t u : ℝ) : ℝ :=
  A M i j k t * u + B M i j k t

def root (M : Motion n) (i j k : Fin n) (t : ℝ) : ℝ :=
  -(B M i j k t) / A M i j k t

def Clear (M : Motion n) (i j : Fin n) (t u : ℝ) : Prop :=
  ∀ k, 0 ≤ D M i j k t u

def General (M : Motion n) (t : ℝ) : Prop :=
  ∀ i j k, i ≠ j → k ≠ i → k ≠ j → A M i j k t ≠ 0

def Stable (M : Motion n) (t : ℝ) : Prop :=
  ∀ i j k, i ≠ j → k ≠ i → k ≠ j → Clear M i j t (root M i j k t) →
    ∀ l, D M i j l t (root M i j k t) = 0 →
      ∀ᶠ z in 𝓝 t, D M i j l z (root M i j k z) = 0

theorem dist_sq (p q : Pt) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply]

theorem bis_fst (a b : Pt) (u : ℝ) :
    bis a b u 0 = (a 0 + b 0) / 2 + u * (b 1 - a 1) := rfl

theorem bis_snd (a b : Pt) (u : ℝ) :
    bis a b u 1 = (a 1 + b 1) / 2 - u * (b 0 - a 0) := rfl

theorem bis_eq (a b : Pt) (u : ℝ) : dist (bis a b u) a = dist (bis a b u) b := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_sq, bis_fst, bis_snd]
  ring

private theorem pt_ext {p q : Pt} (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) : p = q := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

set_option maxHeartbeats 800000 in
theorem bis_surj {a b p : Pt} (h : a ≠ b) (he : dist p a = dist p b) :
    ∃ u, p = bis a b u := by
  have hs : dist p a ^ 2 = dist p b ^ 2 := congrArg (fun r : ℝ => r ^ 2) he
  rw [dist_sq, dist_sq] at hs
  have hperp : (p 0 - (a 0 + b 0) / 2) * (b 0 - a 0) +
      (p 1 - (a 1 + b 1) / 2) * (b 1 - a 1) = 0 := by
    linear_combination hs / 2
  by_cases hx : b 0 - a 0 = 0
  · have hy : b 1 - a 1 ≠ 0 := by
      intro hy
      exact h (pt_ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
    let u := (p 0 - (a 0 + b 0) / 2) / (b 1 - a 1)
    have hu : u * (b 1 - a 1) = p 0 - (a 0 + b 0) / 2 := div_mul_cancel₀ _ hy
    refine ⟨u, pt_ext ?_ ?_⟩
    · rw [bis_fst, hu]
      ring
    · rw [bis_snd]
      apply mul_right_cancel₀ hy
      linear_combination hperp + (b 0 - a 0) * hu
  · let u := ((a 1 + b 1) / 2 - p 1) / (b 0 - a 0)
    have hu : u * (b 0 - a 0) = (a 1 + b 1) / 2 - p 1 := div_mul_cancel₀ _ hx
    refine ⟨u, pt_ext ?_ ?_⟩
    · rw [bis_fst]
      apply mul_right_cancel₀ hx
      linear_combination hperp - (b 1 - a 1) * hu
    · rw [bis_snd, hu]
      ring

set_option maxHeartbeats 800000 in
theorem D_eq (M : Motion n) (i j k : Fin n) (t u : ℝ) :
    D M i j k t u = gap (M.pos i t) (M.pos k t) (bis (M.pos i t) (M.pos j t) u) := by
  simp only [D, A, B, gap, dist_sq, bis_fst, bis_snd, orient]
  ring

theorem D_self (M : Motion n) (i j : Fin n) (t u : ℝ) : D M i j i t u = 0 := by
  rw [D_eq, gap, sub_self]

theorem D_other (M : Motion n) (i j : Fin n) (t u : ℝ) : D M i j j t u = 0 := by
  rw [D_eq, gap, bis_eq, sub_self]

theorem cont_A (M : Motion n) (i j k : Fin n) : Continuous (A M i j k) := by
  unfold A orient Motion.pos
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fun_prop

set_option maxHeartbeats 800000 in
theorem cont_B (M : Motion n) (i j k : Fin n) : Continuous (B M i j k) := by
  unfold B gap
  simp only [dist_sq, bis_fst, bis_snd, Motion.pos, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  fun_prop

theorem gap_eq_zero (a b p : Pt) : gap a b p = 0 ↔ dist p b = dist p a := by
  rw [gap, sub_eq_zero]
  exact sq_eq_sq₀ dist_nonneg dist_nonneg

theorem gap_pos (a b p : Pt) : 0 < gap a b p ↔ dist p a < dist p b := by
  rw [gap, sub_pos]
  exact sq_lt_sq₀ dist_nonneg dist_nonneg

theorem equi_iff (M : Motion n) (i j : Fin n) (s : Finset (Fin n)) (hi : i ∈ s)
    (t u : ℝ) :
    Equidistant M t s (bis (M.pos i t) (M.pos j t) u) ↔
      (∀ k ∈ s, D M i j k t u = 0) ∧ (∀ k ∉ s, 0 < D M i j k t u) := by
  simp only [D_eq, gap_eq_zero, gap_pos]
  constructor
  · rintro ⟨r, hr, hlt⟩
    exact ⟨fun k hk => (hr k hk).trans (hr i hi).symm,
      fun k hk => (hr i hi).trans_lt (hlt k hk)⟩
  · rintro ⟨hr, hlt⟩
    exact ⟨dist (bis (M.pos i t) (M.pos j t) u) (M.pos i t), hr, hlt⟩

theorem face_iff (M : Motion n) (t : ℝ) (hp : Generic M)
    (s : Finset (Fin n)) (i j : Fin n) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    Face M t s ↔ ∃ u, (∀ k ∈ s, D M i j k t u = 0) ∧ (∀ k ∉ s, 0 < D M i j k t u) := by
  constructor
  · rintro ⟨_, p, r, hr, hlt⟩
    obtain ⟨u, rfl⟩ := bis_surj (hp.1 t i j hij) ((hr i hi).trans (hr j hj).symm)
    exact ⟨u, (equi_iff M i j s hi t u).mp ⟨r, hr, hlt⟩⟩
  · rintro ⟨u, hu⟩
    exact ⟨⟨i, hi⟩, bis (M.pos i t) (M.pos j t) u, (equi_iff M i j s hi t u).mpr hu⟩

/- Three or more required sites determine a point on the bisector. At that
point strict signs persist by continuity, and zeros on a clear circle persist
by stability. In the two-site case the remaining inequalities are open rays.
An empty intersection has a certificate given by the tightest opposing rays. -/

private theorem lc_pos {f : ℝ → ℝ} {t : ℝ} (hf : ContinuousAt f t) (h : 0 < f t) :
    ∀ᶠ z in 𝓝 t, 0 < f z :=
  (show Tendsto f (𝓝 t) (𝓝 (f t)) from hf).eventually
    (show ∀ᶠ y in 𝓝 (f t), 0 < y from Ioi_mem_nhds h)

private theorem lc_neg {f : ℝ → ℝ} {t : ℝ} (hf : ContinuousAt f t) (h : f t < 0) :
    ∀ᶠ z in 𝓝 t, f z < 0 :=
  (show Tendsto f (𝓝 t) (𝓝 (f t)) from hf).eventually
    (show ∀ᶠ y in 𝓝 (f t), y < 0 from Iio_mem_nhds h)

private theorem lc_root (M : Motion n) (i j k : Fin n) (t : ℝ)
    (ha : A M i j k t ≠ 0) : ContinuousAt (root M i j k) t :=
  ((cont_B M i j k).neg.continuousAt).div (cont_A M i j k).continuousAt ha

private theorem lc_dcont (M : Motion n) (i j k : Fin n) {t : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousAt u t) : ContinuousAt (fun z => D M i j k z (u z)) t :=
  ((cont_A M i j k).continuousAt.mul hu).add (cont_B M i j k).continuousAt

private theorem lc_factor (M : Motion n) (i j k : Fin n) (t u : ℝ)
    (ha : A M i j k t ≠ 0) :
    D M i j k t u = A M i j k t * (u - root M i j k t) := by
  rw [D, mul_sub, mul_comm (A M i j k t) (root M i j k t), root,
    div_mul_cancel₀ _ ha, sub_neg_eq_add]

private def lc_good (M : Motion n) (i j : Fin n) (s : Finset (Fin n)) (t u : ℝ) : Prop :=
  (∀ k ∈ s, D M i j k t u = 0) ∧ (∀ k ∉ s, 0 < D M i j k t u)

private theorem lc_clear {M : Motion n} {i j : Fin n} {s : Finset (Fin n)} {t u : ℝ}
    (h : lc_good M i j s t u) : Clear M i j t u := by
  intro l
  by_cases hl : l ∈ s
  · exact (h.1 l hl).ge
  · exact (h.2 l hl).le

private theorem lc_pattern (M : Motion n) (t : ℝ) (hs : Stable M t)
    (i j k : Fin n) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (ha : A M i j k t ≠ 0) (s : Finset (Fin n)) :
    ∀ᶠ z in 𝓝 t, lc_good M i j s z (root M i j k z) ↔
      lc_good M i j s t (root M i j k t) := by
  have hc (l : Fin n) := lc_dcont M i j l (lc_root M i j k t ha)
  by_cases h : Clear M i j t (root M i j k t)
  · have ev : ∀ᶠ z in 𝓝 t, ∀ l,
        (D M i j l z (root M i j k z) = 0 ↔ D M i j l t (root M i j k t) = 0) ∧
        (0 < D M i j l z (root M i j k z) ↔ 0 < D M i j l t (root M i j k t)) := by
      apply Filter.eventually_all.mpr
      intro l
      rcases (h l).eq_or_lt with he | hp
      · filter_upwards [hs i j k hij hki hkj h l he.symm] with z hz
        simp [hz, he.symm]
      · filter_upwards [lc_pos (hc l) hp] with z hz
        exact ⟨iff_of_false hz.ne' hp.ne', iff_of_true hz hp⟩
    filter_upwards [ev] with z hz
    exact ⟨fun g => ⟨fun l hl => (hz l).1.mp (g.1 l hl),
      fun l hl => (hz l).2.mp (g.2 l hl)⟩,
      fun g => ⟨fun l hl => (hz l).1.mpr (g.1 l hl),
      fun l hl => (hz l).2.mpr (g.2 l hl)⟩⟩
  · unfold Clear at h
    obtain ⟨l, hl⟩ := Classical.not_forall.mp h
    filter_upwards [lc_neg (hc l) (lt_of_not_ge hl)] with z hz
    exact iff_of_false (fun g => (not_le_of_gt hz) (lc_clear g l))
      (fun g => hl (lc_clear g l))

private theorem lc_at_root (M : Motion n) (z : ℝ) (hp : Generic M)
    (s : Finset (Fin n)) (i j k : Fin n) (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) (hk : k ∈ s) (ha : A M i j k z ≠ 0) :
    Face M z s ↔ lc_good M i j s z (root M i j k z) := by
  rw [face_iff M z hp s i j hi hj hij]
  constructor
  · rintro ⟨u, h, h'⟩
    have hu : u = root M i j k z := by
      have he := h k hk
      rw [lc_factor M i j k z u ha] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ha)
    rw [← hu]
    exact ⟨h, h'⟩
  · exact fun g => ⟨_, g.1, g.2⟩

/- The lower endpoint either strictly violates an upper bound or coincides
with it at a clear point. Only the latter case uses stability later. -/
set_option maxHeartbeats 900000 in
private theorem lc_blocked (M : Motion n) (i j : Fin n) (t : ℝ) (s : Finset (Fin n))
    (hne : ∀ k ∉ s, A M i j k t ≠ 0)
    (hfix : ∀ u, ∀ k ∈ s, D M i j k t u = 0)
    (hno : ¬ ∃ u, ∀ k ∉ s, 0 < D M i j k t u) :
    ∃ k ∉ s, ∃ l ∉ s, 0 < A M i j k t ∧ A M i j l t < 0 ∧
      (D M i j l t (root M i j k t) < 0 ∨
        (D M i j l t (root M i j k t) = 0 ∧ Clear M i j t (root M i j k t))) := by
  let P := Finset.univ.filter (fun k : Fin n => k ∉ s ∧ 0 < A M i j k t)
  let N := Finset.univ.filter (fun k : Fin n => k ∉ s ∧ A M i j k t < 0)
  have pmem (k : Fin n) (hk : k ∉ s) (h : 0 < A M i j k t) : k ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, h⟩
  have nmem (k : Fin n) (hk : k ∉ s) (h : A M i j k t < 0) : k ∈ N :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, h⟩
  have test (u : ℝ) (lo : ∀ k ∈ P, root M i j k t < u)
      (up : ∀ k ∈ N, u < root M i j k t) : False := by
    apply hno
    refine ⟨u, ?_⟩
    intro k hk
    rw [lc_factor M i j k t u (hne k hk)]
    rcases lt_or_gt_of_ne (hne k hk) with hn | hp
    · exact mul_pos_of_neg_of_neg hn (sub_neg.mpr (up k (nmem k hk hn)))
    · exact mul_pos hp (sub_pos.mpr (lo k (pmem k hk hp)))
  by_cases hP : P.Nonempty
  · obtain ⟨k, hk, hmax⟩ := P.exists_max_image (fun k => root M i j k t) hP
    by_cases hN : N.Nonempty
    · obtain ⟨l, hl, hmin⟩ := N.exists_min_image (fun l => root M i j l t) hN
      have hle : root M i j l t ≤ root M i j k t := by
        apply le_of_not_gt
        intro hlt
        exact test ((root M i j k t + root M i j l t) / 2)
          (fun m hm => lt_of_le_of_lt (hmax m hm) (by linarith only [hlt]))
          (fun m hm => lt_of_lt_of_le (by linarith only [hlt]) (hmin m hm))
      have hkp : k ∉ s ∧ 0 < A M i j k t := (Finset.mem_filter.mp hk).2
      have hln : l ∉ s ∧ A M i j l t < 0 := (Finset.mem_filter.mp hl).2
      refine ⟨k, hkp.1, l, hln.1, hkp.2, hln.2, ?_⟩
      rcases hle.eq_or_lt with he | hlt
      · right
        constructor
        · rw [lc_factor M i j l t _ hln.2.ne, he, sub_self, mul_zero]
        · intro m
          by_cases hm : m ∈ s
          · exact (hfix _ m hm).ge
          rw [lc_factor M i j m t _ (hne m hm)]
          rcases lt_or_gt_of_ne (hne m hm) with hn | hp
          · exact mul_nonneg_of_nonpos_of_nonpos hn.le
              (sub_nonpos.mpr (he.ge.trans (hmin m (nmem m hm hn))))
          · exact mul_nonneg hp.le (sub_nonneg.mpr (hmax m (pmem m hm hp)))
      · left
        rw [lc_factor M i j l t _ hln.2.ne]
        exact mul_neg_of_neg_of_pos hln.2 (sub_pos.mpr hlt)
    · exact (test (root M i j k t + 1)
        (fun m hm => lt_of_le_of_lt (hmax m hm) (by linarith))
        (fun m hm => (hN ⟨m, hm⟩).elim)).elim
  · have noP (u : ℝ) : ∀ k ∈ P, root M i j k t < u :=
      fun k hk => (hP ⟨k, hk⟩).elim
    by_cases hN : N.Nonempty
    · obtain ⟨l, _, hmin⟩ := N.exists_min_image (fun l => root M i j l t) hN
      exact (test (root M i j l t - 1) (noP _)
        (fun m hm => lt_of_lt_of_le (by linarith) (hmin m hm))).elim
    · exact (test 0 (noP 0) (fun m hm => (hN ⟨m, hm⟩).elim)).elim

private theorem lc_conflict (M : Motion n) (i j k l : Fin n) (z : ℝ)
    (hk : 0 < A M i j k z) (hl : A M i j l z < 0)
    (hd : D M i j l z (root M i j k z) ≤ 0) (u : ℝ)
    (hk' : 0 < D M i j k z u) (hl' : 0 < D M i j l z u) : False := by
  rw [lc_factor M i j k z u hk.ne'] at hk'
  have hu : root M i j k z < u := by
    apply lt_of_not_ge
    intro hle
    exact (not_le_of_gt hk') (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr hle))
  have hmu := mul_lt_mul_of_neg_left hu hl
  unfold D at hd hl'
  linarith only [hd, hl', hmu]

set_option maxHeartbeats 900000 in
private theorem lc_pair (M : Motion n) (t : ℝ) (hg : General M t)
    (hs : Stable M t) (hp : Generic M) (s : Finset (Fin n)) (i j : Fin n)
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hpair : ∀ k ∈ s, k = i ∨ k = j) :
    ∀ᶠ z in 𝓝 t, Face M z s ↔ Face M t s := by
  have fixD (z u : ℝ) : ∀ k ∈ s, D M i j k z u = 0 := by
    intro k hk
    rcases hpair k hk with h | h
    · rw [h]; exact D_self M i j z u
    · rw [h]; exact D_other M i j z u
  have outside (k : Fin n) (hk : k ∉ s) : k ≠ i ∧ k ≠ j := by
    exact ⟨fun h => hk (h.symm ▸ hi), fun h => hk (h.symm ▸ hj)⟩
  have hne (k : Fin n) (hk : k ∉ s) : A M i j k t ≠ 0 :=
    hg i j k hij (outside k hk).1 (outside k hk).2
  by_cases h : Face M t s
  · obtain ⟨u, _, hout⟩ := (face_iff M t hp s i j hi hj hij).mp h
    have ev : ∀ᶠ z in 𝓝 t, ∀ k ∉ s, 0 < D M i j k z u := by
      apply Filter.eventually_all.mpr
      intro k
      by_cases hk : k ∈ s
      · exact Filter.Eventually.of_forall fun _ h' => (h' hk).elim
      · have hc : ContinuousAt (fun z => D M i j k z u) t :=
          lc_dcont M i j k (u := fun _ => u) continuousAt_const
        filter_upwards [lc_pos hc (hout k hk)] with z hz
        exact fun _ => hz
    filter_upwards [ev] with z hz
    exact iff_of_true ((face_iff M z hp s i j hi hj hij).mpr ⟨u, fixD z u, hz⟩) h
  · have no : ¬ ∃ u, ∀ k ∉ s, 0 < D M i j k t u := by
      rintro ⟨u, hu⟩
      exact h ((face_iff M t hp s i j hi hj hij).mpr ⟨u, fixD t u, hu⟩)
    obtain ⟨k, hk, l, hl, hpos, hneg, hc⟩ := lc_blocked M i j t s hne (fixD t) no
    have ev : ∀ᶠ z in 𝓝 t, D M i j l z (root M i j k z) ≤ 0 := by
      rcases hc with hlt | ⟨he, hclear⟩
      · have hc' := lc_dcont M i j l (lc_root M i j k t hpos.ne')
        filter_upwards [lc_neg hc' hlt] with z hz
        exact hz.le
      · filter_upwards [hs i j k hij (outside k hk).1 (outside k hk).2 hclear l he] with z hz
        exact hz.le
    filter_upwards [ev, lc_pos (cont_A M i j k).continuousAt hpos,
      lc_neg (cont_A M i j l).continuousAt hneg] with z hd hkp hln
    refine iff_of_false ?_ h
    intro hz
    obtain ⟨u, _, hout⟩ := (face_iff M z hp s i j hi hj hij).mp hz
    exact lc_conflict M i j k l z hkp hln hd u (hout k hk) (hout l hl)

theorem faces_local (M : Motion n) (t : ℝ) (hg : General M t) (hs : Stable M t)
    (hp : Generic M) (s : Finset (Fin n)) (i j : Fin n) (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) : ∀ᶠ z in 𝓝 t, Face M z s ↔ Face M t s := by
  by_cases hex : ∃ k ∈ s, k ≠ i ∧ k ≠ j
  · obtain ⟨k, hk, hki, hkj⟩ := hex
    have ha := hg i j k hij hki hkj
    have ev : ∀ᶠ z in 𝓝 t, A M i j k z ≠ 0 := by
      rcases lt_or_gt_of_ne ha with hn | hp'
      · filter_upwards [lc_neg (cont_A M i j k).continuousAt hn] with z hz
        exact hz.ne
      · filter_upwards [lc_pos (cont_A M i j k).continuousAt hp'] with z hz
        exact hz.ne'
    filter_upwards [ev, lc_pattern M t hs i j k hij hki hkj ha s] with z hz he
    exact (lc_at_root M z hp s i j k hi hj hij hk hz).trans
      (he.trans (lc_at_root M t hp s i j k hi hj hij hk ha).symm)
  · apply lc_pair M t hg hs hp s i j hi hj hij
    intro k hk
    by_cases h : k = i
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction fun h' => hex ⟨k, hk, h, h'⟩)

/- With two sites moving together, the orientation determinant of a third
site varies affinely. At a crossing its slope must be nonzero. -/
private def cl_slope (M : Motion n) (i j k : Fin n) : ℝ :=
  (M.a j 0 - M.a i 0) * (M.v k 1 - M.v i 1) -
  (M.a j 1 - M.a i 1) * (M.v k 0 - M.v i 0)

private theorem cl_affine (M : Motion n) (i j k : Fin n) (hv : M.v j = M.v i)
    (t : ℝ) :
    orient (M.pos i t) (M.pos j t) (M.pos k t) =
      orient (M.a i) (M.a j) (M.a k) + t * cl_slope M i j k := by
  simp only [orient, Motion.pos, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    hv, cl_slope]
  ring

private theorem cl_slope_ne (M : Motion n) (hp : Generic M) (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hv : M.v j = M.v i)
    (t : ℝ) (hz : orient (M.pos i t) (M.pos j t) (M.pos k t) = 0) :
    cl_slope M i j k ≠ 0 := by
  intro hs
  obtain ⟨r, hr, hc⟩ := hp.2.1 i j k hij hik hjk t hz
  have hall (s : ℝ) : orient (M.pos i s) (M.pos j s) (M.pos k s) = 0 := by
    rw [cl_affine M i j k hv s, hs, mul_zero, add_zero]
    rw [cl_affine M i j k hv t, hs, mul_zero, add_zero] at hz
    exact hz
  have bad := hc (t - r / 2) ⟨by linarith only [hr], by linarith only [hr]⟩
    (t + r / 2) ⟨by linarith only [hr], by linarith only [hr]⟩
  simpa only [hall, zero_mul, lt_self_iff_false] using bad

private theorem cl_cycle (a b c : Pt) : orient b c a = orient a b c := by
  unfold orient
  ring

set_option maxHeartbeats 800000 in
theorem col_count (M : Motion n) (hp : Generic M) (e : Fin n) (w : Pt)
    (hv : ∀ i, i ≠ e → M.v i = w) :
    {t : ℝ | ¬ General M t}.encard ≤ ((n ^ 2 : ℕ) : ℕ∞) := by
  let f : Fin n × Fin n → ℝ := fun q =>
    -orient (M.a q.1) (M.a q.2) (M.a e) / cl_slope M q.1 q.2 e
  have cover : {t : ℝ | ¬ General M t} ⊆ f '' Set.univ := by
    intro t ht
    change ¬ General M t at ht
    have aux (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
        (hie : i ≠ e) (hje : j ≠ e)
        (hz : orient (M.pos i t) (M.pos j t) (M.pos k t) = 0) :
        t ∈ f '' Set.univ := by
      have hvel : M.v j = M.v i := (hv j hje).trans (hv i hie).symm
      have hs := cl_slope_ne M hp i j k hij hik hjk hvel t hz
      have hke : k = e := by
        by_contra hk
        apply hs
        simp [cl_slope, hv k hk, hv i hie]
      subst k
      refine ⟨(i, j), Set.mem_univ _, ?_⟩
      change -orient (M.a i) (M.a j) (M.a e) / cl_slope M i j e = t
      rw [div_eq_iff hs]
      rw [cl_affine M i j e hvel t] at hz
      linarith only [hz]
    by_contra hn
    apply ht
    intro i j k hij hki hkj ha
    apply hn
    unfold A at ha
    have ho := (mul_eq_zero.mp ha).resolve_left two_ne_zero
    by_cases hie : i = e
    · subst i
      apply aux j k e hkj.symm hij.symm hki hij.symm hki
      exact (cl_cycle (M.pos e t) (M.pos j t) (M.pos k t)).trans ho
    by_cases hje : j = e
    · subst j
      apply aux k i e hki hkj hij hkj hij
      exact (cl_cycle (M.pos k t) (M.pos i t) (M.pos e t)).symm.trans ho
    exact aux i j k hij hki.symm hkj.symm hie hje ho
  calc
    _ ≤ (f '' Set.univ).encard := Set.encard_le_encard cover
    _ ≤ (Set.univ : Set (Fin n × Fin n)).encard := Set.encard_image_le f _
    _ = ((n ^ 2 : ℕ) : ℕ∞) := by
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod,
        Fintype.card_fin, pow_two]

/- In the translating frame, fix an oriented pair i,j of stationary sites.
Along its bisector, clearance from the remaining stationary sites is an
intersection of half-lines. Only one lower endpoint is possible. Reversing
the pair lets us handle upper endpoints using the very same bound. -/

private def LowerEnd (M : Motion n) (e i j : Fin n) (u : ℝ) : Prop :=
  (∀ h, h ≠ e → 0 ≤ D M i j h 0 u) ∧
  ∃ k, k ≠ e ∧ 0 < A M i j k 0 ∧ D M i j k 0 u = 0

private theorem lower_le {M : Motion n} {e i j : Fin n} {u v : ℝ}
    (hu : LowerEnd M e i j u) (hv : LowerEnd M e i j v) : u ≤ v := by
  obtain ⟨k, hk, ha, he⟩ := hu.2
  have hd := hv.1 k hk
  unfold D at hd he
  exact le_of_mul_le_mul_left (by linarith only [hd, he] :
    A M i j k 0 * u ≤ A M i j k 0 * v) ha

private def Hit (M : Motion n) (e : Fin n) (w : Pt) (i j : Fin n) (t : ℝ) : Prop :=
  M.v e ≠ w ∧ ∃ u, LowerEnd M e i j u ∧
    gap (M.a i) (M.a e + t • (M.v e - w)) (bis (M.a i) (M.a j) u) = 0

private theorem speed_sq {d : Pt} (hn : d ≠ 0) : 0 < d 0 ^ 2 + d 1 ^ 2 := by
  have h : 0 < dist d 0 := dist_pos.mpr hn
  have hsq := pow_pos h 2
  simpa only [dist_sq, PiLp.zero_apply, sub_zero] using hsq

set_option maxHeartbeats 1000000 in
private theorem hit_line {p a b d : Pt} {s t : ℝ}
    (hs : gap a (b + s • d) p = 0) (ht : gap a (b + t • d) p = 0) (hne : t ≠ s) :
    (d 0 ^ 2 + d 1 ^ 2) * (t + s) =
      2 * ((p 0 - b 0) * d 0 + (p 1 - b 1) * d 1) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  simp only [gap, dist_sq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hs ht
  linear_combination ht - hs

private theorem two_hits (M : Motion n) (e : Fin n) (w : Pt) (i j : Fin n) :
    ∃ a b : ℝ, ∀ t, Hit M e w i j t → t = a ∨ t = b := by
  classical
  by_cases anyHit : ∃ t, Hit M e w i j t
  · obtain ⟨a, hne, u, hu, ha⟩ := anyHit
    let d := M.v e - w
    let p := bis (M.a i) (M.a j) u
    let c := d 0 ^ 2 + d 1 ^ 2
    let b := 2 * ((p 0 - M.a e 0) * d 0 + (p 1 - M.a e 1) * d 1)
    have hc : 0 < c := speed_sq (sub_ne_zero.mpr hne)
    refine ⟨a, b / c - a, ?_⟩
    rintro t ⟨_, v, hv, ht⟩
    have huv := le_antisymm (lower_le hu hv) (lower_le hv hu)
    subst v
    by_cases h : t = a
    · exact Or.inl h
    · right
      have hh : c * (t + a) = b := hit_line ha ht h
      exact eq_sub_iff_add_eq.mpr ((eq_div_iff hc.ne').mpr ((mul_comm _ _).trans hh))
  · exact ⟨0, 0, fun t h => (anyHit ⟨t, h⟩).elim⟩

private theorem fixed_A (M : Motion n) (i j k : Fin n) (w : Pt)
    (hi : M.v i = w) (hj : M.v j = w) (hk : M.v k = w) (t : ℝ) :
    A M i j k t = A M i j k 0 := by
  simp only [A, orient, Motion.pos, hi, hj, hk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
private theorem fixed_B (M : Motion n) (i j k : Fin n) (w : Pt)
    (hi : M.v i = w) (hj : M.v j = w) (hk : M.v k = w) (t : ℝ) :
    B M i j k t = B M i j k 0 := by
  simp only [B, gap, dist_sq, bis_fst, bis_snd, Motion.pos, hi, hj, hk,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem fixed_zero (M : Motion n) (i j k l : Fin n) (w : Pt)
    (hi : M.v i = w) (hj : M.v j = w) (hk : M.v k = w) (hl : M.v l = w)
    (t : ℝ) (hz : D M i j l t (root M i j k t) = 0) :
    ∀ᶠ z in 𝓝 t, D M i j l z (root M i j k z) = 0 := by
  apply Eventually.of_forall
  intro z
  unfold D root at hz ⊢
  rw [fixed_A M i j l w hi hj hl t, fixed_B M i j l w hi hj hl t,
    fixed_B M i j k w hi hj hk t, fixed_A M i j k w hi hj hk t] at hz
  rw [fixed_A M i j l w hi hj hl z, fixed_B M i j l w hi hj hl z,
    fixed_B M i j k w hi hj hk z, fixed_A M i j k w hi hj hk z]
  exact hz

private theorem fixed_dist (M : Motion n) (i : Fin n) (w : Pt) (hi : M.v i = w)
    (t : ℝ) (p : Pt) : dist (p - t • w) (M.a i) = dist p (M.pos i t) := by
  rw [Motion.pos, hi, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

private theorem mobile_dist (M : Motion n) (e : Fin n) (w : Pt) (t : ℝ) (p : Pt) :
    dist (p - t • w) (M.a e + t • (M.v e - w)) = dist p (M.pos e t) := by
  rw [Motion.pos, smul_sub, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

private theorem mark_lower (M : Motion n) (hp : Generic M)
    (e : Fin n) (w : Pt) (hv : ∀ i, i ≠ e → M.v i = w) (hne : M.v e ≠ w)
    (t : ℝ) (p : Pt) (r : ℝ) (hmin : ∀ a, r ≤ dist p (M.pos a t))
    (he : dist p (M.pos e t) = r)
    (i j k : Fin n) (hi : i ≠ e) (hj : j ≠ e) (hk : k ≠ e) (hij : i ≠ j)
    (di : dist p (M.pos i t) = r) (dj : dist p (M.pos j t) = r)
    (dk : dist p (M.pos k t) = r) (ha : 0 < A M i j k 0) : Hit M e w i j t := by
  let q := p - t • w
  have ds (l : Fin n) (hl : l ≠ e) : dist q (M.a l) = dist p (M.pos l t) :=
    fixed_dist M l w (hv l hl) t p
  have di' := (ds i hi).trans di
  have dj' := (ds j hj).trans dj
  have hij' : M.a i ≠ M.a j := by simpa [Motion.pos] using hp.1 0 i j hij
  obtain ⟨u, hu⟩ := bis_surj hij' (di'.trans dj'.symm)
  have heq (l : Fin n) : D M i j l 0 u = gap (M.a i) (M.a l) q := by
    rw [D_eq, hu]
    simp [Motion.pos]
  refine ⟨hne, u, ⟨?_, k, hk, ha, ?_⟩, ?_⟩
  · intro l hl
    have hle : dist q (M.a i) ≤ dist q (M.a l) := by rw [di', ds l hl]; exact hmin l
    rw [heq, gap, sub_nonneg]
    exact pow_le_pow_left₀ dist_nonneg hle 2
  · rw [heq, gap_eq_zero, di', ds k hk, dk]
  · rw [gap_eq_zero, ← hu, di']
    exact (mobile_dist M e w t p).trans he

private theorem mark_pair (M : Motion n) (hp : Generic M)
    (e : Fin n) (w : Pt) (hv : ∀ i, i ≠ e → M.v i = w) (hne : M.v e ≠ w)
    (t : ℝ) (hg : General M t)
    (p : Pt) (r : ℝ) (hmin : ∀ a, r ≤ dist p (M.pos a t))
    (he : dist p (M.pos e t) = r)
    (i j k : Fin n) (hi : i ≠ e) (hj : j ≠ e) (hk : k ≠ e)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (di : dist p (M.pos i t) = r) (dj : dist p (M.pos j t) = r)
    (dk : dist p (M.pos k t) = r) : ∃ i j, Hit M e w i j t := by
  have ha := hg i j k hij hki hkj
  rw [fixed_A M i j k w (hv i hi) (hv j hj) (hv k hk) t] at ha
  rcases lt_or_gt_of_ne ha with neg | pos
  · have hs : A M j i k 0 = -A M i j k 0 := by unfold A orient; ring
    exact ⟨j, i, mark_lower M hp e w hv hne t p r hmin he j i k hj hi hk hij.symm
      dj di dk (by rw [hs]; exact neg_pos.mpr neg)⟩
  · exact ⟨i, j, mark_lower M hp e w hv hne t p r hmin he i j k hi hj hk hij di dj dk pos⟩

private theorem root_event (M : Motion n) (t : ℝ) (i j k : Fin n)
    (ha : A M i j k t ≠ 0) : ∀ᶠ z in 𝓝 t, D M i j k z (root M i j k z) = 0 := by
  have he : ∀ᶠ z in 𝓝 t, A M i j k z ≠ 0 := by
    rcases lt_or_gt_of_ne ha with h | h
    · exact (lc_neg (cont_A M i j k).continuousAt h).mono fun _ hz => hz.ne
    · exact (lc_pos (cont_A M i j k).continuousAt h).mono fun _ hz => hz.ne'
  filter_upwards [he] with z hz
  rw [lc_factor M i j k z _ hz, sub_self, mul_zero]

/- Away from collinearity, failure of stability gives a clear circle
through four distinct sites. Stationary ties persist under translation,
so the exceptional site must lie on the circle. -/
set_option maxHeartbeats 1300000 in
private theorem record_hit (M : Motion n) (hp : Generic M)
    (e : Fin n) (w : Pt) (hv : ∀ i, i ≠ e → M.v i = w)
    (t : ℝ) (hg : General M t) (hn : ¬ Stable M t) : ∃ i j, Hit M e w i j t := by
  by_contra absent
  apply hn
  intro i j k hij hki hkj hc l hl
  have ha := hg i j k hij hki hkj
  by_cases hli : l = i
  · subst l
    exact Eventually.of_forall fun z => D_self M i j z _
  by_cases hlj : l = j
  · subst l
    exact Eventually.of_forall fun z => D_other M i j z _
  by_cases hlk : l = k
  · subst l
    exact root_event M t i j k ha
  by_cases hall : M.v e = w
  · have allv (a : Fin n) : M.v a = w := by
      by_cases h : a = e
      · exact h.symm ▸ hall
      · exact hv a h
    exact fixed_zero M i j k l w (allv i) (allv j) (allv k) (allv l) t hl
  let u := root M i j k t
  let p := bis (M.pos i t) (M.pos j t) u
  let r := dist p (M.pos i t)
  have heq (a : Fin n) (h : D M i j a t u = 0) : dist p (M.pos a t) = r := by
    rw [D_eq, gap_eq_zero] at h
    exact h
  have hmin (a : Fin n) : r ≤ dist p (M.pos a t) := by
    have hh := hc a
    rw [D_eq, gap, sub_nonneg] at hh
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hh
  have di : dist p (M.pos i t) = r := rfl
  have dj := heq j (D_other M i j t u)
  have dk := heq k (by rw [lc_factor M i j k t u ha]; unfold u; rw [sub_self, mul_zero])
  have dl := heq l hl
  have charge := mark_pair M hp e w hv hall t hg p r hmin
  by_cases hi : i = e
  · subst i
    exact (absent (charge di j k l hij.symm hki hli hkj.symm hlj hlk dj dk dl)).elim
  by_cases hj : j = e
  · subst j
    exact (absent (charge dj i k l hi hkj hlj hki.symm hli hlk di dk dl)).elim
  by_cases hk : k = e
  · subst k
    exact (absent (charge dk i j l hi hj hlk hij hli hlj di dj dl)).elim
  by_cases hle : l = e
  · subst l
    exact (absent (charge dl i j k hi hj hk hij hki hkj di dj dk)).elim
  exact fixed_zero M i j k l w (hv i hi) (hv j hj) (hv k hk) (hv l hle) t hl

theorem circle_count (M : Motion n) (hp : Generic M) (e : Fin n) (w : Pt)
    (hv : ∀ i, i ≠ e → M.v i = w) :
    {t : ℝ | General M t ∧ ¬ Stable M t}.encard ≤ ((2 * n ^ 2 : ℕ) : ℕ∞) := by
  classical
  choose a b hab using two_hits M e w
  let f : Fin n × Fin n → ℝ := fun ij => a ij.1 ij.2
  let g : Fin n × Fin n → ℝ := fun ij => b ij.1 ij.2
  have cover : {t : ℝ | General M t ∧ ¬ Stable M t} ⊆ f '' Set.univ ∪ g '' Set.univ := by
    intro t ht
    obtain ⟨i, j, h⟩ := record_hit M hp e w hv t ht.1 ht.2
    rcases hab i j t h with he | he
    · exact Or.inl ⟨(i,j), Set.mem_univ _, he.symm⟩
    · exact Or.inr ⟨(i,j), Set.mem_univ _, he.symm⟩
  have size : (Set.univ : Set (Fin n × Fin n)).encard = ((n ^ 2 : ℕ) : ℕ∞) := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod,
      Fintype.card_fin, pow_two]
  calc
    _ ≤ (f '' Set.univ ∪ g '' Set.univ).encard := Set.encard_le_encard cover
    _ ≤ (f '' Set.univ).encard + (g '' Set.univ).encard := Set.encard_union_le _ _
    _ ≤ ((n ^ 2 : ℕ) : ℕ∞) + ((n ^ 2 : ℕ) : ℕ∞) :=
      add_le_add ((Set.encard_image_le f _).trans size.le)
        ((Set.encard_image_le g _).trans size.le)
    _ = ((2 * n ^ 2 : ℕ) : ℕ∞) := by rw [two_mul, Nat.cast_add]

/- A point far enough out on a clear bisector has passed all its roots.
   Thus the other sites must be strictly on the same side of the line.
   For a singleton we first move perpendicular to the radius until another
   site ties. This preserves the lower bound on the norm. -/

private def farSide (M : Motion n) (t : ℝ) (i j : Fin n) : Prop :=
  (∀ k, k ≠ i → k ≠ j → 0 < A M i j k t) ∨
  (∀ k, k ≠ i → k ≠ j → A M i j k t < 0)

private def farCode (M : Motion n) (t : ℝ) (s : Finset (Fin n)) (i : Fin n) : Prop :=
  (∀ j, j = i) ∨ ∃ j, i ≠ j ∧ (∀ k ∈ s, k = i ∨ k = j) ∧ farSide M t i j

private theorem far_sq (p : Pt) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem far_bis0 (a b : Pt) (u : ℝ) :
    bis a b u 0 = (a 0 + b 0) / 2 + u * (b 1 - a 1) := rfl

private theorem far_bis1 (a b : Pt) (u : ℝ) :
    bis a b u 1 = (a 1 + b 1) / 2 - u * (b 0 - a 0) := rfl

private theorem far_roots (M : Motion n) (i j : Fin n) (t : ℝ) :
    ∃ L : ℝ, ∀ k, -L ≤ root M i j k t ∧ root M i j k t ≤ L := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ
    (fun k => |root M i j k t|) ⟨i, Finset.mem_univ _⟩
  exact ⟨|root M i j m t|, fun k => abs_le.mp (hm k (Finset.mem_univ k))⟩

private theorem far_factor (M : Motion n) (i j k : Fin n) (t u : ℝ)
    (ha : A M i j k t ≠ 0) :
    D M i j k t u = A M i j k t * (u - root M i j k t) := by
  rw [D, mul_sub, mul_comm (A M i j k t) (root M i j k t), root,
    div_mul_cancel₀ _ ha, sub_neg_eq_add]

private theorem far_bis_bound (a b : Pt) (L : ℝ) :
    ∃ R : ℝ, ∀ u ∈ Icc (-L) L, ‖bis a b u‖ ≤ R := by
  have hc : Continuous (fun u : ℝ => ‖bis a b u‖ ^ 2) := by
    simp only [far_sq, far_bis0, far_bis1]
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-L) L)).bddAbove_image hc.continuousOn
  refine ⟨C + 1, fun u hu => ?_⟩
  have h : ‖bis a b u‖ ^ 2 ≤ C := hC ⟨u, hu, rfl⟩
  nlinarith only [h, sq_nonneg (‖bis a b u‖ - 1 / 2)]

set_option maxHeartbeats 800000 in
private theorem far_detect (M : Motion n) (t : ℝ) (hg : General M t)
    (hp : Generic M) (i j : Fin n) :
    ∃ R : ℝ, i ≠ j → ∀ p : Pt, R < ‖p‖ →
      gap (M.pos i t) (M.pos j t) p = 0 →
      (∀ k, 0 ≤ gap (M.pos i t) (M.pos k t) p) →
      farSide M t i j ∧
        ∀ k, gap (M.pos i t) (M.pos k t) p = 0 → k = i ∨ k = j := by
  obtain ⟨L, hL⟩ := far_roots M i j t
  obtain ⟨R, hR⟩ := far_bis_bound (M.pos i t) (M.pos j t) L
  refine ⟨R, ?_⟩
  intro hij p hnorm he hc
  have de : dist p (M.pos j t) = dist p (M.pos i t) :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (sub_eq_zero.mp he)
  obtain ⟨u, rfl⟩ := bis_surj (hp.1 t i j hij) de.symm
  have hu : u < -L ∨ L < u := by
    by_contra! h
    exact (not_le_of_gt hnorm) (hR u ⟨h.1, h.2⟩)
  have f (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) :
      gap (M.pos i t) (M.pos k t) (bis (M.pos i t) (M.pos j t) u) =
        A M i j k t * (u - root M i j k t) :=
    (D_eq M i j k t u).symm.trans (far_factor M i j k t u (hg i j k hij hki hkj))
  constructor
  · rcases hu with hu | hu
    · right
      intro k hki hkj
      have h := hc k
      rw [f k hki hkj] at h
      rcases lt_or_gt_of_ne (hg i j k hij hki hkj) with hneg | hpos
      · exact hneg
      · exact False.elim ((not_lt_of_ge h)
          (mul_neg_of_pos_of_neg hpos (sub_neg.mpr (hu.trans_le (hL k).1))))
    · left
      intro k hki hkj
      have h := hc k
      rw [f k hki hkj] at h
      rcases lt_or_gt_of_ne (hg i j k hij hki hkj) with hneg | hpos
      · exact False.elim ((not_lt_of_ge h)
          (mul_neg_of_neg_of_pos hneg (sub_pos.mpr ((hL k).2.trans_lt hu))))
      · exact hpos
  · intro k hk
    by_contra! h
    rw [f k h.1 h.2] at hk
    have e := sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left (hg i j k hij h.1 h.2))
    exact (not_le_of_gt hnorm) (hR u (by rw [e]; exact hL k))

set_option maxHeartbeats 800000 in
private theorem far_long (a b : Pt) {u v R : ℝ} (e : u ^ 2 = v ^ 2)
    (h : R + ‖a‖ < v * dist a b) : R < ‖bis a b u‖ := by
  have hs : dist (bis a b u) a ^ 2 = (u ^ 2 + 1 / 4) * dist a b ^ 2 := by
    simp only [dist_sq, far_bis0, far_bis1]
    ring
  have hd : v * dist a b ≤ dist (bis a b u) a := by
    by_contra! hbad
    have hd0 : 0 ≤ dist (bis a b u) a := dist_nonneg
    have hsq := (sq_lt_sq₀ hd0 (hd0.trans hbad.le)).mpr hbad
    rw [hs, e, mul_pow] at hsq
    nlinarith only [hsq, sq_nonneg (dist a b)]
  have hu : dist (bis a b u) a ≤ ‖bis a b u‖ + ‖a‖ := by
    rw [dist_eq_norm]
    exact norm_sub_le _ _
  linarith only [hd, hu, h]

set_option maxHeartbeats 800000 in
private theorem far_ray (M : Motion n) (t : ℝ) (hp : Generic M) (i j : Fin n)
    (hij : i ≠ j) (hs : farSide M t i j) :
    FarFace M t {i,j} := by
  have hi : i ∈ ({i,j} : Finset (Fin n)) := by simp
  refine ⟨⟨i, hi⟩, ?_⟩
  intro R
  obtain ⟨L, hL⟩ := far_roots M i j t
  obtain ⟨v, hv⟩ := exists_gt (max L ((R + ‖M.pos i t‖) / dist (M.pos i t) (M.pos j t)))
  have hvL := (le_max_left _ _).trans_lt hv
  have hvR := (div_lt_iff₀ (dist_pos.mpr (hp.1 t i j hij))).mp ((le_max_right _ _).trans_lt hv)
  have hr : ∃ u : ℝ, u ^ 2 = v ^ 2 ∧ ∀ k, k ≠ i → k ≠ j → 0 < D M i j k t u := by
    rcases hs with hs | hs
    · refine ⟨v, rfl, ?_⟩
      intro k hki hkj
      rw [far_factor M i j k t v (hs k hki hkj).ne']
      exact mul_pos (hs k hki hkj) (sub_pos.mpr ((hL k).2.trans_lt hvL))
    · refine ⟨-v, by ring, ?_⟩
      intro k hki hkj
      rw [far_factor M i j k t (-v) (hs k hki hkj).ne]
      exact mul_pos_of_neg_of_neg (hs k hki hkj)
        (sub_neg.mpr ((neg_lt_neg hvL).trans_le (hL k).1))
  obtain ⟨u, he, hu⟩ := hr
  refine ⟨_, far_long _ _ he hvR, (equi_iff M i j _ hi t u).mpr ⟨?_, ?_⟩⟩
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact D_self _ _ _ _ _
    · exact D_other _ _ _ _ _
  · intro k hk
    exact hu k (fun h => hk (by simp [h])) (fun h => hk (by simp [h]))

private theorem far_gaps {M : Motion n} {t : ℝ} {s : Finset (Fin n)} {i : Fin n} {p : Pt}
    (hi : i ∈ s) (h : Equidistant M t s p) :
    (∀ k ∈ s, gap (M.pos i t) (M.pos k t) p = 0) ∧
    ∀ k, 0 ≤ gap (M.pos i t) (M.pos k t) p := by
  obtain ⟨r, hr, hlt⟩ := h
  have he (k : Fin n) (hk : k ∈ s) : gap (M.pos i t) (M.pos k t) p = 0 := by
    rw [gap, hr k hk, hr i hi, sub_self]
  refine ⟨he, fun k => ?_⟩
  by_cases hk : k ∈ s
  · exact (he k hk).ge
  · exact sub_nonneg.mpr ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr
      ((hr i hi).trans_lt (hlt k hk)).le)

/- A half step towards the site makes every competing distance strictly
   larger. The midpoint still escapes any prescribed ball. -/
set_option maxHeartbeats 800000 in
private theorem far_shrink (M : Motion n) (t : ℝ) (hp : Generic M)
    (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s)
    (hsmall : ∀ k ∈ s, k = i) (j : Fin n) (h : FarFace M t {i,j}) :
    FarFace M t s := by
  refine ⟨⟨i, hi⟩, ?_⟩
  intro R
  let a := M.pos i t
  obtain ⟨p, hnorm, he⟩ := h.2 (2 * R + ‖a‖)
  have hc := (far_gaps (s := ({i,j} : Finset (Fin n))) (i := i) (by simp) he).2
  let m := bis a p 0
  have hm : dist m p = dist m a := (bis_eq a p 0).symm
  have ht := dist_triangle p m (0 : Pt)
  rw [dist_zero_right, dist_zero_right, dist_comm p m, hm] at ht
  have hd : dist m a ≤ ‖m‖ + ‖a‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
  refine ⟨m, by linarith only [hnorm, ht, hd], dist m a, ?_, ?_⟩
  · intro k hk
    rw [hsmall k hk]
  · intro k hk
    have hik : i ≠ k := fun e => hk (e ▸ hi)
    have hpos : 0 < dist a (M.pos k t) := dist_pos.mpr (hp.1 t i k hik)
    have hx : 2 * gap a (M.pos k t) m =
        gap a (M.pos k t) p + dist a (M.pos k t) ^ 2 := by
      simp only [m, gap, dist_sq, far_bis0, far_bis1]
      ring
    have hy : 0 ≤ gap a (M.pos k t) p := hc k
    have hz : 0 < gap a (M.pos k t) m := by
      linarith only [hx, hy, sq_pos_of_pos hpos]
    exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (sub_pos.mp hz)

private def far_spin (p : Pt) (u : ℝ) : Pt :=
  xy (p 0 + u * p 1) (p 1 - u * p 0)

private def far_rate (a b p : Pt) : ℝ :=
  2 * (p 0 * (b 1 - a 1) - p 1 * (b 0 - a 0))

set_option maxHeartbeats 800000 in
private theorem far_spin_norm (p : Pt) (u : ℝ) : ‖p‖ ≤ ‖far_spin p u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [far_sq, far_sq]
  change p 0 ^ 2 + p 1 ^ 2 ≤ (p 0 + u * p 1) ^ 2 + (p 1 - u * p 0) ^ 2
  nlinarith only [sq_nonneg (u * p 0), sq_nonneg (u * p 1)]

set_option maxHeartbeats 800000 in
private theorem far_spin_gap (a b p : Pt) (u : ℝ) :
    gap a b (far_spin p u) = gap a b p + u * far_rate a b p := by
  have h₀ : far_spin p u 0 = p 0 + u * p 1 := rfl
  have h₁ : far_spin p u 1 = p 1 - u * p 0 := rfl
  simp only [gap, dist_sq, far_rate, h₀, h₁]
  ring

set_option maxHeartbeats 800000 in
private theorem far_rate_nonzero (a b c p : Pt) (hp : 0 < ‖p‖)
    (ha : 2 * orient a b c ≠ 0) :
    far_rate a b p ≠ 0 ∨ far_rate a c p ≠ 0 := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ := h
  unfold far_rate at h₁ h₂
  have hx : p 0 * (2 * orient a b c) = 0 := by
    unfold orient
    linear_combination (b 0 - a 0) * h₂ - (c 0 - a 0) * h₁
  have hy : p 1 * (2 * orient a b c) = 0 := by
    unfold orient
    linear_combination (b 1 - a 1) * h₂ - (c 1 - a 1) * h₁
  have hs := sq_pos_of_pos hp
  rw [far_sq, (mul_eq_zero.mp hx).resolve_right ha, (mul_eq_zero.mp hy).resolve_right ha] at hs
  norm_num at hs

set_option maxHeartbeats 800000 in
private theorem far_first_hit (g v : Fin n → ℝ) (hg : ∀ k, 0 ≤ g k)
    (hv : ∃ k, v k ≠ 0) :
    ∃ (j : Fin n) (u : ℝ), v j ≠ 0 ∧ g j + u * v j = 0 ∧
      ∀ k, 0 ≤ g k + u * v k := by
  obtain ⟨b, hb⟩ := hv
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d * v b < 0 := by
    rcases lt_or_gt_of_ne hb with h | h
    · exact ⟨1, by simpa only [one_mul] using h⟩
    · exact ⟨-1, by linarith only [h]⟩
  let T := Finset.univ.filter (fun k => d * v k < 0)
  have hT : T.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
  let f := fun k => -g k / (d * v k)
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image T f hT
  have hjv : d * v j < 0 := (Finset.mem_filter.mp hj).2
  have hje : f j * (d * v j) = -g j := div_mul_cancel₀ _ hjv.ne
  have hjp : 0 ≤ f j := by
    by_contra! h
    have hbad := mul_pos_of_neg_of_neg h hjv
    rw [hje] at hbad
    linarith only [hbad, hg j]
  refine ⟨j, f j * d, ?_, ?_, ?_⟩
  · intro e
    rw [e, mul_zero] at hjv
    exact (lt_irrefl _ hjv)
  · rw [mul_assoc, hje, add_neg_cancel]
  · intro k
    rw [mul_assoc]
    by_cases hk : d * v k < 0
    · have hmin := hjmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      have h := mul_le_mul_of_nonpos_right hmin hk.le
      have he : f k * (d * v k) = -g k := div_mul_cancel₀ _ hk.ne
      rw [he] at h
      linarith only [h]
    · exact add_nonneg (hg k) (mul_nonneg hjp (le_of_not_gt hk))

set_option maxHeartbeats 800000 in
private theorem far_forward (M : Motion n) (t : ℝ) (hg : General M t)
    (hp : Generic M) (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s)
    (h : FarFace M t s) : farCode M t s i := by
  by_cases hall : ∀ j, j = i
  · exact Or.inl hall
  right
  obtain ⟨j, hji⟩ := Classical.not_forall.mp hall
  have hij : i ≠ j := fun h => hji h.symm
  by_cases htwo : ∀ k, k = i ∨ k = j
  · refine ⟨j, hij, fun k _ => htwo k, Or.inl ?_⟩
    intro k hki hkj
    exact False.elim ((htwo k).elim hki hkj)
  obtain ⟨k, hk⟩ := Classical.not_forall.mp htwo
  have hki : k ≠ i := fun e => hk (Or.inl e)
  have hkj : k ≠ j := fun e => hk (Or.inr e)
  choose F hF using fun l => far_detect M t hg hp i l
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ F ⟨i, Finset.mem_univ _⟩
  obtain ⟨p, hnorm, he⟩ := h.2 (max 0 (F m))
  have hb (l : Fin n) : F l < ‖p‖ :=
    (hm l (Finset.mem_univ _)).trans_lt ((le_max_right _ _).trans_lt hnorm)
  have hc := far_gaps hi he
  by_cases hsing : ∀ l ∈ s, l = i
  · let g := fun l => gap (M.pos i t) (M.pos l t) p
    let v := fun l => far_rate (M.pos i t) (M.pos l t) p
    have hv : ∃ l, v l ≠ 0 := by
      have hp0 : 0 < ‖p‖ := (le_max_left _ _).trans_lt hnorm
      rcases far_rate_nonzero (M.pos i t) (M.pos j t) (M.pos k t) p hp0
          (hg i j k hij hki hkj) with h₁ | h₂
      · exact ⟨j, h₁⟩
      · exact ⟨k, h₂⟩
    obtain ⟨l, u, hl, hle, hcl⟩ := far_first_hit g v hc.2 hv
    have hil : i ≠ l := by
      intro e
      subst l
      exact hl (by simp [v, far_rate])
    refine ⟨l, hil, fun q hq => Or.inl (hsing q hq), ?_⟩
    have heq : gap (M.pos i t) (M.pos l t) (far_spin p u) = 0 := by
      rw [far_spin_gap]
      exact hle
    have hclear (q : Fin n) : 0 ≤ gap (M.pos i t) (M.pos q t) (far_spin p u) := by
      rw [far_spin_gap]
      exact hcl q
    exact (hF l hil _ ((hb l).trans_le (far_spin_norm p u)) heq hclear).1
  · obtain ⟨l, hl⟩ := Classical.not_forall.mp hsing
    have hls : l ∈ s := by
      by_contra e
      exact hl (fun hm => False.elim (e hm))
    have hil : i ≠ l := fun e => hl (fun _ => e.symm)
    have hdet := hF l hil p (hb l) (hc.1 l hls) hc.2
    exact ⟨l, hil, fun q hq => hdet.2 q (hc.1 q hq), hdet.1⟩

set_option maxHeartbeats 800000 in
private theorem far_backward (M : Motion n) (t : ℝ) (hp : Generic M)
    (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s)
    (h : farCode M t s i) : FarFace M t s := by
  rcases h with hall | ⟨j, hij, hsub, hside⟩
  · refine ⟨⟨i, hi⟩, ?_⟩
    intro R
    let p := xy (R+1) 0
    have hl : R < ‖p‖ := by
      have hx : ‖p‖ ^ 2 = (R+1)^2 := by
        rw [far_sq]
        change (R+1)^2 + (0 : ℝ)^2 = (R+1)^2
        ring
      by_contra! h
      have hs := (sq_le_sq₀ (norm_nonneg p) ((norm_nonneg p).trans h)).mpr h
      nlinarith only [hx, hs, h, norm_nonneg p]
    refine ⟨p, hl, dist p (M.pos i t), fun k _ => ?_, fun k hk => ?_⟩
    · rw [hall k]
    · exact False.elim (hk ((hall k).symm ▸ hi))
  · have hpair := far_ray M t hp i j hij hside
    by_cases hj : j ∈ s
    · have hset : s = {i,j} := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hsub k, fun e => e.elim (fun h => h.symm ▸ hi) (fun h => h.symm ▸ hj)⟩
      rw [hset]
      exact hpair
    · exact far_shrink M t hp s i hi
        (fun k hk => (hsub k hk).resolve_right (fun h => hj (h ▸ hk))) j hpair

private theorem far_signs (M : Motion n) (t : ℝ) (hg : General M t) :
    ∀ᶠ z in 𝓝 t, ∀ i j k, i ≠ j → k ≠ i → k ≠ j →
      (0 < A M i j k z ↔ 0 < A M i j k t) ∧ (A M i j k z < 0 ↔ A M i j k t < 0) := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  apply Filter.eventually_all.mpr
  intro k
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h => False.elim (h hij)
  by_cases hki : k = i
  · exact Filter.Eventually.of_forall fun _ _ h => False.elim (h hki)
  by_cases hkj : k = j
  · exact Filter.Eventually.of_forall fun _ _ _ h => False.elim (h hkj)
  have hc : Tendsto (A M i j k) (𝓝 t) (𝓝 (A M i j k t)) := (cont_A M i j k).continuousAt
  rcases lt_or_gt_of_ne (hg i j k hij hki hkj) with h | h
  · have ev : ∀ᶠ z in 𝓝 t, A M i j k z < 0 :=
      hc.eventually (show ∀ᶠ x in 𝓝 (A M i j k t), x < 0 from Iio_mem_nhds h)
    filter_upwards [ev] with z hz
    exact fun _ _ _ => ⟨iff_of_false (not_lt_of_ge hz.le) (not_lt_of_ge h.le), iff_of_true hz h⟩
  · have ev : ∀ᶠ z in 𝓝 t, 0 < A M i j k z :=
      hc.eventually (show ∀ᶠ x in 𝓝 (A M i j k t), 0 < x from Ioi_mem_nhds h)
    filter_upwards [ev] with z hz
    exact fun _ _ _ => ⟨iff_of_true hz h, iff_of_false (not_lt_of_ge hz.le) (not_lt_of_ge h.le)⟩

theorem far_local (M : Motion n) (t : ℝ) (hg : General M t) (hp : Generic M)
    (s : Finset (Fin n)) : ∀ᶠ z in 𝓝 t, FarFace M z s ↔ FarFace M t s := by
  filter_upwards [far_signs M t hg] with z hz
  have gz : General M z := by
    intro i j k hij hki hkj
    have e := hz i j k hij hki hkj
    rcases lt_or_gt_of_ne (hg i j k hij hki hkj) with h | h
    · exact (e.2.mpr h).ne
    · exact (e.1.mpr h).ne'
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi⟩ := hs
    have side (j : Fin n) (hij : i ≠ j) : farSide M z i j ↔ farSide M t i j := by
      constructor
      · rintro (h | h)
        · exact Or.inl (fun k a b => (hz i j k hij a b).1.mp (h k a b))
        · exact Or.inr (fun k a b => (hz i j k hij a b).2.mp (h k a b))
      · rintro (h | h)
        · exact Or.inl (fun k a b => (hz i j k hij a b).1.mpr (h k a b))
        · exact Or.inr (fun k a b => (hz i j k hij a b).2.mpr (h k a b))
    constructor
    · intro h
      apply far_backward M t hp s i hi
      rcases far_forward M z gz hp s i hi h with ha | ⟨j, hj, hj', hj''⟩
      · exact Or.inl ha
      · exact Or.inr ⟨j, hj, hj', (side j hj).mp hj''⟩
    · intro h
      apply far_backward M z hp s i hi
      rcases far_forward M t hg hp s i hi h with ha | ⟨j, hj, hj', hj''⟩
      · exact Or.inl ha
      · exact Or.inr ⟨j, hj, hj', (side j hj).mpr hj''⟩
  · exact iff_of_false (fun h => hs h.1) (fun h => hs h.1)

/- An empty label never occurs, and a singleton is witnessed by its own site.
All larger labels are covered by the bisector argument. -/
private theorem full_face_local (M : Motion n) (t : ℝ) (hg : General M t)
    (hs : Stable M t) (hp : Generic M) (s : Finset (Fin n)) :
    ∀ᶠ z in 𝓝 t, Face M z s ↔ Face M t s := by
  by_cases hn : s.Nonempty
  · obtain ⟨i, hi⟩ := hn
    by_cases h : ∃ j ∈ s, i ≠ j
    · obtain ⟨j, hj, hij⟩ := h
      exact faces_local M t hg hs hp s i j hi hj hij
    · have hsingle (z : ℝ) : Face M z s := by
        refine ⟨⟨i, hi⟩, M.pos i z, 0, ?_, ?_⟩
        · intro j hj
          have he : i = j := Classical.byContradiction fun hne => h ⟨j, hj, hne⟩
          rw [← he, dist_self]
        · intro k hk
          exact dist_pos.mpr (hp.1 z i k (fun he => hk (he ▸ hi)))
      exact Filter.Eventually.of_forall fun z => iff_of_true (hsingle z) (hsingle t)
  · have hnone (z : ℝ) : ¬ Face M z s := fun h => hn h.1
    exact Filter.Eventually.of_forall fun z => iff_of_false (hnone z) (hnone t)

private theorem full_comb_local (M : Motion n) (t : ℝ) (hg : General M t)
    (hs : Stable M t) (hp : Generic M) :
    ∀ᶠ z in 𝓝 t, combType M z = combType M t := by
  have hf : ∀ᶠ z in 𝓝 t, ∀ s, Face M z s ↔ Face M t s :=
    Filter.eventually_all.mpr (full_face_local M t hg hs hp)
  have hu : ∀ᶠ z in 𝓝 t, ∀ s, FarFace M z s ↔ FarFace M t s :=
    Filter.eventually_all.mpr (far_local M t hg hp)
  filter_upwards [hf, hu] with z hface hfar
  change (Face M z, FarFace M z) = (Face M t, FarFace M t)
  exact Prod.ext (funext fun s => propext (hface s)) (funext fun s => propext (hfar s))

set_option maxHeartbeats 600000 in
private theorem no_change_at (M : Motion n) (t : ℝ) (hg : General M t)
    (hs : Stable M t) (hp : Generic M) : ¬ IsChange M t := by
  obtain ⟨δ, hδ, hc⟩ := Metric.eventually_nhds_iff.mp (full_comb_local M t hg hs hp)
  rintro ⟨ε, hε, X, Y, hne, hX, hY⟩
  obtain ⟨u, hu, hum⟩ := exists_between (lt_min_iff.mpr ⟨hδ, hε⟩)
  have huδ := hum.trans_le (min_le_left δ ε)
  have huε := hum.trans_le (min_le_right δ ε)
  have hleft : dist (t - u) t < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hu, huδ]
  have hright : dist (t + u) t < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hu, huδ]
  have hx := hX (t - u) ⟨by linarith only [huε], by linarith only [hu]⟩
  have hy := hY (t + u) ⟨by linarith only [hu], by linarith only [huε]⟩
  exact hne (hx.symm.trans ((hc hleft).trans ((hc hright).symm.trans hy)))

private theorem common_count (M : Motion n) (hp : Generic M) (e : Fin n) (w : Pt)
    (hv : ∀ i, i ≠ e → M.v i = w) :
    {t : ℝ | IsChange M t}.encard ≤ ((3 * n ^ 2 : ℕ) : ℕ∞) := by
  let L : Set ℝ := {t | ¬ General M t}
  let C : Set ℝ := {t | General M t ∧ ¬ Stable M t}
  have cover : {t : ℝ | IsChange M t} ⊆ L ∪ C := by
    intro t ht
    by_cases hg : General M t
    · exact Or.inr ⟨hg, fun hs => no_change_at M t hg hs hp ht⟩
    · exact Or.inl hg
  calc
    _ ≤ (L ∪ C).encard := Set.encard_le_encard cover
    _ ≤ L.encard + C.encard := Set.encard_union_le L C
    _ ≤ ((n ^ 2 : ℕ) : ℕ∞) + ((2 * n ^ 2 : ℕ) : ℕ∞) :=
      add_le_add (col_count M hp e w hv) (circle_count M hp e w hv)
    _ = ((3 * n ^ 2 : ℕ) : ℕ∞) := by
      rw [← Nat.cast_add, show n ^ 2 + 2 * n ^ 2 = 3 * n ^ 2 by ring]

end KineticCut

end

theorem OMA.solution : OMA.R_topp_2_quadratic_kinetic_voronoi_R1.H1 := by
  intro n
  cases n with
  | zero =>
    intro M hp _
    have empty : {t : ℝ | IsChange M t} ⊆ ∅ := by
      intro t ht
      have hg : KineticCut.General M t := fun i => Fin.elim0 i
      have hs : KineticCut.Stable M t := fun i => Fin.elim0 i
      exact (KineticCut.no_change_at M t hg hs hp ht).elim
    exact (Set.encard_le_encard empty).trans (by simp)
  | succ n =>
    intro M hp h
    obtain ⟨w, E, hE, hv⟩ := h
    obtain ⟨e, he⟩ := Finset.card_le_one_iff_subset_singleton.mp hE
    apply KineticCut.common_count M hp e w
    intro i hi
    exact hv i (fun hmem => hi (Finset.mem_singleton.mp (he hmem)))
