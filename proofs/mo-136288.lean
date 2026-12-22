import OMAStatements.S_mo_136288

-- Credit: @damred
open OMA.S_mo_136288 Finset Filter
open scoped Classical Topology BigOperators

noncomputable section
namespace WalkGrowth

variable {V : Type*} (G : Diagram V)

-- Normalize the walk by the positive eigenvector. The edge weights are
-- symmetric, and their row sums give the reversible vertex measure.
def D (u : V) := G.w u ^ 2
def C (u v : V) := (G.mult u v : ℝ) * G.w u * G.w v / G.δ
def F (n : ℕ) (u : V) := (paths G n u : ℝ) / G.δ ^ n / G.w u

lemma wp (u : V) : 0 < G.w u := lt_of_lt_of_le zero_lt_one (G.lower u)
lemma dp (u : V) : 0 < D G u := pow_pos (wp G u) _
lemma cn (u v : V) : 0 ≤ C G u v := by
  unfold C
  have := G.pos
  have := wp G u
  have := wp G v
  positivity
lemma cp {u v : V} (h : v ∈ G.nb u) : 0 < C G u v :=
  div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr ((G.mem u v).mp h)) (wp G u)) (wp G v)) G.pos
lemma cz {u v : V} (h : v ∉ G.nb u) : C G u v = 0 := by
  have e := Nat.eq_zero_of_not_pos (mt (G.mem u v).mpr h)
  simp [C, e]
lemma cs (u v : V) : C G u v = C G v u := by
  unfold C
  rw [G.symm u v]
  ring
lemma fn (n : ℕ) (u : V) : 0 ≤ F G n u :=
  div_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_pos G.pos _).le) (wp G u).le

lemma off (n : ℕ) {u : V} (hu : u ∉ level G n) : F G n u = 0 := by
  suffices paths G n u = 0 by simp [F, this]
  induction n generalizing u with
  | zero => simp [paths, show u ≠ G.root by simpa [level] using hu]
  | succ n ih =>
    rw [paths]
    refine sum_eq_zero fun v hv => mul_eq_zero_of_right _ (ih ?_)
    intro h
    apply hu
    exact mem_biUnion.mpr ⟨v,h,(G.mem _ _).mpr (by rw [G.symm]; exact (G.mem _ _).mp hv)⟩

lemma row (u : V) : ∑ v ∈ G.nb u, C G u v = D G u := by
  calc
    _ = (∑ v ∈ G.nb u, (G.mult u v : ℝ) * G.w v) * G.w u / G.δ := by
      rw [sum_mul, sum_div]
      exact sum_congr rfl fun v _ => by unfold C; ring
    _ = _ := by rw [G.scale]; unfold D; have := G.pos; field_simp

lemma applyF (n : ℕ) (u : V) :
    ∑ v ∈ G.nb u, C G u v * F G n v = D G u * F G (n+1) u := by
  have δ := G.pos
  have wu := wp G u
  calc
    _ = (∑ v ∈ G.nb u, ((G.mult u v * paths G n v : ℕ) : ℝ)) * G.w u / G.δ ^ (n+1) := by
      rw [sum_mul, sum_div]
      refine sum_congr rfl fun v _ => ?_
      have wv := wp G v
      unfold C F
      rw [Nat.cast_mul, pow_succ]
      field_simp
    _ = _ := by unfold D F; rw [paths, Nat.cast_sum]; field_simp

lemma rows (n : ℕ) {u : V} (hu : u ∈ level G n) :
    ∑ v ∈ level G (n+1), C G u v = D G u := by
  rw [← row G u]
  exact (sum_subset (fun v hv => mem_biUnion.mpr ⟨u,hu,hv⟩) fun v _ h => cz G h).symm

lemma cols (n : ℕ) (v : V) :
    ∑ u ∈ level G n, C G u v * F G n u = D G v * F G (n+1) v := by
  rw [← applyF]
  simp_rw [fun u => cs G u v]
  apply Eq.trans (b := ∑ u ∈ level G n ∪ G.nb v, C G v u * F G n u)
  · exact sum_subset subset_union_left fun u _ h => by rw [off G n h, mul_zero]
  · exact (sum_subset subset_union_right fun u _ h => by rw [cz G h, zero_mul]).symm

lemma mass (n : ℕ) : ∑ u ∈ level G n, D G u * F G n u = 1 := by
  induction n with
  | zero => simp [level, D, F, paths, G.unit]
  | succ n ih =>
    simp_rw [← cols G n]
    rw [sum_comm, ← ih]
    exact sum_congr rfl fun u hu => by rw [← sum_mul, rows G n hu]

lemma energy (n : ℕ) : ∑ u ∈ level G n, D G u * F G n u ^ 2 = growth G n := by
  unfold growth dimension
  rw [Nat.cast_sum, sum_div]
  refine sum_congr rfl fun u hu => ?_
  unfold D F
  have := G.pos
  have := wp G u
  rw [Nat.cast_pow, ← pow_mul, mul_comm 2 n, pow_mul]
  field_simp

lemma positive (n : ℕ) : 0 < growth G n := by
  rw [← energy]
  have e : ∃ u ∈ level G n, F G n u ≠ 0 := by
    by_contra! h
    have := mass G n
    rw [sum_eq_zero (fun u hu => by rw [h u hu, mul_zero])] at this
    exact zero_ne_one this
  obtain ⟨u,hu,h⟩ := e
  exact sum_pos' (fun v _ => mul_nonneg (dp G v).le (sq_nonneg _))
    ⟨u,hu,mul_pos (dp G u) (pow_pos (lt_of_le_of_ne (fn G n u) (Ne.symm h)) _)⟩

lemma spread (n : ℕ) (g : V → ℝ) (hg : ∀ u, u ∉ level G n → g u = 0) :
    ∑ v ∈ level G (n+1), ∑ u ∈ G.nb v, C G v u * g u =
      ∑ u ∈ level G n, D G u * g u := by
  have t (v : V) : ∑ u ∈ G.nb v, C G v u * g u = ∑ u ∈ level G n, C G u v * g u := by
    simp_rw [fun u => cs G u v]
    apply Eq.trans (b := ∑ u ∈ level G n ∪ G.nb v, C G v u * g u)
    · exact sum_subset subset_union_right fun u _ h => by rw [cz G h, zero_mul]
    · exact (sum_subset subset_union_left fun u _ h => by rw [hg u h, mul_zero]).symm
  simp_rw [t]
  rw [sum_comm]
  exact sum_congr rfl fun u hu => by rw [← sum_mul, rows G n hu]

-- The loss in squared norm is the sum of local variances.
lemma loss (n : ℕ) :
    ∑ v ∈ level G (n+1), ∑ u ∈ G.nb v, C G v u * (F G n u - F G (n+1) v)^2 =
      growth G n - growth G (n+1) := by
  rw [← energy, ← energy, ← spread G n (fun u => F G n u ^ 2)
    (fun u hu => by rw [off G n hu]; norm_num), ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  calc
    _ = ∑ u ∈ G.nb v, (C G v u * F G n u ^ 2 -
        C G v u * F G n u * (2 * F G (n+1) v) + C G v u * F G (n+1) v ^ 2) :=
      sum_congr rfl fun u _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, applyF, row]
      ring

lemma anti : Antitone (growth G) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [← sub_nonneg, ← loss]
  exact sum_nonneg fun v _ => sum_nonneg fun u _ => mul_nonneg (cn G v u) (sq_nonneg _)

-- Move one step of a walk across the inner product.
lemma shift (n k : ℕ) :
    ∑ u ∈ level G n, D G u * F G n u * F G (k+1) u =
      ∑ v ∈ level G (n+1), D G v * F G (n+1) v * F G k v := by
  simp_rw [← cols G n, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  have h : ∑ v ∈ level G (n+1), C G u v * F G k v = D G u * F G (k+1) u := by
    rw [← applyF]
    exact (sum_subset (fun v hv => mem_biUnion.mpr ⟨u,hu,hv⟩)
      fun v _ h => by rw [cz G h, zero_mul]).symm
  calc
    _ = F G n u * (D G u * F G (k+1) u) := by ring
    _ = _ := by rw [← h, mul_sum]; exact sum_congr rfl fun v _ => by ring

lemma moment (n k : ℕ) :
    ∑ u ∈ level G n, D G u * F G n u * F G k u = F G (n+k) G.root := by
  induction n generalizing k with
  | zero =>
    rw [level, sum_singleton, zero_add]
    simp [D, F, paths, G.unit]
  | succ n ih =>
    rw [← shift, ih, Nat.succ_add, Nat.add_succ]

lemma evenMoment (n : ℕ) : F G (n+n) G.root = growth G n := by
  rw [← moment, ← energy]
  exact sum_congr rfl fun u _ => by ring

lemma cross (n : ℕ) :
    ∑ u ∈ level G n, D G u * F G n u * F G (n+2) u = growth G (n+1) := by
  rw [moment, show n + (n+2) = (n+1)+(n+1) by omega, evenMoment]

lemma nest (n : ℕ) : level G n ⊆ level G (n+2) := by
    intro u hu
    have e : ∃ v, v ∈ G.nb u := by
      by_contra! h
      have z := row G u
      rw [sum_eq_zero (fun v hv => (h v hv).elim)] at z
      exact (dp G u).ne z
    obtain ⟨v,hv⟩ := e
    exact mem_biUnion.mpr ⟨v,mem_biUnion.mpr ⟨u,hu,hv⟩,
      (G.mem _ _).mpr (by rw [G.symm]; exact (G.mem _ _).mp hv)⟩

lemma logConvex (n : ℕ) : growth G (n+1) ^ 2 ≤ growth G n * growth G (n+2) := by
  have sub := nest G n
  rw [← cross, ← energy, ← energy]
  apply le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul (level G n)
    (f := fun u => D G u * F G n u ^ 2) (g := fun u => D G u * F G (n+2) u ^ 2)
    (fun i _ => mul_nonneg (dp G i).le (sq_nonneg _))
    (fun i _ => mul_nonneg (dp G i).le (sq_nonneg _)) (fun i _ => le_of_eq (by ring)))
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => mul_nonneg (dp G i).le (sq_nonneg _))) (by rw [energy]; exact (positive G n).le)

lemma extendLevel (n t : ℕ) : level G n ⊆ level G (n+t+t) := by
  induction t with
  | zero => exact Subset.rfl
  | succ t ih =>
    rw [show n + (t+1) + (t+1) = n+t+t+2 by omega]
    exact Subset.trans ih (nest G _)

lemma oneEdge (n : ℕ) {u v : V} (hv : v ∈ level G (n+1)) (hu : u ∈ G.nb v) :
    C G v u * (F G n u - F G (n+1) v)^2 ≤ growth G n - growth G (n+1) := by
  rw [← loss]
  refine le_trans ?_ (single_le_sum
    (f := fun j => ∑ i ∈ G.nb j, C G j i * (F G n i - F G (n+1) j)^2)
    (fun j _ => sum_nonneg fun i _ => mul_nonneg (cn G j i) (sq_nonneg _)) hv)
  exact single_le_sum (f := fun i => C G v i * (F G n i - F G (n+1) v)^2)
    (fun i _ => mul_nonneg (cn G v i) (sq_nonneg _)) hu

lemma edgeBound (n : ℕ) {u v : V} (hu : u ∈ level G n) (hv : v ∈ G.nb u) :
    C G v u * (F G n u - F G (n+1) v)^2 ≤ growth G n - growth G (n+1) :=
  oneEdge G n (mem_biUnion.mpr ⟨u,hu,hv⟩)
    ((G.mem _ _).mpr (by rw [G.symm]; exact (G.mem _ _).mp hv))

lemma vanish {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ t, c * a t ^ 2 ≤ b t) :
    Tendsto a atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero a).mpr
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact Eventually.of_forall fun t => hr.trans_le (abs_nonneg _)
  · intro r hr
    filter_upwards [hb.eventually (gt_mem_nhds (mul_pos hc (pow_pos hr 2)))] with t ht
    have e : a t ^ 2 < r ^ 2 := lt_of_mul_lt_mul_left ((h t).trans_lt ht) hc.le
    change |a t| < r
    rw [← sq_abs] at e
    nlinarith [abs_nonneg (a t)]

-- A fixed edge costs a positive amount whenever its two successive
-- values differ. Since the total loss tends to zero, the limit at the
-- root propagates along every finite path of the appropriate parity.
lemma localLimit {L : ℝ} (hl : Tendsto (growth G) atTop (𝓝 L))
    (n : ℕ) {u : V} (hu : u ∈ level G n) :
    Tendsto (fun t : ℕ => F G (n+t+t) u) atTop (𝓝 L) := by
  induction n generalizing u with
  | zero =>
    have : u = G.root := by simpa [level] using hu
    simp_rw [this, zero_add, evenMoment]
    exact hl
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := mem_biUnion.mp hu
    have h₀ : Tendsto (fun t : ℕ => n+t+t) atTop atTop :=
      tendsto_atTop_mono (fun t => by simp only [id_eq]; omega) tendsto_id
    have h₁ : Tendsto (fun t : ℕ => n+t+t+1) atTop atTop :=
      tendsto_atTop_mono (fun t => by simp only [id_eq]; omega) tendsto_id
    have hd := (hl.comp h₀).sub (hl.comp h₁)
    rw [sub_self] at hd
    have hc : 0 < C G u v := by rw [cs]; exact cp G he
    have diff : Tendsto (fun t : ℕ => F G (n+t+t) v - F G (n+t+t+1) u) atTop (𝓝 0) :=
      vanish hc hd (fun t => edgeBound G _ (extendLevel G n t hv) he)
    have h := (ih hv).sub diff
    simpa only [sub_sub_cancel, sub_zero, Nat.succ_add, Nat.succ_eq_add_one] using h

lemma boundedLevel {L : ℝ} (hl : Tendsto (growth G) atTop (𝓝 L))
    (hL : 0 ≤ L) (n : ℕ) : (level G n).card * L ≤ 1 := by
  have h := tendsto_finsetSum (level G n) (fun u hu => (localLimit G hl n hu).const_mul (D G u))
  have hs : ∑ u ∈ level G n, D G u * L ≤ 1 := by
    refine le_of_tendsto h (Eventually.of_forall fun t => ?_)
    rw [← mass G (n+t+t)]
    exact sum_le_sum_of_subset_of_nonneg (extendLevel G n t)
      fun i _ _ => mul_nonneg (dp G i).le (fn G _ i)
  apply le_trans _ hs
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun u _ => le_mul_of_one_le_left hL (one_le_pow₀ (G.lower u))

lemma depth_of_positive {L : ℝ} (hl : Tendsto (growth G) atTop (𝓝 L))
    (hL : 0 < L) : finiteDepth G := by
  obtain ⟨B,hB⟩ := exists_nat_gt (1 / L)
  refine ⟨B, fun n => Nat.cast_le (α := ℝ) |>.mp ?_⟩
  exact ((le_div_iff₀ hL).mpr (boundedLevel G hl hL.le n)).trans hB.le

lemma limit_positive {L : ℝ} (hl : Tendsto (growth G) atTop (𝓝 L))
    (hL : 0 ≤ L) (hf : finiteDepth G) : 0 < L := by
  obtain ⟨B,hB⟩ := hf
  let s := Set.range fun k : ℕ => (level G (k+k)).card
  have ub : BddAbove s := ⟨B, by rintro _ ⟨i,rfl⟩; exact hB _⟩
  obtain ⟨k,hk⟩ := Nat.sSup_mem (s := s) (Set.range_nonempty _) ub
  change (level G (k+k)).card = sSup s at hk
  have he (t : ℕ) : level G (k+k) = level G (k+k+t+t) := by
    apply eq_of_subset_of_card_le (extendLevel G _ t)
    rw [hk]
    apply le_csSup ub
    exact ⟨k+t,by dsimp only; rw [show k+t+(k+t) = k+k+t+t by omega]⟩
  by_contra! h
  have eq := le_antisymm h hL
  have lim := tendsto_finsetSum (level G (k+k))
    (fun u hu => (localLimit G hl _ hu).const_mul (D G u))
  have b : 1 ≤ ∑ u ∈ level G (k+k), D G u * L := by
    refine ge_of_tendsto lim (Eventually.of_forall fun t => ?_)
    rw [he t, mass]
  simp [eq] at b
  exact (not_le_of_gt zero_lt_one) b

lemma dimpos (n : ℕ) : 0 < (dimension G n : ℝ) := by
  have h := positive G n
  unfold growth at h
  rwa [lt_div_iff₀ (pow_pos (pow_pos G.pos 2) n), zero_mul] at h

lemma ratios (n : ℕ) :
    ratio G n = growth G (n+1) / growth G n * G.δ ^ 2 := by
  unfold ratio growth
  have := G.pos
  have := dimpos G n
  rw [pow_succ]
  field_simp

lemma monoRatio : Monotone (ratio G) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [ratios, ratios]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_div_iff₀ (positive G _) (positive G _)]
  simpa only [sq, mul_comm (growth G (n+2))] using logConvex G n

lemma ratioBound (n : ℕ) : ratio G n ≤ G.δ ^ 2 := by
  rw [ratios]
  exact mul_le_of_le_one_left (sq_nonneg _)
    ((div_le_one (positive G n)).mpr (anti G (Nat.le_succ n)))

lemma sharp (n : ℕ) : ratio G n = G.δ ^ 2 ↔ growth G (n+1) = growth G n := by
  rw [ratios, mul_eq_right₀ (pow_pos G.pos 2).ne', div_eq_one_iff_eq (positive G n).ne']

lemma forward {n : ℕ} (h : ratio G n = G.δ ^ 2) (m : ℕ) (hm : n ≤ m) :
    ratio G m = G.δ ^ 2 := le_antisymm (ratioBound G m) (h ▸ monoRatio G hm)

lemma fullSupport (n : ℕ) {u : V} (hu : u ∈ level G n) : 0 < F G n u := by
  induction n generalizing u with
  | zero =>
    have : u = G.root := by simpa [level] using hu
    simp [F, this, paths, G.unit]
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := mem_biUnion.mp hu
    have hu' : v ∈ G.nb u := (G.mem _ _).mpr (by rw [G.symm]; exact (G.mem _ _).mp he)
    apply pos_of_mul_pos_right _ (dp G u).le
    rw [← applyF]
    exact sum_pos' (fun i _ => mul_nonneg (cn G u i) (fn G n i))
      ⟨v,hu',mul_pos (cp G hu') (ih hv)⟩

-- Equality forces each edge variance to vanish, twice in succession.
-- Use a return along an edge to compare the same vertex two steps apart.
lemma rigid {n : ℕ} (h : ratio G n = G.δ ^ 2) (u : V) : F G (n+2) u = F G n u := by
  by_cases hu : u ∈ level G (n+2)
  · obtain ⟨v,hv,he⟩ := mem_biUnion.mp hu
    have hv' : v ∈ G.nb u := (G.mem _ _).mpr (by rw [G.symm]; exact (G.mem _ _).mp he)
    have hc := cp G he
    have hc' := cp G hv'
    have e := edgeBound G (n+1) hv he
    rw [((sharp G _).mp (forward G h _ (Nat.le_succ n))), sub_self] at e
    have hz : F G (n+1) v = F G (n+2) u := by
      by_contra hn
      exact (mul_pos hc' (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))).not_ge e
    rw [← hz]
    have e' := oneEdge G n hv he
    rw [(sharp G _).mp h, sub_self] at e'
    by_contra hn
    exact (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)))).not_ge e'
  · rw [off G _ hu, off G n (fun he => hu (nest G n he))]

-- Pairing this identity with a walk two steps earlier moves equality
-- back by one index. There is no need to invert the adjacency operator.
lemma back (k : ℕ) (h : ratio G (k+2) = G.δ ^ 2) :
    ratio G (k+1) = G.δ ^ 2 := by
  apply (sharp G _).mpr
  rw [← evenMoment, ← evenMoment, show k+2+(k+2) = k+(k+2+2) by omega,
      show k+1+(k+1) = k+(k+2) by omega, ← moment, ← moment]
  exact sum_congr rfl fun u _ => by rw [rigid G h u]

lemma allSharp (h : ∃ n, ratio G n = G.δ ^ 2) : ∀ n, ratio G (n+1) = G.δ ^ 2 := by
  obtain ⟨k,hk⟩ := h
  have h1 : ratio G 1 = G.δ ^ 2 := by
    have hs := forward G hk _ (Nat.le_succ k)
    clear hk
    induction k with
    | zero => exact hs
    | succ k ih => exact ih (back G k hs)
  exact fun n => forward G h1 _ (by omega)

-- The smallest positive common multiplier of all powers of x must
-- divide its own product with x. Otherwise the remainder works too.
lemma integral (x : ℝ) (hx : 0 < x)
    (hex : ∃ b : ℕ, 0 < b ∧ ∀ n : ℕ, ∃ z : ℕ, (b : ℝ) * x ^ n = z) :
    ∃ d : ℕ, x = d := by
  let b := Nat.find hex
  obtain ⟨hb,h⟩ := Nat.find_spec hex
  change 0 < b at hb
  change ∀ n : ℕ, ∃ z : ℕ, (b : ℝ) * x ^ n = z at h
  obtain ⟨a,ha⟩ := h 1
  rw [pow_one] at ha
  have hd : (a % b : ℕ) = 0 := by
    by_contra hn
    refine (Nat.find_min hex (Nat.mod_lt a hb)) ⟨Nat.pos_of_ne_zero hn, fun n => ?_⟩
    obtain ⟨u,hu⟩ := h (n+1)
    obtain ⟨v,hv⟩ := h n
    have e : ((a % b : ℕ) : ℝ) + (b : ℝ) * (a / b : ℕ) = a := by
      exact_mod_cast Nat.mod_add_div a b
    have t : ((a % b : ℕ) : ℝ) * x ^ n + (v : ℝ) * (a / b : ℕ) = u := by
      rw [← hu, ← hv, pow_succ']
      calc
        _ = (((a % b : ℕ) : ℝ) + (b : ℝ) * (a / b : ℕ)) * x ^ n := by ring
        _ = _ := by rw [e, ← ha, mul_assoc]
    have le : v * (a / b) ≤ u := by
      have hh : (v : ℝ) * (a / b : ℕ) ≤ u := by
        rw [← t]
        exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (pow_pos hx _).le)
      exact_mod_cast hh
    refine ⟨u - v * (a / b), ?_⟩
    rw [Nat.cast_sub le, Nat.cast_mul, eq_sub_iff_add_eq]
    exact t
  refine ⟨a / b, ?_⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hb.ne' : (b : ℝ) ≠ 0)
  rw [ha]
  have e := Nat.mod_add_div a b
  rw [hd, zero_add] at e
  exact_mod_cast e.symm

lemma whole (hs : ∀ n, ratio G (n+1) = G.δ ^ 2) : ∃ d : ℕ, G.δ ^ 2 = d := by
  apply integral _ (pow_pos G.pos 2)
  refine ⟨dimension G 1, Nat.cast_pos (α := ℝ) |>.mp (dimpos G 1), fun n => ⟨dimension G (n+1), ?_⟩⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hs n
    unfold ratio at h
    rw [pow_succ, ← mul_assoc, ih, mul_comm, ← (div_eq_iff (dimpos G _).ne').mp h]

end WalkGrowth
end

open WalkGrowth

theorem OMA.solution : type_of% @OMA.S_mo_136288.main := by
  intro V G
  let L := ⨅ n, growth G n
  have hl : Tendsto (growth G) atTop (𝓝 L) :=
    tendsto_atTop_ciInf (anti G) ⟨0, by rintro _ ⟨n,rfl⟩; exact (positive G n).le⟩
  have hL : 0 ≤ L := ge_of_tendsto hl (Eventually.of_forall fun n => (positive G n).le)
  refine ⟨⟨L,hL,hl,⟨depth_of_positive G hl,limit_positive G hl hL⟩,boundedLevel G hl hL⟩,
    ⟨monoRatio G,ratioBound G,?_⟩,?_⟩
  · have hr := tendsto_atTop_ciSup (monoRatio G)
      (show BddAbove (Set.range (ratio G)) from
        ⟨G.δ^2, by rintro _ ⟨n,rfl⟩; exact ratioBound G n⟩)
    exact ⟨_,hr,le_of_tendsto hr (Eventually.of_forall (ratioBound G))⟩
  · intro h
    have hs := allSharp G h
    refine ⟨?_, whole G hs, hs, ?_⟩
    · have hconst (n : ℕ) : growth G (n+1) = growth G 1 := by
        induction n with
        | zero => rfl
        | succ n ih => exact ((sharp G _).mp (hs n)).trans ih
      apply depth_of_positive G hl
      apply lt_of_lt_of_le (positive G 1)
      refine ge_of_tendsto hl ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_comm, hconst k]
    · intro n
      refine Subset.antisymm ?_ (nest G (n+1))
      intro u hu
      by_contra hnu
      have hp := fullSupport G (n+3) hu
      rw [rigid G (hs n), off G (n+1) hnu] at hp
      exact lt_irrefl _ hp
