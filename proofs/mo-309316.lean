import OMAStatements.S_mo_309316

/-!
Credit: @damred

We alternate long blocks of dense and sparse rows. At sparse endpoints the
rank is usually tiny; at dense endpoints a fourth moment bound on just the
new rows keeps the truncated second moment away from zero. The test only
uses singular values, not the locations of the blocks.
-/

open Matrix MeasureTheory Filter Topology
open OMA.S_mo_309316
open scoped ENNReal

namespace RowBlocks
noncomputable section

def probe (s : ℝ) : ℝ := min 1 (s ^ 2)
variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

lemma probe_eq (X : Mat n) :
    statistic X probe =
    (∑ j, min 1 ((isHermitian_conjTranspose_mul_self X).eigenvalues j / n)) / n := by
  unfold statistic probe
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.sq_sqrt (div_nonneg ((posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg j)
      (Nat.cast_nonneg n))]

lemma sparse_rank (X : Mat n) (m : ℕ) (hz : ∀ i j, m ≤ i.val → X i j = 0) :
    statistic X probe ≤ (m : ℝ) / n := by
  classical
  let d : Fin n → ℝ := fun i => if i.val < m then 1 else 0
  have hX : diagonal d * X = X := by
    ext i j
    rw [diagonal_mul]
    by_cases h : i.val < m
    · simp [d, h]
    · simp [hz i j (not_lt.mp h)]
  have hr : (Xᴴ * X).rank ≤ m := by
    refine (rank_mul_le_right _ _).trans ?_
    rw [← hX]
    refine (rank_mul_le_left _ _).trans ?_
    rw [rank_diagonal]
    let f : {i // d i ≠ 0} → Fin m := fun i => ⟨i.val.val, by
      by_contra he
      exact i.property (if_neg he)⟩
    exact (Fintype.card_le_of_injective f (fun _ _ h => Subtype.ext (Fin.ext
      (congrArg (fun x : Fin m => x.val) h)))).trans_eq (Fintype.card_fin m)
  rw [probe_eq]
  let e := (isHermitian_conjTranspose_mul_self X).eigenvalues
  rw [(isHermitian_conjTranspose_mul_self X).rank_eq_card_non_zero_eigs,
    Fintype.card_subtype] at hr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ j : Fin n, if e j ≠ 0 then (1:ℝ) else 0 := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : e j ≠ 0
      · rw [if_pos h]; exact min_le_left _ _
      · change min 1 (e j / _) ≤ _
        simp [not_ne_iff.mp h]
    _ ≤ m := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hr

lemma gram_diag (Z : Mat n) (i : Fin n) : (Zᴴ * Z) i i = ∑ j, Z j i ^ 2 := by
  simp [mul_apply, sq]

lemma gram_trace (Z : Mat n) : (Zᴴ * Z).trace = ∑ j, ∑ i, Z j i ^ 2 := by
  simp only [trace, diag_apply, gram_diag]
  rw [Finset.sum_comm]

lemma gram_square (Z : Mat n) :
    ((Zᴴ * Z) * (Zᴴ * Z)).trace = ∑ i, ∑ j, ((Z * Zᴴ) i j)^2 := by
  have hh : (Z * Zᴴ).IsHermitian := isHermitian_mul_conjTranspose_self Z
  rw [← gram_trace (Z * Zᴴ), hh.eq]
  calc
    _ = (Zᴴ * (Z * Zᴴ * Z)).trace := by simp [mul_assoc]
    _ = (Z * Zᴴ * Z * Zᴴ).trace := trace_mul_comm _ _
    _ = _ := by simp [mul_assoc]

lemma dense_bound (X Y : Mat n) (hn : 0 < (n : ℝ))
    (hsub : ∀ i, (∀ j, Y i j = X i j) ∨ ∀ j, Y i j = 0)
    (hl : (n : ℝ)^2 / 2 ≤ (Yᴴ * Y).trace)
    (hu : ((Yᴴ * Y) * (Yᴴ * Y)).trace ≤ 16 * (n : ℝ)^3) :
    1 / 256 ≤ statistic X probe := by
  let h := isHermitian_conjTranspose_mul_self X
  let U : Mat n := h.eigenvectorUnitary
  have uni : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have he : (X * U)ᴴ * (X * U) = diagonal h.eigenvalues := by
    have e := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at e
    simpa [U, mul_assoc, Matrix.star_eq_conjTranspose] using e
  let B := (Y * U)ᴴ * (Y * U)
  have bd (i : Fin n) : B i i ≤ h.eigenvalues i := by
    rw [← diagonal_apply_eq h.eigenvalues i, ← he, gram_diag]
    unfold B
    rw [gram_diag]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases hsub k with h1|h1
    · simp [mul_apply,h1]
    · simp [mul_apply, h1, sq_nonneg]
  have tr : B.trace = (Yᴴ * Y).trace := by
    unfold B
    rw [trace_mul_comm, conjTranspose_mul, ← mul_assoc, mul_assoc Y U, uni, mul_one,
        trace_mul_comm]
  have sqtr : (B * B).trace = ((Yᴴ * Y) * (Yᴴ * Y)).trace := by
    unfold B
    rw [gram_square, gram_square, conjTranspose_mul, ← mul_assoc, mul_assoc Y U, uni, mul_one]
  have d2 : (∑ i, B i i ^ 2) ≤ 16 * (n : ℝ)^3 := by
    have hb : B.IsHermitian := isHermitian_conjTranspose_mul_self _
    apply le_trans _ (sqtr.le.trans hu)
    conv_rhs => arg 1; lhs; rw [← hb.eq]
    rw [gram_trace]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j => B i j ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have est (i : Fin n) : 64 * n * B i i ≤
      4096 * (n : ℝ)^2 * min 1 (h.eigenvalues i / n) + B i i ^ 2 := by
    rcases le_total 1 (h.eigenvalues i / n) with hi|hi
    · rw [min_eq_left hi]; nlinarith [sq_nonneg (B i i - 32*n)]
    · rw [min_eq_right hi, show 4096 * (n : ℝ)^2 * (h.eigenvalues i / n)
          = 4096 * n * h.eigenvalues i by field_simp]
      have hp := (posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg i
      nlinarith [mul_le_mul_of_nonneg_left (bd i) hn.le, mul_nonneg hn.le hp]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => est i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hh
  rw [← tr] at hl
  simp only [trace,diag_apply] at hl
  rw [probe_eq, le_div_iff₀ hn]
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ)^2 by positivity)
  linarith only [hh,d2,mul_le_mul_of_nonneg_left hl hn.le]

lemma moments (a : ℕ) {v : ℝ} (hv : v ∈ Set.Icc (1:ℝ) 2) :
    (∑ b : Bool, ∑ z : Fin ((a + 1) ^ 2), entry a v b z) = 0 ∧
    (∑ b : Bool, ∑ z : Fin ((a + 1) ^ 2), (entry a v b z) ^ 2) /
      (2 * ((a : ℝ) + 1) ^ 2) = v := by
  have hz (z : Fin ((a+1)^2)) : z.val = 0 ↔ z = 0 := by simp
  simp only [entry, hz, ite_pow, sign, Fintype.sum_bool, Finset.sum_ite_eq']
  simp [mul_pow,Real.sq_sqrt (show 0 ≤ v from zero_le_one.trans hv.1)]
  field_simp
  simp
  ring

lemma sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

def pair (b : Signs n) (i j k : Fin n) : ℝ := sign (b (i,k)) * sign (b (j,k))
def correlation (b : Signs n) (i j : Fin n) : ℝ := ∑ k, pair b i j k
def energy (b : Signs n) : ℝ := ∑ i, ∑ j, correlation b i j ^ 2

lemma cancel (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l) :
    (∑ b : Signs n, pair b i j k * pair b i j l) = 0 := by
  let f : Signs n → Signs n := fun b => Function.update b (i,k) (!b (i,k))
  have inv : Function.Involutive f := fun b => by
    simp [f, Function.update_idem]
  let e : Signs n ≃ Signs n := ⟨f,f,inv,inv⟩
  let t (b : Signs n) := pair b i j k * pair b i j l
  have flip (b : Signs n) : t (e b) = -t b := by
    change t (f b) = _
    have hs (c : Bool) : sign (!c) = - sign c := by cases c <;> simp [sign]
    simp [t, pair, f, hij.symm, hkl.symm, hs]
  have h := e.sum_comp t
  simp_rw [flip, Finset.sum_neg_distrib] at h
  change (∑ b, t b) = 0
  linarith

lemma corr_moment (i j : Fin n) :
    (∑ b : Signs n, correlation b i j ^ 2) ≤
      (Fintype.card (Signs n) : ℝ) * ((if i = j then (n : ℝ)^2 else 0) + n) := by
  by_cases hij : i = j
  · subst j
    have d (b : Signs n) : correlation b i i = n := by
      simp [correlation, pair, ← sq, sign_sq]
    simp only [if_true, d, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have he (k l : Fin n) :
      (∑ b : Signs n, pair b i j k * pair b i j l)
        = if k = l then (Fintype.card (Signs n) : ℝ) else 0 := by
    split_ifs with h
    · subst l; simp [← sq, pair, mul_pow, sign_sq]
    · exact cancel i j k l hij h
  simp only [correlation, sq, Finset.sum_mul_sum, if_neg hij, zero_add]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  simp [he, mul_comm]

lemma total_energy :
    (∑ b : Signs n, energy b) ≤ (Fintype.card (Signs n) : ℝ) * (2 * (n : ℝ)^3) := by
  unfold energy
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun j _ => corr_moment i j))) ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

def goodSigns (n : ℕ) : Finset (Signs n) := by
  classical
  exact Finset.univ.filter (fun b => energy b ≤ 4 * (n : ℝ)^3)

lemma many_signs (hn : 0 < n) :
    Fintype.card (Signs n) ≤ 2 * (goodSigns n).card := by
  classical
  let s := (Finset.univ : Finset (Signs n)).filter (fun b => ¬ energy b ≤ 4 * (n : ℝ)^3)
  have hsum : (s.card : ℝ) * (4 * (n : ℝ)^3) ≤ ∑ b : Signs n, energy b := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum fun b hb => (not_le.mp (Finset.mem_filter.mp hb).2).le)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_)
    exact fun b _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have small : 2 * s.card ≤ Fintype.card (Signs n) := by
    suffices 2 * (s.card : ℝ) ≤ Fintype.card (Signs n) by exact_mod_cast this
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2 * (n : ℝ)^3 by positivity)
    linarith only [hsum.trans total_energy]
  have hcard : (goodSigns n).card + s.card = Fintype.card (Signs n) :=
    (Finset.card_filter_add_card_filter_not _).trans Finset.card_univ
  omega

lemma dense_test (r : ℕ → ℕ) (m : ℕ) (hn : 0 < n) (hm : 2*m ≤ n)
    (hd : ∀ i : Fin n, m ≤ i.val → r i = 0)
    (v : Fin n → ℝ) (hv : v ∈ Set.Icc (1 : Fin n → ℝ) 2)
    (b : Signs n) (hb : b ∈ goodSigns n) (z : Marks r n) :
    1 / 256 ≤ statistic (sample r n v b z) probe := by
  let w (i : Fin n) : ℝ := if m ≤ i.val then Real.sqrt (v i) else 0
  let Y : Mat n := of fun i j => w i * sign (b (i,j))
  have ws (i : Fin n) : w i ^ 2 = if m ≤ i.val then v i else 0 := by
    have vi : 1 ≤ v i := hv.1 i
    unfold w
    split <;> simp [Real.sq_sqrt (zero_le_one.trans vi)]
  have wu (i : Fin n) : w i ^ 2 ≤ 2 := by
    rw [ws]
    split
    · exact hv.2 i
    · norm_num
  apply dense_bound _ Y (by positivity)
  · intro i
    by_cases h : m ≤ i.val
    · left; intro j
      have ez : (z (i,j)).val = 0 := by
        have h1 : (z (i,j)).val < (r i + 1)^2 := (z (i,j)).isLt
        conv at h1 => rhs; rw [hd i h]
        omega
      simp only [sample, of_apply, entry, if_pos ez, Y, w, if_pos h]
      rw [hd i h]
      push_cast
      ring
    · right; intro j; simp [Y,w,h]
  · have muln : (n : ℝ)/2 ≤ ∑ i, w i ^ 2 := by
      let S : Finset (Fin n) := Finset.univ.filter fun i => m ≤ i.val
      have hc : n - m ≤ S.card := by
        let f : Fin (n - m) → S := fun k =>
          ⟨⟨k.val + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        have hin : Function.Injective f := by
          intro i j h
          apply Fin.ext
          exact Nat.add_right_cancel (congrArg (fun x : S => x.val.val) h)
        simpa using Fintype.card_le_of_injective f hin
      have hc' : (n : ℝ) ≤ 2 * S.card := by
        exact_mod_cast (show n ≤ 2 * S.card by omega)
      calc
        _ ≤ ∑ _i ∈ S, (1:ℝ) := by simp; linarith
        _ ≤ ∑ i ∈ S, w i ^ 2 := Finset.sum_le_sum fun i hi => by
          rw [ws, if_pos (Finset.mem_filter.mp hi).2]; exact hv.1 i
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)
    rw [gram_trace]
    simp only [Y, of_apply, mul_pow, sign_sq, mul_one, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left muln (Nat.cast_nonneg n)]
  · have hz (i j : Fin n) : (Y * Yᴴ) i j = w i * w j * correlation b i j := by
      simp only [Y, mul_apply, of_apply, conjTranspose_apply, star_trivial, correlation, pair,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [gram_square]
    calc
      _ ≤ 4 * energy b := by
        unfold energy
        simp only [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [hz, mul_pow, mul_pow]
        gcongr
        nlinarith [mul_le_mul (wu i) (wu j) (sq_nonneg _) (by norm_num)]
      _ ≤ _ := by
        have hh : energy b ≤ 4 * (n : ℝ)^3 := (Finset.mem_filter.mp hb).2
        linarith

def goodMarks (r : ℕ → ℕ) (n m : ℕ) : Finset (Marks r n) := by
  classical
  exact Finset.univ.filter (fun z => ∀ p : Fin n × Fin n, m ≤ p.1.val → (z p).val ≠ 0)

lemma count_zero (r : ℕ → ℕ) (p : Fin n × Fin n) :
    (r p.1 + 1)^2 * (∑ z : Marks r n, if (z p).val = 0 then 1 else 0) =
      Fintype.card (Marks r n) := by
  classical
  let β (q : Fin n × Fin n) := Fin ((r q.1 + 1)^2)
  let e := Equiv.piSplitAt p β
  have he := e.symm.sum_comp (fun z : Marks r n => if (z p).val = 0 then (1:ℕ) else 0)
  rw [← he, Fintype.card_congr e, Fintype.card_prod, Fintype.sum_prod_type]
  have h0 (a : β p) : a.val = 0 ↔ a = 0 := by simp
  simp [e, Equiv.piSplitAt_symm_apply, h0, β]

lemma many_marks (r : ℕ → ℕ) (m : ℕ) (hn : 0 < n)
    (hs : ∀ i : Fin n, m ≤ i.val → 2*n^2 ≤ (r i + 1)^2) :
    Fintype.card (Marks r n) ≤ 2 * (goodMarks r n m).card := by
  classical
  let W (p : Fin n × Fin n) (z : Marks r n) :=
    if m ≤ p.1.val then if (z p).val = 0 then 1 else 0 else (0 : ℕ)
  let fail (z : Marks r n) := ¬ ∀ p, m ≤ p.1.val → (z p).val ≠ 0
  let s := Finset.univ.filter fail
  have ub (p : Fin n × Fin n) :
      2*n^2 * (∑ z : Marks r n, W p z) ≤ Fintype.card (Marks r n) := by
    by_cases h : m ≤ p.1.val
    · simp only [W, if_pos h]
      exact (Nat.mul_le_mul_right _ (hs p.1 h)).trans_eq (count_zero r p)
    · simp [W,h]
  have hsum : s.card ≤ ∑ z : Marks r n, ∑ p, W p z := by
    change (Finset.univ.filter fail).card ≤ _
    rw [← Nat.cast_id (Finset.univ.filter fail).card, ← Finset.sum_boole]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases h : fail z
    · rw [if_pos h]
      unfold fail at h
      push Not at h
      obtain ⟨p,hp,hz⟩ := h
      exact le_trans (show 1 ≤ W p z by simp only [W,if_pos hp,if_pos hz,le_refl])
        (Finset.single_le_sum (f := fun q => W q z) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ p))
    · rw [if_neg h]
      exact Nat.zero_le _
  have small : 2 * s.card ≤ Fintype.card (Marks r n) := by
    apply le_of_mul_le_mul_left _ (show 0 < n ^ 2 by positivity)
    calc
      _ = 2*n^2 * s.card := by ring
      _ ≤ 2*n^2 * (∑ z : Marks r n, ∑ p, W p z) := Nat.mul_le_mul_left _ hsum
      _ = ∑ p, 2*n^2 * (∑ z : Marks r n, W p z) := by rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _p : Fin n × Fin n, Fintype.card (Marks r n) := Finset.sum_le_sum fun p _ => ub p
      _ = _ := by simp [sq]
  have hcard : (goodMarks r n m).card + s.card = Fintype.card (Marks r n) :=
    (Finset.card_filter_add_card_filter_not _).trans Finset.card_univ
  omega

lemma sparse_test (r : ℕ → ℕ) (m : ℕ) (v : Fin n → ℝ)
    (b : Signs n) (z : Marks r n) (hz : z ∈ goodMarks r n m) :
    statistic (sample r n v b z) probe ≤ (m : ℝ) / n := by
  apply sparse_rank
  intro i j hi
  exact if_neg ((Finset.mem_filter.mp hz).2 (i,j) hi)

lemma half_count {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (s : Finset α)
    (hs : Fintype.card α ≤ 2 * s.card) :
    (1:ℝ≥0∞) / 2 ≤ (PMF.uniformOfFintype α).toMeasure (s : Set α) := by
  classical
  rw [PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete, ← Set.toFinset_card, show (s : Set α).toFinset = s by ext; simp]
  rw [ENNReal.le_div_iff_mul_le (by simp [Fintype.card_ne_zero]) (by simp), mul_comm, div_eq_mul_inv, one_mul, ← div_eq_mul_inv,
    ENNReal.div_le_iff (by norm_num) (by norm_num), mul_comm]
  exact_mod_cast hs

lemma volume_box (n : ℕ) :
    (volume.restrict (Set.Icc (1 : Fin n → ℝ) 2)) (Set.Icc (1 : Fin n → ℝ) 2) = 1 := by
  rw [Measure.restrict_apply_self, Real.volume_Icc_pi]
  norm_num [Pi.one_apply,Pi.ofNat_apply]

lemma sign_event (r : ℕ → ℕ) (s : Finset (Signs n))
    (hs : Fintype.card (Signs n) ≤ 2 * s.card) (c ε : ℝ)
    (h : ∀ v ∈ Set.Icc (1 : Fin n → ℝ) 2, ∀ b ∈ s, ∀ z : Marks r n,
      ε ≤ |statistic (sample r n v b z) probe - c|) :
    (1:ℝ≥0∞)/2 ≤ bad r probe c ε n := by
  let S := (Set.Icc (1 : Fin n → ℝ) 2) ×ˢ ((s : Set (Signs n)) ×ˢ (Set.univ : Set (Marks r n)))
  have he : (1:ℝ≥0∞)/2 ≤ law r n S := by
    unfold law S
    rw [Measure.prod_prod, Measure.prod_prod, volume_box, measure_univ, mul_one, one_mul]
    exact half_count s hs
  exact he.trans (measure_mono fun ω hω => h ω.1 hω.1 ω.2.1 hω.2.1 ω.2.2)

lemma mark_event (r : ℕ → ℕ) (s : Finset (Marks r n))
    (hs : Fintype.card (Marks r n) ≤ 2 * s.card) (c ε : ℝ)
    (h : ∀ v : Fin n → ℝ, ∀ b : Signs n, ∀ z ∈ s,
      ε ≤ |statistic (sample r n v b z) probe - c|) :
    (1:ℝ≥0∞)/2 ≤ bad r probe c ε n := by
  let S := (Set.Icc (1 : Fin n → ℝ) 2) ×ˢ ((Set.univ : Set (Signs n)) ×ˢ (s : Set (Marks r n)))
  have he : (1:ℝ≥0∞)/2 ≤ law r n S := by
    unfold law S
    rw [Measure.prod_prod, Measure.prod_prod, volume_box, measure_univ, one_mul, one_mul]
    exact half_count s hs
  exact he.trans (measure_mono fun ω hω => h ω.1 ω.2.1 ω.2.2 hω.2.2)

def base (t : ℕ) := (2048 ^ 2 : ℕ) ^ t

lemma base_mono : StrictMono base :=
  pow_right_strictMono₀ (by norm_num : (1:ℕ) < 2048 ^ 2)

open Classical in
def blocks (i : ℕ) : ℕ :=
  if ∃ t, base t ≤ i ∧ i < 2048 * base t then 0 else (i + 1)^2

lemma sparse_block (t i : ℕ) (hl : 2048 * base t ≤ i)
    (hu : i < 2048 * (2048 * base t)) : blocks i = (i+1)^2 := by
  apply if_neg
  rintro ⟨k,hk,hk'⟩
  rcases le_or_gt k t with h|h
  · have := base_mono.monotone h
    omega
  · have := base_mono.monotone (show t+1 ≤ k by omega)
    rw [show base (t+1) = base t * 2048^2 by simp [base,pow_succ]] at this
    omega

lemma mark_size {m i : ℕ} (hm : 4096 ≤ m) (hi : m ≤ i) :
    2 * (2048*m)^2 ≤ ((i+1)^2+1)^2 := by
  calc
    _ ≤ (4096*m)^2 := by ring_nf; omega
    _ ≤ (m*m)^2 := by gcongr
    _ ≤ _ := by
      gcongr
      nlinarith

lemma event_dense {m n : ℕ} (hn : 0 < n) (hm : 2*m ≤ n)
    (hd : ∀ i : Fin n, m ≤ i.val → blocks i = 0)
    (c : ℝ) (h : c ≤ 1/512) :
    (1:ℝ≥0∞)/2 ≤ bad blocks probe c (1/1024) n := by
  refine sign_event blocks _ (many_signs hn) _ _ ?_
  intro v hv b hb z
  have ht := dense_test blocks m hn hm hd v hv b hb z
  exact le_trans (by linarith : 1/1024 ≤ statistic (sample blocks n v b z) probe - c)
    (le_abs_self _)

lemma event_sparse {m n : ℕ} (hn : 0 < n) (hm : 2048*m ≤ n)
    (hs : ∀ i : Fin n, m ≤ i.val → 2 * n^2 ≤ (blocks i + 1)^2)
    (c : ℝ) (h : 1/512 ≤ c) :
    (1:ℝ≥0∞)/2 ≤ bad blocks probe c (1/1024) n := by
  refine mark_event blocks _ (many_marks blocks m hn hs) _ _ ?_
  intro v b z hz
  have hu := sparse_test blocks m v b z hz
  have hq : (m:ℝ)/n ≤ 1/2048 := by
    rw [div_le_iff₀ (by positivity : 0 < (n : ℝ))]
    have hm' : (2048:ℝ)*m ≤ n := by exact_mod_cast hm
    linarith
  refine le_trans ?_ (neg_le_abs _)
  linarith only [hu,hq,h]

lemma oscillate (c : ℝ) :
    ¬ Tendsto (bad blocks probe c (1/1024)) atTop (𝓝 0) := by
  intro hc
  have hp : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds hp))
  let t := N + 4096
  have big : N + 4096 ≤ base t := base_mono.id_le t
  rcases le_total c (1/512) with h|h
  · let n := 2048 * base t
    have hn : 0 < n := by unfold n; omega
    have hd (i : Fin n) (hi : base t ≤ i.val) : blocks i = 0 :=
      if_pos ⟨t,hi,i.isLt⟩
    exact (not_le.mpr (hN n (by unfold n; omega)))
      (event_dense hn (by unfold n; omega) hd c h)
  · let m := 2048 * base t
    let n := 2048 * m
    have hm : 4096 ≤ m := by unfold m; omega
    have hn : 0 < n := by unfold n; omega
    have hs (i : Fin n) (hi : m ≤ i.val) : 2 * n^2 ≤ (blocks i + 1)^2 := by
      rw [sparse_block t i hi i.isLt]
      exact mark_size hm hi
    exact (not_le.mpr (hN n (by unfold n m; omega)))
      (event_sparse hn le_rfl hs c h)

end
end RowBlocks

open RowBlocks

theorem OMA.solution : type_of% @OMA.S_mo_309316.main := by
  refine ⟨blocks, fun i _ hv => moments (blocks i) hv, probe, ?_, ?_,
    fun c => ⟨1/1024, by norm_num, oscillate c⟩⟩
  · exact continuous_const.min (continuous_id.pow 2)
  · intro t
    rw [abs_of_nonneg (show 0 ≤ probe t from le_min zero_le_one (sq_nonneg _))]
    exact min_le_left _ _
