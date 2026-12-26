import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1

-- Credit: @damred
-- Credit: @bigdegenenergy
-- The definitions and coordinate lemmas below are private in the reduction.
-- Reproduce them here to work directly with the specified barycentric coordinates.

namespace ArcCompatibility
open Set
open scoped BigOperators Classical

private abbrev topBdry {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + (i.val - 1), by omega⟩

private abbrev botBdry {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + k' + (i.val - 1), by omega⟩

private abbrev polyVert {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + 2 * k' + extra + (i.val - 1), by omega⟩

private abbrev incM (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + k')) ↪ Fin ((m + 2 * k' + extra + k') + 3) :=
  Fin.castLEEmb (Nat.le_add_right _ 3)

private abbrev cu₀ {m k' extra : ℕ} (u : Fin m) : Fin ((m + 2 * k' + extra + k') + 3) := ⟨u.val, by omega⟩
private abbrev cv₀ {m k' extra : ℕ} (v : Fin m) : Fin ((m + 2 * k' + extra + k') + 3) := ⟨v.val, by omega⟩
private abbrev cL₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (topBdry (extra := extra) u v i)
private abbrev cR₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (botBdry (extra := extra) u v i)
private abbrev cQ₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (polyVert (extra := extra) u v i)

private abbrev cTopA₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val, by omega⟩, cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
   cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cTopB₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cL₀ (extra := extra) u v ⟨i.val + 2, by omega⟩,
   cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cBotC₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cQ₀ (extra := extra) u v ⟨i.val, by omega⟩,
   cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cBotD₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
   cR₀ (extra := extra) u v ⟨i.val + 2, by omega⟩}

private def cTinTop {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  (Finset.univ.image (cTopA₀ (extra := extra) u v)) ∪ (Finset.univ.image (cTopB₀ (extra := extra) u v))
private def cTinBot {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  (Finset.univ.image (cBotC₀ (extra := extra) u v)) ∪ (Finset.univ.image (cBotD₀ (extra := extra) u v))
private def cTin {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  cTinTop (extra := extra) u v ∪ cTinBot (extra := extra) u v

private abbrev cTopC (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + 5)) := ⟨(m + 2 * k' + extra) + 3, by omega⟩
private abbrev cBotC (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + 5)) := ⟨(m + 2 * k' + extra) + 4, by omega⟩
private abbrev cu_n {m k' extra : ℕ} (u : Fin m) : Fin ((m + 2 * k' + extra + 5)) := ⟨u.val, by omega⟩
private abbrev cv_n {m k' extra : ℕ} (v : Fin m) : Fin ((m + 2 * k' + extra + 5)) := ⟨v.val, by omega⟩
private def RealSet {ι : Type*} [Fintype ι] (F : Finset (Finset ι)) : Set (ι → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ F, ∀ v, x v ≠ 0 → v ∈ t}

private abbrev OldN (m k extra : ℕ) := (m + 2 * k + extra + k) + 3
private abbrev NewN (m k extra : ℕ) := (m + 2 * k + extra + 5)

private abbrev onArc {m k extra : ℕ} (u v : Fin m) (t : Set.Icc (0 : ℝ) 1)
    (x : Fin (NewN m k extra) → ℝ) : Prop :=
  x (cu_n (k' := k) (extra := extra) u) = 1 - t.1 ∧
  x (cv_n (k' := k) (extra := extra) v) = t.1 ∧
  ∀ z, z ≠ cu_n (k' := k) (extra := extra) u →
    z ≠ cv_n (k' := k) (extra := extra) v → x z = 0

private noncomputable abbrev oldArc {m k extra : ℕ} (u v : Fin m) (t : Set.Icc (0 : ℝ) 1)
    (w : Fin (OldN m k extra)) : ℝ :=
  let s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ)
  let j : ℕ := min k ⌊s⌋₊
  let r : ℝ := s - (j : ℝ)
  if w = cQ₀ (k' := k) (extra := extra) u v ⟨j, by omega⟩ then 1 - r
  else if w = cQ₀ (k' := k) (extra := extra) u v ⟨j + 1, by omega⟩ then r else 0

private noncomputable def boundaryVertex {m k : ℕ} (u v : Fin m) (i : ℕ) :
    ℝ × ℝ :=
  if i = u.val then (0, 0)
  else if i = v.val then ((k : ℝ) + 1, 0)
  else if m ≤ i ∧ i < m + k then ((i - m + 1 : ℕ), 1)
  else if m + k ≤ i ∧ i < m + 2 * k then ((i - (m + k) + 1 : ℕ), -1)
  else (0, 0)

private noncomputable def oldVertex {m k extra : ℕ} (u v : Fin m)
    (w : Fin (OldN m k extra)) : ℝ × ℝ :=
  if m + 2 * k + extra ≤ w.val ∧ w.val < m + 2 * k + extra + k then
    ((w.val - (m + 2 * k + extra) + 1 : ℕ), 0)
  else boundaryVertex (k := k) u v w.val

private noncomputable def newVertex {m k extra : ℕ} (u v : Fin m)
    (z : Fin (NewN m k extra)) : ℝ × ℝ :=
  if z = cTopC m k extra then (((k : ℝ) + 1) / 2, 1 / 2)
  else if z = cBotC m k extra then (((k : ℝ) + 1) / 2, -1 / 2)
  else boundaryVertex (k := k) u v z.val

private noncomputable def moment {ι : Type*} [Fintype ι] (p : ι → ℝ × ℝ)
    (x : ι → ℝ) : ℝ × ℝ :=
  (∑ i, x i * (p i).1, ∑ i, x i * (p i).2)

-- The old broken arc and new straight edge have identical affine coordinates.
private def ArcData : Prop :=
  ∀ {m k extra : ℕ}, 1 ≤ k → ∀ {u v : Fin m}, u ≠ v →
    ∀ t x, onArc (k := k) (extra := extra) u v t x →
      oldArc u v t ∈ RealSet (cTin (k' := k) (extra := extra) u v) ∧
      moment (oldVertex (k := k) (extra := extra) u v) (oldArc u v t) =
        moment (newVertex (k := k) (extra := extra) u v) x

private theorem q_value {m k extra : ℕ} (u v : Fin m) (i : Fin (k + 2)) :
    (cQ₀ (k' := k) (extra := extra) u v i).val =
      if i.val = 0 then u.val else if i.val = k + 1 then v.val
      else m + 2 * k + extra + (i.val - 1) := by
  by_cases h0 : i.val = 0
  · simp [cQ₀, incM, polyVert, h0]
  · by_cases h1 : i.val = k + 1 <;> simp [cQ₀, incM, polyVert, h0, h1]

private theorem endpoint_old {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v) :
    oldVertex (k := k) (extra := extra) u v (cu₀ u) = (0, 0) ∧
    oldVertex (k := k) (extra := extra) u v (cv₀ v) = ((k : ℝ) + 1, 0) := by
  have hu : ¬ (m + 2 * k + extra ≤ u.val ∧ u.val < m + 2 * k + extra + k) := by
    have := u.isLt
    omega
  have hv : ¬ (m + 2 * k + extra ≤ v.val ∧ v.val < m + 2 * k + extra + k) := by
    have := v.isLt
    omega
  have hne : v.val ≠ u.val := fun h => huv (Fin.ext h.symm)
  exact ⟨by simp [oldVertex, boundaryVertex, hu], by simp [oldVertex, boundaryVertex, hv, hne]⟩

private theorem q_position {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v)
    (i : Fin (k + 2)) :
    oldVertex (k := k) (extra := extra) u v (cQ₀ (extra := extra) u v i) =
      ((i.val : ℝ), 0) := by
  by_cases h0 : i.val = 0
  · have he : cQ₀ (k' := k) (extra := extra) u v i = cu₀ u :=
      Fin.ext (by rw [q_value, if_pos h0])
    rw [he, (endpoint_old (k := k) (extra := extra) huv).1, h0, Nat.cast_zero]
  · by_cases h1 : i.val = k + 1
    · have he : cQ₀ (k' := k) (extra := extra) u v i = cv₀ v :=
        Fin.ext (by rw [q_value, if_neg h0, if_pos h1])
      rw [he, (endpoint_old (k := k) (extra := extra) huv).2, h1, Nat.cast_add, Nat.cast_one]
    · have hi : i.val < k + 2 := i.isLt
      have hh : m + 2 * k + extra ≤ m + 2 * k + extra + (i.val - 1) ∧
          m + 2 * k + extra + (i.val - 1) < m + 2 * k + extra + k := by omega
      have hn : m + 2 * k + extra + (i.val - 1) - (m + 2 * k + extra) + 1 = i.val := by omega
      unfold oldVertex
      rw [q_value, if_neg h0, if_neg h1, if_pos hh, hn]

private theorem endpoint_new {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v) :
    newVertex (k := k) (extra := extra) u v (cu_n u) = (0, 0) ∧
    newVertex (k := k) (extra := extra) u v (cv_n v) = ((k : ℝ) + 1, 0) := by
  have hne : v.val ≠ u.val := fun h => huv (Fin.ext h.symm)
  have h (a : Fin m) : cu_n (k' := k) (extra := extra) a ≠ cTopC m k extra ∧
      cu_n (k' := k) (extra := extra) a ≠ cBotC m k extra := by
    have ha := a.isLt
    constructor <;> intro e <;> have he := congrArg Fin.val e <;>
      change a.val = _ at he <;> dsimp at he <;> omega
  exact ⟨by simp [newVertex, (h u).1, (h u).2, boundaryVertex],
    by simpa only using (show newVertex (k := k) (extra := extra) u v (cu_n v) = _ by
      simp [newVertex, (h v).1, (h v).2, boundaryVertex, hne])⟩

private theorem two_sum {ι : Type} [Fintype ι] {a b : ι} (h : a ≠ b)
    (f : ι → ℝ) (hz : ∀ i, i ≠ a → i ≠ b → f i = 0) : ∑ i, f i = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset ι)) (by
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hz i hi.1 hi.2)]
  rw [Finset.sum_pair h]

private theorem two_moment {ι : Type} [Fintype ι] {a b : ι} (h : a ≠ b)
    (p : ι → ℝ × ℝ) (x : ι → ℝ) (hz : ∀ i, i ≠ a → i ≠ b → x i = 0)
    {A B : ℝ} (ha : p a = (A,0)) (hb : p b = (B,0)) :
    moment p x = (x a * A + x b * B, 0) := by
  unfold moment
  rw [two_sum h (fun i => x i * (p i).1) (fun i hi hj => by rw [hz i hi hj, zero_mul]),
      two_sum h (fun i => x i * (p i).2) (fun i hi hj => by rw [hz i hi hj, zero_mul])]
  simp [ha, hb]

-- Each segment lies in the top triangulation, including the segment ending at v.
private theorem segment_face {m k extra : ℕ} (u v : Fin m) (hk : 1 ≤ k)
    (j : ℕ) (hj : j ≤ k) :
    ∃ T ∈ cTin (k' := k) (extra := extra) u v,
      cQ₀ (k' := k) (extra := extra) u v ⟨j, by omega⟩ ∈ T ∧
      cQ₀ (k' := k) (extra := extra) u v ⟨j + 1, by omega⟩ ∈ T := by
  rcases lt_or_eq_of_le hj with hj | rfl
  · let i : Fin k := ⟨j, hj⟩
    refine ⟨cTopA₀ (extra := extra) u v i, Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))), ?_, ?_⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · let i : Fin j := ⟨j - 1, by omega⟩
    let a : Fin (j+2) := ⟨i.val + 1, by omega⟩
    let b : Fin (j+2) := ⟨i.val + 2, by omega⟩
    have ea : a.val = j := by simp only [a, i]; omega
    have eb : b.val = j + 1 := by simp only [b, i]; omega
    have h₁ : cQ₀ (k' := j) (extra := extra) u v ⟨j, by omega⟩ =
        cQ₀ (extra := extra) u v a := congrArg _ (Fin.ext ea.symm)
    have h₂ : cQ₀ (k' := j) (extra := extra) u v ⟨j+1, by omega⟩ =
        cL₀ (extra := extra) u v b := by
      apply Fin.ext
      rw [q_value]
      simp [cL₀, incM, topBdry, eb]
    refine ⟨cTopB₀ (extra := extra) u v i, Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))), ?_, ?_⟩
    · rw [h₁]
      exact Finset.mem_insert_self _ _
    · rw [h₂]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

private theorem clamped {s : ℝ} {k : ℕ} (h0 : 0 ≤ s) (h1 : s ≤ (k : ℝ) + 1) :
    0 ≤ s - (min k ⌊s⌋₊ : ℕ) ∧ s - (min k ⌊s⌋₊ : ℕ) ≤ 1 := by
  constructor
  · exact sub_nonneg.mpr ((Nat.cast_le.mpr (min_le_right k ⌊s⌋₊)).trans (Nat.floor_le h0))
  · rcases le_total k ⌊s⌋₊ with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith [Nat.lt_floor_add_one s]

set_option maxHeartbeats 900000 in
private theorem compatible : ArcData := by
  intro m k extra hk u v huv t x hx
  let s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ)
  let j := min k ⌊s⌋₊
  let r : ℝ := s - j
  have hj : j ≤ k := min_le_left _ _
  have hs : s ≤ (k : ℝ) + 1 := by
    simpa only [s, Nat.cast_add, Nat.cast_one, one_mul] using
      mul_le_mul_of_nonneg_right t.property.2 (Nat.cast_nonneg (α := ℝ) (k + 1))
  have hr : 0 ≤ r ∧ r ≤ 1 :=
    clamped (mul_nonneg t.property.1 (Nat.cast_nonneg _)) hs
  let a := cQ₀ (k' := k) (extra := extra) u v ⟨j, by omega⟩
  let b := cQ₀ (k' := k) (extra := extra) u v ⟨j+1, by omega⟩
  let p := oldVertex (k := k) (extra := extra) u v
  let y := oldArc (k := k) (extra := extra) u v t
  have ha : p a = ((j : ℝ),0) := q_position huv _
  have hb : p b = (((j + 1 : ℕ) : ℝ),0) := q_position huv _
  have hab : a ≠ b := by
    intro e
    rw [e, hb] at ha
    have h := congrArg Prod.fst ha
    simp at h
  have form (w) : y w = if w = a then 1 - r else if w = b then r else 0 := rfl
  have ya : y a = 1 - r := by rw [form, if_pos rfl]
  have yb : y b = r := by rw [form, if_neg hab.symm, if_pos rfl]
  have hz : ∀ w, w ≠ a → w ≠ b → y w = 0 := by
    intro w h₁ h₂
    rw [form, if_neg h₁, if_neg h₂]
  change y ∈ RealSet _ ∧ moment p y = _
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro w
      rw [form]
      split
      · exact sub_nonneg.mpr hr.2
      · split
        · exact hr.1
        · exact le_rfl
    · rw [two_sum hab y hz, ya, yb, sub_add_cancel]
    · obtain ⟨T, ht, h₁, h₂⟩ := segment_face (extra := extra) u v hk j hj
      refine ⟨T, ht, fun w hw => ?_⟩
      by_cases hw₁ : w = a
      · exact hw₁.symm ▸ (show a ∈ T from h₁)
      by_cases hw₂ : w = b
      · exact hw₂.symm ▸ (show b ∈ T from h₂)
      exact (hw (hz w hw₁ hw₂)).elim
  · have he : cu_n (k' := k) (extra := extra) u ≠ cv_n v :=
      fun h => huv (Fin.ext (congrArg (@Fin.val (NewN m k extra)) h))
    obtain ⟨hu, hv⟩ := endpoint_new (k := k) (extra := extra) huv
    obtain ⟨xu, xv, xz⟩ := hx
    rw [two_moment hab p y hz ha hb, two_moment he _ x xz hu hv, ya, yb, xu, xv]
    simp only [r, s, Nat.cast_add, Nat.cast_one, Prod.mk.injEq, and_true]
    ring

end ArcCompatibility

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1.H4 := by
  exact ArcCompatibility.compatible
