import OMAStatements.S_oeis_a261986

/-!
  Search lemmas for OEIS A261986. The live-value search and coefficient
  bounds follow Neill Clift, The Crouton Algorithm for Optimal Addition Chains.
  https://www.additionchains.com/crouton.pdf
-/

namespace A261986
open OMA.S_oeis_a261986

/-- Extending a chain by copying its final operation preserves its target. -/
theorem pad {n r s : Nat} {c : Nat → Nat} (h : IsAdditionChain n r c)
    (hn : 1 < n) (hrs : r ≤ s) : ∃ d, IsAdditionChain n s d := by
  obtain ⟨h0, hr, hstep⟩ := h
  have hp : 0 < r := by
    by_contra! h
    have e : r = 0 := by omega
    rw [e, h0] at hr
    omega
  obtain ⟨j, hj, k, hk, e⟩ := hstep r hp le_rfl
  let d := fun i => if i ≤ r then c i else n
  refine ⟨d, by simpa [d] using h0, ?_, ?_⟩
  · rcases eq_or_lt_of_le hrs with rfl | hlt
    · simpa [d] using hr
    · simp [d, Nat.not_le_of_lt hlt]
  · intro i hi _
    by_cases h : i ≤ r
    · obtain ⟨a, ha, b, hb, hab⟩ := hstep i hi h
      have har : a ≤ r := by omega
      have hbr : b ≤ r := by omega
      exact ⟨a, ha, b, hb, by simpa [d, h, har, hbr] using hab⟩
    · have hjr : j ≤ r := by omega
      have hkr : k ≤ r := by omega
      exact ⟨j, by omega, k, by omega, by simpa [d, h, hjr, hkr, hr] using e⟩

private theorem positive {n r : Nat} {c : Nat → Nat} (h : IsAdditionChain n r c)
    (i : Nat) (hi : i ≤ r) : 0 < c i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hz : i = 0
    · simp [hz, h.1]
    · obtain ⟨j, hj, k, hk, e⟩ := h.2.2 i (by omega) hi
      have hj' := ih j hj (by omega)
      omega

/-- Remove repeated and oversized entries, then sort the remaining values. Each
summand survives, since it is positive and strictly smaller than its sum. -/
theorem normalize {n r : Nat} {c : Nat → Nat} (h : IsAdditionChain n r c) :
    ∃ s ≤ r, ∃ d, IsAdditionChain n s d ∧
      ∀ i j, i < j → j ≤ s → d i < d j := by
  let values := ((Finset.range (r + 1)).image c).filter (· ≤ n)
  have inValues (i : Nat) (hi : i ≤ r) (hc : c i ≤ n) : c i ∈ values :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩, hc⟩
  have nn : 0 < n := h.2.1 ▸ positive h r le_rfl
  have oneMem : 1 ∈ values := by simpa [h.1] using inValues 0 (by omega) (by rw [h.1]; omega)
  have lastMem : n ∈ values := by simpa [h.2.1] using inValues r le_rfl (by rw [h.2.1])
  have witness : values.Nonempty := ⟨1, oneMem⟩
  have occurs (v : Nat) (hv : v ∈ values) : ∃ i ≤ r, c i = v := by
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
    exact ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), e⟩
  have first : values.min' witness = 1 :=
    (values.min'_eq_iff witness 1).2 ⟨oneMem, fun v hv => by
      obtain ⟨i, hi, e⟩ := occurs v hv
      have := positive h i hi
      omega⟩
  have last : values.max' witness = n :=
    (values.max'_eq_iff witness n).2 ⟨lastMem, fun _ hv => (Finset.mem_filter.mp hv).2⟩
  let xs := values.sort
  let d := fun i => xs.getD i 0
  let s := xs.length - 1
  have len : 0 < xs.length := by simpa [xs, Finset.length_sort] using witness.card_pos
  have size : xs.length ≤ r+1 := by
    dsimp [xs]
    rw [Finset.length_sort]
    exact (Finset.card_filter_le ..).trans (Finset.card_image_le.trans (by simp))
  have start : d 0 = 1 := by
    rw [show d 0 = xs.getD 0 0 from rfl, List.getD_eq_getElem _ _ len]
    exact Finset.min'_eq_sorted_zero.symm.trans first
  have finish : d s = n := by
    rw [show d s = xs.getD s 0 from rfl, List.getD_eq_getElem _ _ (by dsimp [s]; omega)]
    exact Finset.max'_eq_sorted_last.symm.trans last
  have inc (i j : Nat) (hij : i < j) (hj : j < xs.length) : d i < d j := by
    have hi : i < xs.length := hij.trans hj
    change xs.getD i 0 < xs.getD j 0
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact (values.sortedLT_sort).strictMono_get (show (⟨i, hi⟩ : Fin xs.length) < ⟨j, hj⟩ from hij)
  refine ⟨s, by dsimp [s]; omega, d, ⟨start, finish, ?_⟩,
    fun i j hij hj => inc i j hij (by dsimp [s] at hj; omega)⟩
  intro i hi his
  have hil : i < xs.length := by dsimp [s] at his; omega
  have hm : d i ∈ values := by
    apply (Finset.mem_sort (· ≤ · : Nat → Nat → Prop)).mp
    change xs.getD i 0 ∈ xs
    simpa only [List.getD_eq_getElem _ _ hil] using List.getElem_mem (l := xs) hil
  obtain ⟨u, hur, eu⟩ := occurs (d i) hm
  have hdu : 1 < d i := start ▸ inc 0 i hi hil
  have hu : 1 ≤ u := by
    by_contra! hz
    have e : u = 0 := by omega
    rw [e, h.1] at eu
    omega
  obtain ⟨j, hj, k, hk, e⟩ := h.2.2 u hu hur
  have jp := positive h j (by omega)
  have kp := positive h k (by omega)
  have top : d i ≤ n := (Finset.mem_filter.mp hm).2
  have find (a : Nat) (ha : a ≤ r) (hlt : c a < d i) : ∃ b < i, d b = c a := by
    have av := inValues a ha (by omega)
    have mem : c a ∈ xs := (Finset.mem_sort (· ≤ · : Nat → Nat → Prop)).mpr av
    let b := xs.idxOf (c a)
    have bl : b < xs.length := List.idxOf_lt_length_of_mem mem
    have eq : d b = c a := by
      change xs.getD b 0 = c a
      rw [List.getD_eq_getElem _ _ bl]
      exact List.getElem_idxOf bl
    refine ⟨b, ?_, eq⟩
    rcases lt_trichotomy b i with hb | he | hb
    · exact hb
    · rw [he] at eq
      omega
    · have := inc i b hb bl
      omega
  obtain ⟨a, ha, ea⟩ := find j (by omega) (by omega)
  obtain ⟨b, hb, eb⟩ := find k (by omega) (by omega)
  exact ⟨a, ha, b, hb, by omega⟩

end A261986
#print axioms A261986.pad
#print axioms A261986.normalize

namespace A261986.Dual
open OMA.S_oeis_a261986

/-- Values available after a given number of scalar additions. -/
inductive Produced : Nat → Finset Nat → Prop
  | one : Produced 0 {1}
  | add {k values x y} : Produced k values → x ∈ values → y ∈ values →
      Produced (k+1) (insert (x+y) values)

theorem Produced.bound {k values} (h : Produced k values) :
    ∀ x ∈ values, x ≤ 2^k := by
  induction h with
  | one => simp
  | @add k values x y h hx hy ih =>
    intro a ha
    rw [Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · simpa only [Nat.pow_succ, Nat.mul_two] using Nat.add_le_add (ih _ hx) (ih _ hy)
    · exact (ih _ ha).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem Produced.pos {k values} (h : Produced k values) :
    ∀ x ∈ values, 0 < x := by
  induction h with
  | one => simp
  | @add k values x y h hx hy ih =>
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Nat.add_pos_left (ih _ hx) _
    · exact ih _ hb

/-- The active coefficients are read from highest index to lowest. -/
def weighted (c : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: w => a * c w.length + weighted c w

private def deposit (a i : Nat) : List Nat → List Nat
  | [] => []
  | b :: w => if i = w.length then (b+a)::w else b::deposit a i w

@[simp] private theorem deposit_length (a i : Nat) (w : List Nat) :
    (deposit a i w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [deposit]; split <;> simp [ih]

private theorem weighted_deposit (c a i) (w : List Nat) (hi : i < w.length) :
    weighted c (deposit a i w) = weighted c w + a*c i := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    simp only [deposit]
    split
    · rename_i h
      simp only [weighted, Nat.add_mul, h]
      omega
    · rename_i h
      have hh : i < w.length := by simp at hi; omega
      simp only [weighted, deposit_length, ih hh]
      omega

def liveCount : List Nat → Nat
  | [] => 0
  | b :: w => (if b = 0 then 0 else 1) + liveCount w

def Covered (values : Finset Nat) (w : List Nat) : Prop :=
  ∀ x ∈ w, x = 0 ∨ x ∈ values

private theorem update {k values w i a} (made : Produced k values)
    (old : Covered values w) (ha : a ∈ values) (ha0 : a ≠ 0) (hi : i < w.length) :
    ∃ pay ≤ 1, ∃ newValues,
      Produced (k+pay) newValues ∧ values ⊆ newValues ∧ Covered newValues (deposit a i w) ∧
        liveCount (deposit a i w) + pay = liveCount w + 1 := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    have head : b = 0 ∨ b ∈ values := old b (by simp)
    have tail : Covered values w := fun x hx => old x (by simp [hx])
    by_cases atHead : i = w.length
    · rw [deposit, if_pos atHead]
      rcases head with hz | hb
      · subst b
        refine ⟨0, by decide, values, by simpa using made, Finset.Subset.rfl, ?_, ?_⟩
        · simpa using (show Covered values (a :: w) from by
            intro x hx
            rcases List.mem_cons.mp hx with e | e
            · exact Or.inr (e ▸ ha)
            · exact tail x e)
        · simp [liveCount, ha0, Nat.add_comm]
      · refine ⟨1, le_rfl, insert (b+a) values, made.add hb ha,
          Finset.subset_insert _ _, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hw
          · exact Or.inr (Finset.mem_insert_self _ _)
          · exact (tail x hw).imp_right (fun h => Finset.mem_insert_of_mem h)
        · have hb0 : b ≠ 0 := by
            exact Nat.ne_of_gt (made.pos b hb)

          simp [liveCount, hb0]
    · have hlt : i < w.length := by simp at hi; omega
      obtain ⟨pay, hp, vals, hm, hv, hc, heq⟩ := ih tail hlt
      refine ⟨pay, hp, vals, hm, hv, ?_, ?_⟩
      · rw [deposit, if_neg atHead]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact head.imp_right (fun hx => hv hx)
        · exact hc x hx
      · simp only [deposit, if_neg atHead, liveCount]
        omega

/-- The prefix entries used by a suffix with the given coefficients. -/
def liveValues (c : Nat → Nat) : List Nat → Finset Nat
  | [] => ∅
  | b::w => if b = 0 then liveValues c w else insert (c w.length) (liveValues c w)

private theorem deposit_liveValues {c : Nat → Nat} {a i : Nat} {w : List Nat}
    (ha : a ≠ 0) (hi : i < w.length) :
    liveValues c (deposit a i w) = insert (c i) (liveValues c w) := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    by_cases atHead : i = w.length
    · by_cases hz : b = 0
      · simp [deposit, atHead, liveValues, hz, ha]
      · simp [deposit, atHead, liveValues, hz]
    · have hlt : i < w.length := by simp at hi; omega
      by_cases hz : b = 0
      · simp [deposit, liveValues, atHead, hz, ih hlt]
      · simp [deposit, liveValues, atHead, hz, ih hlt, Finset.insert_comm]

/-- A reverse substitution either skips an unused term or replaces its positive
coefficient by deposits into the two operand positions. -/
inductive Eliminates (c : Nat → Nat) : List Nat → List Nat → Prop
  | refl (w) : Eliminates c w w
  | skip {w v} : Eliminates c w v → Eliminates c (0::w) v
  | substitute {a w v j k} : a ≠ 0 → j < w.length → k < w.length →
      c w.length = c j + c k →
      Eliminates c (deposit a k (deposit a j w)) v → Eliminates c (a::w) v

/-- At each substitution, stepping forward adds the sum and may retire either operand. -/
theorem live_transition {c : Nat → Nat} {a j k : Nat} {w : List Nat}
    (ha : a ≠ 0) (hj : j < w.length) (hk : k < w.length)
    (e : c w.length = c j + c k) :
    let before := liveValues c (deposit a k (deposit a j w))
    let after := liveValues c (a::w)
    c j ∈ before ∧ c k ∈ before ∧ c w.length ∈ after ∧
      (∀ x ∈ after, x = c j + c k ∨ x ∈ before) ∧
      (∀ x ∈ before, x = c j ∨ x = c k ∨ x ∈ after) := by
  dsimp only
  rw [deposit_liveValues ha (by simpa using hk), deposit_liveValues ha hj]
  simp only [liveValues, ha, ↓reduceIte, Finset.mem_insert]
  refine ⟨Or.inr (Or.inl True.intro), Or.inl True.intro, Or.inl True.intro, ?_, ?_⟩
  · intro x hx
    rcases hx with rfl | hx
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inr hx))
  · intro x hx
    rcases hx with hx | hx | hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inl hx
    · exact Or.inr (Or.inr (Or.inr hx))

/-- Expand a suffix backwards through the selected summands. A deposit into an
unused index copies a coefficient. A deposit into a used index costs one scalar addition. -/
theorem expand {c : Nat → Nat} {r : Nat} (step : ∀ i, 0 < i → i ≤ r →
    ∃ j < i, ∃ k < i, c i = c j + c k)
    {w : List Nat} {values : Finset Nat} {used : Nat} (made : Produced used values)
    (covered : Covered values w) (d : Nat) (hd : d < w.length) (wr : w.length ≤ r+1) :
    ∃ v, v.length = d+1 ∧ weighted c v = weighted c w ∧ Eliminates c w v ∧
      ∃ paid ≤ used + w.length - (d+1) + liveCount w,
        ∃ known, Produced paid known ∧ Covered known v ∧
          paid + liveCount v ≤ used + w.length - (d+1) + liveCount w := by
  obtain ⟨gap, hg⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hd)
  induction gap generalizing w values used with
  | zero =>
    simp only [Nat.add_zero] at hg
    refine ⟨w, hg, rfl, .refl w, used, by omega, values, made, covered, by omega⟩
  | succ gap ih =>
    obtain ⟨a, ws, rfl⟩ := List.exists_cons_of_ne_nil (l := w) (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hd))
    have length : ws.length = d+1+gap := by simp at hg; omega
    have dlt : d < ws.length := by omega
    have head := covered a (by simp)
    have old : Covered values ws := fun x hx => covered x (by simp [hx])
    by_cases hz : a = 0
    · obtain ⟨v, hv, he, path, p, hp, u, hm, hc, hb⟩ := ih made old dlt (by simp at wr; omega) length
      refine ⟨v, hv, by simpa [weighted, hz] using he, by simpa [hz] using path.skip, p, ?_, u, hm, hc, ?_⟩
      · simp only [List.length_cons, liveCount, hz, ↓reduceIte, Nat.zero_add]
        omega
      · simp only [List.length_cons, liveCount, hz, ↓reduceIte, Nat.zero_add]
        omega
    · obtain ⟨j,hj,k,hk,e⟩ := step ws.length (by omega) (by simp at wr; omega)
      have ha := head.resolve_left hz
      obtain ⟨p,hp,u,hu,inc,hcu,liveu⟩ := update made old ha hz hj
      obtain ⟨q,hq,t,ht,_,hct,livet⟩ := update hu hcu (inc ha) hz
        (show k < (deposit a j ws).length by simpa using hk)
      have same : weighted c (deposit a k (deposit a j ws)) = weighted c (a::ws) := by
        rw [weighted_deposit _ _ _ _ (by simpa using hk), weighted_deposit _ _ _ _ hj,
          weighted, e, Nat.mul_add]
        omega
      obtain ⟨v, hv, he, path, p', _, known, hm, hc, hb⟩ := ih ht hct
        (by simpa using dlt) (by simp at wr ⊢; omega) (by simpa using length)
      refine ⟨v,hv,he.trans same,.substitute hz hj hk e path,p',?_,known,hm,hc,?_⟩ <;>
        simp only [deposit_length] at hb <;>
        simp only [List.length_cons, liveCount, hz, ↓reduceIte] <;> omega

/-- The suffix above position d is a weighted sum of prefix entries. Its nonzero
coefficients can all be produced using at most r - d + 1 - liveCount additions. -/
theorem coefficients {n r : Nat} {c : Nat → Nat} (h : IsAdditionChain n r c)
    {d : Nat} (hd : d ≤ r) :
    ∃ w, w.length = d+1 ∧ weighted c w = n ∧
      Eliminates c (1 :: List.replicate r 0) w ∧ ∃ k values,
      Produced k values ∧ Covered values w ∧ k + liveCount w ≤ r - d + 1 := by
  have zeros (t : Nat) : weighted c (List.replicate t 0) = 0 ∧
      liveCount (List.replicate t 0) = 0 := by
    induction t with
    | zero => exact ⟨rfl,rfl⟩
    | succ t ih => simp [List.replicate_succ, weighted, liveCount, ih.1, ih.2]
  let initial := 1 :: List.replicate r 0
  have covered : Covered {1} initial := by
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · exact Or.inr (by simpa using e)
    · exact Or.inl (List.eq_of_mem_replicate e)
  obtain ⟨w, hw, eq, trace, k, _, values, made, hv, bound⟩ :=
    expand h.2.2 Produced.one covered d (by simpa [initial] using Nat.lt_succ_of_le hd)
      (by simp [initial])
  refine ⟨w, hw, ?_, trace, k, values, made, hv, ?_⟩
  · simpa [initial, weighted, (zeros r).1, h.2.1] using eq
  · simpa [initial, liveCount, (zeros r).2, Nat.succ_sub_succ_eq_sub] using bound

/-- Either all known coefficients are powers of two, or every one is at most
three quarters of the unconstrained maximum. -/
theorem Produced.powerGap {k values} (h : Produced k values) :
    (∀ x ∈ values, ∃ t ≤ k, x = 2^t) ∨ (∀ x ∈ values, 4*x ≤ 3*2^k) := by
  induction h with
  | one =>
    left
    intro x hx
    have e : x = 1 := by simpa using hx
    exact ⟨0, le_rfl, e⟩
  | @add k values x y h hx hy ih =>
    have oldGap (a : Nat) (ha : a ∈ values) : 4*a ≤ 3*2^(k+1) := by
      have hb := h.bound a ha
      rw [Nat.pow_succ, Nat.mul_two]
      omega
    rcases ih with powers | gap
    · obtain ⟨i, hi, ei⟩ := powers _ hx
      obtain ⟨j, hj, ej⟩ := powers _ hy
      by_cases same : i = j
      · left
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact ⟨j+1, by omega, by simp [ei, ej, same, Nat.pow_succ, Nat.mul_two]⟩
        · obtain ⟨t, ht, et⟩ := powers _ ha
          exact ⟨t, by omega, et⟩
      · right
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · have half (t : Nat) (ht : t < k) : 2^t + 2^t ≤ 2^k := by
            have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+1 ≤ k by omega)
            rwa [Nat.pow_succ, Nat.mul_two] at hh
          have bx := h.bound _ hx
          have by' := h.bound _ hy
          rw [Nat.pow_succ, Nat.mul_two]
          rcases lt_or_gt_of_ne same with hl | hl
          · have hh := half i (by omega)
            omega
          · have hh := half j (by omega)
            omega
        · exact oldGap _ ha
    · right
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · have bx := gap _ hx
        have by' := gap _ hy
        rw [Nat.pow_succ, Nat.mul_two]
        omega
      · exact oldGap _ ha

/-- The sum of the active entries of the prefix. -/
def liveSum (c : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a::w => (if a = 0 then 0 else c w.length) + liveSum c w

theorem weighted_bound (c : Nat → Nat) (w : List Nat) (scale cap : Nat)
    (bounds : ∀ a ∈ w, scale*a ≤ cap) :
    scale * weighted c w ≤ cap * liveSum c w := by
  induction w with
  | nil => simp [weighted, liveSum]
  | cons a w ih =>
    have head := bounds a (by simp)
    have tail := ih (fun b hb => bounds b (by simp [hb]))
    by_cases hz : a = 0
    · simpa [weighted, liveSum, hz] using tail
    · simp [weighted, liveSum, hz, Nat.mul_add, ← Nat.mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ head) tail

/-- Two inexpensive necessary bounds for a proposed weighted prefix. -/
theorem prune_bounds {c w k values} (h : Produced k values) (hw : Covered values w) :
    weighted c w ≤ 2^k * liveSum c w ∧
      ((∀ a ∈ w, a = 0 ∨ ∃ t ≤ k, a = 2^t) ∨
        4 * weighted c w ≤ (3 * 2^k) * liveSum c w) := by
  constructor
  · have hh (a) (ha : a ∈ w) : 1*a ≤ 2^k := by
      rcases hw a ha with rfl | ha
      · simp
      · simpa using h.bound _ ha
    simpa using weighted_bound c w 1 (2^k) hh
  · rcases h.powerGap with pow | gap
    · exact Or.inl (fun a ha => (hw a ha).imp_right (fun h => pow a h))
    · right
      apply weighted_bound
      intro a ha
      rcases hw a ha with rfl | ha
      · simp
      · exact gap _ ha

/-- For a short list of live values, test whether assigning each a power-of-two
coefficient can produce the target. -/
def powerSum (maxExponent : Nat) : List Nat → Nat → Bool
  | [], n => n == 0
  | x :: xs, n => (List.range (maxExponent+1)).any fun t =>
      let contribution := x * 2^t
      contribution ≤ n && powerSum maxExponent xs (n-contribution)

def active (c : Nat → Nat) : List Nat → List Nat
  | [] => []
  | a::w => if a = 0 then active c w else c w.length :: active c w

private theorem active_sum (c : Nat → Nat) (w : List Nat) :
    (active c w).sum = liveSum c w := by
  induction w with
  | nil => rfl
  | cons a w ih => by_cases hz : a = 0 <;> simp [active, liveSum, hz, ih]

private theorem powerSum_accepts {c : Nat → Nat} {w : List Nat} {k : Nat}
    (power : ∀ a ∈ w, a = 0 ∨ ∃ t ≤ k, a = 2^t) :
    powerSum k (active c w) (weighted c w) = true := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have tail := ih (fun b hb => power b (by simp [hb]))
    rcases power a (by simp) with rfl | ⟨t, ht, ha⟩
    · simpa [active, weighted] using tail
    · have hpos : a ≠ 0 := by simp [ha]
      have hsum : c w.length * 2^t + weighted c w = weighted c (a :: w) := by
        simp [weighted, ha, Nat.mul_comm]
      rw [active, if_neg hpos, ← hsum, powerSum, List.any_eq_true]
      refine ⟨t, List.mem_range.mpr (by omega), ?_⟩
      simp [tail]

/-- A false result can prune a prefix with the supplied number of scalar
additions left. The power-of-two test is needed only above the three-quarter bound. -/
def feasiblePrefix (target budget : Nat) (xs : List Nat) : Bool :=
  target ≤ 2^budget * xs.sum &&
    (4*target ≤ (3*2^budget) * xs.sum || powerSum budget xs target)

theorem feasiblePrefix_accepts {c w k values} (h : Produced k values)
    (hw : Covered values w) :
    feasiblePrefix (weighted c w) k (active c w) = true := by
  obtain ⟨bound, hcases⟩ := prune_bounds h hw
  simp only [feasiblePrefix, active_sum, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true]
  refine ⟨bound, ?_⟩
  rcases hcases with hp | hb
  · exact Or.inr (powerSum_accepts hp)
  · exact Or.inl hb

/-- For each pair of operands, the old prefix can retain both, either, or neither. -/
def children (before : Finset Nat) (x y : Nat) : Finset (Finset Nat) :=
  {insert (x+y) before, insert (x+y) (before.erase x),
    insert (x+y) (before.erase y), insert (x+y) ((before.erase x).erase y)}

private theorem child_of_live {before after : Finset Nat} {x y : Nat}
    (total : x+y ∈ after)
    (added : ∀ a ∈ after, a = x+y ∨ a ∈ before)
    (removed : ∀ a ∈ before, a = x ∨ a = y ∨ a ∈ after) :
    after ∈ children before x y := by
  by_cases hx : x ∈ after <;> by_cases hy : y ∈ after
  · have eq : after = insert (x+y) before := by
      ext a
      simp only [Finset.mem_insert]
      constructor
      · exact added a
      · rintro (rfl | ha)
        · exact total
        · rcases removed a ha with rfl | rfl | ha <;> assumption
    simp [children, eq]
  · have eq : after = insert (x+y) (before.erase y) := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro ha
        rcases added a ha with ha' | ha'
        · exact Or.inl ha'
        · exact Or.inr ⟨fun h => hy (h ▸ ha), ha'⟩
      · rintro (rfl | ⟨hn, ha⟩)
        · exact total
        · rcases removed a ha with rfl | e | ha
          · exact hx
          · exact (hn e).elim
          · exact ha
    simp [children, eq]
  · have eq : after = insert (x+y) (before.erase x) := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro ha
        rcases added a ha with ha' | ha'
        · exact Or.inl ha'
        · exact Or.inr ⟨fun h => hx (h ▸ ha), ha'⟩
      · rintro (rfl | ⟨hn, ha⟩)
        · exact total
        · rcases removed a ha with e | rfl | ha
          · exact (hn e).elim
          · exact hy
          · exact ha
    simp [children, eq]
  · have eq : after = insert (x+y) ((before.erase x).erase y) := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro ha
        rcases added a ha with ha' | ha'
        · exact Or.inl ha'
        · exact Or.inr ⟨fun h => hy (h ▸ ha), fun h => hx (h ▸ ha), ha'⟩
      · rintro (rfl | ⟨hny, hnx, ha⟩)
        · exact total
        · rcases removed a ha with e | e | ha
          · exact (hnx e).elim
          · exact (hny e).elim
          · exact ha
    simp [children, eq]

/-- Sequence of forward transitions on the live values of an addition chain. -/
inductive Walk : Nat → Finset Nat → Finset Nat → Prop
  | stop (values) : Walk 0 values values
  | step {length before middle after x y} :
      Walk length before middle → x ∈ middle → y ∈ middle →
      after ∈ children middle x y → Walk (length+1) before after

private theorem Eliminates.length_le {c w v} (h : Eliminates c w v) :
    v.length ≤ w.length := by
  induction h with
  | refl => exact le_rfl
  | skip _ ih => simp only [List.length_cons]; omega
  | substitute _ _ _ _ _ ih =>
    simp only [List.length_cons, deposit_length] at ih ⊢
    omega

/-- An elimination trace can be read forward as a walk on live values. -/
theorem Eliminates.walk {c w v} (h : Eliminates c w v) :
    ∃ r, r ≤ w.length - v.length ∧ Walk r (liveValues c v) (liveValues c w) := by
  induction h with
  | refl w => exact ⟨0, Nat.zero_le _, .stop _⟩
  | @skip w v h ih =>
    obtain ⟨r, hr, route⟩ := ih
    refine ⟨r, ?_, by simpa [liveValues] using route⟩
    simp only [List.length_cons]
    omega
  | @substitute a w v j k ha hj hk e h ih =>
    obtain ⟨r, hr, route⟩ := ih
    obtain ⟨hj', hk', hsum, add, remove⟩ := live_transition ha hj hk e
    have length := h.length_le
    refine ⟨r+1, ?_, route.step hj' hk' ?_⟩
    · simp only [List.length_cons, deposit_length] at hr length ⊢
      omega
    · exact child_of_live (e ▸ hsum) add remove

theorem chain_walk {n r : Nat} {c : Nat → Nat} (h : IsAdditionChain n r c)
    (hn : 0 < n) : ∃ t ≤ r, Walk t {1} {n} := by
  obtain ⟨w, hw, he, trace, _⟩ := coefficients h (Nat.zero_le r)
  have noLive (m : Nat) : liveValues c (List.replicate m 0) = ∅ := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, liveValues, ih]
  match w with
  | [a] =>
    have ha : a = n := by simpa [weighted, h.1] using he
    have nonzero : a ≠ 0 := by omega
    obtain ⟨t, ht, route⟩ := trace.walk
    refine ⟨t, ?_, ?_⟩
    · simpa using ht
    · simpa [liveValues, nonzero, h.1, h.2.1, noLive] using route
  | [] => contradiction
  | _::_::_ => simp at hw

end A261986.Dual
#print axioms A261986.Dual.expand
#print axioms A261986.Dual.coefficients
#print axioms A261986.Dual.Produced.powerGap
#print axioms A261986.Dual.live_transition
#print axioms A261986.Dual.prune_bounds
#print axioms A261986.Dual.feasiblePrefix_accepts
#print axioms A261986.Dual.Eliminates.walk
#print axioms A261986.Dual.chain_walk
