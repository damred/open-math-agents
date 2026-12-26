import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1

-- Credit: @damred
-- Credit: @bigdegenenergy
-- The definitions and coordinate lemmas below are private in the reduction.
-- Reproduce them here to work directly with the specified barycentric coordinates.

namespace StripCoordinates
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

private def RealSet {ι : Type*} [Fintype ι] (F : Finset (Finset ι)) : Set (ι → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ F, ∀ v, x v ≠ 0 → v ∈ t}

private abbrev OldN (m k extra : ℕ) := (m + 2 * k + extra + k) + 3
private abbrev NewN (m k extra : ℕ) := (m + 2 * k + extra + 5)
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

private noncomputable def moment {ι : Type*} [Fintype ι] (p : ι → ℝ × ℝ)
    (x : ι → ℝ) : ℝ × ℝ :=
  (∑ i, x i * (p i).1, ∑ i, x i * (p i).2)

private def OldChartData : Prop :=
  ∀ {m k extra : ℕ}, 1 ≤ k → ∀ {u v : Fin m}, u ≠ v →
    InjOn (moment (oldVertex (k := k) (extra := extra) u v))
      (RealSet (cTin (k' := k) (extra := extra) u v))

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

private abbrev oldPath {m k extra : ℕ} (side : Bool) (u v : Fin m)
    (i : Fin (k + 2)) : Fin (OldN m k extra) :=
  if side then cL₀ (extra := extra) u v i else cR₀ (extra := extra) u v i

private theorem oldPath_value {m k extra : ℕ} (side : Bool) (u v : Fin m) (i : Fin (k + 2)) :
    (oldPath (k := k) (extra := extra) side u v i).val =
      if i.val = 0 then u.val else if i.val = k + 1 then v.val
      else m + (if side then 0 else k) + (i.val - 1) := by
  cases side <;> by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = k + 1 <;>
    simp [oldPath, cL₀, cR₀, incM, topBdry, botBdry, h0, h1]


variable {m k extra : ℕ}

-- Axial masses a,b and outer masses d,e, in columns j and j+1.
-- The two triangles in a regular cell omit opposite corners.
private structure Cell (k : ℕ) where
  s : Bool
  j : ℕ
  hj : j ≤ k
  a : ℝ
  b : ℝ
  d : ℝ
  e : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hd : 0 ≤ d
  he : 0 ≤ e
  mass : a+b+d+e = 1
  left : j = 0 → d = 0
  right : j = k → e = 0
  diag : j = k ∨ b = 0 ∨ d = 0

private noncomputable def X (p : Cell k) : ℝ := p.j + (p.b+p.e)
private noncomputable def Y (p : Cell k) : ℝ := if p.s then p.d+p.e else -(p.d+p.e)
private noncomputable def test (p : Cell k) (f : Fin (k+2) → ℝ)
    (g : Bool → Fin (k+2) → ℝ) : ℝ :=
  p.a * f ⟨p.j, by have := p.hj; omega⟩ +
  p.b * f ⟨p.j+1, by have := p.hj; omega⟩ +
  p.d * g p.s ⟨p.j, by have := p.hj; omega⟩ +
  p.e * g p.s ⟨p.j+1, by have := p.hj; omega⟩

private theorem signs (p q : Cell k) (hy : Y p = Y q) :
    p.d+p.e = q.d+q.e ∧ (p.s = q.s ∨ (p.d = 0 ∧ p.e = 0 ∧ q.d = 0 ∧ q.e = 0)) := by
  unfold Y at hy
  cases h : p.s <;> cases h' : q.s <;> simp [h,h'] at hy ⊢ <;>
    repeat' first | constructor | linarith [p.hd,p.he,q.hd,q.he]

private theorem at_column (p q : Cell k) (hj : p.j < q.j) (hx : X p = X q)
    (hy : Y p = Y q) (f : Fin (k+2) → ℝ) (g : Bool → Fin (k+2) → ℝ) :
    test p f g = test q f g := by
  have hj' : (p.j:ℝ) + 1 ≤ q.j := by exact_mod_cast hj
  unfold X at hx
  have h0 := p.ha
  have h1 := p.hd
  have h2 := q.hb
  have h3 := q.he
  have hp := p.mass
  have hq := q.mass
  have ha : p.a = 0 := by linarith
  have hd : p.d = 0 := by linarith
  have hb : q.b = 0 := by linarith
  have he : q.e = 0 := by linarith
  have hjq : p.j + 1 = q.j := by
    exact_mod_cast (show (p.j : ℝ) + 1 = q.j by linarith)
  obtain ⟨hm,hs⟩ := signs p q hy
  have hab : p.b = q.a := by linarith
  have hed : p.e = q.d := by linarith
  have hi : (⟨p.j+1, by have := p.hj; omega⟩ : Fin (k+2)) =
      ⟨q.j,by have := q.hj; omega⟩ := Fin.ext hjq
  unfold test
  rw [ha,hd,hb,he,hab,hed,hi]
  rcases hs with hs | ⟨_,_,hz,_⟩
  · rw [hs]; ring
  · rw [hz]; ring

private theorem unique_weights (p q : Cell k) (hx : X p = X q) (hy : Y p = Y q)
    (f : Fin (k+2) → ℝ) (g : Bool → Fin (k+2) → ℝ) : test p f g = test q f g := by
  rcases lt_trichotomy p.j q.j with h|h|h
  · exact at_column p q h hx hy f g
  · obtain ⟨hm,hs⟩ := signs p q hy
    unfold X at hx
    rw [h] at hx
    have he : p.e = q.e := by
      by_cases hj : p.j = k
      · rw [p.right hj, q.right (h.symm.trans hj)]
      have hp := p.diag.resolve_left hj
      have hq := q.diag.resolve_left (by omega)
      rcases hp with hp|hp <;> rcases hq with hq|hq <;> linarith [p.hb,p.hd,q.hb,q.hd]
    have hb : p.b = q.b := by linarith
    have hd : p.d = q.d := by linarith
    have ha : p.a = q.a := by linarith [p.mass,q.mass]
    have jp := p.hj
    have jq := q.hj
    have i : (⟨p.j, by omega⟩ : Fin (k+2)) = ⟨q.j,by omega⟩ := Fin.ext h
    have j : (⟨p.j+1, by omega⟩ : Fin (k+2)) = ⟨q.j+1,by omega⟩ :=
      Fin.ext (congrArg Nat.succ h)
    unfold test
    rw [ha,hb,hd,he,i,j]
    rcases hs with hs|⟨_,_,hd',he'⟩
    · rw [hs]
    · simp [hd',he']
  · exact (at_column q p h hx.symm hy.symm f g).symm

private noncomputable def rise (s : Bool) : ℝ := if s then 1 else -1

private theorem outer_pos (s : Bool) (u v : Fin m) (i : Fin (k+2))
    (h0 : 0 < i.val) (hk : i.val ≤ k) :
    oldVertex u v (oldPath (extra := extra) s u v i) = ((i.val:ℝ), rise s) := by
  have hu := u.isLt
  have hv := v.isLt
  unfold oldVertex
  rw [oldPath_value, if_neg (show i.val ≠ 0 by omega), if_neg (show i.val ≠ k+1 by omega)]
  cases s
  · have hs : m+k+(i.val-1) - (m+k) + 1 = i.val := by omega
    simp only [Bool.false_eq_true, if_false, boundaryVertex, rise, hs]
    split_ifs <;> first | rfl | omega
  · have hs : m+0+(i.val-1) - m + 1 = i.val := by omega
    simp only [if_true, boundaryVertex, rise, hs]
    split_ifs <;> first | rfl | omega

private theorem three {ι : Type} [Fintype ι] (x : ι → ℝ)
    {a b d : ι} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hs : ∀ i, x i ≠ 0 → i = a ∨ i = b ∨ i = d) (f : ι → ℝ) :
    ∑ i, x i * f i = x a*f a + x b*f b + x d*f d := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({a,b,d} : Finset ι)) (by
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [show x i = 0 from by_contra (fun he => hi (hs i he)), zero_mul])]
  rw [Finset.sum_insert (by simp [hab,had]), Finset.sum_pair hbd, add_assoc]

set_option maxHeartbeats 1500000 in
private theorem encode (u v : Fin m) (huv : u ≠ v)
    (x : Fin (OldN m k extra) → ℝ) (hx : x ∈ RealSet (cTin u v)) :
    ∃ p : Cell k, ∀ f : Fin (OldN m k extra) → ℝ,
      ∑ i, x i * f i = test p (fun i => f (cQ₀ (extra := extra) u v i))
        (fun s i => f (oldPath (extra := extra) s u v i)) := by
  let Q : Fin (k+2) → Fin (OldN m k extra) := cQ₀ (extra := extra) u v
  let P (s : Bool) : Fin (k+2) → Fin (OldN m k extra) := oldPath (extra := extra) s u v
  let Good := ∃ p : Cell k, ∀ f : Fin (OldN m k extra) → ℝ,
    ∑ i, x i * f i = test p (fun i => f (Q i)) (fun s i => f (P s i))
  have posQ (i : Fin (k+2)) : oldVertex u v (Q i) = ((i.val:ℝ),0) := q_position huv _
  have posP (s : Bool) (i : Fin (k+2)) (hi : 0 < i.val) (hj : i.val ≤ k) :
      oldVertex u v (P s i) = ((i.val:ℝ),rise s) := outer_pos s u v i hi hj
  have sep (s : Bool) (a b : Fin (k+2)) (hb : 0 < b.val) (hb' : b.val ≤ k) : Q a ≠ P s b := by
    intro h
    have e := posQ a
    rw [h, posP _ _ hb hb'] at e
    have := congrArg Prod.snd e
    cases s <;> simp [rise] at this
  have qa (i j : Fin (k+2)) (hlt : i.val < j.val) : Q i ≠ Q j := by
    intro h
    have e := posQ i
    rw [h, posQ] at e
    have hh : (j.val:ℝ) = i.val := congrArg Prod.fst e
    have hh' : j.val = i.val := by exact_mod_cast hh
    omega
  obtain ⟨hn,hm,T,hT,hs⟩ := hx
  have A (s : Bool) (i : Fin k)
      (h : ∀ w, x w ≠ 0 → w = Q ⟨i.val,by omega⟩ ∨ w = Q ⟨i.val+1,by omega⟩ ∨
        w = P s ⟨i.val+1,by omega⟩) : Good := by
    let a : Fin (k+2) := ⟨i.val,by omega⟩
    let b : Fin (k+2) := ⟨i.val+1,by omega⟩
    have e := three x (qa a b (by dsimp [a,b];omega))
      (sep s a b (by dsimp [b];omega) (by dsimp [b];omega))
      (sep s b b (by dsimp [b];omega) (by dsimp [b];omega)) h
    have eq := e (fun _ => 1)
    simp only [mul_one, hm] at eq
    refine ⟨⟨s,i.val,by omega,x (Q a),x (Q b),0,x (P s b),hn _,hn _,le_rfl,hn _,
      by rw [add_zero];exact eq.symm,fun _ => rfl,by omega,Or.inr (Or.inr rfl)⟩,?_⟩
    intro f
    rw [e]
    simp only [test, zero_mul, add_zero]
    rfl
  have B (s : Bool) (i : Fin k)
      (h : ∀ w, x w ≠ 0 → w = Q ⟨i.val+1,by omega⟩ ∨ w = P s ⟨i.val+1,by omega⟩ ∨
        w = P s ⟨i.val+2,by omega⟩) : Good := by
    let a : Fin (k+2) := ⟨i.val+1,by omega⟩
    let b : Fin (k+2) := ⟨i.val+2,by omega⟩
    have ha : 0 < a.val := by dsimp [a]; omega
    have ha' : a.val ≤ k := by dsimp [a]; omega
    have hb : b.val = a.val + 1 := rfl
    by_cases hj : a.val = k
    · have hlast : P s b = Q b := by
        apply Fin.ext
        unfold P Q
        rw [oldPath_value,q_value,if_neg (by omega),if_pos (by omega),
          if_neg (by omega),if_pos (by omega)]
      change ∀ w, x w ≠ 0 → w = Q a ∨ w = P s a ∨ w = P s b at h
      rw [hlast] at h
      have e := three x (qa a b (by omega)) (sep s a a ha ha') (sep s b a ha ha')
        (fun w hw => (h w hw).imp_right Or.symm)
      have eq := e (fun _ => 1)
      simp only [mul_one, hm] at eq
      refine ⟨⟨s,a.val,ha',x (Q a),x (Q b),x (P s a),0,hn _,hn _,hn _,le_rfl,
        by rw [add_zero];exact eq.symm,by omega,fun _ => rfl,Or.inl hj⟩,?_⟩
      intro f
      rw [e]
      simp only [test,zero_mul,add_zero]
      rfl
    · have hp : P s a ≠ P s b := by
        intro he
        have eq := posP s a ha ha'
        rw [he, posP _ _ (by omega) (by omega)] at eq
        have hh : (b.val:ℝ) = a.val := congrArg Prod.fst eq
        have hh' : b.val = a.val := by exact_mod_cast hh
        omega
      have e := three x (sep s a a ha ha') (sep s a b (by omega) (by omega)) hp h
      have eq := e (fun _ => 1)
      simp only [mul_one,hm] at eq
      refine ⟨⟨s,a.val,ha',x (Q a),0,x (P s a),x (P s b),hn _,le_rfl,hn _,hn _,
        by rw [add_zero];exact eq.symm,by omega,by omega,Or.inr (Or.inl rfl)⟩,?_⟩
      intro f
      rw [e]
      simp only [test,zero_mul,add_zero]
      rfl
  simp only [cTin,cTinTop,cTinBot,Finset.mem_union,Finset.mem_image] at hT
  rcases hT with (⟨i,_,rfl⟩|⟨i,_,rfl⟩)|(⟨i,_,rfl⟩|⟨i,_,rfl⟩)
  · simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at hs
    exact A true i hs
  · simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hs
    exact B true i (fun w hw => (hs w hw).imp_right Or.symm)
  · simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hs
    exact A false i (fun w hw => or_left_comm.mp (hs w hw))
  · simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hs
    exact B false i hs

private theorem readXY (u v : Fin m) (huv : u ≠ v)
    (x : Fin (OldN m k extra) → ℝ) (p : Cell k)
    (he : ∀ f : Fin (OldN m k extra) → ℝ,
      ∑ i, x i * f i = test p (fun i => f (cQ₀ (extra := extra) u v i))
        (fun s i => f (oldPath (extra := extra) s u v i))) :
    moment (oldVertex u v) x = (X p,Y p) := by
  have hj := p.hj
  have pos (i : Fin (k+2)) (w : ℝ) (h0 : i.val = 0 → w = 0)
      (h1 : i.val = k+1 → w = 0) :
      let z := oldVertex u v (oldPath (extra := extra) p.s u v i)
      w*z.1 = w*i.val ∧ w*z.2 = w*rise p.s := by
    intro z
    by_cases hw : w = 0
    · simp [hw]
    have hi : i.val ≠ 0 := fun h => hw (h0 h)
    have hi' : i.val ≠ k+1 := fun h => hw (h1 h)
    unfold z
    rw [outer_pos _ _ _ _ (by omega) (by omega)]
    exact ⟨rfl,rfl⟩
  have hl := pos ⟨p.j,by omega⟩ p.d p.left (by dsimp;omega)
  have hr := pos ⟨p.j+1,by omega⟩ p.e (by dsimp;omega)
    (fun h => p.right (Nat.succ.inj h))
  unfold moment
  rw [he, he]
  simp only [test, q_position huv, hl.1, hl.2, hr.1, hr.2, Nat.cast_add, Nat.cast_one, X, Y]
  apply Prod.ext
  · dsimp only
    linarith only [congrArg (fun w : ℝ => w*p.j) p.mass]
  · dsimp only
    cases p.s <;> simp [rise]
    ring

private theorem compatible : OldChartData := by
  intro m k extra _ u v huv x hx y hy he
  obtain ⟨p,hp⟩ := encode u v huv x hx
  obtain ⟨q,hq⟩ := encode u v huv y hy
  rw [readXY u v huv x p hp, readXY u v huv y q hq] at he
  have eq (f : Fin (OldN m k extra) → ℝ) : ∑ i, x i * f i = ∑ i, y i * f i := by
    rw [hp,hq]
    exact unique_weights p q (congrArg Prod.fst he) (congrArg Prod.snd he) _ _
  funext j
  simpa using eq (fun i => if i = j then 1 else 0)

end StripCoordinates

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1.H1 := by
  exact StripCoordinates.compatible
