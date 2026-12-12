import OMAStatements.S_mo_404393
import Mathlib

/-!
# Translation and half-turn dissections in the plane

Source: https://mathoverflow.net/questions/404393
The construction implements the classical equal-area principle for this
family of polygons. The key move is a shear of one side of a parallelogram:
cut off a triangle and translate it by the other side. Three such shears
(with subdivision for large shears) relate any two equal-area rectangles.
-/

open OMA.S_mo_404393 Filter
open scoped Classical
noncomputable section
namespace Scissors

abbrev E := ℝ × ℝ
abbrev Iso := FoliationIso
abbrev Poly := PolyPiece

def ok (L : Line) (p : E) := L.a * p.1 + L.b * p.2 ≠ L.c

def gen : Filter E where
  sets := {s | ∃ l : List Line, ∀ p : E, (∀ L ∈ l, ok L p) → p ∈ s}
  univ_sets := ⟨[], by simp⟩
  sets_of_superset := by
    rintro a b ⟨l,h⟩ hab
    exact ⟨l, fun p hp => hab (h p hp)⟩
  inter_sets := by
    rintro a b ⟨l, h⟩ ⟨r, g⟩
    exact ⟨l ++ r, fun p hp =>
      ⟨h p (fun L hL => hp L (List.mem_append_left _ hL)),
       g p (fun L hL => hp L (List.mem_append_right _ hL))⟩⟩

theorem avoid (L : Line) : ∀ᶠ p in gen, ok L p :=
  ⟨[L], fun _ h => h L (by simp)⟩

def tr (x y : ℝ) : Iso := ⟨1, Or.inl rfl, x, y⟩
def turn (x y : ℝ) : Iso := ⟨-1, Or.inr rfl, x, y⟩

def inv (f : Iso) : Iso :=
  ⟨f.sign, f.hsign, -f.sign * f.tx, -f.sign * f.ty⟩

def mul (f g : Iso) : Iso :=
  ⟨f.sign * g.sign, by rcases f.hsign with h|h <;> rcases g.hsign with k|k <;> simp [h,k],
    f.sign * g.tx + f.tx, f.sign * g.ty + f.ty⟩

@[simp] theorem id_apply (p : E) : (tr 0 0).apply p = p := by
  simp [tr,FoliationIso.apply]

@[simp] theorem inv_apply (f : Iso) (p : E) : (inv f).apply (f.apply p) = p := by
  rcases f.hsign with h|h <;> ext <;> simp [inv,FoliationIso.apply,h]

@[simp] theorem apply_inv (f : Iso) (p : E) : f.apply ((inv f).apply p) = p := by
  rcases f.hsign with h|h <;> ext <;> simp [inv,FoliationIso.apply,h]

@[simp] theorem inv_inv (f : Iso) : inv (inv f) = f := by
  cases f with
  | mk s h x y => rcases h with rfl|rfl <;> simp [inv]

@[simp] theorem mul_apply (f g : Iso) (p : E) :
    (mul f g).apply p = f.apply (g.apply p) := by
  ext <;> simp [mul,FoliationIso.apply] <;> ring

theorem generic_image (f : Iso) {P : E → Prop} (h : ∀ᶠ p in gen, P p) :
    ∀ᶠ p in gen, P (f.apply p) := by
  obtain ⟨l,hl⟩ := h
  let pull (L : Line) : Line := ⟨L.a*f.sign,L.b*f.sign,L.c-L.a*f.tx-L.b*f.ty,by
    rcases f.hsign with h|h <;> simpa [h] using L.nondeg⟩
  refine ⟨l.map pull, ?_⟩
  intro p hp
  apply hl
  intro L hL he
  apply hp _ (List.mem_map.mpr ⟨L,hL,rfl⟩)
  simp only [pull]
  simp only [FoliationIso.apply] at he
  linarith

def pre (f : Iso) (P : Poly) : Poly :=
  P.map fun h => ⟨h.a*f.sign,h.b*f.sign,h.c-h.a*f.tx-h.b*f.ty⟩

@[simp] theorem mem_pre (f : Iso) (P : Poly) (p : E) :
    p ∈ (pre f P).set ↔ f.apply p ∈ P.set := by
  simp only [pre,PolyPiece.set,Set.mem_ofPred_eq,List.forall_mem_map,FoliationIso.apply]
  exact forall_congr' fun h => forall_congr' fun _ => by constructor <;> intro he <;> linarith

@[simp] theorem mem_append (P Q : Poly) (p : E) :
    p ∈ PolyPiece.set (P ++ Q) ↔ p ∈ P.set ∧ p ∈ Q.set := by
  simp only [PolyPiece.set, Set.mem_ofPred_eq, List.forall_mem_append]

/-- An indexed cover with unique indices at generic points. -/
def Part {I : Type} (X : Set E) (P : I → E → Prop) : Prop :=
  ∀ᶠ p in gen, (p ∈ X ↔ ∃ i, P i p) ∧ ∀ i j, P i p → P j p → i = j

def Cut (b : Bool) (X Y : Set E) : Prop :=
  ∃ (I : Type) (_ : Finite I) (P : I → Poly) (g : I → Iso),
    (b = true → ∀ i, (g i).sign = 1) ∧
    Part X (fun i p => p ∈ (P i).set) ∧ Part Y (fun i p => (inv (g i)).apply p ∈ (P i).set)

variable {b : Bool} {X Y Z : Set E}

theorem image_iff (pg : Poly × Iso) (q : E) :
    (∃ p, p ∈ pg.1.set ∧ pg.2.apply p = q) ↔ (inv pg.2).apply q ∈ pg.1.set := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    simpa
  · exact fun h => ⟨_,h,apply_inv _ _⟩

theorem toCut (h : Equidecomp b X Y) : Cut b X Y := by
  obtain ⟨l,r,hs,h⟩ := h
  obtain ⟨hx,hu,hy,hv⟩ := h
  refine ⟨Fin l.length,inferInstance,fun i => (l.get i).1,fun i => (l.get i).2,
    fun hb i => hs hb _ (List.get_mem _ _),⟨r,?_⟩,⟨r,?_⟩⟩
  · intro p hp
    refine ⟨(hx p hp).trans ?_, ?_⟩
    · simp only [List.mem_iff_get]; aesop
    · intro i j hi hj
      exact by_contra fun hne => hu _ _ i.isLt j.isLt (fun h => hne (Fin.ext h)) p hp hi hj
  · intro q hq
    refine ⟨(hy q hq).trans ?_, ?_⟩
    · simp only [List.mem_iff_get,image_iff]; aesop
    · intro i j hi hj
      exact by_contra fun hne => hv _ _ i.isLt j.isLt (fun h => hne (Fin.ext h)) q hq
        ((image_iff (l.get i) q).mpr hi) ((image_iff (l.get j) q).mpr hj)

theorem Cut.out (h : Cut b X Y) : Equidecomp b X Y := by
  obtain ⟨I,hI,P,g,hs,hx,hy⟩ := h
  have := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let l := List.ofFn (fun j => (P (e j),g (e j)))
  have mem (pg : Poly × Iso) : pg ∈ l ↔ ∃ i, (P i,g i) = pg := by
    simp only [l,List.mem_ofFn]
    exact ⟨fun ⟨j,h⟩ => ⟨_,h⟩, fun ⟨i,h⟩ => ⟨e.symm i,by simpa using h⟩⟩
  obtain ⟨r,hr⟩ := Filter.Eventually.and hx hy
  refine ⟨l,r,?_,?_⟩
  · intro hb pg hm
    obtain ⟨i,rfl⟩ := (mem pg).mp hm
    exact hs hb i
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    rw [(hr p hp).1.1]
    simp only [mem]; aesop
  · intro i j hi hj hne p hp h1 h2
    unfold l at hi hj h1 h2
    rw [List.getElem_ofFn] at h1 h2
    exact hne (congrArg Fin.val (e.injective ((hr p hp).1.2 _ _ h1 h2)))
  · intro p hp
    rw [(hr p hp).2.1]
    simp only [mem,image_iff]; aesop
  · intro i j hi hj hne p hp h1 h2
    rw [image_iff] at h1 h2
    unfold l at hi hj h1 h2
    rw [List.getElem_ofFn] at h1 h2
    exact hne (congrArg Fin.val (e.injective ((hr p hp).2.2 _ _ h1 h2)))

theorem Cut.symm (h : Cut b X Y) : Cut b Y X := by
  obtain ⟨I,hI,P,g,hs,hx,hy⟩ := h
  refine ⟨I,hI,fun i => pre (inv (g i)) (P i),fun i => inv (g i),
    fun hb i => hs hb i,?_,?_⟩
  · simpa only [mem_pre] using hy
  · simpa only [mem_pre,inv_inv,inv_apply] using hx

theorem Cut.relax (h : Cut true X Y) : Cut false X Y := by
  obtain ⟨I,hI,P,g,_,hx,hy⟩ := h
  exact ⟨I,hI,P,g,by simp,hx,hy⟩

theorem Cut.trans (h : Cut b X Y) (k : Cut b Y Z) : Cut b X Z := by
  obtain ⟨I,hI,P,g,hs,hx,hy⟩ := h
  obtain ⟨J,hJ,Q,f,ht,hy',hz⟩ := k
  refine ⟨I × J,inferInstance,fun ij => P ij.1 ++ pre (g ij.1) (Q ij.2),
    fun ij => mul (f ij.2) (g ij.1),fun hb ij => by simp [mul,hs hb,ht hb],?_,?_⟩
  · have mid := Filter.eventually_all.mpr fun i => generic_image (g i) (hy.and hy')
    unfold Part
    simp only [mem_append,mem_pre]
    filter_upwards [hx,mid] with p hp hu
    constructor
    · rw [hp.1]
      constructor
      · rintro ⟨i,hi⟩
        obtain ⟨j,hj⟩ := (hu i).2.1.mp ((hu i).1.1.mpr ⟨i,by simpa using hi⟩)
        exact ⟨(i,j),hi,hj⟩
      · exact fun ⟨ij,hij⟩ => ⟨_,hij.1⟩
    · rintro ⟨i,j⟩ ⟨i',j'⟩ ⟨hi,hj⟩ ⟨hi',hj'⟩
      obtain rfl := hp.2 i i' hi hi'
      exact Prod.ext rfl ((hu i).2.2 _ _ hj hj')
  · have im (u v : Iso) (p : E) :
        (inv (mul u v)).apply p = (inv v).apply ((inv u).apply p) := by
      have h := inv_apply (mul u v) ((inv v).apply ((inv u).apply p))
      simpa only [mul_apply,apply_inv] using h
    have mid := Filter.eventually_all.mpr fun j => generic_image (inv (f j)) (hy.and hy')
    unfold Part
    simp only [mem_append,mem_pre,im,apply_inv]
    filter_upwards [hz,mid] with p hp hu
    constructor
    · rw [hp.1]
      constructor
      · rintro ⟨j,hj⟩
        obtain ⟨i,hi⟩ := (hu j).1.1.mp ((hu j).2.1.mpr ⟨j,hj⟩)
        exact ⟨(i,j),hi,hj⟩
      · exact fun ⟨ij,hij⟩ => ⟨_,hij.2⟩
    · rintro ⟨i,j⟩ ⟨i',j'⟩ ⟨hi,hj⟩ ⟨hi',hj'⟩
      obtain rfl := hp.2 j j' hj hj'
      exact Prod.ext ((hu j).1.2 _ _ hi hi') rfl

theorem Cut.change {X' Y' : Set E} (h : Cut b X Y)
    (hx : ∀ᶠ p in gen, p ∈ X' ↔ p ∈ X)
    (hy : ∀ᶠ p in gen, p ∈ Y' ↔ p ∈ Y) : Cut b X' Y' := by
  obtain ⟨I,hI,P,g,hs,h1,h2⟩ := h
  refine ⟨I,hI,P,g,hs,?_,?_⟩
  · filter_upwards [hx,h1] with p a c using ⟨a.trans c.1,c.2⟩
  · filter_upwards [hy,h2] with p a c using ⟨a.trans c.1,c.2⟩

theorem joined {I J : Type} {X' : Set E} {P : I → E → Prop} {Q : J → E → Prop}
    (hx : Part X P) (hy : Part X' Q) (hd : Disjoint X X') :
    Part (X ∪ X') (Sum.elim P Q) := by
  filter_upwards [hx,hy] with p a c
  constructor
  · simp only [Set.mem_union,a.1,c.1,Sum.exists,Sum.elim_inl,Sum.elim_inr]
  · have dis (i j) (hi : P i p) (hj : Q j p) :=
      Set.disjoint_left.mp hd (a.1.mpr ⟨i,hi⟩) (c.1.mpr ⟨j,hj⟩)
    rintro (i|j) (i'|j') h k
    · exact congrArg Sum.inl (a.2 i i' h k)
    · exact (dis i j' h k).elim
    · exact (dis i' j k h).elim
    · exact congrArg Sum.inr (c.2 j j' h k)

theorem Cut.join {X' Y' : Set E} (h : Cut b X Y) (k : Cut b X' Y')
    (hd : Disjoint X X') (he : Disjoint Y Y') : Cut b (X ∪ X') (Y ∪ Y') := by
  obtain ⟨I,hI,P,g,hs,hx,hy⟩ := h
  obtain ⟨J,hJ,Q,f,ht,hu,hv⟩ := k
  refine ⟨I ⊕ J,inferInstance,Sum.elim P Q,Sum.elim g f,?_,?_,?_⟩
  · rintro hb (i|j)
    · exact hs hb i
    · exact ht hb j
  · convert joined hx hu hd using 1
    funext a
    cases a <;> rfl
  · convert joined hy hv he using 1
    funext a
    cases a <;> rfl

theorem one (P : Poly) (f : Iso) (hs : b = true → f.sign = 1)
    (hx : ∀ p : E, p ∈ X ↔ p ∈ P.set)
    (hy : ∀ p : E, p ∈ Y ↔ (inv f).apply p ∈ X) : Cut b X Y := by
  refine ⟨Unit,inferInstance,fun _ => P,fun _ => f,fun h _ => hs h,?_,?_⟩
  · exact Eventually.of_forall fun p => ⟨by simp [hx p],fun _ _ _ _ => rfl⟩
  · exact Eventually.of_forall fun p => ⟨by simp [hy p,hx],fun _ _ _ _ => rfl⟩

def dot (u p : E) := u.1*p.1 + u.2*p.2

def strip (a t : E) := {p : E | (0 < dot a p ∧ dot a p < 1) ∧ (0 < dot t p ∧ dot t p < 1)}

def low (a : E) : HalfPlane := ⟨-a.1,-a.2,0⟩
def high (a : E) : HalfPlane := ⟨a.1,a.2,1⟩
def wall (a : E) : HalfPlane := ⟨a.1,a.2,0⟩
def slab (a t : E) : Poly := [low a,high a,low t,high t]

@[simp] theorem in_strip (a t p : E) : p ∈ (slab a t).set ↔ p ∈ strip a t := by
  simp [slab,PolyPiece.set,low,high,strip,dot]
  grind

theorem avoid_dot {a v : E} (h : dot a v = 1) (k : ℝ) :
    ∀ᶠ p in gen, dot a p ≠ k := by
  have hn : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
    by_contra! h'
    simp [dot,h'.1,h'.2] at h
  exact avoid ⟨a.1,a.2,k,hn⟩

theorem slide (a t c v : E) (hv : dot a v = 1) (ht : dot t v = 0)
    (hc : dot c v = 1)
    (h : ∀ p : E, 0 < dot t p → dot t p < 1 → 0 ≤ dot a p - dot c p ∧ dot a p - dot c p ≤ 1) :
    Cut true (strip a t) (strip c t) := by
  let P := {p : E | p ∈ strip a t ∧ 0 < dot c p}
  let Q := {p : E | p ∈ strip a t ∧ dot c p < 0}
  let R := {p : E | p ∈ strip c t ∧ 1 < dot a p}
  have same : Cut true P P := by
    refine one (slab a t ++ [low c]) (tr 0 0) (by intro; rfl) ?_ ?_
    · intro p
      rw [mem_append,in_strip]
      simp [P,PolyPiece.set,low,dot]
      grind
    · intro p; simp [inv,tr,FoliationIso.apply]
  have move : Cut true Q R := by
    refine one (slab a t ++ [wall c]) (tr v.1 v.2) (by intro; rfl) ?_ ?_
    · intro p
      rw [mem_append,in_strip]
      simp [Q,PolyPiece.set,wall,dot]
    · intro p
      have sub (u : E) : dot u ((inv (tr v.1 v.2)).apply p) = dot u p - dot u v := by
        simp [dot,inv,tr,FoliationIso.apply]
        ring
      simp only [Q,R,strip,Set.mem_ofPred_eq,sub,hv,hc,ht,sub_zero]
      constructor
      · rintro ⟨⟨⟨u,w⟩,s⟩,z⟩
        have := h p s.1 s.2
        exact ⟨⟨⟨by linarith, by linarith⟩,s⟩,by linarith⟩
      · rintro ⟨⟨⟨u,w⟩,s⟩,z⟩
        have := h p s.1 s.2
        exact ⟨⟨⟨by linarith, by linarith⟩,s⟩,by linarith⟩
  have d : Disjoint P Q := Set.disjoint_left.mpr fun _ hp hq => (not_lt.mpr hp.2.le) hq.2
  have e : Disjoint P R := Set.disjoint_left.mpr fun _ hp hr => (not_lt.mpr hp.1.1.2.le) hr.2
  refine (same.join move d e).change ?_ ?_
  · filter_upwards [avoid_dot hc 0] with p hp
    simp only [Set.mem_union,P,Q,Set.mem_ofPred_eq]
    grind
  · filter_upwards [avoid_dot hv 1] with p hp
    simp only [Set.mem_union,P,R,strip,Set.mem_ofPred_eq]
    have := h p
    grind

def sh (a t : E) (r : ℝ) : E := (a.1 - r*t.1,a.2 - r*t.2)

@[simp] theorem sh_apply (a t : E) (r : ℝ) (p : E) :
    dot (sh a t r) p = dot a p - r * dot t p := by
  simp [sh,dot]; ring

theorem shear (a t v : E) (hv : dot a v = 1) (ht : dot t v = 0) (s : ℝ) :
    Cut true (strip a t) (strip (sh a t s) t) := by
  have h (n : ℕ) (u w : ℝ) (huw : u ≤ w) (hwu : w ≤ u + (n:ℝ) + 1) :
      Cut true (strip (sh a t u) t) (strip (sh a t w) t) := by
    have unit (i j : ℝ) (hij : i ≤ j) (hji : j ≤ i + 1) :
        Cut true (strip (sh a t i) t) (strip (sh a t j) t) := by
      refine slide _ _ _ v (by simp [hv,ht]) ht (by simp [hv,ht]) ?_
      intro p hp hp'
      simp only [sh_apply]
      constructor <;> nlinarith
    induction n generalizing u with
    | zero => exact unit _ _ huw (by simpa using hwu)
    | succ n ih =>
      by_cases hw : w ≤ u + 1
      · exact unit _ _ huw hw
      · refine (unit u (u+1) (by linarith) le_rfl).trans (ih _ (by linarith) ?_)
        push_cast at hwu; linarith
  have z : sh a t 0 = a := by simp [sh]
  obtain ⟨n,hn⟩ := exists_nat_gt |s|
  rcases le_total 0 s with hs | hs
  · simpa only [z] using h n 0 s hs (by linarith [le_abs_self s])
  · simpa only [z] using (h n s 0 hs (by linarith [neg_le_abs s])).symm

theorem rev (a t : E) : strip a t = strip t a := by
  ext; exact and_comm

theorem axis (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    strip (1/a,0) (0,1/b) = openRect 0 0 a b := by
  ext p
  simp [strip,dot,openRect,-one_div,div_mul_eq_mul_div,div_pos_iff_of_pos_right ha,
    div_pos_iff_of_pos_right hb,div_lt_iff₀ ha,div_lt_iff₀ hb,and_assoc]

def box (x y a b : ℝ) : Poly :=
  [⟨-1,0,-x⟩,⟨1,0,x+a⟩,⟨0,-1,-y⟩,⟨0,1,y+b⟩]

theorem in_box (x y a b : ℝ) (p : E) :
    p ∈ openRect x y a b ↔ p ∈ (box x y a b).set := by
  simp [openRect,box,PolyPiece.set]

theorem rect_shift (x y x' y' a b : ℝ) :
    Cut true (openRect x y a b) (openRect x' y' a b) := by
  refine one (box x y a b) (tr (x'-x) (y'-y)) (fun _ => rfl) (in_box _ _ _ _) ?_
  intro p
  simp [openRect,inv,tr,FoliationIso.apply]
  grind

/-- Shear to a common oblique direction, change the other side, and shear back. -/
theorem rect (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a * b = c * d) : Cut true (openRect 0 0 a b) (openRect 0 0 c d) := by
  have h1 := shear (1/a,0) (0,1/b) (a,0) (by simp [dot,ha.ne']) (by simp [dot]) (-b/d)
  have e1 : sh (1/a,0) (0,1/b) (-b/d) = (1/a,1/d) := by
    ext <;> simp [sh]; field_simp
  rw [e1,axis a b ha hb,rev (1/a,1/d)] at h1
  have h2 := shear (0,1/b) (1/a,1/d) (-c,b) (by simp [dot,hb.ne'])
    (by simp [dot]; field_simp; linarith) (d/b)
  have e2 : sh (0,1/b) (1/a,1/d) (d/b) = (-1/c,0) := by
    ext <;> simp [sh] <;> field_simp <;> linarith
  rw [e2,rev (-1/c,0)] at h2
  have h3 := shear (1/a,1/d) (-1/c,0) (0,d) (by simp [dot,hd.ne']) (by simp [dot]) (-c/a)
  have e3 : sh (1/a,1/d) (-1/c,0) (-c/a) = (0,1/d) := by
    ext <;> simp [sh]; field_simp; ring
  have e4 : strip (0,1/d) (-1/c,0) = openRect (-c) 0 c d := by
    ext p
    simp [strip,dot,openRect,-one_div,div_mul_eq_mul_div,div_pos_iff_of_pos_right hc,
      div_pos_iff_of_pos_right hd,div_lt_iff₀ hc,div_lt_iff₀ hd]
    grind
  rw [e3,e4] at h3
  exact ((h1.trans h2).trans h3).trans (rect_shift _ _ _ _ _ _)

theorem disjoint_col {S T : Set E} (h : ∀ p ∈ S, ∀ q ∈ T, p.1 < q.1) :
    Disjoint S T := Set.disjoint_left.mpr fun p hp hq => lt_irrefl _ (h p hp p hq)

theorem avoid_x (x : ℝ) : ∀ᶠ p in gen, p.1 ≠ x := by
  simpa [ok] using avoid ⟨1,0,x,Or.inl one_ne_zero⟩

theorem many (n : ℕ) (x y a b : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hd : ∀ i j, i ≠ j → Disjoint (openRect (x i) (y i) (a i) (b i))
      (openRect (x j) (y j) (a j) (b j))) (s : Finset (Fin n)) :
    Cut true (⋃ i ∈ s, openRect (x i) (y i) (a i) (b i))
      (openRect 0 0 (∑ i ∈ s, a i*b i) 1) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp,?_,?_⟩
    · simp [Part]
    · apply Eventually.of_forall
      intro p
      simp [openRect]
      grind
  | @insert i s hi ih =>
    let w := ∑ j ∈ s, a j*b j
    have hw : 0 ≤ w := Finset.sum_nonneg fun j _ => (mul_pos (ha j) (hb j)).le
    have hp := mul_pos (ha i) (hb i)
    have h := ((rect_shift (x i) (y i) 0 0 (a i) (b i)).trans
      (rect (a i) (b i) (a i*b i) 1 (ha i) (hb i) hp one_pos (by ring))).trans
      (rect_shift 0 0 w 0 (a i*b i) 1)
    have hd' : Disjoint (openRect (x i) (y i) (a i) (b i))
        (⋃ j ∈ s, openRect (x j) (y j) (a j) (b j)) := by
      apply Set.disjoint_left.mpr
      intro p h₁ h₂
      obtain ⟨j,hj,hp⟩ := Set.mem_iUnion₂.mp h₂
      exact Set.disjoint_left.mp (hd i j (fun e => hi (e ▸ hj))) h₁ hp
    have dis : Disjoint (openRect 0 0 w 1) (openRect w 0 (a i*b i) 1) := by
      apply disjoint_col
      simp [openRect]
      intros; linarith
    rw [Finset.sum_insert hi,Finset.set_biUnion_insert]
    refine (h.join ih hd' dis.symm).change (Eventually.of_forall fun _ => Iff.rfl) ?_
    change ∀ᶠ p in gen, p ∈ openRect 0 0 (a i*b i+w) 1 ↔
      p ∈ openRect w 0 (a i*b i) 1 ∪ openRect 0 0 w 1
    filter_upwards [avoid_x w] with p hne
    simp only [Set.mem_union,openRect,Set.mem_ofPred_eq]
    grind

def triPoly (b h x : ℝ) : Poly :=
  [⟨0,-1,0⟩,⟨0,1,h⟩,⟨-h,x,0⟩,⟨h,b-x,b*h⟩]

theorem in_tri (b h x : ℝ) (p : E) :
    p ∈ (triPoly b h x).set ↔ p ∈ openTri b h x := by
  simp [triPoly,PolyPiece.set,openTri]

/-- Cut halfway up the altitude; a half-turn about the midpoint of the
right edge makes the upper triangle complete a parallelogram. -/
theorem triangle (b h x : ℝ) (hb : 0 < b) (hh : 0 < h) :
    Cut false (openTri b h x) (openRect 0 0 b (h/2)) := by
  let P := {p : E | p ∈ openTri b h x ∧ p.2 < h/2}
  let Q := {p : E | p ∈ openTri b h x ∧ h/2 < p.2}
  let R := {p : E | 0 < p.2 ∧ p.2 < h/2 ∧
    b*h < h*p.1+(b-x)*p.2 ∧ h*p.1-x*p.2 < b*h}
  let D := {p : E | 0 < p.2 ∧ p.2 < h/2 ∧
    0 < h*p.1 - x*p.2 ∧ h*p.1 - x*p.2 < b*h}
  have same : Cut false P P := by
    refine one (triPoly b h x ++ [⟨0,1,h/2⟩]) (tr 0 0) (by simp) ?_ ?_
    · intro p
      rw [mem_append,in_tri]
      simp [PolyPiece.set,P]
    · intro p; simp [inv,tr,FoliationIso.apply]
  have move : Cut false Q R := by
    refine one (triPoly b h x ++ [⟨0,-1,-(h/2)⟩]) (turn (b+x) h) (by simp) ?_ ?_
    · intro p
      rw [mem_append,in_tri]
      simp [PolyPiece.set,Q]
    · intro p
      simp only [R,Q,Set.mem_ofPred_eq,openTri,inv,turn,FoliationIso.apply]
      push_cast
      constructor
      · rintro ⟨u,v,w,z⟩
        exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,by linarith⟩
      · rintro ⟨⟨u,v,w,z⟩,t⟩
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have d : Disjoint P Q := Set.disjoint_left.mpr fun _ hp hq => (not_lt.mpr hp.2.le) hq.2
  have e : Disjoint P R :=
    Set.disjoint_left.mpr fun _ hp hr => (not_lt.mpr hp.1.2.2.2.le) hr.2.2.1
  have toD : Cut false (openTri b h x) D := by
    refine (same.join move d e).change ?_ ?_
    · have hne : ∀ᶠ p in gen, p.2 ≠ h/2 := by
        simpa [ok] using avoid ⟨0,1,h/2,Or.inr one_ne_zero⟩
      filter_upwards [hne] with p hp
      simp only [P,Q,Set.mem_union,Set.mem_ofPred_eq]
      grind
    · have hne : ∀ᶠ p in gen, h*p.1+(b-x)*p.2 ≠ b*h :=
        avoid ⟨h,b-x,b*h,Or.inl hh.ne'⟩
      filter_upwards [hne] with p hp
      simp only [D,P,R,openTri,Set.mem_union,Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u,v,w,z⟩
        rcases lt_or_gt_of_ne hp with hp|hp
        · exact Or.inl ⟨⟨u,by linarith,by linarith,hp⟩,v⟩
        · exact Or.inr ⟨u,v,hp,z⟩
      · rintro (⟨⟨u,_,w,z⟩,v⟩|⟨u,v,w,z⟩)
        · exact ⟨u,v,by linarith,by linarith [mul_pos hb u]⟩
        · exact ⟨u,v,by linarith [mul_lt_mul_of_pos_left v hb,mul_pos hb hh],z⟩
  have hs := shear (1/b,0) (0,1/(h/2)) (b,0)
    (by simp [dot,hb.ne']) (by simp [dot]) (x/(2*b))
  have eq : strip (sh (1/b,0) (0,1/(h/2)) (x/(2*b))) (0,1/(h/2)) = D := by
    ext p
    have e1 : dot (sh (1/b,0) (0,1/(h/2)) (x/(2*b))) p =
        (h*p.1 - x*p.2)/(b*h) := by
      rw [sh_apply]; simp [dot]; field_simp
    have e2 : dot (0,1/(h/2)) p = p.2/(h/2) := by
      simp [dot]; ring
    have hp : 0 < h/2 := by linarith
    have hb' := mul_pos hb hh
    simp only [strip,D,Set.mem_ofPred_eq,e1,e2,div_pos_iff_of_pos_right hp,
      div_pos_iff_of_pos_right hb',div_lt_iff₀ hp,div_lt_iff₀ hb',one_mul]
    tauto
  rw [eq,axis b _ hb (by linarith)] at hs
  exact toD.trans hs.symm.relax

end Scissors
open Scissors

theorem OMA.solution : type_of% @OMA.S_mo_404393.main := by
  refine ⟨fun _ _ _ h => (toCut h).symm.out,
    fun _ _ _ _ h k => ((toCut h).trans (toCut k)).out,
    fun _ _ h => (toCut h).relax.out, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b c d ha hb hc hd h => (rect a b c d ha hb hc hd h).out
  · intro n x y a b ha hb hd
    simpa using (many n x y a b ha hb hd Finset.univ).out
  · exact fun b h x hb hh => (triangle b h x hb hh).out
  · intro b h x c d y hb hh hc hd he
    have e := rect b (h/2) c (d/2) hb (by linarith) hc (by linarith) (by linarith)
    exact (((triangle b h x hb hh).trans e.relax).trans (triangle c d y hc hd).symm).out
  · have h : 0 < Real.sqrt 2 := by positivity
    exact (rect _ _ _ _ one_pos one_pos h (by positivity) (by field_simp)).out
