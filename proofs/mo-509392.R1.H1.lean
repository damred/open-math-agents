import OMAReductions.R_mo_509392_R1

/-!
# Quadratic alternating paths with few uncovered cells

We prove the stronger uniform statement: for any (not necessarily maximal)
packing with at most K monomers on an n by n grid, n ≥ 64(K+1) implies a
single checkerboard-oriented alternating path containing at least n²/8192
distinct dominoes. The remaining arbitrary-density branch is not used.

Sweep rectangles in northwest-to-southeast order. The boundary carries n
row wires and n column wires. A domino reverses three consecutive slots and
a monomer reverses two. At most K wires in each direction meet any monomer.
The rest retain both their checkerboard phase and their order within each
phase family. At the middle diagonal cell, slot parity and finite counting
give four large separated families: forward row and column wires on one side
of the cut, backward ones on the other.

The lower envelope of two forward arms and the upper envelope of two
backward arms bound a directed cycle around the middle cut. Every fourth
rank supplies another strictly nested cycle. Multiple disjoint forward
spokes pierce them. On each cycle, run to the furthest of its distinct exit
marks, follow that spoke to the first inner cycle, and repeat. The annular
separation proof guarantees that all event times are different. Finally
expand times to the fixed-phase entry cells of their actual dominoes.

The known sparse-regime observation in the project discussion motivates
the leaf. This proof is self-contained: no directed-grid-minor theorem or
assumption on completability of the partial packing is needed.
-/

namespace DominoLenses
open scoped Classical

/-- A gate covers at most three consecutive slots of a moving frontier. -/
structure Board where
  bot : ℕ → ℕ
  top : ℕ → ℕ
  width : ∀ t, top t ≤ bot t + 2

def Board.In (B : Board) (t x : ℕ) : Prop := B.bot t≤x ∧ x≤B.top t
def Board.Hit (B : Board) (p : ℕ→ℕ) (t : ℕ) : Prop := B.In t (p t)

-- Each time step can only permute slots inside its gate.
def Board.Moves (B : Board) (p : ℕ→ℕ) : Prop :=
  ∀ t, p (t+1)=p t ∨ (B.In t (p t) ∧ B.In t (p (t+1)))

theorem ordered_step {B : Board} {a b : ℕ→ℕ} (ha : B.Moves a) (hb : B.Moves b)
    {t : ℕ} (old : a t≤b t) (sw : b (t+1)<a (t+1)) : B.Hit a t ∧ B.Hit b t := by
  rcases ha t with e|⟨ha₀,ha₁⟩ <;> rcases hb t with f|⟨hb₀,hb₁⟩
  · omega
  · exact ⟨by dsimp [Board.Hit,Board.In] at *; omega,hb₀⟩
  · exact ⟨ha₀,by dsimp [Board.Hit,Board.In] at *; omega⟩
  · exact ⟨ha₀,hb₀⟩

theorem min_moves {B : Board} {a b : ℕ→ℕ} (ha : B.Moves a) (hb : B.Moves b) :
    B.Moves (fun t => min (a t) (b t)) := by
  intro t
  obtain e|⟨ha₀,ha₁⟩ := ha t <;> obtain f|⟨hb₀,hb₁⟩ := hb t
  all_goals dsimp [Board.In] at *; omega

theorem max_moves {B : Board} {a b : ℕ→ℕ} (ha : B.Moves a) (hb : B.Moves b) :
    B.Moves (fun t => max (a t) (b t)) := by
  intro t
  obtain e|⟨ha₀,ha₁⟩ := ha t <;> obtain f|⟨hb₀,hb₁⟩ := hb t
  all_goals dsimp [Board.In] at *; omega

theorem cross_interval {B : Board} {a b : ℕ→ℕ} (ha : B.Moves a) (hb : B.Moves b)
    {l r : ℕ} (lr : l≤r) (left : a l≤b l) (right : b r<a r) :
    ∃ t, l≤t ∧ t<r ∧ B.Hit a t ∧ B.Hit b t := by
  induction r with
  | zero => have z : l=0 := by omega
            subst l; omega
  | succ r ih =>
    by_cases h : l≤r
    · by_cases g : b r<a r
      · obtain ⟨t,tl,tr,ht⟩ := ih h g
        exact ⟨t,tl,by omega,ht⟩
      · exact ⟨r,h,by omega,ordered_step ha hb (by omega) right⟩
    · have z : l=r+1 := by omega
      rw [z] at left; omega

theorem unchanged {B : Board} {a : ℕ→ℕ} (ha : B.Moves a) {u v : ℕ}
    (uv : u≤v) (no : ∀ t, u≤t → t<v → ¬B.Hit a t) : a v=a u := by
  induction v with
  | zero => have e : u=0 := by omega
            rw [e]
  | succ v ih =>
    by_cases h : u≤v
    · have e := ih h (by intro t ht htv; exact no t ht (by omega))
      obtain z|⟨p,_⟩ := ha v
      · exact z.trans e
      · exact (no v h (by omega) p).elim
    · congr 1; omega

-- Directed adjacency of consecutive gate visits on this channel.
def Board.Follows (B : Board) (p : ℕ→ℕ) (R : ℕ→ℕ→Prop) : Prop :=
  ∀ i j, i<j → B.Hit p i → B.Hit p j →
    (∀ t, i<t → t<j → ¬B.Hit p t) → R i j

private theorem arm_follows {B : Board} {a b : ℕ→ℕ} (ha : B.Moves a) (hb : B.Moves b)
    (op : ℕ→ℕ→ℕ)
    (pick : ∀ x y, op x y=x ∨ op x y=y)
    (side : ∀ x y z w t, (x=z ∨ B.In t x ∧ B.In t z) → (y=w ∨ B.In t y ∧ B.In t w) →
      ∀ k, (k=0 ∧ op z w=z ∨ k=1 ∧ op z w=w) →
        (op x y = if k=0 then x else y) ∨ (B.In t (op x y) ∧ B.In t (if k=0 then x else y)))
    (hm : B.Moves (fun t => op (a t) (b t)))
    {R : ℕ→ℕ→Prop} (fa : B.Follows a R) (fb : B.Follows b R) :
    B.Follows (fun t => op (a t) (b t)) R := by
  intro i j ij hi hj no
  let c := fun t => op (a t) (b t)
  have same : c j=c (i+1) := unchanged hm (by omega) (by intro t ht htj; exact no t (by omega) htj)
  -- A channel selected just before j is the same channel throughout the open, untouched interval.
  have back (t : ℕ) (u v : ℕ) (ht : i<t ∧ t≤j) (hsel : c t=u) (ksel : v≤1)
      (hu : u=if v=0 then a t else b t) :
      (c (i+1) = if v=0 then a (i+1) else b (i+1)) ∧
      ∀ k, i<k → k<t → ¬B.In k (if v=0 then a k else b k) := by
    induction t generalizing u with
    | zero => omega
    | succ t ih =>
      by_cases early : t=i
      · subst t; exact ⟨hsel.trans hu,by intros; omega⟩
      · have ht' : i<t ∧ t≤j := by omega
        have how := side (a t) (b t) (a (t+1)) (b (t+1)) t
          (by rcases ha t with e|h; exact Or.inl e.symm; exact Or.inr h)
          (by rcases hb t with e|h; exact Or.inl e.symm; exact Or.inr h) v (by
            by_cases vv : v=0
            · exact Or.inl ⟨vv,by simpa [c,vv] using hsel.trans hu⟩
            · exact Or.inr ⟨by omega,by simpa [c,vv] using hsel.trans hu⟩)
        have nohit := no t ht'.1 (by omega)
        have eqsel : c t=(if v=0 then a t else b t) := how.resolve_right (fun h => nohit h.1)
        obtain ⟨front,middle⟩ := ih _ ht' eqsel rfl
        refine ⟨front,?_⟩
        intro k hki hkt
        by_cases e : k=t
        · subst k; rw [←eqsel]; exact nohit
        · exact middle k hki (by omega)
  rcases pick (a j) (b j) with ea|eb
  · obtain ⟨a₁,mid⟩ := back j (a j) 0 ⟨ij,le_rfl⟩ ea (by decide) (by simp)
    have how := side (a i) (b i) (a (i+1)) (b (i+1)) i
      (by rcases ha i with e|h; exact Or.inl e.symm; exact Or.inr h)
      (by rcases hb i with e|h; exact Or.inl e.symm; exact Or.inr h) 0 (Or.inl ⟨rfl,by simpa [c] using a₁⟩)
    apply fa i j ij _ _ (by simpa [Board.Hit] using mid)
    · rcases how with e|h
      · simpa [c,e,Board.Hit] using hi
      · exact h.2
    · simpa [c,ea,Board.Hit] using hj
  · obtain ⟨b₁,mid⟩ := back j (b j) 1 ⟨ij,le_rfl⟩ eb (by decide) (by simp)
    have how := side (a i) (b i) (a (i+1)) (b (i+1)) i
      (by rcases ha i with e|h; exact Or.inl e.symm; exact Or.inr h)
      (by rcases hb i with e|h; exact Or.inl e.symm; exact Or.inr h) 1 (Or.inr ⟨rfl,by simpa [c] using b₁⟩)
    apply fb i j ij _ _ (by simpa [Board.Hit] using mid)
    · rcases how with e|h
      · simpa [c,e,Board.Hit] using hi
      · exact h.2
    · simpa [c,eb,Board.Hit] using hj

theorem min_follows {B : Board} {a b : ℕ→ℕ} (ha : B.Moves a) (hb : B.Moves b)
    {R : ℕ→ℕ→Prop} (fa : B.Follows a R) (fb : B.Follows b R) :
    B.Follows (fun t => min (a t) (b t)) R := by
  apply arm_follows ha hb min (fun _ _ => by omega) _ (min_moves ha hb) fa fb
  intro x y z w t h₁ h₂ k h; rcases h with ⟨rfl,h⟩|⟨rfl,h⟩ <;> dsimp [Board.In] at * <;> omega

theorem max_follows {B : Board} {a b : ℕ→ℕ} (ha : B.Moves a) (hb : B.Moves b)
    {R : ℕ→ℕ→Prop} (fa : B.Follows a R) (fb : B.Follows b R) :
    B.Follows (fun t => max (a t) (b t)) R := by
  apply arm_follows ha hb max (fun _ _ => by omega) _ (max_moves ha hb) fa fb
  intro x y z w t h₁ h₂ k h; rcases h with ⟨rfl,h⟩|⟨rfl,h⟩ <;> dsimp [Board.In] at * <;> omega

/-- Counts at the central gate. Plus and minus in the two geometric families
are paired differently in the alternating parity of a slot. -/
theorem central_balance (n K h₀ h₁ v₀ v₁ H₀ H₁ V₀ V₁ : ℕ)
    (size : 64*(K+1)≤n)
    (hp : n/2≤h₀+h₁+K+1) (hp' : h₀+h₁≤n/2+1)
    (vp : n/2≤v₀+v₁+K+1) (vp' : v₀+v₁≤n/2+1)
    (bal : h₀+v₁ ≤ h₁+v₀+2*K+1) (bal' : h₁+v₀≤h₀+v₁+2*K+1)
    (totH₀ : n/2≤h₀+H₀+K+1) (totH₁ : n/2≤h₁+H₁+K+1)
    (totV₀ : n/2≤v₀+V₀+K+1) (totV₁ : n/2≤v₁+V₁+K+1) :
    (n/8 ≤ H₀ ∧ n/8 ≤ V₀ ∧ n/8 ≤ h₁ ∧ n/8 ≤ v₁) ∨
    (n/8 ≤ H₁ ∧ n/8 ≤ V₁ ∧ n/8 ≤ h₀ ∧ n/8 ≤ v₀) := by
  by_cases h : h₀≤n/4
  · left; omega
  · right; omega

end DominoLenses

namespace DominoRing
open scoped Classical
variable {α : Type*} {R : α→α→Prop}

private theorem chainInfix {l k : List α} (h : k <:+: l) (hl : l.IsChain R) : k.IsChain R := by
  obtain ⟨u,v,e⟩ := h
  have hh : (u++k++v).IsChain R := e ▸ hl
  exact hh.left_of_append.right_of_append

private theorem splitLastMark (M : α→Prop) (l : List α) (ex : ∃ x∈l, M x) :
    ∃ u x v, l=u++x::v ∧ M x ∧ ∀ j∈l, M j → j∈u++[x] := by
  induction l with
  | nil => simp at ex
  | cons a l ih =>
    by_cases e : ∃ x∈l, M x
    · obtain ⟨u,x,v,eq,h,hit⟩ := ih e
      refine ⟨a::u,x,v,by rw [eq]; rfl,h,?_⟩
      intro j jmem mark
      rcases List.mem_cons.mp jmem with rfl|jm
      · simp
      · exact List.mem_cons_of_mem _ (hit _ jm mark)
    · have ha : M a := by
        obtain ⟨x,xm,xh⟩ := ex
        rcases List.mem_cons.mp xm with rfl|h
        · exact xh
        · exact (e ⟨_,h,xh⟩).elim
      refine ⟨[],a,l,rfl,ha,?_⟩
      intro j hm mark
      rcases List.mem_cons.mp hm with rfl|h
      · simp
      · exact (e ⟨_,h,mark⟩).elim

structure Ring (R : α→α→Prop) where
  head : α
  tail : List α
  nd : (head::tail).Nodup
  cyc : ((head::tail)++[head]).IsChain R

def Ring.points (C : Ring R) := C.head::C.tail

private theorem Ring.doubled (C : Ring R) : (C.points++C.points).IsChain R := by
  have h₁ : C.points.IsChain R := C.cyc.left_of_append
  apply h₁.append h₁
  intro x hx y hy
  have hy' : C.head=y := by simpa [points] using hy
  subst y
  exact (List.isChain_append.mp C.cyc).2.2 x hx C.head (by simp)

theorem Ring.segment [DecidableEq α] (C : Ring R) (a : α) (ha : a∈C.points)
    (M : Finset α) (ne : M.Nonempty) (sub : ∀ x∈M, x∈C.points) :
    ∃ p x, x∈M ∧ (p++[x]).head?=some a ∧ (p++[x]).IsChain R ∧
       (p++[x]).Nodup ∧ (∀ j∈p++[x], j∈C.points) ∧ M.card≤p.length+1 := by
  obtain ⟨u,v,h⟩ := List.append_of_mem ha
  let L := (a::v)++u
  have perm : L.Perm C.points := by rw [h]; exact List.perm_append_comm
  have nc := perm.nodup_iff.mpr C.nd
  have hl : L.IsChain R := by
    apply chainInfix (l:=C.points++C.points) _ C.doubled
    exact ⟨u,a::v,by simp [L,h,List.append_assoc]⟩
  have S := fun j hm => perm.mem_iff.mpr (sub j hm)
  obtain ⟨mx,mxm⟩ := ne
  obtain ⟨p,x,t,e,hx,hit⟩ := splitLastMark (fun z => z∈M) L ⟨mx,S _ mxm,mxm⟩
  have embed : p++[x] <+: L := ⟨t,by simp [e,List.append_assoc]⟩
  have nn := nc.sublist embed.sublist
  refine ⟨p,x,hx,?_,chainInfix embed.isInfix hl,nn,fun j hj => perm.mem_iff.mp (embed.sublist.subset hj),?_⟩
  · have q : (p++[x])++t=L := by simp [e,List.append_assoc]
    have hh := congrArg List.head? q
    have pnon : p++[x]≠[] := by simp
    have left : (p++[x]++t).head?=(p++[x]).head? := by
      rcases p with _|⟨j,m⟩ <;> rfl
    rw [left] at hh
    simpa [L] using hh
  · have sub' : M ⊆ (p++[x]).toFinset := by
      intro j hj; exact List.mem_toFinset.mpr (hit j (S j hj) hj)
    have k := Finset.card_le_card sub'
    rw [List.toFinset_card_of_nodup nn] at k
    simpa using k

/-- The intermediate event times on one arm of a lens. -/
noncomputable def middle (P : ℕ→Prop) (a b : ℕ) : List ℕ := by
  classical exact ((Finset.Ioo a b).filter P).sort

theorem memMiddle {P : ℕ→Prop} {a b k : ℕ} :
    k∈middle P a b ↔ a<k ∧ k<b ∧ P k := by
  classical simp [middle,and_assoc]

theorem sortedMiddle (P : ℕ→Prop) (a b : ℕ) :
    (middle P a b).Pairwise (· < ·) := by
  classical exact (Finset.sortedLT_sort _).pairwise

private theorem orderChain {l : List ℕ} (asc : l.Pairwise (· < ·)) {S : ℕ→ℕ→Prop}
    (f : ∀ i∈l, ∀ j∈l, i<j → (∀ k∈l, i<k → j≤k) → S i j) : l.IsChain S := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  rintro i j u v e
  have h := e ▸ asc
  have h : (u++i::j::v).Pairwise (· < ·) := e ▸ asc
  obtain ⟨hu,tail,cut⟩ := List.pairwise_append.mp h
  obtain ⟨ai,tail⟩ := List.pairwise_cons.mp tail
  obtain ⟨aj,hv⟩ := List.pairwise_cons.mp tail
  apply f i (by simp [e]) j (by simp [e]) (ai j (by simp))
  intro k hk ik
  rw [e] at hk
  rcases List.mem_append.mp hk with pre|rest
  · have less := cut k pre i (by simp)
    omega
  · rcases List.mem_cons.mp rest with rfl|rest
    · omega
    rcases List.mem_cons.mp rest with e'|h'
    · omega
    · exact le_of_lt (aj k h')

theorem arm {P : ℕ→Prop} {S : ℕ→ℕ→Prop} {a b : ℕ}
    (lo : P a) (hi : P b) (ab : a<b)
    (follow : ∀ i j, i<j → P i → P j → (∀ k, i<k → k<j → ¬P k) → S i j) :
    (a::(middle P a b)++[b]).IsChain S := by
  let l := a::(middle P a b)++[b]
  have mem (k : ℕ) : k∈l ↔ a≤k ∧ k≤b ∧ P k := by
    simp only [l,List.cons_append,List.mem_cons,List.mem_append,List.mem_singleton,memMiddle,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|⟨u,v,w⟩|rfl) <;> exact ⟨by omega,by omega,by assumption⟩
    · rintro ⟨ak,kb,pk⟩
      by_cases e : k=a
      · exact Or.inl e
      by_cases e' : k=b
      · exact Or.inr (Or.inr e')
      exact Or.inr (Or.inl ⟨by omega,by omega,pk⟩)
  have ascending : l.Pairwise (· < ·) := by
    simp only [l,List.cons_append,List.pairwise_cons,List.pairwise_append]
    refine ⟨?_,sortedMiddle ..,by simp,?_⟩
    · intro x xm
      rcases List.mem_append.mp xm with h|h
      · exact (memMiddle.mp h).1
      · have e : x=b := by simpa using h
        omega
    · intro x hx y hy
      have e : y=b := by simpa using hy
      have := (memMiddle.mp hx).2.1; omega
  apply orderChain ascending
  intro i hi' j hj ij gap
  apply follow i j ij ((mem i).mp hi').2.2 ((mem j).mp hj).2.2
  intro k ik kj hk
  have lo' := ((mem i).mp hi').1
  have hi'' := ((mem j).mp hj).2.1
  have large := gap k ((mem k).mpr ⟨by omega,by omega,hk⟩) ik
  omega

/-- Between consecutive common gate visits, oppositely directed arms make a
simple directed ring without an appeal to plane separation. -/
noncomputable def makeRing (R : ℕ→ℕ→Prop) (P Q : ℕ→Prop) (l r : ℕ) (lr : l<r)
    (pl : P l) (pr : P r) (ql : Q l) (qr : Q r)
    (separate : ∀ k, l<k → k<r → P k → ¬Q k)
    (top : ∀ i j, i<j → P i → P j → (∀ k, i<k → k<j → ¬P k) → R i j)
    (bot : ∀ i j, i<j → Q i → Q j → (∀ k, i<k → k<j → ¬Q k) → R j i) : Ring R := by
  let a := middle P l r; let b := middle Q l r
  have ht := arm pl pr lr top
  have hb := arm ql qr lr bot
  have rb : (r::b.reverse++[l]).IsChain R := by
    have rev := List.isChain_reverse.mpr hb
    simpa [b,List.append_assoc] using rev
  refine ⟨l,a++r::b.reverse,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_append,List.mem_cons,List.mem_reverse,not_or,List.nodup_append]
    have am := fun k (h:k∈a) => memMiddle.mp h
    have bm := fun k (h:k∈b) => memMiddle.mp h
    refine ⟨⟨fun h => by have := (am l h).1; omega,by omega,fun h => by have := (bm l h).1; omega⟩,
      (sortedMiddle ..).imp (by intro x y h; omega),?_,?_⟩
    · exact ⟨fun h => by have := (bm r h).2.1; omega,by have hnd : b.Nodup := (sortedMiddle Q l r).imp (by intro x y h; omega); simpa using hnd⟩
    · intro i hi j hj e
      subst j
      rcases hj with eq|q
      · have := (am i hi).2.1; omega
      · have bp := bm i q
        exact (separate i (am i hi).1 (am i hi).2.1 (am i hi).2.2) bp.2.2
  · have both := (List.isChain_split (l₁:=l::a) (l₂:=b.reverse++[l]) (c:=r)).mpr ⟨ht,rb⟩
    simpa [List.append_assoc] using both

theorem makeRing_mem (R : ℕ→ℕ→Prop) (P Q : ℕ→Prop) (l r : ℕ) (lr : l<r)
    (pl : P l) (pr : P r) (ql : Q l) (qr : Q r) (sep top bot) (t : ℕ) :
    t∈(makeRing R P Q l r lr pl pr ql qr sep top bot).points ↔ l≤t ∧ t≤r ∧ (P t ∨ Q t) := by
  change t∈l::middle P l r++r::(middle Q l r).reverse ↔ _
  simp only [List.cons_append,List.mem_cons,List.mem_append,List.mem_reverse,memMiddle]
  constructor
  · rintro (rfl|⟨a,b,h⟩|rfl|⟨a,b,h⟩) <;> exact ⟨by omega,by omega,by tauto⟩
  · rintro ⟨a,b,h⟩
    by_cases e : t=l
    · exact Or.inl e
    by_cases f : t=r
    · exact Or.inr (Or.inr (Or.inl f))
    rcases h with h|h
    · exact Or.inr (Or.inl ⟨by omega,by omega,h⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,h⟩))

end DominoRing

namespace DominoLenses
open scoped Classical

/-- An interval of separated arms around the central cut. -/
structure Slab (B : Board) (s : ℕ) where
  up : ℕ→ℕ
  low : ℕ→ℕ
  left : ℕ
  right : ℕ
  ls : left < s
  sr : s≤right
  mu : B.Moves up
  ml : B.Moves low
  endsL : B.Hit up left ∧ B.Hit low left
  endsR : B.Hit up right ∧ B.Hit low right
  separate : ∀ k, left<k → k<right → B.Hit up k → ¬B.Hit low k
  ord : ∀ k, left<k → k≤right → low k<up k

noncomputable def pickSlab {B : Board} {s T : ℕ} {u l : ℕ→ℕ}
    (mu : B.Moves u) (ml : B.Moves l) (st : s≤T) (start : u 0<l 0)
    (center : l s<u s) (endp : u T<l T) (different : ∀ t, u t≠l t) : Slab B s := by
  classical
  let L := (Finset.range s).filter (fun t => B.Hit u t ∧ B.Hit l t)
  let U := (Finset.Ico s T).filter (fun t => B.Hit u t ∧ B.Hit l t)
  have leG : L.Nonempty := by
    obtain ⟨t,_,h,p⟩ := cross_interval mu ml (Nat.zero_le s) (le_of_lt start) center
    exact ⟨t,by simpa [L] using And.intro h p⟩
  have geG : U.Nonempty := by
    obtain ⟨t,a,b,v,w⟩ := cross_interval ml mu st (le_of_lt center) endp
    exact ⟨t,by simp [U,a,b,v,w]⟩
  let A := L.max' leG; let Z := U.min' geG
  have ao : A < s ∧ B.Hit u A ∧ B.Hit l A := by simpa only [L,Finset.mem_filter,Finset.mem_range] using L.max'_mem leG
  have zo : (s≤Z ∧ Z<T) ∧ B.Hit u Z ∧ B.Hit l Z := by simpa only [U,Finset.mem_filter,Finset.mem_Ico] using U.min'_mem geG
  have no (k : ℕ) (ka:A<k) (kz:k<Z) (kh:B.Hit u k) (kl:B.Hit l k) : False := by
    by_cases cmp : k < s
    · have km : k∈L := by simp [L,cmp,kh,kl]
      have := L.le_max' k km
      change k≤A at this; omega
    · have km : k∈U := by simp [U,show s≤k by omega,show k<T by omega,kh,kl]
      have := U.min'_le k km
      change Z≤k at this; omega
  refine ⟨u,l,A,Z,ao.1,zo.1.1,mu,ml,ao.2,zo.2,no,?_⟩
  intro k ka kz
  by_contra! bad
  by_cases pre : k ≤ s
  · obtain ⟨t,kt,ts,w⟩ := cross_interval mu ml pre bad center
    exact no t (by omega) (by omega) w.1 w.2
  · have sk : s≤k := by omega
    have hkl : u k<l k := lt_of_le_of_ne bad (different k)
    obtain ⟨t,ts,tk,p,q⟩ := cross_interval ml mu sk (le_of_lt center) hkl
    exact no t (by omega) (by omega) q p

def Slab.On {B s} (C : Slab B s) (t : ℕ) : Prop :=
  C.left≤t ∧ t≤C.right ∧ (B.Hit C.up t ∨ B.Hit C.low t)
def Slab.Interior {B s} (C : Slab B s) (t : ℕ) : Prop :=
  C.left<t ∧ t<C.right ∧ C.low t<B.bot t ∧ B.top t<C.up t
def Slab.Closed {B s} (C : Slab B s) (t : ℕ) : Prop := C.On t ∨ C.Interior t

theorem Slab.notBoth {B s} (C : Slab B s) {t : ℕ} (h : C.On t) : ¬C.Interior t := by
  rcases h with ⟨_,_,up|lo⟩ <;> dsimp [Interior,Board.Hit,Board.In] at * <;> omega

noncomputable def Slab.ring {B s} (C : Slab B s) {R : ℕ→ℕ→Prop}
    (u : B.Follows C.up R) (l : B.Follows C.low (fun i j => R j i)) : DominoRing.Ring R :=
  DominoRing.makeRing R _ _ C.left C.right (by have := C.ls; have := C.sr; omega)
    C.endsL.1 C.endsR.1 C.endsL.2 C.endsR.2 C.separate u l

theorem Slab.ring_mem {B s} (C : Slab B s) {R : ℕ→ℕ→Prop} (u l) (t : ℕ) :
    t∈(C.ring (R:=R) u l).points ↔ C.On t := DominoRing.makeRing_mem .. 

def Slab.Nests {B s} (O I : Slab B s) := ∀ t,
    O.low t+4 ≤ I.low t ∧ I.up t+4 ≤ O.up t

private theorem pairClose {B : Board} {a b t : ℕ} (p:B.In t a) (q:B.In t b) : a≤b+2 := by
  have := B.width t; dsimp [Board.In] at *; omega

theorem Slab.time_nested {B s} {O I : Slab B s} (nest : O.Nests I) :
    O.left<I.left ∧ I.right<O.right := by
  have le_end (t : ℕ) (h : I.left≤t ∧ t≤I.right) :
      ¬(B.Hit O.up t ∧ B.Hit O.low t) := by
    intro ⟨p,q⟩
    have s := pairClose p q
    obtain ⟨d,e⟩ := nest t
    by_cases z : t=I.left
    · subst t; have v := pairClose I.endsL.2 I.endsL.1; omega
    · have v := I.ord t (by omega) h.2; omega
  have ol := O.ls; have il := I.ls; have or := O.sr; have ir := I.sr
  constructor
  · by_contra! h; exact le_end O.left ⟨h,by omega⟩ O.endsL
  · by_contra! h; exact le_end O.right ⟨by omega,h⟩ O.endsR

theorem Slab.inside_outer {B s} {O I : Slab B s} (nest : O.Nests I) {t : ℕ}
    (ht : I.Closed t) : O.Interior t := by
  obtain ⟨ol,orr⟩ := time_nested nest
  obtain ⟨d,e⟩ := nest t
  have ww := B.width t
  rcases ht with ⟨l,r,active⟩|⟨l,r,left,right⟩
  · have ord : I.low t ≤ I.up t+2 := by
      by_cases h : t=I.left
      · subst t; exact pairClose I.endsL.2 I.endsL.1
      · exact le_trans (le_of_lt (I.ord t (by omega) r)) (by omega)
    have ordStrong : t=I.left ∨ I.low t<I.up t := by
      by_cases h : t=I.left
      · exact Or.inl h
      · exact Or.inr (I.ord t (by omega) r)
    refine ⟨by omega,by omega,?_,?_⟩
    · rcases active with u|v
      · rcases ordStrong with eq|lt
        · subst t; have z := I.endsL.2; dsimp [Board.Hit,Board.In] at *; omega
        · dsimp [Board.Hit,Board.In] at *; omega
      · dsimp [Board.Hit,Board.In] at *; omega
    · rcases active with u|v
      · dsimp [Board.Hit,Board.In] at *; omega
      · rcases ordStrong with eq|lt
        · subst t; have z := I.endsL.1; dsimp [Board.Hit,Board.In] at *; omega
        · dsimp [Board.Hit,Board.In] at *; omega
  · exact ⟨by omega,by omega,by omega,by omega⟩

@[simp] theorem pickSlab_up {B s T u l} (mu ml) (st:s ≤ T) (x y z d) :
    (pickSlab (B:=B) (u:=u) (l:=l) mu ml st x y z d).up=u := rfl
@[simp] theorem pickSlab_low {B s T u l} (mu ml) (st:s ≤ T) (x y z d) :
    (pickSlab (B:=B) (u:=u) (l:=l) mu ml st x y z d).low=l := rfl

end DominoLenses

namespace DominoLenses
open scoped Classical

-- A wire at the central cut, in the interior of a lens.
def Slab.Pierces {B s} (C : Slab B s) (z : ℕ→ℕ) := C.low s<z s ∧ z s<C.up s

private theorem Slab.hit_before_center {B s} (C : Slab B s) {z : ℕ→ℕ}
    (move : B.Moves z) (pierce : C.Pierces z) {t : ℕ} (lt : C.left≤t) (ts : t ≤ s)
    (outside : z t≤C.low t ∨ C.up t≤z t) :
    ∃ j, t≤j ∧ j < s ∧ B.Hit z j ∧ C.On j := by
  have sr := C.sr
  rcases outside with o|o
  · obtain ⟨j,tj,js,p,q⟩ := cross_interval move C.ml ts o pierce.1
    exact ⟨j,tj,js,p,by exact ⟨by omega,by omega,Or.inr q⟩⟩
  · obtain ⟨j,tj,js,p,q⟩ := cross_interval C.mu move ts o pierce.2
    exact ⟨j,tj,js,q,by exact ⟨by omega,by omega,Or.inl p⟩⟩

private theorem Slab.wire_hit {B s} (C : Slab B s) {z : ℕ→ℕ}
    (move : B.Moves z) (pierce : C.Pierces z) :
    ∃ j, j < s ∧ B.Hit z j ∧ C.On j := by
  by_cases outside : z C.left≤C.low C.left ∨ C.up C.left≤z C.left
  · obtain ⟨j,_,h⟩ := C.hit_before_center move pierce le_rfl (le_of_lt C.ls) outside
    exact ⟨j,h⟩
  · have u := C.endsL.1; have l := C.endsL.2
    have hit : B.Hit z C.left := by dsimp [Board.Hit,Board.In] at *; omega
    exact ⟨C.left,C.ls,hit,⟨le_rfl,C.ls.le.trans C.sr,Or.inl C.endsL.1⟩⟩

noncomputable def Slab.lastMark {B s} (C : Slab B s) {z : ℕ→ℕ}
    (move : B.Moves z) (pierce : C.Pierces z) : ℕ := by
  classical
  let S := (Finset.range s).filter fun j => B.Hit z j ∧ C.On j
  have ex : S.Nonempty := by
    obtain ⟨j,js,h⟩ := C.wire_hit move pierce
    exact ⟨j,by simpa only [S,Finset.mem_filter,Finset.mem_range] using And.intro js h⟩
  exact S.max' ex

theorem Slab.mark_spec {B s} (C : Slab B s) {z : ℕ→ℕ}
    (move : B.Moves z) (p : C.Pierces z) :
    let j := C.lastMark move p
    j < s ∧ B.Hit z j ∧ C.On j ∧ ∀ t, j<t → t < s → B.Hit z t → ¬C.On t := by
  classical
  let S := (Finset.range s).filter fun j => B.Hit z j ∧ C.On j
  have ex : S.Nonempty := by
    obtain ⟨j,js,h⟩ := C.wire_hit move p
    exact ⟨j,by simpa only [S,Finset.mem_filter,Finset.mem_range] using And.intro js h⟩
  let j := S.max' ex
  have b : j < s ∧ B.Hit z j ∧ C.On j := by
    simpa only [S,Finset.mem_filter,Finset.mem_range] using S.max'_mem ex
  change j < s ∧ B.Hit z j ∧ C.On j ∧ _
  refine ⟨b.1,b.2.1,b.2.2,?_⟩
  intro t jt ts h g
  have mem : t∈S := by simpa only [S,Finset.mem_filter,Finset.mem_range] using And.intro ts (And.intro h g)
  exact (Nat.not_le_of_gt jt) (S.le_max' t mem)

private theorem Slab.between_after {B s} (C : Slab B s) {z : ℕ→ℕ} (move : B.Moves z)
    (p : C.Pierces z) {t : ℕ} (mt : C.lastMark move p<t) (ts : t ≤ s) :
    C.low t<z t ∧ z t<C.up t := by
  obtain ⟨ms,mh,mo,last⟩ := C.mark_spec move p
  by_contra! h
  have outside : z t≤C.low t ∨ C.up t≤z t := by omega
  have l := mo.1
  obtain ⟨j,tj,js,hit,on⟩ := C.hit_before_center move p (by omega) ts outside
  exact last j (by omega) js hit on

theorem Slab.inside_after {B s} (C : Slab B s) {z : ℕ→ℕ} (move : B.Moves z)
    (p : C.Pierces z) {t : ℕ} (mt : C.lastMark move p<t) (ts : t < s) (h : B.Hit z t) :
    C.Interior t := by
  obtain ⟨_,_,mo,last⟩ := C.mark_spec move p
  have l := mo.1; have r := C.sr
  have noc := last t mt ts h
  have place := C.between_after move p mt ts.le
  dsimp [Slab.Interior,Slab.On,Board.Hit,Board.In] at *
  omega

theorem Slab.earlier_mark {B s} {O I : Slab B s} (nest : O.Nests I)
    {z : ℕ→ℕ} (move : B.Moves z) (pi : I.Pierces z) (po : O.Pierces z) :
    O.lastMark move po<I.lastMark move pi := by
  obtain ⟨ts,h,on,_⟩ := O.mark_spec move po
  obtain ⟨_,_,ion,_⟩ := I.mark_spec move pi
  by_contra! bad
  by_cases eq : O.lastMark move po=I.lastMark move pi
  · rw [←eq] at ion
    exact O.notBoth on (Slab.inside_outer nest (Or.inl ion))
  · have inn := I.inside_after move pi (by omega) ts h
    exact O.notBoth on (Slab.inside_outer nest (Or.inr inn))

-- First hit of a specified lens after an outer mark; the intervening wire
-- segment stays outside that lens, even when it leaves and re-enters later.
theorem Slab.entry_between {B s} (C : Slab B s) {z : ℕ→ℕ}
    (move : B.Moves z) {a k : ℕ} (ak : a<k) (ks : k < s)
    (start : B.Hit z a) (out : ¬C.Closed a) (inside : C.Interior k) (hit : B.Hit z k) :
    ∃ j, a<j ∧ j<k ∧ B.Hit z j ∧ C.On j := by
  have endInside : C.low k<z k ∧ z k<C.up k := by
    dsimp [Slab.Interior,Board.Hit,Board.In] at *; omega
  obtain ⟨kl,kr,_,_⟩ := inside
  let t := max a C.left
  have tk : t<k := by dsimp [t]; omega
  have ltc : C.left≤t := le_max_right ..
  have at' : a≤t := le_max_left ..
  have future (j : ℕ) (tj:t≤j) (jk:j<k) (hz:B.Hit z j) (hc:C.On j) :
      ∃ v, a<v ∧ v<k ∧ B.Hit z v ∧ C.On v := by
    have ne : j≠a := by intro e; subst j; exact out (Or.inl hc)
    exact ⟨j,by omega,jk,hz,hc⟩
  by_cases front : z t≤C.low t ∨ C.up t≤z t
  · rcases front with f|f
    · obtain ⟨j,tj,jk,hz,hc⟩ := cross_interval move C.ml tk.le f endInside.1
      exact future j tj jk hz ⟨by omega,by omega,Or.inr hc⟩
    · obtain ⟨j,tj,jk,hc,hz⟩ := cross_interval C.mu move tk.le f endInside.2
      exact future j tj jk hz ⟨by omega,by omega,Or.inl hc⟩
  · by_cases tl : t=C.left
    · have u : B.Hit C.up t := tl ▸ C.endsL.1
      have l : B.Hit C.low t := tl ▸ C.endsL.2
      have hz : B.Hit z t := by dsimp [Board.Hit,Board.In] at *; omega
      exact future t le_rfl tk hz ⟨ltc,by omega,Or.inl u⟩
    · have ta : t=a := by dsimp [t] at *; omega
      have oa : C.left<a ∧ a<C.right := by omega
      have notOn : ¬C.On a := fun h => out (Or.inl h)
      have notIn : ¬C.Interior a := fun h => out (Or.inr h)
      rw [ta] at front
      dsimp [Slab.On,Slab.Interior,Board.Hit,Board.In] at *
      omega

end DominoLenses

namespace DominoLenses
open scoped Classical
variable {B : Board} {s : ℕ} {R : ℕ→ℕ→Prop}

/-- A connector from the outer boundary to the inner boundary.  Its strict
interior is inside the former lens and disjoint from the latter closed lens. -/
theorem connector {O I : Slab B s} (nest : O.Nests I) {z : ℕ→ℕ}
    (move : B.Moves z) (forward : B.Follows z R) (po : O.Pierces z) (pi : I.Pierces z) :
    let a := O.lastMark move po
    ∃ b mid, I.On b ∧ (a::mid++[b]).IsChain R ∧ mid.Nodup ∧
      (∀ k∈mid, O.Interior k ∧ ¬I.Closed k) := by
  classical
  let a := O.lastMark move po
  let j := I.lastMark move pi
  have aj : a<j := Slab.earlier_mark nest move pi po
  obtain ⟨js,jh,jo,_⟩ := I.mark_spec move pi
  obtain ⟨_,ah,ao,_⟩ := O.mark_spec move po
  let T := (Finset.Ioc a j).filter fun v => B.Hit z v ∧ I.On v
  have ex : T.Nonempty := ⟨j,by simpa only [T,Finset.mem_filter,Finset.mem_Ioc] using And.intro (And.intro aj (le_refl j)) (And.intro jh jo)⟩
  let b := T.min' ex
  have hb : (a<b ∧ b≤j) ∧ B.Hit z b ∧ I.On b := by
    simpa only [T,Finset.mem_filter,Finset.mem_Ioc] using T.min'_mem ex
  let mid := DominoRing.middle (B.Hit z) a b
  refine ⟨b,mid,hb.2.2,DominoRing.arm ah hb.2.1 hb.1.1 forward,
      (DominoRing.sortedMiddle ..).imp (by intro x y h; omega),?_⟩
  intro k hk
  obtain ⟨ak,kb,kh⟩ := DominoRing.memMiddle.mp hk
  have kj : k<j := lt_of_lt_of_le kb hb.1.2
  have ks : k < s := lt_trans kj js
  have none (t : ℕ) (at' : a<t) (tb:t<b) (ht:B.Hit z t) (on:I.On t) : False := by
    have tm : t∈T := by simp [T,at',show t≤j by omega,ht,on]
    exact (Nat.not_le_of_gt tb) (T.min'_le t tm)
  refine ⟨O.inside_after move po ak ks kh,?_⟩
  rintro (on|inside)
  · exact none k ak kb kh on
  · have out : ¬I.Closed a := fun h => O.notBoth ao (Slab.inside_outer nest h)
    obtain ⟨v,av,vk,hv,vo⟩ := I.entry_between move ak ks ah out inside kh
    exact none v av (lt_trans vk kb) hv vo

/-- Consecutive levels with a reservoir of distinct radial marks. -/
structure Layer (B : Board) (s : ℕ) (R : ℕ→ℕ→Prop) where
  C : Slab B s
  up : B.Follows C.up R
  down : B.Follows C.low (fun i j => R j i)

def Layer.Links (O I : Layer B s R) (q : ℕ) : Prop :=
  O.C.Nests I.C ∧ ∃ M : Finset ℕ, q≤M.card ∧ M.Nonempty ∧
    ∀ x∈M, O.C.On x ∧ ∃ b mid, I.C.On b ∧ (x::mid++[b]).IsChain R ∧ mid.Nodup ∧
      (∀ k∈mid, O.C.Interior k ∧ ¬I.C.Closed k)

theorem Layer.links_of_rays (O I : Layer B s R) {q : ℕ} (pos : 0<q)
    (nest : O.C.Nests I.C) (ray : Fin q→ℕ→ℕ)
    (move : ∀ z, B.Moves (ray z)) (forward : ∀ z, B.Follows (ray z) R)
    (po : ∀ z, O.C.Pierces (ray z)) (pi : ∀ z, I.C.Pierces (ray z))
    (unique : ∀ x y t, B.Hit (ray x) t → B.Hit (ray y) t → x=y) : O.Links I q := by
  classical
  let f := fun z : Fin q => O.C.lastMark (move z) (po z)
  have inj : Function.Injective f := by
    intro a b eq
    have ha := (O.C.mark_spec (move a) (po a)).2.1
    have hb := (O.C.mark_spec (move b) (po b)).2.1
    apply unique a b (f a) ha
    rwa [eq]
  let M := Finset.univ.image f
  have card : M.card=q := by simp [M,Finset.card_image_of_injective _ inj]
  refine ⟨nest,M,card.ge,Finset.card_pos.mp (by omega),?_⟩
  intro x hx
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨(O.C.mark_spec (move z) (po z)).2.2.1,connector nest (move z) (forward z) (po z) (pi z)⟩

/-- In nested lenses, take the longest boundary prefix leading to a radial
mark, then traverse its connector.  Only the two adjoining ends are shared. -/
theorem long_path {q : ℕ} (C : Layer B s R) (tail : List (Layer B s R))
    (links : (C::tail).IsChain (fun O I => O.Links I q)) {a : ℕ} (start : C.C.On a) :
    ∃ xs, (a::xs).IsChain R ∧ (a::xs).Nodup ∧
      (∀ u∈a::xs, C.C.Closed u) ∧ q*tail.length+1≤(a::xs).length := by
  induction tail generalizing C a with
  | nil =>
    exact ⟨[],by simp,by simp,by
      intro u hu
      have e : u=a := by simpa using hu
      exact e ▸ (Or.inl start : C.C.Closed a),by simp⟩
  | cons I rest ih =>
    obtain ⟨link,remaining⟩ := List.isChain_cons_cons.mp links
    obtain ⟨nest,M,card,nonempty,marks⟩ := link
    let ring := C.C.ring C.up C.down
    have mem (x : ℕ) : x∈ring.points ↔ C.C.On x := C.C.ring_mem .. 
    obtain ⟨p,x,xm,head,pc,pnd,pm,grow⟩ := ring.segment a ((mem a).mpr start) M nonempty
      (fun x hx => (mem x).mpr (marks x hx).1)
    obtain ⟨on,b,mid,bon,bridge,mnd,mm⟩ := marks x xm
    obtain ⟨ys,yc,ynd,ym,ygrow⟩ := ih I remaining bon
    let A := p++[x]
    have am (k : ℕ) (h : k∈A) : C.C.On k := (mem k).mp (pm k h)
    have chain1 : (p++x::(mid++[b])).IsChain R :=
      (List.isChain_split (l₁:=p) (c:=x)).mpr ⟨pc,bridge⟩
    have chain2 : (A++mid++b::ys).IsChain R := by
      apply List.isChain_split.mpr
      exact ⟨by simpa [A,List.append_assoc] using chain1,yc⟩
    have nd1 : (A++mid).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨pnd,mnd,?_⟩
      intro i hi j hj e
      subst j
      exact C.C.notBoth (am i hi) (mm _ hj).1
    have nd : (A++mid++b::ys).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨nd1,ynd,?_⟩
      intro i hi j hj e; subst j
      have closed := ym i hj
      rcases List.mem_append.mp hi with h|h
      · exact C.C.notBoth (am i h) (Slab.inside_outer nest closed)
      · exact (mm i h).2 closed
    have closed (k : ℕ) (hk : k∈A++mid++b::ys) : C.C.Closed k := by
      rcases List.mem_append.mp hk with h|h
      · rcases List.mem_append.mp h with h|h
        · exact Or.inl (am _ h)
        · exact Or.inr (mm _ h).1
      · exact Or.inr (Slab.inside_outer nest (ym _ h))
    have length : q*(I::rest).length+1≤(A++mid++b::ys).length := by
      simp only [List.length_cons,List.length_append,List.length_singleton,Nat.mul_succ,A] at *
      omega
    cases ev : A with
    | nil =>
      have bad : A≠[] := by simp [A]
      exact (bad ev).elim
    | cons u l =>
      have h : u=a := by change A.head?=some a at head; simpa [ev] using head
      subst u
      rw [ev] at chain2 nd closed length
      exact ⟨l++mid++b::ys,chain2,nd,closed,length⟩
end DominoLenses

namespace DominoLenses
open scoped Classical
structure Train (B : Board) (m : ℕ) (R : ℕ→ℕ→Prop) where
  line : Fin m→ℕ→ℕ
  move : ∀ i, B.Moves (line i)
  flow : ∀ i, B.Follows (line i) R
  disjoint : ∀ i j t, B.Hit (line i) t → B.Hit (line j) t → i=j

/-- The four ordered families of pristine, phase-compatible wires. Indices
increase away from the central cut: upper families grow and lower families
decrease in slot number. -/
structure Four (B : Board) (s T m : ℕ) (R : ℕ→ℕ→Prop) where
  es : Train B m R
  ss : Train B m R
  ws : Train B m (fun i j=>R j i)
  ns : Train B m (fun i j=>R j i)
  eord : ∀ i j : Fin m, i ≤ j → ∀ t, es.line i t + j ≤ es.line j t + i
  sord : ∀ i j : Fin m, i ≤ j → ∀ t, ss.line i t + j ≤ ss.line j t + i
  word : ∀ i j : Fin m, i ≤ j → ∀ t, ws.line j t + j ≤ ws.line i t + i
  nord : ∀ i j : Fin m, i ≤ j → ∀ t, ns.line j t + j ≤ ns.line i t + i
  cut : ℕ
  above : ∀ i, cut ≤ es.line i s ∧ cut ≤ ss.line i s
  below : ∀ i, ws.line i s < cut ∧ ns.line i s < cut
  initial : ∀ i, min (es.line i 0) (ss.line i 0) < max (ws.line i 0) (ns.line i 0)
  finalp : ∀ i, min (es.line i T) (ss.line i T) < max (ws.line i T) (ns.line i T)
  distinct : ∀ i t, min (es.line i t) (ss.line i t)≠max (ws.line i t) (ns.line i t)
  bound : s ≤ T

namespace Four
variable {B : Board} {s T m : ℕ} {R : ℕ→ℕ→Prop} (F : Four B s T m R)
noncomputable def layer (i : Fin m) : Layer B s R := by
  let u := fun t=>min (F.es.line i t) (F.ss.line i t)
  let l := fun t=>max (F.ws.line i t) (F.ns.line i t)
  have mu := min_moves (F.es.move i) (F.ss.move i)
  have ml := max_moves (F.ws.move i) (F.ns.move i)
  have mid : l s < u s := by
    have := F.above i; have := F.below i; dsimp [u,l]; omega
  let slab := pickSlab (u:=u) (l:=l) mu ml F.bound (F.initial i) mid (F.finalp i) (F.distinct i)
  refine ⟨slab,min_follows (F.es.move i) (F.ss.move i) (F.es.flow i) (F.ss.flow i),
    max_follows (F.ws.move i) (F.ns.move i) (F.ws.flow i) (F.ns.flow i)⟩
theorem up_eq (i : Fin m) (t) : (F.layer i).C.up t=min (F.es.line i t) (F.ss.line i t) := rfl
theorem low_eq (i : Fin m) (t) : (F.layer i).C.low t=max (F.ws.line i t) (F.ns.line i t) := rfl

theorem layers_nest {i j : Fin m} (gap:(i:ℕ)+4 ≤ j) : (F.layer j).C.Nests (F.layer i).C := by
  intro t
  have ij : i ≤ j := by exact show (i:ℕ) ≤ j by omega
  have h1 := F.eord i j ij t; have h2 := F.sord i j ij t
  have h3 := F.word i j ij t; have h4 := F.nord i j ij t
  simp only [low_eq,up_eq]; omega

include F in
theorem large_path (hm : 8 ≤ m) : ∃ a xs, (a::xs).IsChain R ∧ (a::xs).Nodup ∧
    m/4*(m/8)+1 ≤ (a::xs).length := by
  let L := m/8
  let q := m/4
  let depth (k : Fin (L+1)) : Fin m := ⟨m-1-4*k,by dsimp [L];omega⟩
  let last : Fin (L+1) := ⟨L,by omega⟩
  let X := F.layer (depth last)
  let P (k : Fin (L+1)) := F.layer (depth k)
  have lim (k : Fin (L+1)) : (depth last:ℕ) ≤ depth k := by
    have := k.isLt; dsimp [depth,last,L] at *; omega
  have inrange (z : Fin q) : (z:ℕ) < depth last := by
    have := z.isLt; dsimp [q,depth,last,L] at *; omega
  let emb (z : Fin q) : Fin m := ⟨z,by have := z.isLt;dsimp [q] at *;omega⟩
  have ei : Function.Injective emb := by intro x y h; exact Fin.ext (congrArg (fun v : Fin m=>v.val) h)
  have ab (z : Fin q) (k : Fin (L+1)) : (emb z:ℕ) < depth k := lt_of_lt_of_le (inrange z) (lim k)
  obtain ⟨A,ap⟩ : ∃ A : Train B m R, ∀ z : Fin q, ∀ k, (P k).C.Pierces (A.line (emb z)) := by
    by_cases who : F.es.line (depth last) s ≤ F.ss.line (depth last) s
    · refine ⟨F.es,?_⟩; intro z k
      have ray := (F.above (emb z)).1; have low := F.below (depth k)
      have a := inrange z; have u := F.eord (emb z) (depth last) (by exact le_of_lt a) s
      have high := lim k
      have e := F.eord (depth last) (depth k) (by exact high) s
      have f := F.sord (depth last) (depth k) (by exact high) s
      change max _ _ < _ ∧ _ < min _ _
      have val : (emb z:ℕ)=(z:ℕ) := rfl
      rw [val] at u; omega
    · refine ⟨F.ss,?_⟩; intro z k
      have ray := (F.above (emb z)).2; have low := F.below (depth k)
      have a := inrange z; have u := F.sord (emb z) (depth last) (by exact le_of_lt a) s
      have high := lim k
      have e := F.eord (depth last) (depth k) (by exact high) s
      have f := F.sord (depth last) (depth k) (by exact high) s
      change max _ _ < _ ∧ _ < min _ _
      have val : (emb z:ℕ)=(z:ℕ) := rfl
      rw [val] at u; omega
  have links : (List.ofFn P).IsChain (fun O I=>O.Links I q) := by
    apply List.isChain_ofFn.mpr
    intro i hi
    let j : Fin (L+1) := ⟨i,by omega⟩; let k : Fin (L+1) := ⟨i+1,hi⟩
    have nest : (P j).C.Nests (P k).C := by
      apply F.layers_nest
      dsimp only [depth,j,k];dsimp [L] at hi;omega
    exact Layer.links_of_rays (P j) (P k) (by dsimp [q];omega) nest
      (fun z=>A.line (emb z)) (fun z=>A.move _) (fun z=>A.flow _) (fun z=>ap z j) (fun z=>ap z k)
      (fun x y t hx hy=>ei (A.disjoint _ _ t hx hy))
  have split := List.ofFn_succ (f:=P)
  rw [split] at links
  let C := P 0
  have start : C.C.On C.C.left := ⟨le_rfl,C.C.ls.le.trans C.C.sr,Or.inl C.C.endsL.1⟩
  obtain ⟨xs,xc,nd,_,len⟩ := long_path C _ links start
  exact ⟨_,xs,xc,nd,by simpa [q,L] using len⟩
end Four
end DominoLenses

namespace DominoFront
open OMA.S_mo_509392
inductive Shape | hole | vert | hor deriving DecidableEq,Repr
structure Tile where
  row : ℕ
  col : ℕ
  shape : Shape
deriving DecidableEq,Repr
namespace Tile
def dh (T : Tile) : ℕ := if T.shape=.vert then 2 else 1
def dw (T : Tile) : ℕ := if T.shape=.hor then 2 else 1
def nw (T : Tile) : Cell := (T.row,T.col)
def se (T : Tile) : Cell := (T.row+(T.dh-1),T.col+(T.dw-1))
def Has (T : Tile) (p : Cell) := T.row≤p.1 ∧ p.1<T.row+T.dh ∧ T.col≤p.2 ∧ p.2<T.col+T.dw
def Bounded (T : Tile) (n : ℕ) := T.row+T.dh≤n ∧ T.col+T.dw≤n
def grade (T : Tile) : ℕ := T.row+T.col
def family (T : Tile) : ℕ := match T.shape with | .hole=>0 | .vert=>1 | .hor=>2
def off (T : Tile) : ℕ := if T.shape=.hor then T.row else T.col
def stamp (T : Tile) (n : ℕ) := (T.grade*3+T.family)*(n+1)+T.off

theorem shape_bounds (T : Tile) :
    1≤T.dh ∧ 1≤T.dw ∧ T.dh+T.dw≤3 := by
  rcases T with ⟨r,c,k⟩; cases k <;> simp [dh,dw]

theorem mem_ends (T : Tile) (p : Cell) : T.Has p ↔ p=T.nw ∨ p=T.se := by
  rcases T with ⟨r,c,k⟩; rcases p with ⟨a,b⟩
  cases k <;> simp [Has,nw,se,dh,dw,Prod.ext_iff] <;> omega

theorem stamp_inj {n : ℕ} {T U : Tile} (t : T.Bounded n) (u : U.Bounded n) (e:T.stamp n=U.stamp n) : T=U := by
  have off_lt (A : Tile) (hA : A.Bounded n) : A.off<n+1 := by
    have h := shape_bounds A; dsimp [off,Bounded] at *; split <;> omega
  have fam (A : Tile) : A.family<3 := by rcases A with ⟨r,c,k⟩; cases k <;> simp [family]
  have ft := fam T; have fu := fam U
  have radix {a b x y : ℕ} (ha:x<n+1) (hb:y<n+1) (eq:a*(n+1)+x=b*(n+1)+y) : a=b ∧ x=y := by
    have mono {v w : ℕ} (vw:v<w) : v*(n+1)+(n+1)≤w*(n+1) := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (n+1) (show v+1≤w by omega)
    have ab : a=b := by
      rcases lt_trichotomy a b with lt|he|gt
      · have := mono lt; omega
      · exact he
      · have := mono gt; omega
    subst b; exact ⟨rfl,by omega⟩
  obtain ⟨et,eo⟩ := radix (off_lt _ t) (off_lt _ u) (show (T.grade*3+T.family)*(n+1)+T.off=(U.grade*3+U.family)*(n+1)+U.off from e)
  have eg : T.grade=U.grade := by omega
  have ef : T.family=U.family := by omega
  rcases T with ⟨r,c,k⟩; rcases U with ⟨a,b,l⟩
  cases k <;> cases l <;> simp [grade,family,off] at eg ef eo ⊢ <;> omega

theorem order_of_ne (n : ℕ) {T U : Tile} (t : T.Bounded n) (u : U.Bounded n)
    (ne : T≠U) (edge : ∃ i j, (T.Has (i,j) ∧ U.Has (i,j+1) ∨ T.Has (i,j) ∧ U.Has (i+1,j)))
    (apart : ∀ p, T.Has p → ¬U.Has p) : T.stamp n<U.stamp n := by
  have noover : T.row+T.dh≤U.row ∨ U.row+U.dh≤T.row ∨ T.col+T.dw≤U.col ∨ U.col+U.dw≤T.col := by
    by_contra! bad
    have t0 := T.shape_bounds; have u0 := U.shape_bounds
    have h1 : T.Has (max T.row U.row,max T.col U.col) := by dsimp [Has]; omega
    apply apart _ h1; dsimp [Has]; omega
  obtain ⟨i,j,edge⟩ := edge
  have offT : T.off<n+1 := by have h:=T.shape_bounds; dsimp [Bounded,off] at *; split <;> omega
  have offU : U.off<n+1 := by have h:=U.shape_bounds; dsimp [Bounded,off] at *; split <;> omega
  have lexstep {a b x y : ℕ} (hx:x<n+1) (lt:a<b ∨ a=b ∧ x<y) : a*(n+1)+x<b*(n+1)+y := by
    rcases lt with h|⟨rfl,h⟩
    · have p := Nat.mul_le_mul_right (n+1) (show a+1≤b by omega)
      rw [Nat.succ_mul] at p; omega
    · omega
  apply lexstep offT
  rcases T with ⟨r,c,k⟩; rcases U with ⟨a,b,l⟩
  cases k <;> cases l <;> simp_all [Bounded,Has,dh,dw,grade,family,off,Prod.ext_iff] <;> omega
end Tile

def tile (m : Cell→Cell) (p : Cell) : Tile :=
  if m p=p then ⟨p.1,p.2,.hole⟩
  else if p.2=(m p).2 then ⟨min p.1 (m p).1,p.2,.vert⟩
  else ⟨p.1,min p.2 (m p).2,.hor⟩

/-- Every physical tile couples its two corners, or fixes its sole corner. -/
theorem tile_data {n m} (pm : packing n m) {p : Cell} (hp:onBoard n p) :
    let T := tile m p
    T.Has p ∧ T.Bounded n ∧ m T.nw=T.se ∧ m T.se=T.nw ∧
      (∀ q, T.Has q → tile m q=T) := by
  let T := tile m p
  have aux : T.Has p ∧ T.Bounded n ∧ m T.nw=T.se ∧ m T.se=T.nw ∧
      tile m T.nw=T ∧ tile m T.se=T := by
    dsimp [T]
    obtain ⟨hb,inv,h⟩ := pm p hp
    rcases p with ⟨r,c⟩
    cases e : m (r,c) with | mk a b =>
      rw [e] at h hb inv
      rcases h with eq|⟨e',h'|h'⟩|⟨e',h'|h'⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        simp [tile,e,Tile.nw,Tile.dh,Tile.dw,Tile.se,Tile.Bounded,onBoard,Tile.mem_ends] at hp hb ⊢
        omega
      all_goals
        simp only at e' h'; subst_vars
        simp [tile,e,inv,Tile.nw,Tile.se,Tile.Bounded,Tile.dh,Tile.dw,Tile.mem_ends,
          onBoard,Prod.ext_iff] at hp hb ⊢
        try omega
  obtain ⟨mem,b,mn,ms,tn,ts⟩ := aux
  refine ⟨mem,b,mn,ms,?_⟩
  intro q h
  rcases (T.mem_ends q).mp h with rfl|rfl
  · exact tn
  · exact ts
end DominoFront

namespace DominoFront
open OMA.S_mo_509392
open scoped Classical
namespace Tile
def transpose (T : Tile) : Tile := ⟨T.col,T.row,match T.shape with | .hole=>.hole | .vert=>.hor | .hor=>.vert⟩
@[simp] theorem transpose_row (T : Tile) : T.transpose.row=T.col := rfl
@[simp] theorem transpose_col (T : Tile) : T.transpose.col=T.row := rfl
@[simp] theorem transpose_dh (T : Tile) : T.transpose.dh=T.dw := by rcases T with ⟨a,b,k⟩; cases k <;> rfl
@[simp] theorem transpose_dw (T : Tile) : T.transpose.dw=T.dh := by rcases T with ⟨a,b,k⟩; cases k <;> rfl
@[simp] theorem transpose_twice (T : Tile) : T.transpose.transpose=T := by rcases T with ⟨a,b,k⟩; cases k <;> rfl
@[simp] theorem transpose_has {T : Tile} {p : Cell} : T.transpose.Has p ↔ T.Has p.swap := by
  simp [Has,and_assoc,and_left_comm,and_comm]
@[simp] theorem transpose_bounded {T : Tile} {n} : T.transpose.Bounded n ↔ T.Bounded n := by
  simp [Bounded,and_comm]
end Tile

/-- A rectangle tiling ordered by a linear extension of its east/south contacts. -/
structure Diagram (n : ℕ) where
  piece : Cell→Tile
  time : Cell→ℕ
  cover : ∀ p, onBoard n p → (piece p).Has p
  bounded : ∀ p, onBoard n p → (piece p).Bounded n
  same : ∀ p q, onBoard n p → (piece p).Has q → piece q=piece p ∧ time q=time p
  unique : ∀ p q, onBoard n p → onBoard n q → time p=time q → piece p=piece q
  east : ∀ r c, r<n → c+1<n → time (r,c) ≤ time (r,c+1)
  south : ∀ r c, r+1<n → c<n → time (r,c) ≤ time (r+1,c)

def Diagram.ofPacking {n m} (pm : packing n m) : Diagram n := by
  let P := tile m
  have D (p : Cell) (h:onBoard n p) := tile_data pm h
  have ord (p q : Cell) (hp:onBoard n p) (hq:onBoard n q)
      (edge : q=(p.1,p.2+1) ∨ q=(p.1+1,p.2)) :
      (P p).stamp n ≤ (P q).stamp n := by
    by_cases e : P p=P q
    · rw [e]
    apply Nat.le_of_lt; apply Tile.order_of_ne n (D p hp).2.1 (D q hq).2.1 e
    · refine ⟨p.1,p.2,?_⟩
      rcases edge with rfl|rfl
      · exact Or.inl ⟨(D p hp).1,(D _ hq).1⟩
      · exact Or.inr ⟨(D p hp).1,(D _ hq).1⟩
    · intro u h k
      exact e (((D p hp).2.2.2.2 u h).symm.trans ((D q hq).2.2.2.2 u k))
  refine ⟨P,fun p=>(P p).stamp n,fun p h=>(D p h).1,fun p h=>(D p h).2.1,?_,?_,?_,?_⟩
  · intro p q hp hq
    have e := (D p hp).2.2.2.2 q hq
    exact ⟨e,congrArg (fun T : Tile=>T.stamp n) e⟩
  · intro p q hp hq he
    exact Tile.stamp_inj (D p hp).2.1 (D q hq).2.1 he
  · intro r c hr hc
    exact ord _ _ ⟨hr,by omega⟩ ⟨hr,hc⟩ (Or.inl rfl)
  · intro r c hr hc
    exact ord _ _ ⟨by omega,hc⟩ ⟨hr,hc⟩ (Or.inr rfl)

def Diagram.transpose {n} (D : Diagram n) : Diagram n where
  piece := fun p => (D.piece p.swap).transpose
  time := fun p => D.time p.swap
  cover := fun p hp => Tile.transpose_has.mpr (D.cover p.swap ⟨hp.2,hp.1⟩)
  bounded := fun p hp => Tile.transpose_bounded.mpr (D.bounded p.swap ⟨hp.2,hp.1⟩)
  same := by
    intro p q hp hq
    obtain ⟨e,f⟩ := D.same p.swap q.swap ⟨hp.2,hp.1⟩ (Tile.transpose_has.mp hq)
    exact ⟨congrArg Tile.transpose e,f⟩
  unique := by
    intro p q hp hq eq
    exact congrArg Tile.transpose (D.unique _ _ ⟨hp.2,hp.1⟩ ⟨hq.2,hq.1⟩ eq)
  east := fun r c hr hc => D.south c r hc hr
  south := fun r c hr hc => D.east c r hc hr

namespace Diagram
variable {n : ℕ} (D : Diagram n)
def Event (t : ℕ) (T : Tile) : Prop := ∃ p, onBoard n p ∧ D.piece p=T ∧ D.time p=t
theorem event_unique {t T U} (h : D.Event t T) (k : D.Event t U) : T=U := by
  obtain ⟨p,pb,rfl,pt⟩ := h; obtain ⟨q,qb,rfl,qt⟩ := k
  exact D.unique _ _ pb qb (pt.trans qt.symm)
theorem event_bdd {t T} (h : D.Event t T) : T.Bounded n := by
  obtain ⟨p,pb,rfl,_⟩ := h; exact D.bounded p pb
theorem at_event {t T} (h : D.Event t T) {p : Cell} (hp : T.Has p) :
    D.piece p=T ∧ D.time p=t := by
  obtain ⟨q,qb,rfl,qt⟩ := h
  obtain ⟨e,f⟩ := D.same _ _ qb hp
  exact ⟨e,f.trans qt⟩
theorem mem_event {t T} (h : D.Event t T) {p : Cell} (hp:onBoard n p) :
    D.time p=t ↔ T.Has p := by
  constructor
  · intro e
    have eq := D.event_unique (show D.Event t (D.piece p) from ⟨p,hp,rfl,e⟩) h
    exact eq ▸ D.cover p hp
  · exact fun g=>(D.at_event h g).2

theorem transpose_event {t T} : D.transpose.Event t T.transpose ↔ D.Event t T := by
  constructor
  · rintro ⟨p,hp,e,f⟩
    exact ⟨p.swap,⟨hp.2,hp.1⟩,by simpa [transpose] using congrArg Tile.transpose e,f⟩
  · rintro ⟨p,hp,e,f⟩
    exact ⟨p.swap,⟨hp.2,hp.1⟩,by simpa [transpose] using congrArg Tile.transpose e,by simpa [transpose] using f⟩

theorem mono_east {r c k} (hr:r<n) (h:c ≤ k) (hk:k<n) : D.time (r,c) ≤ D.time (r,k) := by
  induction k with
  | zero => have e := Nat.le_zero.mp h; subst c; rfl
  | succ k ih =>
    by_cases e : c=k+1
    · rw [e]
    · exact (ih (by omega) (by omega)).trans (D.east r k hr hk)

noncomputable def cut (t r : ℕ) : ℕ := by
  classical exact ((Finset.range n).filter fun j=>D.time (r,j)<t).card

theorem cut_le (t r : ℕ) : D.cut t r ≤ n := by
  classical simpa [cut] using (Finset.card_filter_le (Finset.range n) (fun j=>D.time (r,j)<t))

theorem cut_spec {t r c} (hr:r<n) (hc:c<n) : c<D.cut t r ↔ D.time (r,c)<t := by
  classical
  let F := (Finset.range n).filter fun j=>D.time (r,j)<t
  change c<F.card ↔ _
  constructor
  · contrapose!
    intro bad
    have sub : F⊆Finset.range c := by
      intro j hj; obtain ⟨jn,hj⟩ := Finset.mem_filter.mp hj
      simp only [Finset.mem_range] at *
      by_contra! h
      have := D.mono_east hr h jn
      omega
    simpa using Finset.card_le_card sub
  · intro yes
    have sub : Finset.range (c+1)⊆F := by
      intro j hj
      have jle : j ≤ c := by simpa using hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),lt_of_le_of_lt (D.mono_east hr jle hc) yes⟩
    simpa using Finset.card_le_card sub

theorem before_after {t T i} (h:D.Event t T) (row:T.row ≤ i ∧ i<T.row+T.dh) :
    D.cut t i=T.col ∧ D.cut (t+1) i=T.col+T.dw := by
  have bounds := D.event_bdd h
  have shape := T.shape_bounds
  have ht : i<n ∧ T.col<n ∧ T.col+T.dw ≤ n := by dsimp [Tile.Bounded] at *; omega
  have covers (j : ℕ) (hj:T.col ≤ j ∧ j<T.col+T.dw) : D.time (i,j)=t := (D.at_event h ⟨row.1,row.2,hj⟩).2
  have now := covers T.col ⟨le_refl _,by omega⟩
  have cut0 := D.cut_spec (t:=t) ht.1 ht.2.1
  have lower : T.col ≤ D.cut t i := by
    by_contra! bad
    let j := D.cut t i
    have jn : j<n := by dsimp [j]; omega
    have ltj : j<T.col := bad
    have monot := D.mono_east ht.1 ltj.le ht.2.1
    have neq : D.time (i,j)≠t := by
      intro e
      have inT := (D.mem_event h (show onBoard n (i,j) from ⟨ht.1,jn⟩)).mp e
      have z := inT.2.2.1; dsimp at z; omega
    have g : D.time (i,j)<t := by omega
    have := (D.cut_spec ht.1 jn).mpr g
    dsimp [j] at *; omega
  have top := D.cut_le (t+1) i
  have post := covers (T.col+T.dw-1) ⟨by omega,by omega⟩
  have postCut := (D.cut_spec (t:=t+1) ht.1 (show T.col+T.dw-1<n by omega)).mpr (by omega)
  have upper : D.cut (t+1) i ≤ T.col+T.dw := by
    by_contra! bad
    let j := T.col+T.dw
    have jn : j<n := by dsimp [j]; omega
    have monot := D.mono_east ht.1 (show T.col ≤ j by dsimp [j]; omega) jn
    have past := (D.cut_spec (t:=t+1) ht.1 jn).mp bad
    have eq : D.time (i,j)=t := by omega
    have inT := (D.mem_event h (show onBoard n (i,j) from ⟨ht.1,jn⟩)).mp eq
    have z := inT.2.2.2; dsimp [j] at z; omega
  omega

theorem outside_same {t i} (hi:i<n)
    (no : ∀ T, D.Event t T → ¬(T.row ≤ i ∧ i<T.row+T.dh)) :
    D.cut (t+1) i=D.cut t i := by
  classical
  change ((Finset.range n).filter _).card=((Finset.range n).filter _).card
  congr 1; ext j
  simp only [Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨jn,h⟩
    refine ⟨jn,?_⟩
    by_contra! e
    have eq : D.time (i,j)=t := by omega
    have cov := D.cover _ (show onBoard n (i,j) from ⟨hi,jn⟩)
    exact no _ ⟨(i,j),⟨hi,jn⟩,rfl,eq⟩ ⟨cov.1,cov.2.1⟩
  · rintro ⟨jn,h⟩; exact ⟨jn,by omega⟩
end Diagram
end DominoFront

namespace DominoFront
open OMA.S_mo_509392
open scoped Classical
namespace Diagram
variable {n : ℕ} (D : Diagram n)

/-- Two views of a southwest-closed cut. -/
theorem dual_cut {r c t} (hr:r<n) (hc:c<n) :
    c<D.cut t r ↔ r<D.transpose.cut t c := by
  rw [D.cut_spec hr hc,D.transpose.cut_spec hc hr]; rfl

theorem cut_antitone {r u t} (ru:r ≤ u) (un:u<n) : D.cut t u ≤ D.cut t r := by
  by_contra! bad
  have bound := D.cut_le t u
  let c := D.cut t r
  have cb : c<n := by dsimp [c]; omega
  have ub := (D.dual_cut un cb).mp bad
  have rb := (D.dual_cut (show r<n by omega) cb).mpr (lt_of_le_of_lt ru ub)
  exact (lt_irrefl c) rb

noncomputable def slot (t r : ℕ) : ℕ := n-1-r+D.cut t r

theorem slot_lt {t r u} (ru : r<u) (un:u<n) : D.slot t u<D.slot t r := by
  have := D.cut_antitone (t:=t) ru.le un; dsimp [slot]; omega

theorem slot_bound {t r} (hr:r<n) : D.slot t r<2*n := by
  have := D.cut_le t r; dsimp [slot]; omega

theorem distinct_axis {r c t} (hr:r<n) (hc:c<n) :
    D.slot t r + D.transpose.slot t c ≠ 2*n-1 := by
  have a := D.cut_le t r; have b := D.transpose.cut_le t c
  have iff' := D.dual_cut (t:=t) hr hc
  dsimp [slot]; omega

def lo (n : ℕ) (T : Tile) := n-T.row-T.dh+T.col
def hi (n : ℕ) (T : Tile) := lo n T+T.dh+T.dw-1

theorem slot_in_event {t T i} (h:D.Event t T) (ib:i<n) :
    (lo n T ≤ D.slot t i ∧ D.slot t i ≤ hi n T) ↔ (T.row ≤ i ∧ i<T.row+T.dh) := by
  have bounds := D.event_bdd h
  obtain ⟨dh,dw,sum⟩ := T.shape_bounds
  have rb : T.row<n ∧ T.col+T.dw-1<n ∧ T.row+T.dh ≤ n := by dsimp [Tile.Bounded] at bounds; omega
  have first := (D.before_after h (i:=T.row) ⟨le_rfl,by omega⟩).1
  constructor
  · intro hs
    by_contra! no
    by_cases above : i<T.row
    · let j := T.col+T.dw-1
      have jc : T.col ≤ j ∧ j<T.col+T.dw := by dsimp [j]; omega
      have cross := (D.transpose.before_after ((D.transpose_event).mpr h) (i:=j) (by simpa using jc)).1
      have lepast : j<D.cut t i := (D.dual_cut ib rb.2.1).mpr (by change i<D.transpose.cut t j; rw [cross]; exact above)
      dsimp [j,hi,lo,slot] at *; omega
    · have lowrow : T.row+T.dh ≤ i := by omega
      have mono := D.cut_antitone (t:=t) (show T.row ≤ i by omega) ib
      dsimp [hi,lo,slot] at *; omega
  · intro ir
    have same := (D.before_after h ir).1
    dsimp [lo,hi,slot]; omega

noncomputable def active (t : ℕ) : Option Tile := by
  classical exact if he : ∃ T, D.Event t T then some he.choose else none

theorem active_eq {t T} (h : D.Event t T) : D.active t=some T := by
  have ex : ∃ U, D.Event t U := ⟨T,h⟩
  simp [active,ex,D.event_unique ex.choose_spec h]

theorem active_spec {t T} : D.active t=some T ↔ D.Event t T := by
  constructor
  · intro h; classical
    by_cases ex : ∃ T, D.Event t T
    · have ht : ex.choose=T := by simpa [active,ex] using h
      exact ht ▸ ex.choose_spec
    · simp [active,ex] at h
  · exact D.active_eq

noncomputable def network : DominoLenses.Board where
  bot := fun t=>(D.active t).elim (2*n+1) (lo n)
  top := fun t=>(D.active t).elim 0 (hi n)
  width := by
    intro t
    cases e : D.active t with
    | none => simp [e]
    | some T =>
      have shape := T.shape_bounds
      simp [e,hi]; omega

theorem hit_slot_iff {t i} (ib:i<n) : D.network.In t (D.slot t i) ↔
    ∃ T, D.Event t T ∧ T.row ≤ i ∧ i<T.row+T.dh := by
  cases e : D.active t with
  | none =>
    have bound := D.slot_bound (t:=t) ib
    have no (T : Tile) (h:D.Event t T) := e.symm.trans (D.active_eq h)
    simp only [DominoLenses.Board.In,network,e,Option.elim_none]
    constructor
    · omega
    · rintro ⟨T,h,_⟩; cases no T h
  | some T =>
    have ev := D.active_spec.mp e
    simp only [DominoLenses.Board.In,network,e,Option.elim_some,D.slot_in_event ev ib]
    constructor
    · exact fun h=>⟨T,ev,h⟩
    · rintro ⟨U,u,h⟩
      have eq := D.event_unique u ev; simpa [eq] using h

theorem network_dual {t x : ℕ} (bound : x<2*n) :
    D.network.In t (2*n-1-x) ↔ D.transpose.network.In t x := by
  cases e : D.active t with
  | none =>
    have d : D.transpose.active t=none := by
      cases v : D.transpose.active t with
      | none => rfl
      | some T =>
        have h := D.transpose.active_spec.mp v
        have d' : D.Event t T.transpose := (D.transpose_event).mp (by simpa using h)
        have := D.active_eq d'; simp [e] at this
    simp only [DominoLenses.Board.In,network,e,d,Option.elim_none]; omega
  | some T =>
    have evt := D.active_spec.mp e
    have d := D.transpose.active_eq (D.transpose_event.mpr evt)
    have bds := D.event_bdd evt
    have shape := T.shape_bounds
    simp only [DominoLenses.Board.In,network,e,d,Option.elim_some,hi,lo,Tile.transpose_row,
      Tile.transpose_col,Tile.transpose_dh,Tile.transpose_dw,Tile.Bounded] at *
    omega
end Diagram
end DominoFront

namespace DominoFront
open OMA.S_mo_509392
open scoped Classical
namespace Tile
def mirror (T : Tile) (i : ℕ) := if T.row ≤ i ∧ i<T.row+T.dh then T.row+T.row+T.dh-1-i else i
theorem mirror_inside {T : Tile} {i} (h:T.row ≤ i ∧ i<T.row+T.dh) :
    T.row ≤ T.mirror i ∧ T.mirror i<T.row+T.dh := by rw [mirror,if_pos h]; omega
theorem mirror_twice (T : Tile) (i) : T.mirror (T.mirror i)=i := by
  by_cases h : T.row ≤ i ∧ i<T.row+T.dh
  · rw [mirror,if_pos (mirror_inside h),mirror,if_pos h]; omega
  · simp [mirror,h]
theorem mirror_bound {n i T} (b : Tile.Bounded T n) (hi:i<n) : T.mirror i<n := by
  by_cases h : T.row ≤ i ∧ i<T.row+T.dh
  · have p := mirror_inside h; dsimp [Bounded] at b; omega
  · simpa [mirror,h] using hi
end Tile
namespace Diagram
variable {n : ℕ} (D : Diagram n)
noncomputable def step (t : ℕ) : Fin n ≃ Fin n := by
  classical
  match eq : D.active t with
  | none => exact Equiv.refl _
  | some T =>
    have bd := D.event_bdd (D.active_spec.mp eq)
    let f := fun j : Fin n=> (⟨T.mirror j,Tile.mirror_bound bd j.isLt⟩ : Fin n)
    have inv (i : Fin n) : f (f i)=i := Fin.ext (Tile.mirror_twice T i)
    exact ⟨f,f,inv,inv⟩

theorem step_evt {t T} (ev : D.Event t T) (i : Fin n) : ((D.step t i : Fin n):ℕ)=T.mirror i := by
  unfold step; split
  · rename_i e
    have := D.active_eq ev; simp [e] at this
  · rename_i U e
    have eq := D.event_unique (D.active_spec.mp e) ev
    subst U; rfl

theorem step_inactive {t} (no : D.active t=none) (i : Fin n) : D.step t i=i := by
  unfold step; split <;> rename_i e
  · rfl
  · simp [no] at e

noncomputable def state : ℕ→(Fin n ≃ Fin n)
  | 0 => Equiv.refl _
  | t+1 => (state t).trans (D.step t)
noncomputable def rowAt (i : Fin n) (t : ℕ) : ℕ := D.state t i
noncomputable def wire (i : Fin n) (t : ℕ) : ℕ := D.slot t (D.rowAt i t)
noncomputable def port (i : Fin n) (t : ℕ) : Cell := (D.rowAt i t,D.cut t (D.rowAt i t))

theorem row_bound (i : Fin n) (t : ℕ) : D.rowAt i t<n := (D.state t i).isLt
theorem wire_bound (i : Fin n) (t : ℕ) : D.wire i t<2*n := D.slot_bound (D.row_bound i t)
theorem wire_start (i : Fin n) : D.wire i 0=n-1-(i:ℕ) := by simp [wire,rowAt,state,slot,cut]

theorem step_inside {t T} (ev:D.Event t T) {i : Fin n} (inside:T.row ≤ D.rowAt i t ∧ D.rowAt i t<T.row+T.dh) :
    D.port i t=(D.rowAt i t,T.col) ∧ D.port i (t+1)=(T.mirror (D.rowAt i t),T.col+T.dw) := by
  have eq := D.step_evt ev (D.state t i)
  have v : D.rowAt i (t+1)=T.mirror (D.rowAt i t) := eq
  exact ⟨Prod.ext rfl (D.before_after ev inside).1,Prod.ext v (by
    change D.cut (t+1) (D.rowAt i (t+1))=T.col+T.dw
    rw [v]; exact (D.before_after ev (Tile.mirror_inside inside)).2)⟩

theorem wire_hit {i : Fin n} {t} : D.network.Hit (D.wire i) t ↔
    ∃ T, D.Event t T ∧ T.row ≤ D.rowAt i t ∧ D.rowAt i t<T.row+T.dh := D.hit_slot_iff (D.row_bound i t)

theorem harmless {i : Fin n} {t} (no : ¬D.network.Hit (D.wire i) t) :
    D.port i (t+1)=D.port i t ∧ D.wire i (t+1)=D.wire i t := by
  have notOn (T : Tile) (h:D.Event t T) : ¬(T.row ≤ D.rowAt i t ∧ D.rowAt i t<T.row+T.dh) :=
    fun ha=>no (D.wire_hit.mpr ⟨T,h,ha⟩)
  have eq : D.rowAt i (t+1)=D.rowAt i t := by
    cases ev : D.active t with
    | none => exact congrArg Fin.val (D.step_inactive ev (D.state t i))
    | some T =>
      have h := D.active_spec.mp ev
      change ((D.step t (D.state t i) : Fin n) : ℕ)=D.rowAt i t
      rw [D.step_evt h]; exact if_neg (notOn T h)
  have cut := D.outside_same (D.row_bound i t) notOn
  simp [port,wire,slot,eq,cut]

theorem wire_moves (i : Fin n) : D.network.Moves (D.wire i) := by
  intro t
  by_cases incident : D.network.Hit (D.wire i) t
  · obtain ⟨T,ev,h⟩ := D.wire_hit.mp incident
    have old := D.step_inside ev h
    have r := D.row_bound i t
    have nT := D.event_bdd ev
    have sh := T.shape_bounds
    have active := D.active_eq ev
    have eq := D.step_evt ev (D.state t i)
    have row : D.rowAt i (t+1)=T.mirror (D.rowAt i t) := eq
    have inside := Tile.mirror_inside h
    have cut := (D.before_after ev inside).2
    right; refine ⟨incident,?_⟩
    simp only [DominoLenses.Board.In,network,active,Option.elim_some,wire,slot,row,cut,hi,lo]
    dsimp [Tile.Bounded] at nT; omega
  · exact Or.inl (D.harmless incident).2

theorem port_constant {i : Fin n} {a b} (ab:a ≤ b)
    (no : ∀ k, a ≤ k → k<b → ¬D.network.Hit (D.wire i) k) : D.port i b=D.port i a := by
  induction b with
  | zero => have e := Nat.le_zero.mp ab; subst a; rfl
  | succ b ih =>
    by_cases early : a ≤ b
    · exact (D.harmless (no b early (by omega))).1.trans (ih early (fun k ak kb=>no k ak (by omega)))
    · have eq : a=b+1 := by omega
      rw [eq]

theorem slot_or_parity (i : Fin n) (t : ℕ) : (D.wire i t+(D.port i t).1+(D.port i t).2)%2=(n-1)%2 := by
  have := D.row_bound i t; dsimp [wire,slot,port]; omega
end Diagram
end DominoFront

namespace DominoFront
open OMA.S_mo_509392
open scoped Classical
namespace Tile
def entry (T : Tile) (b : ℕ) : Cell := if (T.row+T.col)%2=b then T.nw else T.se
def exitCell (T : Tile) (b : ℕ) : Cell := if (T.row+T.col)%2=b then T.se else T.nw
theorem port_pair {T : Tile} {r b} (row : T.row ≤ r ∧ r<T.row+T.dh) (matched:T.shape≠.hole)
    (bit:b<2) :
    (if (r+T.col)%2=b then
      T.entry b=(r,T.col) ∧ T.exitCell b=(T.mirror r,T.col+T.dw-1)
     else T.exitCell b=(r,T.col) ∧ T.entry b=(T.mirror r,T.col+T.dw-1)) := by
  simp only [mirror,if_pos row]
  rcases T with ⟨i,c,k⟩
  cases k with
  | hole => exact (matched rfl).elim
  | vert =>
    have rr : r=i ∨ r=i+1 := by simpa [dh] using (show r=i ∨ r=i+1 by simp [dh] at row; omega)
    rcases rr with rfl|rfl <;> simp [entry,exitCell,se,nw,dh,dw] <;> split_ifs <;> simp_all <;> omega
  | hor =>
    have rr : r=i := by simp [dh] at row; omega
    subst r; simp [entry,exitCell,se,nw,dh,dw] <;> split_ifs <;> simp_all <;> omega

theorem port_sign {T : Tile} {r} (row : T.row ≤ r ∧ r<T.row+T.dh) (matched:T.shape≠.hole) :
    (T.mirror r+(T.col+T.dw))%2=(r+T.col)%2 := by
  rw [mirror,if_pos row]
  rcases T with ⟨i,c,k⟩
  cases k <;> simp [dh,dw] at row matched ⊢ <;> omega

@[simp] theorem transpose_nw {T : Tile} : T.transpose.nw=T.nw.swap := rfl
@[simp] theorem transpose_se {T : Tile} : T.transpose.se=T.se.swap := by simp [se]
@[simp] theorem transpose_entry {T : Tile} (b) : T.transpose.entry b=(T.entry b).swap := by
  simp [entry,Nat.add_comm T.col T.row]; split <;> simp_all
@[simp] theorem transpose_exit {T : Tile} (b) : T.transpose.exitCell b=(T.exitCell b).swap := by
  simp [exitCell,Nat.add_comm T.col T.row]; split <;> simp_all
@[simp] theorem transpose_hole {T : Tile} : T.transpose.shape=.hole ↔ T.shape=.hole := by
  rcases T with ⟨i,j,k⟩; cases k <;> simp [transpose]
end Tile

theorem adj_swap {p q : Cell} : adjacent p.swap q.swap ↔ adjacent p q := by
  simp [adjacent,or_comm]
theorem adj_symmetry {p q : Cell} (a:adjacent p q) : adjacent q p := by
  rcases a with ⟨e,h|h⟩|⟨e,h|h⟩
  · exact Or.inl ⟨e.symm,Or.inr h⟩
  · exact Or.inl ⟨e.symm,Or.inl h⟩
  · exact Or.inr ⟨e.symm,Or.inr h⟩
  · exact Or.inr ⟨e.symm,Or.inl h⟩

namespace Diagram
variable {n : ℕ} (D : Diagram n)
def Good (i : Fin n) := ∀ t T, D.Event t T → T.shape=.hole → ¬ D.network.Hit (D.wire i) t
def Next (b t u : ℕ) := ∃ T U, D.Event t T ∧ D.Event u U ∧ T.shape≠.hole ∧ U.shape≠.hole ∧ adjacent (T.exitCell b) (U.entry b)
theorem goodsign {i : Fin n} (ok:D.Good i) (t : ℕ) :
    ((D.port i t).1+(D.port i t).2)%2=(i:ℕ)%2 := by
  induction t with
  | zero => simp [port,cut,rowAt,state]
  | succ t ih =>
    by_cases hit : D.network.Hit (D.wire i) t
    · obtain ⟨T,ev,r⟩ := D.wire_hit.mp hit
      have match' : T.shape≠.hole := fun e=>ok t T ev e hit
      obtain ⟨old,new⟩ := D.step_inside ev r
      rw [old] at ih; rw [new]
      exact (Tile.port_sign r match').trans ih
    · rw [(D.harmless hit).1]; exact ih

theorem at_most_one {i j : Fin n} (ogi:D.Good i) (ogj:D.Good j) (phase:(i:ℕ)%2=(j:ℕ)%2)
    {t} (hi:D.network.Hit (D.wire i) t) (hj:D.network.Hit (D.wire j) t) : i=j := by
  obtain ⟨T,et,ir⟩ := D.wire_hit.mp hi
  obtain ⟨U,eu,jr⟩ := D.wire_hit.mp hj
  have e := D.event_unique eu et; subst U
  have p := D.goodsign ogi t
  have q := D.goodsign ogj t
  rw [(D.step_inside et ir).1] at p
  rw [(D.step_inside et jr).1] at q
  have sh := T.shape_bounds
  have eq : D.rowAt i t=D.rowAt j t := by dsimp only at p q;omega
  exact (D.state t).injective (Fin.ext eq)

theorem same_phase_follows {i : Fin n} (ok:D.Good i) {b : ℕ} (bit:b<2) :
    D.network.Follows (D.wire i) (fun x y=>if (i:ℕ)%2=b then D.Next b x y else D.Next b y x) := by
  intro t u tu ht hu no
  obtain ⟨T,ev,r⟩ := D.wire_hit.mp ht
  obtain ⟨U,eu,q⟩ := D.wire_hit.mp hu
  have mt : T.shape≠.hole := fun h=>ok t T ev h ht
  have mu : U.shape≠.hole := fun h=>ok u U eu h hu
  have equal := D.port_constant (show t+1≤u by omega) (by intro k h g; exact no k (by omega) g)
  obtain ⟨tin,tout⟩ := D.step_inside ev r
  obtain ⟨uin,_⟩ := D.step_inside eu q
  rw [uin,tout] at equal
  have eqr := congrArg Prod.fst equal
  have eqc := congrArg Prod.snd equal
  dsimp only at eqr eqc
  have p := D.goodsign ok t; rw [tin] at p
  have w := D.goodsign ok u; rw [uin] at w
  have f := Tile.port_pair r mt bit; have g := Tile.port_pair q mu bit
  dsimp only at p w
  rw [p] at f; rw [w] at g
  have sh := T.shape_bounds
  have edge : adjacent (T.mirror (D.rowAt i t),T.col+T.dw-1) (D.rowAt i u,U.col) := by
    exact Or.inl ⟨eqr.symm,Or.inl (by dsimp only; omega)⟩
  by_cases z : (i:ℕ)%2=b
  · simp only [if_pos z] at f g ⊢
    exact ⟨T,U,ev,eu,mt,mu,by rw [f.2,g.1]; exact edge⟩
  · simp only [if_neg z] at f g ⊢
    exact ⟨U,T,eu,ev,mu,mt,by rw [g.1,f.2]; exact adj_symmetry edge⟩

theorem transpose_next {b x y} : D.transpose.Next b x y ↔ D.Next b x y := by
  constructor
  · rintro ⟨T,U,et,eu,mt,mu,ad⟩
    refine ⟨T.transpose,U.transpose,(D.transpose_event).mp (by simpa using et),
      (D.transpose_event).mp (by simpa using eu),by simpa using mt,by simpa using mu,?_⟩
    simpa [adj_swap] using ad
  · rintro ⟨T,U,et,eu,mt,mu,ad⟩
    exact ⟨T.transpose,U.transpose,D.transpose_event.mpr et,D.transpose_event.mpr eu,by simpa using mt,
      by simpa using mu,by simpa [adj_swap] using ad⟩
end Diagram
end DominoFront

namespace DominoFront.Diagram
open OMA.S_mo_509392
open scoped Classical
variable {n : ℕ} (D : DominoFront.Diagram n)

noncomputable def finish : ℕ := ((Finset.range n ×ˢ Finset.range n).sup D.time)+1
theorem time_lt_finish {p : Cell} (hp:onBoard n p) : D.time p < D.finish := by
  have m : p∈Finset.range n ×ˢ Finset.range n := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.1,Finset.mem_range.mpr hp.2⟩
  have h := Finset.le_sup (f:=D.time) m
  dsimp [finish]; omega

theorem full_cut {r} (hr:r < n) {t} (donep : ∀ p, onBoard n p → D.time p < t) : D.cut t r=n := by
  classical
  have e : (Finset.range n).filter (fun c=>D.time (r,c) < t)=Finset.range n := by
    ext c; simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨And.left,fun hc=>⟨hc,donep _ ⟨hr,hc⟩⟩⟩
  simp [cut,e]

/-- Successive diagonal cells belong to different tiles, so their timestamps
strictly increase even when an adjacent tile is long in the other direction. -/
theorem main_diag {a} (hn:a+1 < n) : D.time (a,a) < D.time (a+1,a+1) := by
  have le1 := D.east a a (by omega) hn
  have le2 := D.south a (a+1) hn hn
  by_contra! bad
  have e : D.time (a,a)=D.time (a+1,a+1) := by omega
  have b1 : onBoard n (a,a) := ⟨by omega,by omega⟩
  have b2 : onBoard n (a+1,a+1) := ⟨hn,hn⟩
  let T := D.piece (a,a)
  have h1 : T.Has (a,a) := D.cover _ b1
  have h2 : T.Has (a+1,a+1) := by
    change (D.piece (a,a)).Has _
    rw [D.unique _ _ b1 b2 e]; exact D.cover _ b2
  have sh := T.shape_bounds
  dsimp [Tile.Has] at h1 h2;omega

theorem center_slot {a i} (ha : 0 < a) (an:a < n) (ib:i < n) :
    D.slot (D.time (a,a)) i < n ↔ a ≤ i := by
  let s := D.time (a,a)
  have eq : D.cut s a ≤ a := by have := D.cut_spec (t:=s) an an; dsimp [s] at *;omega
  have early : D.time (a-1,a-1) < s := by
    have := D.main_diag (a:=a-1) (by omega)
    simpa [s,show a-1+1=a by omega] using this
  have before := (D.cut_spec (show a-1 < n by omega) (show a-1 < n by omega)).mpr early
  change n-1-i+D.cut s i < n ↔ _
  by_cases cmp : a ≤ i
  · have monot := D.cut_antitone (t:=s) cmp ib
    omega
  · have monot := D.cut_antitone (t:=s) (show i ≤ a-1 by omega) (show a-1 < n by omega)
    omega
end DominoFront.Diagram

namespace DominoLenses
open scoped Classical

private theorem spacing {m} {f : Fin m→ℕ} (mono:StrictMono f) (i j : Fin m) (h:i ≤ j) :
    f i+(j:ℕ) ≤ f j+(i:ℕ) := by
  rcases j with ⟨j,hj⟩
  induction j with
  | zero =>
    have hi : (i:ℕ)=0 := by exact Nat.le_zero.mp h
    have e : i=⟨0,hj⟩ := Fin.ext hi
    subst i; rfl
  | succ j ih =>
    by_cases p : (i:ℕ)=j+1
    · have e : i=⟨j+1,hj⟩ := Fin.ext p
      subst i; rfl
    · have jb : j < m := by omega
      have ij : i ≤ (⟨j,jb⟩ : Fin m) := by change (i:ℕ) ≤ j; change (i:ℕ) ≤ j+1 at h;omega
      have a := ih jb ij
      have b := mono (show (⟨j,jb⟩ : Fin m)<⟨j+1,hj⟩ by exact Nat.lt_succ_self j)
      dsimp only at a ⊢;omega

structure Fleet (B : Board) (n : ℕ) (R : ℕ→ℕ→ℕ→Prop) where
  pos : Fin n→ℕ→ℕ
  good : Fin n→Prop
  moves : ∀ i, B.Moves (pos i)
  at_inj : ∀ t, Function.Injective (fun i=>pos i t)
  exclusive : ∀ i j, good i → good j → (i:ℕ)%2=(j:ℕ)%2 → ∀ t,
    B.Hit (pos i) t → B.Hit (pos j) t → i=j
  follows : ∀ i, good i → ∀ b, b < 2 → B.Follows (pos i) (fun t u=> if (i:ℕ)%2=b then R b t u else R b u t)

namespace Fleet
variable {B : Board} {n : ℕ} {R : ℕ→ℕ→ℕ→Prop} (A : Fleet B n R)

noncomputable def group (s k b : ℕ) (high : Bool) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i=> A.good i ∧ (i:ℕ)%2=b ∧ (if high then k ≤ A.pos i s else A.pos i s < k)

theorem group_spec {s k b high i} : i∈A.group s k b high ↔ A.good i ∧ (i:ℕ)%2=b ∧
    (if high then k ≤ A.pos i s else A.pos i s < k) := by classical simp [group]

theorem upwards {s k b high m} (hm:m ≤ (A.group s k b high).card) :
    ∃ f : Fin m→Fin n, (∀ i, f i ∈ A.group s k b high) ∧
      (∀ t, StrictMono (fun i=>A.pos (f i) t)) := by
  classical
  let S := A.group s k b high
  let W := S.image (fun i=>A.pos i s)
  have size : m ≤ W.card := by simpa [W,Finset.card_image_of_injective _ (A.at_inj s)] using hm
  let g := W.orderEmbOfCardLe size
  have ex (i : Fin m) : ∃ j, j∈S ∧ A.pos j s=g i := by
    exact Finset.mem_image.mp (W.orderEmbOfCardLe_mem size i)
  let f := fun i : Fin m=>(ex i).choose
  have spec (i : Fin m) : f i∈S ∧ A.pos (f i) s=g i := (ex i).choose_spec
  refine ⟨f,fun i=>(spec i).1,?_⟩
  intro t i j ij
  have old : A.pos (f i) s<A.pos (f j) s := by rw [(spec i).2,(spec j).2]; exact g.strictMono ij
  have ne : f i≠f j := fun e=>(lt_irrefl _) (e ▸ old)
  have x := A.group_spec.mp (spec i).1;have y := A.group_spec.mp (spec j).1
  have no (v) (hx:B.Hit (A.pos (f i)) v) (hy:B.Hit (A.pos (f j)) v) : False :=
    ne (A.exclusive _ _ x.1 y.1 (x.2.1.trans y.2.1.symm) v hx hy)
  by_contra! h
  have neq : A.pos (f i) t≠A.pos (f j) t := fun eq=>ne (A.at_inj t eq)
  by_cases ord : t ≤ s
  · obtain ⟨v,_,_,hy,hx⟩ := cross_interval (A.moves _) (A.moves _) ord h old
    exact no v hx hy
  · obtain ⟨v,_,_,hx,hy⟩ := cross_interval (A.moves _) (A.moves _) (show s ≤ t by omega) old.le (show A.pos (f j) t<A.pos (f i) t by omega)
    exact no v hx hy

theorem choose_forward {s k b m} (bit:b < 2) (hm:m ≤ (A.group s k b true).card) :
    ∃ (f : Fin m→Fin n) (F : Train B m (R b)), (∀ i, f i∈A.group s k b true) ∧
    (∀ i, F.line i=A.pos (f i)) ∧ ∀ i j : Fin m, i ≤ j → ∀ t, F.line i t+j ≤ F.line j t+i := by
  obtain ⟨f,ok,ord⟩ := A.upwards hm
  have data (i) := A.group_spec.mp (ok i)
  let F : Train B m (R b) := {
    line := fun i=>A.pos (f i)
    move := fun i=>A.moves _
    flow := fun i=>by simpa [(data i).2.1] using A.follows (f i) (data i).1 b bit
    disjoint := by
      intro i j t hi hj
      have e := A.exclusive _ _ (data i).1 (data j).1 ((data i).2.1.trans (data j).2.1.symm) t hi hj
      exact (ord s).injective (congrArg (fun z=>A.pos z s) e) }
  exact ⟨f,F,ok,fun _=>rfl,fun i j ij t=>spacing (ord t) i j ij⟩

theorem choose_backward {s k b m} (bit:b < 2) (hm:m ≤ (A.group s k (1-b) false).card) :
    ∃ (f : Fin m→Fin n) (F : Train B m (fun i j=>R b j i)), (∀ i, f i∈A.group s k (1-b) false) ∧
    (∀ i, F.line i=A.pos (f i)) ∧ ∀ i j : Fin m, i ≤ j → ∀ t, F.line j t+j ≤ F.line i t+i := by
  obtain ⟨g,ok,ord⟩ := A.upwards hm
  let f := fun i : Fin m=>g (Fin.rev i)
  have data (i) := A.group_spec.mp (ok (Fin.rev i))
  let F : Train B m (fun i j=>R b j i) := {
    line := fun i=>A.pos (f i)
    move := fun i=>A.moves _
    flow := fun i=>by
      have neq : (f i:ℕ)%2≠b := by have h := (data i).2.1;change (f i:ℕ)%2=1-b at h;omega
      simpa [neq] using A.follows (f i) (data i).1 b bit
    disjoint := by
      intro i j t hi hj
      have e := A.exclusive _ _ (data i).1 (data j).1 ((data i).2.1.trans (data j).2.1.symm) t hi hj
      exact Fin.rev_injective ((ord s).injective (congrArg (fun z=>A.pos z s) e)) }
  refine ⟨f,F,fun i=>ok _,fun _=>rfl,?_⟩
  intro i j ij t
  have h := spacing (ord t) (Fin.rev j) (Fin.rev i) (Fin.rev_le_rev.mpr ij)
  change A.pos (g (Fin.rev j)) t+(j:ℕ) ≤ A.pos (g (Fin.rev i)) t+(i:ℕ)
  simp only [Fin.val_rev] at h
  have := i.isLt;have := j.isLt;omega
end Fleet
end DominoLenses

namespace DominoFront.Diagram
open OMA.S_mo_509392
open scoped Classical
variable {n : ℕ} (D : DominoFront.Diagram n)

theorem wire_injective (t : ℕ) : Function.Injective (fun i=>D.wire i t) := by
  intro i j h
  have eq : D.rowAt i t=D.rowAt j t := by
    rcases lt_trichotomy (D.rowAt i t) (D.rowAt j t) with l|e|r
    · exact ((ne_of_lt (D.slot_lt (t:=t) l (D.row_bound _ _))) h.symm).elim
    · exact e
    · exact ((ne_of_lt (D.slot_lt (t:=t) r (D.row_bound _ _))) h).elim
  exact (D.state t).injective (Fin.ext eq)

noncomputable def hFleet : DominoLenses.Fleet D.network n D.Next where
  pos := D.wire
  good := D.Good
  moves := D.wire_moves
  at_inj := D.wire_injective
  exclusive := fun _ _ h k c _ a b=>D.at_most_one h k c a b
  follows := fun _ hi _ bit=>D.same_phase_follows hi bit

noncomputable def vwire (i : Fin n) (t : ℕ) := 2*n-1-D.transpose.wire i t
theorem vhit {i : Fin n} {t} : D.network.Hit (D.vwire i) t ↔
    D.transpose.network.Hit (D.transpose.wire i) t := D.network_dual (D.transpose.wire_bound i t)
theorem vh_distinct (i j : Fin n) (t) : D.wire i t≠D.vwire j t := by
  have d := D.distinct_axis (t:=t) (D.row_bound i t) (D.transpose.row_bound j t)
  have b := D.transpose.wire_bound j t
  change D.wire i t+D.transpose.wire j t≠2*n-1 at d
  dsimp only [vwire];omega

noncomputable def vFleet : DominoLenses.Fleet D.network n D.Next where
  pos := D.vwire
  good := D.transpose.Good
  moves := by
    intro i t
    rcases D.transpose.wire_moves i t with eq|⟨x,y⟩
    · left; simp [vwire,eq]
    · exact Or.inr ⟨D.vhit.mpr x,(D.network_dual (D.transpose.wire_bound i (t+1))).mpr y⟩
  at_inj := by
    intro t i j h
    have a := D.transpose.wire_bound i t;have b := D.transpose.wire_bound j t
    apply D.transpose.wire_injective t
    change D.transpose.wire i t=D.transpose.wire j t
    change 2*n-1-D.transpose.wire i t=2*n-1-D.transpose.wire j t at h;omega
  exclusive := fun _ _ h k c _ a b=>D.transpose.at_most_one h k c (D.vhit.mp a) (D.vhit.mp b)
  follows := by
    intro i hi b bit u v uv uh vh gap
    have p := D.transpose.same_phase_follows hi bit u v uv (D.vhit.mp uh) (D.vhit.mp vh)
      (fun k uk kv h=>gap k uk kv (D.vhit.mpr h))
    split_ifs at p ⊢ <;> first | exact D.transpose_next.mp p | contradiction

noncomputable def holes : Finset Cell := by
  classical exact (Finset.range n ×ˢ Finset.range n).filter fun p=>(D.piece p).shape=.hole

theorem hole_card_bound : ((Finset.univ : Finset (Fin n)).filter (fun i=>¬D.Good i)).card ≤ D.holes.card := by
  classical
  let bad := (Finset.univ : Finset (Fin n)).filter (fun i=>¬D.Good i)
  have wit (i : Fin n) (hi : i∈bad) : ∃ t T, D.Event t T ∧ T.shape=.hole ∧ D.network.Hit (D.wire i) t := by
    have no := (Finset.mem_filter.mp hi).2; simpa [Good] using no
  let f (i : Fin n) := if h : i∈bad then ((wit i h).choose_spec.choose).nw else (0,0)
  have data (i : Fin n) (hi : i∈bad) : onBoard n (f i) ∧ (D.piece (f i)).shape=.hole ∧
      D.network.Hit (D.wire i) (D.time (f i)) := by
    let t := (wit i hi).choose
    let T := (wit i hi).choose_spec.choose
    obtain ⟨ev,shape,hit⟩ : D.Event t T ∧ T.shape=.hole ∧ D.network.Hit (D.wire i) t := (wit i hi).choose_spec.choose_spec
    have eq : f i=T.nw := by simp [f,hi,T]
    rw [eq]
    have bounds := D.event_bdd ev; have sizes := T.shape_bounds
    have info := D.at_event ev ((T.mem_ends _).mpr (Or.inl rfl))
    exact ⟨by dsimp [Tile.Bounded,Tile.nw,onBoard] at *;omega,by rw [info.1,shape],by rwa [info.2]⟩
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    obtain ⟨⟨r,c⟩,h,_⟩ := data i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr r,Finset.mem_range.mpr c⟩,h⟩
  · intro i hi j hj eq
    obtain ⟨ib,ih,ihit⟩ := data i hi
    obtain ⟨jb,jh,jhit⟩ := data j hj
    rw [←eq] at jhit
    obtain ⟨T,et,ir⟩ := D.wire_hit.mp ihit
    obtain ⟨U,eu,jr⟩ := D.wire_hit.mp jhit
    have same := D.event_unique eu et; subst U
    have tEq := D.event_unique (show D.Event (D.time (f i)) (D.piece (f i)) from ⟨f i,ib,rfl,rfl⟩) et
    have hole : T.shape=.hole := tEq ▸ ih
    have one : T.dh=1 := by simp [Tile.dh,hole]
    apply (D.state (D.time (f i))).injective
    apply Fin.ext;change D.rowAt i (D.time (f i))=D.rowAt j (D.time (f i));omega

theorem transpose_holes_card : D.transpose.holes.card=D.holes.card := by
  classical
  have eq : D.transpose.holes=D.holes.image Prod.swap := by
    ext p
    constructor
    · intro h
      obtain ⟨mem,sh⟩ := Finset.mem_filter.mp h
      have bds := Finset.mem_product.mp mem
      apply Finset.mem_image.mpr
      exact ⟨p.swap,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨bds.2,bds.1⟩,by simpa [transpose] using sh⟩,Prod.swap_swap _⟩
    · intro h
      obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨mem,sh⟩ := Finset.mem_filter.mp qm
      obtain ⟨r,c⟩ := Finset.mem_product.mp mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨c,r⟩,by simpa [transpose] using sh⟩
  rw [eq,Finset.card_image_of_injective _ Prod.swap_injective]
end DominoFront.Diagram

namespace DominoLenses.Fleet
open scoped Classical
variable {B : Board} {n : ℕ} {R : ℕ→ℕ→ℕ→Prop} (A : Fleet B n R)
noncomputable def raw (s k : ℕ) : Finset (Fin n) := by classical exact Finset.univ.filter fun i=>A.pos i s < k
noncomputable def badLabels : Finset (Fin n) := by classical exact Finset.univ.filter fun i=>¬A.good i

theorem side_counts (s k : ℕ) :
    (A.group s k 0 false).card+(A.group s k 1 false).card ≤ (A.raw s k).card ∧
    (A.raw s k).card ≤ (A.group s k 0 false).card+(A.group s k 1 false).card+A.badLabels.card := by
  classical
  let X := A.group s k 0 false; let Y := A.group s k 1 false
  have dx : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro i hx hy
    have a := (A.group_spec.mp hx).2.1;have b := (A.group_spec.mp hy).2.1;omega
  have sub : X∪Y⊆A.raw s k := by
    intro i hi
    rcases Finset.mem_union.mp hi with h|h <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(A.group_spec.mp h).2.2⟩
  have cover : A.raw s k⊆(X∪Y)∪A.badLabels := by
    intro i hi
    have pos := (Finset.mem_filter.mp hi).2
    by_cases e : A.good i
    · apply Finset.mem_union_left; apply Finset.mem_union.mpr
      by_cases z : (i:ℕ)%2=0
      · exact Or.inl ((A.group_spec).mpr ⟨e,z,pos⟩)
      · exact Or.inr ((A.group_spec).mpr ⟨e,by omega,pos⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  have sm := Finset.card_le_card sub; have lg := Finset.card_le_card cover
  have union := Finset.card_union_le (X∪Y) A.badLabels
  rw [Finset.card_union_of_disjoint dx] at sm union
  exact ⟨sm,lg.trans union⟩

theorem phase_count (s k b : ℕ) (bit:b < 2) : n/2 ≤
    (A.group s k b false).card+(A.group s k b true).card+A.badLabels.card := by
  classical
  let X := A.group s k b false; let Y := A.group s k b true
  let P : Finset (Fin n) := Finset.univ.filter fun i : Fin n=>(i:ℕ)%2=b
  let f (i : Fin (n/2)) : Fin n := ⟨2*i+b,by have := i.isLt;omega⟩
  have small : n/2 ≤ P.card := by
    have bound : (Finset.univ : Finset (Fin (n/2))).card ≤ P.card := by
      apply Finset.card_le_card_of_injOn f
      · intro i _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [f];omega⟩
      · intro i _ j _ eq;apply Fin.ext; have h := congrArg Fin.val eq; dsimp [f] at h;omega
    simpa using bound
  have cover : P⊆(X∪Y)∪A.badLabels := by
    intro i hi;have p := (Finset.mem_filter.mp hi).2
    by_cases yes : A.good i
    · apply Finset.mem_union_left;apply Finset.mem_union.mpr
      by_cases z : A.pos i s<k
      · exact Or.inl (A.group_spec.mpr ⟨yes,p,z⟩)
      · exact Or.inr (A.group_spec.mpr ⟨yes,p,by simpa using Nat.le_of_not_gt z⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩)
  have u := Finset.card_union_le (X∪Y) A.badLabels
  have v := Finset.card_union_le X Y
  exact small.trans ((Finset.card_le_card cover).trans (u.trans (Nat.add_le_add_right v _)))

/-- A single parity class in a prefix contains at most ceiling(n/2)
positions, even after two wire families are combined. -/
theorem pair_cap {s : ℕ} (V : Fleet B n R) {b c : ℕ}
    (distinct : ∀ i j, A.pos i s≠V.pos j s)
    (sameH : ∀ i j, i∈A.group s n b false → j∈A.group s n b false → A.pos i s%2=A.pos j s%2)
    (sameV : ∀ i j, i∈V.group s n c false → j∈V.group s n c false → V.pos i s%2=V.pos j s%2)
    (across : ∀ i j, i∈A.group s n b false → j∈V.group s n c false → A.pos i s%2=V.pos j s%2) :
    (A.group s n b false).card+(V.group s n c false).card ≤ (n+1)/2 := by
  classical
  let X := A.group s n b false; let Y := V.group s n c false; let Z := X.disjSum Y
  let pos : Fin n ⊕ Fin n→ℕ := Sum.elim (fun i=>A.pos i s) (fun i=>V.pos i s)
  have upper (v) (h:v∈Z) : pos v<n := by
    cases v with
    | inl i => exact (A.group_spec.mp (Finset.inl_mem_disjSum.mp h)).2.2
    | inr i => exact (V.group_spec.mp (Finset.inr_mem_disjSum.mp h)).2.2
  have cap : Z.card ≤ (Finset.range ((n+1)/2)).card := by
    apply Finset.card_le_card_of_injOn (fun i=>pos i/2)
    · intro i hi; exact Finset.mem_range.mpr (by change pos i/2 < (n+1)/2;have := upper i hi;omega)
    · intro i hi j hj h
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          have p := sameH i j (Finset.inl_mem_disjSum.mp hi) (Finset.inl_mem_disjSum.mp hj)
          exact congrArg Sum.inl (A.at_inj s (by change A.pos i s=A.pos j s;dsimp [pos] at h;omega))
        | inr j =>
          have p := across i j (Finset.inl_mem_disjSum.mp hi) (Finset.inr_mem_disjSum.mp hj)
          exact (distinct i j (by dsimp [pos] at h;omega)).elim
      | inr i =>
        cases j with
        | inl j =>
          have p := across j i (Finset.inl_mem_disjSum.mp hj) (Finset.inr_mem_disjSum.mp hi)
          exact (distinct j i (by dsimp [pos] at h;omega)).elim
        | inr j =>
          have p := sameV i j (Finset.inr_mem_disjSum.mp hi) (Finset.inr_mem_disjSum.mp hj)
          exact congrArg Sum.inr (V.at_inj s (by change V.pos i s=V.pos j s;dsimp [pos] at h;omega))
  simpa [Z,X,Y] using cap
end DominoLenses.Fleet

namespace DominoFront.Diagram
open OMA.S_mo_509392
open scoped Classical
variable {n : ℕ} (D : DominoFront.Diagram n)
theorem raw_counts {a} (ha:0<a) (an:a<n) :
    (D.hFleet.raw (D.time (a,a)) n).card=n-a ∧ (D.vFleet.raw (D.time (a,a)) n).card=a := by
  classical
  let s := D.time (a,a);let z : Fin n := ⟨a,an⟩
  let H := D.hFleet.raw s n;let V := D.vFleet.raw s n
  have hmem (i : Fin n) : i∈H ↔ z ≤ D.state s i := by
    simp only [H,DominoLenses.Fleet.raw,Finset.mem_filter,Finset.mem_univ,true_and]
    exact D.center_slot ha an (D.row_bound i s)
  have vmem (i : Fin n) : i∈V ↔ D.transpose.state s i < z := by
    simp only [V,DominoLenses.Fleet.raw,Finset.mem_filter,Finset.mem_univ,true_and]
    change 2*n-1-D.transpose.wire i s<n ↔ (D.transpose.rowAt i s)<a
    have bound := D.transpose.wire_bound i s
    have iff' := D.transpose.center_slot (i:=D.transpose.rowAt i s) ha an (D.transpose.row_bound i s)
    change D.transpose.wire i s<n ↔ a ≤ D.transpose.rowAt i s at iff';omega
  have hm : H.image (D.state s)=Finset.Ici z := by
    ext i; rw [Finset.mem_image,Finset.mem_Ici]
    constructor
    · rintro ⟨j,h,rfl⟩;exact (hmem _).mp h
    · intro h; exact ⟨(D.state s).symm i,(hmem _).mpr (by simpa),by simp⟩
  have vm : V.image (D.transpose.state s)=Finset.Iio z := by
    ext i; rw [Finset.mem_image,Finset.mem_Iio]
    constructor
    · rintro ⟨j,h,rfl⟩;exact (vmem _).mp h
    · intro h;exact ⟨(D.transpose.state s).symm i,(vmem _).mpr (by simpa),by simp⟩
  have h := congrArg Finset.card hm; have v := congrArg Finset.card vm
  simpa [Finset.card_image_of_injective _ (D.state s).injective,
    Finset.card_image_of_injective _ (D.transpose.state s).injective,z,H,V,s] using And.intro h v

theorem phase_slot_H {i : Fin n} (g : D.Good i) (s : ℕ) : (D.wire i s+(i:ℕ))%2=(n-1)%2 := by
  have sig := D.goodsign g s; have pos := D.slot_or_parity i s;omega
theorem phase_slot_V {i : Fin n} (g : D.transpose.Good i) (s : ℕ) :
    (D.vwire i s+(i:ℕ))%2=n%2 := by
  have sig := D.transpose.phase_slot_H g s
  have bound := D.transpose.wire_bound i s; have := i.isLt;dsimp [vwire];omega

theorem cap_signed (s b : ℕ) (hb:b<2) : (D.hFleet.group s n b false).card+
    (D.vFleet.group s n (1-b) false).card ≤ (n+1)/2 := by
  apply D.hFleet.pair_cap D.vFleet (fun i j=>D.vh_distinct i j s)
  · intro i j hi hj
    obtain ⟨gi,pi,_⟩ := D.hFleet.group_spec.mp hi;obtain ⟨gj,pj,_⟩ := D.hFleet.group_spec.mp hj
    have hh := D.phase_slot_H gi s;have kk := D.phase_slot_H gj s
    change D.wire i s%2=D.wire j s%2;omega
  · intro i j hi hj
    obtain ⟨gi,pi,_⟩ := D.vFleet.group_spec.mp hi;obtain ⟨gj,pj,_⟩ := D.vFleet.group_spec.mp hj
    have hh := D.phase_slot_V gi s;have kk := D.phase_slot_V gj s
    change D.vwire i s%2=D.vwire j s%2;omega
  · intro i j hi hj
    obtain ⟨gi,pi,_⟩ := D.hFleet.group_spec.mp hi;obtain ⟨gj,pj,_⟩ := D.vFleet.group_spec.mp hj
    have hh := D.phase_slot_H gi s;have kk := D.phase_slot_V gj s; have := i.isLt
    change D.wire i s%2=D.vwire j s%2;omega

theorem choose_color {K} (size : 64*(K+1) ≤ n) (sparse:D.holes.card ≤ K) :
    let s := D.time (n/2,n/2)
    ∃ b, b<2 ∧ n/8 ≤ (D.hFleet.group s n b true).card ∧ n/8 ≤ (D.vFleet.group s n b true).card ∧
    n/8 ≤ (D.hFleet.group s n (1-b) false).card ∧ n/8 ≤ (D.vFleet.group s n (1-b) false).card := by
  let s := D.time (n/2,n/2)
  let H := D.hFleet.group s n; let V := D.vFleet.group s n
  let h := fun b hi=>(H b hi).card; let v := fun b hi=>(V b hi).card
  have raw := D.raw_counts (a:=n/2) (by omega) (by omega)
  have hc := D.hFleet.side_counts s n;have vc := D.vFleet.side_counts s n
  have hb : D.hFleet.badLabels.card ≤ K := D.hole_card_bound.trans sparse
  have vb : D.vFleet.badLabels.card ≤ K := D.transpose.hole_card_bound.trans (D.transpose_holes_card ▸ sparse)
  change h 0 false+h 1 false ≤ _ ∧ _ ≤ h 0 false+h 1 false+D.hFleet.badLabels.card at hc
  change v 0 false+v 1 false ≤ _ ∧ _ ≤ v 0 false+v 1 false+D.vFleet.badLabels.card at vc
  change (D.hFleet.raw s n).card=n-n/2 ∧ (D.vFleet.raw s n).card=n/2 at raw
  have p := D.cap_signed s 0 (by decide); have q := D.cap_signed s 1 (by decide)
  change h 0 false+v 1 false ≤ (n+1)/2 at p
  change h 1 false+v 0 false ≤ (n+1)/2 at q
  have ht (b : ℕ) (bit:b<2) : n/2 ≤ h b false+h b true+K := (D.hFleet.phase_count s n b bit).trans (Nat.add_le_add_left hb _)
  have vt (b : ℕ) (bit:b<2) : n/2 ≤ v b false+v b true+K := (D.vFleet.phase_count s n b bit).trans (Nat.add_le_add_left vb _)
  have h0 := ht 0 (by decide);have h1 := ht 1 (by decide);have v0 := vt 0 (by decide);have v1 := vt 1 (by decide)
  have res := DominoLenses.central_balance n K (h 0 false) (h 1 false) (v 0 false) (v 1 false)
    (h 0 true) (h 1 true) (v 0 true) (v 1 true) size
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rcases res with g|g
  · exact ⟨0,by decide,g⟩
  · exact ⟨1,by decide,g⟩
end DominoFront.Diagram

namespace DominoFront.Diagram
open OMA.S_mo_509392
open scoped Classical
variable {n : ℕ} (D : DominoFront.Diagram n)
theorem network_path {K} (size : 64*(K+1) ≤ n) (sparse:D.holes.card ≤ K) :
    ∃ b a xs, b<2 ∧ (a::xs).IsChain (D.Next b) ∧ (a::xs).Nodup ∧
      2 ≤ (a::xs).length ∧ n^2 ≤ 8192*(a::xs).length := by
  let s := D.time (n/2,n/2)
  let m := n/8
  let H := D.hFleet;let V := D.vFleet
  obtain ⟨b,bit,he,hs,hw,hn⟩ := D.choose_color size sparse
  obtain ⟨e,E,em,ep,eo⟩ := H.choose_forward bit he
  obtain ⟨v,S,sm,sp,so⟩ := V.choose_forward bit hs
  obtain ⟨w,W,wm,wp,wo⟩ := H.choose_backward bit hw
  obtain ⟨g,N,nm,np,no⟩ := V.choose_backward bit hn
  have epos (i : Fin m) : E.line i=D.wire (e i) := ep i
  have spos (i : Fin m) : S.line i=D.vwire (v i) := sp i
  have wpos (i : Fin m) : W.line i=D.wire (w i) := wp i
  have npos (i : Fin m) : N.line i=D.vwire (g i) := np i
  have startH (i : Fin n) : D.wire i 0<n := by rw [D.wire_start];have := i.isLt;omega
  have startV (i : Fin n) : n ≤ D.vwire i 0 := by rw [vwire,D.transpose.wire_start];have := i.isLt;omega
  have endH (i : Fin n) : n ≤ D.wire i D.finish := by
    have := D.full_cut (D.row_bound i D.finish) (fun p hp=>D.time_lt_finish hp)
    change n ≤ n-1-D.rowAt i D.finish+D.cut D.finish (D.rowAt i D.finish)
    omega
  have endV (i : Fin n) : D.vwire i D.finish<n := by
    have donep (p : Cell) (hp:onBoard n p) : D.transpose.time p<D.finish := D.time_lt_finish (p:=p.swap) ⟨hp.2,hp.1⟩
    have := D.transpose.full_cut (D.transpose.row_bound i D.finish) donep
    change 2*n-1-(n-1-D.transpose.rowAt i D.finish+D.transpose.cut D.finish (D.transpose.rowAt i D.finish))<n
    have := i.isLt;omega
  have mkF : DominoLenses.Four D.network s D.finish m (D.Next b) := {
    es := E,ss:=S,ws:=W,ns:=N,eord:=eo,sord:=so,word:=wo,nord:=no,cut:=n
    above := fun i=>by rw [ep,sp];exact ⟨(H.group_spec.mp (em i)).2.2,(V.group_spec.mp (sm i)).2.2⟩
    below := fun i=>by rw [wp,np];exact ⟨(H.group_spec.mp (wm i)).2.2,(V.group_spec.mp (nm i)).2.2⟩
    initial := fun i=>by rw [epos,npos]; have := startH (e i);have := startV (g i);omega
    finalp := fun i=>by rw [spos,wpos]; have := endV (v i);have := endH (w i);omega
    distinct := fun i t=>by
      rw [epos,wpos,spos,npos]
      have eh := (H.group_spec.mp (em i)).2.1; have wh := (H.group_spec.mp (wm i)).2.1
      have ev := (V.group_spec.mp (sm i)).2.1; have nv := (V.group_spec.mp (nm i)).2.1
      have hne : D.wire (e i) t≠D.wire (w i) t := by
        intro eq; have same := D.wire_injective t eq; rw [same] at eh;omega
      have vne : D.vwire (v i) t≠D.vwire (g i) t := by
        intro eq; have same := D.vFleet.at_inj t eq;rw [same] at ev;omega
      have hn := D.vh_distinct (e i) (g i) t;have hv := D.vh_distinct (w i) (v i) t
      omega
    bound := le_of_lt (D.time_lt_finish (p:=(n/2,n/2)) ⟨by dsimp;omega,by dsimp;omega⟩) }
  have mm : 8 ≤ m := by dsimp [m];omega
  obtain ⟨a,xs,path,nd,len⟩ := mkF.large_path mm
  have pos : 1 ≤ m/4*(m/8) := Nat.mul_pos (by omega) (by omega)
  refine ⟨b,a,xs,bit,path,nd,by omega,?_⟩
  have h : n ≤ 64*(m/4) := by dsimp [m];omega
  have v : n ≤ 128*(m/8) := by dsimp [m];omega
  calc n^2 = n*n := by ring
       _ ≤ (64*(m/4))*(128*(m/8)) := Nat.mul_le_mul h v
       _ = 8192*(m/4*(m/8)) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
end DominoFront.Diagram

namespace DominoFront
open OMA.S_mo_509392
open scoped Classical
namespace Tile
theorem entry_spec {T : Tile} {b} (h:T.shape≠.hole) (bit:b<2) :
    T.Has (T.entry b) ∧ T.Has (T.exitCell b) ∧ T.exitCell b≠T.entry b ∧
    ((T.entry b).1+(T.entry b).2)%2=b := by
  rcases T with ⟨r,c,k⟩
  cases k <;> simp [entry,exitCell,nw,se,dh,dw,Has] at * <;> split_ifs <;> simp_all <;> omega
end Tile

theorem physical_path {K n m} (pm : packing n m) (big : 64*(K+1) ≤ n)
    (holes : (((Finset.range n ×ˢ Finset.range n).filter fun p=>m p=p).card ≤ K)) :
    ∃ b : ℕ, ∃ l : List Cell, (∀ p∈l, onBoard n p ∧ m p≠p ∧ (p.1+p.2)%2=b) ∧
      l.Nodup ∧ l.IsChain (fun p q=>adjacent (m p) q) ∧ n^2 ≤ 8192*l.length := by
  classical
  let D := Diagram.ofPacking pm
  have sparse : D.holes.card ≤ K := by
    have eq : D.holes=((Finset.range n ×ˢ Finset.range n).filter fun p=>m p=p) := by
      ext p; simp only [Diagram.holes,Finset.mem_filter]
      suffices h : (tile m p).shape=.hole ↔ m p=p by
        exact and_congr_right fun _=>h
      unfold tile;split_ifs <;> simp_all
    rwa [eq]
  obtain ⟨b,a,xs,bit,chain,nd,len,bound⟩ := D.network_path big sparse
  let rep (t : ℕ) := (D.active t).elim (0,0) (fun T=>T.entry b)
  have rep_eq {t T} (ev:D.Event t T) : rep t=T.entry b := by simp [rep,D.active_eq ev]
  have data {t T} (ev:D.Event t T) (h:T.shape≠.hole) :
      onBoard n (rep t) ∧ m (rep t)=T.exitCell b ∧ m (rep t)≠rep t ∧
      ((rep t).1+(rep t).2)%2=b ∧ D.time (rep t)=t := by
    rw [rep_eq ev]
    have bounds := D.event_bdd ev
    obtain ⟨inside,_,neq,parity⟩ := Tile.entry_spec h bit
    have tm := (D.at_event ev inside).2
    obtain ⟨q,qb,hq,_⟩ := ev
    have pEq : tile m q=T := hq
    obtain ⟨_,_,p1,p2,_⟩ := tile_data pm qb
    rw [pEq] at p1 p2
    have e : m (T.entry b)=T.exitCell b := by
      dsimp [Tile.entry,Tile.exitCell];split <;> assumption
    exact ⟨by dsimp [Tile.Has,Tile.Bounded,onBoard] at *;omega,e,e ▸ neq,parity,tm⟩
  let G := fun t=>∃ T, D.Event t T ∧ T.shape≠.hole
  have good {t u} (edge : D.Next b t u) : G t ∧ G u := by
    obtain ⟨T,U,et,eu,h,k,_⟩ := edge
    exact ⟨⟨T,et,h⟩,⟨U,eu,k⟩⟩
  have map_edge (t u) (edge : D.Next b t u) : adjacent (m (rep t)) (rep u) := by
    obtain ⟨T,U,et,eu,h,k,ed⟩ := edge
    rw [(data et h).2.1,rep_eq eu];exact ed
  have isgood {t : ℕ} {l : List ℕ} (start:G t) (path:(t::l).IsChain (D.Next b)) :
      ∀ v∈t::l, G v := by
    induction l generalizing t with
    | nil => simpa using start
    | cons u us ih =>
      obtain ⟨edge,tail⟩ := List.isChain_cons_cons.mp path
      exact fun v hv=> (List.mem_cons.mp hv).elim (fun eq=>eq ▸ start) (fun h=>ih (good edge).2 tail _ h)
  have head : G a := by
    cases xs with
    | nil => simp at len
    | cons x l => exact (good (List.isChain_cons_cons.mp chain).1).1
  have all := isgood head chain
  refine ⟨b,(a::xs).map rep,?_,?_,List.isChain_map_of_isChain rep map_edge chain,by simpa using bound⟩
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    obtain ⟨T,et,h⟩ := all _ ht
    have info := data et h
    exact ⟨info.1,info.2.2.1,info.2.2.2.1⟩
  · apply nd.map_on
    intro t th u uh eq
    obtain ⟨T,et,h⟩ := all _ th;obtain ⟨U,eu,k⟩ := all _ uh
    have at' := (data et h).2.2.2.2;have au := (data eu k).2.2.2.2
    rw [eq] at at';exact at'.symm.trans au
end DominoFront

theorem OMA.solution : OMA.R_mo_509392_R1.H1 := by
  intro K
  refine ⟨8192,by decide,64*(K+1),?_⟩
  intro n hn m pm _ few
  exact DominoFront.physical_path pm hn few
