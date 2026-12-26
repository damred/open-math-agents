import OMAReductions.R_Erdos128_erdos_128_R6
/-!
# Vertex-deletion stability at the pentagon

G may have arbitrary attachments to a complete pentagon blow-up on all but
|O| vertices. If the exceptional part has maximum degree d, the explicit
conditions 40 d ≤ n and 10 (|O|+2d) ≤ n suffice. In particular any |O| ≤ n/40
works, and up to n/10 independent exceptional vertices work. No balance of
the five fibres or parity is assumed. The proof uses the parent’s finite
sparse-seed extension with a separate charge for virtual singleton labels.
This is a class proof, not a result for all triangle-free graphs.
-/
open Finset SimpleGraph
open scoped Classical
namespace Erdos128VertexPentagon
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem away :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A C:Finset V) (f:V→ℚ) (_support:∀x,x∉C→ f x=0) (_ac:∀x∈A,∀y∈C,¬G.Adj x y), energy G (mark A) f=0 :=by
  intro mark energy
  have away {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A C:Finset V)(f:V→ℚ)
      (support:∀x,x∉C→ f x=0)(ac:∀x∈A,∀y∈C,¬G.Adj x y):energy G (mark A) f=0:=by
    unfold energy;apply sum_eq_zero;intro x _;apply sum_eq_zero;intro y _
    by_cases a:x∈A
    · by_cases c:y∈C
      · simp[ac x a y c]
      · simp[support y c]
    · simp[mark,a]
  exact @away

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem zeroCore :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5 → Bool)):ℕ:=pentSlots m-2;
  ∀j:Fin 5,pentCharge (pentCycle j)=0 :=by
  intro pentCycle pentDisjoint pentKeep pentSlots pentCharge
  have zeroCore:∀j:Fin 5,pentCharge (pentCycle j)=0:=by decide +kernel
  exact @zeroCore

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem independentCap :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (_no:¬∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2) (A:Finset V) (_ind:∀u∈A,∀v∈A,¬G.Adj u v), 5*A.card<2*Fintype.card V :=by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R6.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R6.partCount
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R6.independentFloor
  have slope15 : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (A:Finset V) (_small:A.card≤ Fintype.card V/2) (_good:100*((G.induce (A:Set V)).edgeSet.ncard:ℚ)+6*(Fintype.card V:ℚ)^2≤
     15*(Fintype.card V:ℚ)*A.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R6.slope15
  have independentCap {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(no:¬∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2)
   (A:Finset V)(ind:∀u∈A,∀v∈A,¬G.Adj u v):5*A.card<2*Fintype.card V:=by
   by_contra! h
   apply no
   by_cases large:Fintype.card V/2≤ A.card
   · exact independentFloor G A ind large
   apply slope15 G tri A (le_of_not_ge large)
   have ze:=no_edges G A A ind;rw[partCount]at ze
   have nn:0≤(Fintype.card V:ℚ):=by positivity
   have z:2*(Fintype.card V:ℚ)≤5*(A.card:ℚ):=by exact_mod_cast h
   nlinarith only[ze,mul_nonneg nn (sub_nonneg.mpr z)]
  exact @independentCap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem coreMass :
  let coreClass {V:Type}[Fintype V](C:V→Option (Fin 5))(j:Fin 5):Finset V:=
   univ.filter fun v=>C v=some j;
  let badSet {V:Type}[Fintype V](C:V→Option (Fin 5)):Finset V:=
   univ.filter fun v=>C v=none;
  ∀ {V:Type} [Fintype V] (C:V→Option (Fin 5)), (∑j:Fin 5,(coreClass C j).card)+(badSet C).card=Fintype.card V :=by
  intro coreClass badSet
  have coreMass {V:Type}[Fintype V](C:V→Option (Fin 5)):
   (∑j:Fin 5,(coreClass C j).card)+(badSet C).card=Fintype.card V:=by
   classical
   have id(i:Option (Fin 5)):((univ:Finset V).filter fun v=>C v=i).card=∑v:V,(if C v=i then 1 else 0):=by simp
   have h(j:Fin 5):(coreClass C j).card=∑v:V,(if C v=some j then 1 else 0):=id _
   have ho:(badSet C).card=∑v:V,(if C v=none then 1 else 0):=id _
   simp_rw[h];rw[ho,sum_comm,←sum_add_distrib]
   calc ∑v:V,((∑j:Fin 5,if C v=some j then 1 else 0)+if C v=none then 1 else 0)=∑_:V,1:=by
          apply sum_congr rfl;intro v _;cases he:C v <;>simp[he]
        _=Fintype.card V:=by simp
  exact @coreMass

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairCover :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let coreClass {V:Type}[Fintype V](C:V→Option (Fin 5))(j:Fin 5):Finset V:=
   univ.filter fun v=>C v=some j;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→Option (Fin 5)) (_core:∀u v i j,C u=some i→C v=some j→(G.Adj u v ↔ pentCycle i j=true)) (_cap:∀A:Finset V,(∀u∈A,∀v∈A,¬G.Adj u v)→5*A.card≤2*Fintype.card V) (i j:Fin 5) (_ne:i≠j) (_nc:pentCycle i j=false), 5*((coreClass C i).card+(coreClass C j).card)≤2*Fintype.card V :=by
  intro pentCycle coreClass
  have pairCover {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→Option (Fin 5))(core:∀u v i j,C u=some i→C v=some j→(G.Adj u v ↔ pentCycle i j=true))
   (cap:∀A:Finset V,(∀u∈A,∀v∈A,¬G.Adj u v)→5*A.card≤2*Fintype.card V)
   (i j:Fin 5)(ne:i≠j)(nc:pentCycle i j=false):
   5*((coreClass C i).card+(coreClass C j).card)≤2*Fintype.card V:=by
   have zero:∀i:Fin 5,pentCycle i i=false:=by decide +kernel
   have sym:∀i j:Fin 5,pentCycle j i=pentCycle i j:=by decide +kernel
   have eq(i:Fin 5)(v:V):v∈coreClass C i↔C v=some i:=by simp[coreClass]
   have disj:Disjoint (coreClass C i) (coreClass C j):=by
     rw[Finset.disjoint_left];intro v vi vj;exact ne (Option.some.inj (((eq i v).mp vi).symm.trans ((eq j v).mp vj)))
   have h:=cap (coreClass C i∪coreClass C j) (by
     intro u hu v hv e;rcases mem_union.mp hu with ui|uj <;>rcases mem_union.mp hv with vi|vj
     · have ed:=(core u v i i ((eq i u).mp ui) ((eq i v).mp vi)).mp e;rw[zero]at ed;contradiction
     · have ed:=(core u v i j ((eq i u).mp ui) ((eq j v).mp vj)).mp e;rw[nc]at ed;contradiction
     · have ed:=(core u v j i ((eq j u).mp uj) ((eq i v).mp vi)).mp e;rw[sym,nc]at ed;contradiction
     · have ed:=(core u v j j ((eq j u).mp uj) ((eq j v).mp vj)).mp e;rw[zero]at ed;contradiction)
   rwa[Finset.card_union_of_disjoint disj]at h
  exact @pairCover

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem classBound :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let coreClass {V:Type}[Fintype V](C:V→Option (Fin 5))(j:Fin 5):Finset V:=
   univ.filter fun v=>C v=some j;
  let badSet {V:Type}[Fintype V](C:V→Option (Fin 5)):Finset V:=
   univ.filter fun v=>C v=none;
  ∀ {V:Type} [Fintype V] (C:V→Option (Fin 5)) (_pairs:∀i j:Fin 5,i≠j→pentCycle i j=false→5*((coreClass C i).card+(coreClass C j).card)≤2*Fintype.card V) (j:Fin 5), 5*(coreClass C j).card≤ Fintype.card V+5*(badSet C).card :=by
  intro pentCycle coreClass badSet
  have coreMass : ∀ {V:Type} [Fintype V] (C:V→Option (Fin 5)), (∑j:Fin 5,(coreClass C j).card)+(badSet C).card=Fintype.card V := @Erdos128VertexPentagon.coreMass
  have classBound {V:Type}[Fintype V](C:V→Option (Fin 5))
   (pairs:∀i j:Fin 5,i≠j→pentCycle i j=false→5*((coreClass C i).card+(coreClass C j).card)≤2*Fintype.card V)
   (j:Fin 5):5*(coreClass C j).card≤ Fintype.card V+5*(badSet C).card:=by
   have p02:=pairs 0 2 (by decide) (by decide +kernel)
   have p13:=pairs 1 3 (by decide) (by decide +kernel)
   have p24:=pairs 2 4 (by decide) (by decide +kernel)
   have p30:=pairs 3 0 (by decide) (by decide +kernel)
   have p41:=pairs 4 1 (by decide) (by decide +kernel)
   have all:=coreMass C
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]at all
   change (coreClass C 0).card+((coreClass C 1).card+((coreClass C 2).card+((coreClass C 3).card+(coreClass C 4).card)))+(badSet C).card=Fintype.card V at all
   fin_cases j
   · change 5*(coreClass C 0).card≤ Fintype.card V+5*(badSet C).card;omega
   · change 5*(coreClass C 1).card≤ Fintype.card V+5*(badSet C).card;omega
   · change 5*(coreClass C 2).card≤ Fintype.card V+5*(badSet C).card;omega
   · change 5*(coreClass C 3).card≤ Fintype.card V+5*(badSet C).card;omega
   · change 5*(coreClass C 4).card≤ Fintype.card V+5*(badSet C).card;omega
  exact @classBound

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem lowerMask :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5 → Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  ∀s t:(Fin 5 → Bool),pentLegal t=true→(∀j,s j=true→ t j=true)→ pentLegal s=true :=by
  intro pentCycle pentLegal
  have lowerMask:∀s t:(Fin 5 → Bool),pentLegal t=true→(∀j,s j=true→ t j=true)→ pentLegal s=true:=by decide +kernel
  exact @lowerMask

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chosenOK :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5 → Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let present(s:(Fin 5 → Bool)):Bool:=decide (∃i:Fin 5,s i=true);
  let primary(s:(Fin 5 → Bool))(a:Fin 5):(Fin 5 → Bool):=if present s then s else fun j=>j==a;
  ∀s:(Fin 5 → Bool),∀a:Fin 5,pentLegal s=true→ pentLegal (primary s a)=true :=by
  intro pentCycle pentLegal present primary
  have chosenOK:∀s:(Fin 5 → Bool),∀a:Fin 5,pentLegal s=true→ pentLegal (primary s a)=true:=by decide +kernel
  exact @chosenOK

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem virtualLe :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5 → Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5 → Bool)):ℕ:=pentSlots m-2;
  let present(s:(Fin 5 → Bool)):Bool:=decide (∃i:Fin 5,s i=true);
  let primary(s:(Fin 5 → Bool))(a:Fin 5):(Fin 5 → Bool):=if present s then s else fun j=>j==a;
  let virt(s:(Fin 5 → Bool)):ℕ:=if present s then 0 else 1;
  ∀s:(Fin 5 → Bool),∀a:Fin 5,pentLegal s=true→ virt s≤ pentCharge (primary s a) :=by
  intro pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge present primary virt
  have virtualLe:∀s:(Fin 5 → Bool),∀a:Fin 5,pentLegal s=true→ virt s≤ pentCharge (primary s a):=by decide +kernel
  exact @virtualLe

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chargedOverlap :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5 → Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5 → Bool)):ℕ:=pentSlots m-2;
  let present(s:(Fin 5 → Bool)):Bool:=decide (∃i:Fin 5,s i=true);
  let primary(s:(Fin 5 → Bool))(a:Fin 5):(Fin 5 → Bool):=if present s then s else fun j=>j==a;
  let virt(s:(Fin 5 → Bool)):ℕ:=if present s then 0 else 1;
  let outCharge(s:(Fin 5 → Bool))(a:Fin 5):ℕ:=pentCharge (primary s a)+virt s;
  let overlap(s t:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep s i && pentKeep t i then 1 else 0;
  ∀s t:(Fin 5 → Bool),pentLegal s=true→ pentLegal t=true→ pentDisjoint s t=true→∀a b:Fin 5,
   overlap (primary s a) (primary t b)≤ outCharge s a+outCharge t b :=by
  intro pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge present primary virt outCharge overlap
  have chargedOverlap:∀s t:(Fin 5 → Bool),pentLegal s=true→ pentLegal t=true→ pentDisjoint s t=true→∀a b:Fin 5,
   overlap (primary s a) (primary t b)≤ outCharge s a+outCharge t b:=by decide +kernel
  exact @chargedOverlap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem coreIndependent :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  ∀i j k:Fin 5,pentKeep (pentCycle j) i=true→ pentKeep (pentCycle k) i=true→ pentCycle j k=false :=by
  intro pentCycle pentDisjoint pentKeep
  have coreIndependent:∀i j k:Fin 5,pentKeep (pentCycle j) i=true→ pentKeep (pentCycle k) i=true→ pentCycle j k=false:=by decide +kernel
  exact @coreIndependent

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem oneOther :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5 → Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5 → Bool)):ℕ:=pentSlots m-2;
  let present(s:(Fin 5 → Bool)):Bool:=decide (∃i:Fin 5,s i=true);
  let primary(s:(Fin 5 → Bool))(a:Fin 5):(Fin 5 → Bool):=if present s then s else fun j=>j==a;
  let overlap(s t:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep s i && pentKeep t i then 1 else 0;
  ∀p s:(Fin 5 → Bool),pentLegal p=true→(∀j,s j=true→ p j=true)→∀a:Fin 5,(p a=true ∨ present p=false)→
   ((∀j,p j=true→ overlap (primary s a) (pentCycle j)=0) ∨
   (∃j t:Fin 5,j≠t ∧ p j=true ∧ p t=true ∧ pentCycle j t=false ∧
     s j=false ∧ (present s=true ∨ t=a) ∧ pentCharge (primary s a)=1 ∧
     (∀u:Fin 5,p u=true→ u≠j→ overlap (primary s a) (pentCycle u)=0) ∧ overlap (primary s a) (pentCycle j)=1)) :=by
  intro pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge present primary overlap
  have oneOther:∀p s:(Fin 5 → Bool),pentLegal p=true→(∀j,s j=true→ p j=true)→∀a:Fin 5,(p a=true ∨ present p=false)→
   ((∀j,p j=true→ overlap (primary s a) (pentCycle j)=0) ∨
   (∃j t:Fin 5,j≠t ∧ p j=true ∧ p t=true ∧ pentCycle j t=false ∧
     s j=false ∧ (present s=true ∨ t=a) ∧ pentCharge (primary s a)=1 ∧
     (∀u:Fin 5,p u=true→ u≠j→ overlap (primary s a) (pentCycle u)=0) ∧ overlap (primary s a) (pentCycle j)=1)):=by
   decide +kernel
  exact @oneOther

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem supportLegal :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5 → Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let coreClass {V:Type}[Fintype V](C:V→Option (Fin 5))(j:Fin 5):Finset V:=
   univ.filter fun v=>C v=some j;
  let neighborCore {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):Finset V:=(coreClass C j).filter (G.Adj v);
  let neighSize {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):ℕ:=(neighborCore G C v j).card;
  let supportMask {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):Bool:=decide (0<neighSize G C v j);
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Option (Fin 5)) (_core:∀u v i j,C u=some i→ C v=some j→(G.Adj u v ↔ pentCycle i j=true)) (v:V), pentLegal (supportMask G C v)=true :=by
  intro pentCycle pentLegal coreClass neighborCore neighSize supportMask
  have supportLegal {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(C:V→ Option (Fin 5))
   (core:∀u v i j,C u=some i→ C v=some j→(G.Adj u v ↔ pentCycle i j=true))(v:V):
   pentLegal (supportMask G C v)=true:=by
   classical
   apply decide_eq_true;intro i j hi hj
   have first:0<(neighborCore G C v i).card:=of_decide_eq_true hi
   have second:0<(neighborCore G C v j).card:=of_decide_eq_true hj
   obtain ⟨x,hx⟩:=card_pos.mp first
   obtain ⟨y,hy⟩:=card_pos.mp second
   have ex:G.Adj v x:=(mem_filter.mp hx).2
   have ey:G.Adj v y:=(mem_filter.mp hy).2
   have xi:C x=some i:=(mem_filter.mp (mem_filter.mp hx).1).2
   have yj:C y=some j:=(mem_filter.mp (mem_filter.mp hy).1).2
   by_cases h:pentCycle i j=true
   · exact False.elim (tri {v,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ex,ey,(core x y i j xi yj).mpr h⟩))
   · simpa using h
  exact @supportLegal

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem strongIncluded :
  let coreClass {V:Type}[Fintype V](C:V→Option (Fin 5))(j:Fin 5):Finset V:=
   univ.filter fun v=>C v=some j;
  let neighborCore {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):Finset V:=(coreClass C j).filter (G.Adj v);
  let neighSize {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):ℕ:=(neighborCore G C v j).card;
  let supportMask {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):Bool:=decide (0<neighSize G C v j);
  let strongMask {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):Bool:=decide ((coreClass C j).card<2*neighSize G C v j);
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Option (Fin 5)) (v:V) (j:Fin 5) (_hj:strongMask G C v j=true), supportMask G C v j=true :=by
  intro coreClass neighborCore neighSize supportMask strongMask
  have strongIncluded {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5)(hj:strongMask G C v j=true):supportMask G C v j=true:=by
   have first:(coreClass C j).card<2*neighSize G C v j:=of_decide_eq_true hj
   apply decide_eq_true;omega
  exact @strongIncluded

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem strongDisjoint :
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let coreClass {V:Type}[Fintype V](C:V→Option (Fin 5))(j:Fin 5):Finset V:=
   univ.filter fun v=>C v=some j;
  let neighborCore {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):Finset V:=(coreClass C j).filter (G.Adj v);
  let neighSize {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):ℕ:=(neighborCore G C v j).card;
  let strongMask {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):Bool:=decide ((coreClass C j).card<2*neighSize G C v j);
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Option (Fin 5)) (u v:V) (_ed:G.Adj u v), pentDisjoint (strongMask G C u) (strongMask G C v)=true :=by
  intro pentDisjoint coreClass neighborCore neighSize strongMask
  have strongDisjoint {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(C:V→ Option (Fin 5))(u v:V)(ed:G.Adj u v):
   pentDisjoint (strongMask G C u) (strongMask G C v)=true:=by
   classical
   apply decide_eq_true;intro j ju
   have ux:(coreClass C j).card<2*(neighborCore G C u j).card:=of_decide_eq_true ju
   have dj:Disjoint (neighborCore G C u j) (neighborCore G C v j):=by
     rw[Finset.disjoint_left];intro w hw hv
     exact tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ed,(mem_filter.mp hw).2,(mem_filter.mp hv).2⟩)
   have sub:neighborCore G C u j∪neighborCore G C v j⊆coreClass C j:=by
     intro x hx;rcases mem_union.mp hx with a|b <;>exact (mem_filter.mp (by assumption)).1
   have sz:=card_le_card sub;rw[card_union_of_disjoint dj]at sz
   have vz:¬(coreClass C j).card<2*neighSize G C v j:=by dsimp only[neighSize];omega
   simp[strongMask,vz]
  exact @strongDisjoint

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markTrial :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let trial {V:Type}[Fintype V](m:V→ (Fin 5 → Bool))(i:Fin 5):Finset V:=univ.filter fun v=>pentKeep (m v) i=true;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (m:V→ (Fin 5 → Bool)) (i:Fin 5) (v:V), mark (trial m i) v=(((if pentKeep (m v) i then 1 else 0):ℕ):ℚ) :=by
  intro mark pentCycle pentDisjoint pentKeep trial
  have markTrial {V:Type}[Fintype V][DecidableEq V](m:V→ (Fin 5 → Bool))(i:Fin 5)(v:V):
   mark (trial m i) v=(((if pentKeep (m v) i then 1 else 0):ℕ):ℚ):=by
   by_cases h:pentKeep (m v) i=true <;>simp[mark,trial,h]
  exact @markTrial

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem overlapMark :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let overlap(s t:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep s i && pentKeep t i then 1 else 0;
  let trial {V:Type}[Fintype V](m:V→ (Fin 5 → Bool))(i:Fin 5):Finset V:=univ.filter fun v=>pentKeep (m v) i=true;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (m:V→ (Fin 5 → Bool)) (u v:V), (∑i:Fin 5,mark (trial m i) u*mark (trial m i) v)=(overlap (m u) (m v):ℚ) :=by
  intro mark pentCycle pentDisjoint pentKeep overlap trial
  have markTrial : ∀ {V:Type} [Fintype V] [DecidableEq V] (m:V→ (Fin 5 → Bool)) (i:Fin 5) (v:V), mark (trial m i) v=(((if pentKeep (m v) i then 1 else 0):ℕ):ℚ) := @Erdos128VertexPentagon.markTrial
  have overlapMark {V:Type}[Fintype V][DecidableEq V](m:V→ (Fin 5 → Bool))(u v:V):
   (∑i:Fin 5,mark (trial m i) u*mark (trial m i) v)=(overlap (m u) (m v):ℚ):=by
   have h(i:Fin 5):mark (trial m i) u*mark (trial m i) v=
             (((if pentKeep (m u) i && pentKeep (m v) i then 1 else 0):ℕ):ℚ):=by
           by_cases h:pentKeep (m u) i=true <;>by_cases h':pentKeep (m v) i=true <;>simp[markTrial,h,h']
   simp_rw[h];dsimp[overlap];push_cast;rfl
  exact @overlapMark

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem trialMass :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5 → Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5 → Bool)):ℕ:=pentSlots m-2;
  let trial {V:Type}[Fintype V](m:V→ (Fin 5 → Bool))(i:Fin 5):Finset V:=univ.filter fun v=>pentKeep (m v) i=true;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (m:V→ (Fin 5 → Bool)) (_ok:∀v,pentLegal (m v)=true), (∑i:Fin 5,((trial m i).card:ℚ))=2*(Fintype.card V:ℚ)+∑v:V,(pentCharge (m v):ℚ) :=by
  intro mark pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge trial
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R6.sum_mark
  have legalCount : ∀m:(Fin 5 → Bool),pentLegal m=true→pentSlots m=2+pentCharge m := @OMA.R_Erdos128_erdos_128_R6.legalCount
  have markTrial : ∀ {V:Type} [Fintype V] [DecidableEq V] (m:V→ (Fin 5 → Bool)) (i:Fin 5) (v:V), mark (trial m i) v=(((if pentKeep (m v) i then 1 else 0):ℕ):ℚ) := @Erdos128VertexPentagon.markTrial
  have trialMass {V:Type}[Fintype V][DecidableEq V](m:V→ (Fin 5 → Bool))(ok:∀v,pentLegal (m v)=true):
   (∑i:Fin 5,((trial m i).card:ℚ))=2*(Fintype.card V:ℚ)+∑v:V,(pentCharge (m v):ℚ):=by
   have h(v:V):∑i:Fin 5,mark (trial m i) v=2+(pentCharge (m v):ℚ):=by
     simp_rw[markTrial]
     exact_mod_cast legalCount (m v) (ok v)
   calc (∑i:Fin 5,((trial m i).card:ℚ))=∑i:Fin 5,∑v:V,mark (trial m i) v:=by simp_rw [sum_mark]
        _=∑v:V,∑i:Fin 5,mark (trial m i) v:=sum_comm
        _=2*(Fintype.card V:ℚ)+∑v:V,(pentCharge (m v):ℚ):=by simp_rw[h];rw[sum_add_distrib];simp;ring
  exact @trialMass

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem edgeTrialSymm :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let overlap(s t:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep s i && pentKeep t i then 1 else 0;
  let edgeTrial {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](m:V→ (Fin 5 → Bool))(u v:V):ℚ:=
   if G.Adj u v then (overlap (m u) (m v):ℚ) else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (m:V→ (Fin 5 → Bool)) (u v:V), edgeTrial G m u v=edgeTrial G m v u :=by
  intro pentCycle pentDisjoint pentKeep overlap edgeTrial
  have edgeTrialSymm {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](m:V→ (Fin 5 → Bool))(u v:V):
   edgeTrial G m u v=edgeTrial G m v u:=by
   have sym:overlap (m u) (m v)=overlap (m v) (m u):=by simp only[overlap,Bool.and_comm]
   by_cases ed:G.Adj u v
   · simp[edgeTrial,ed,ed.symm,sym]
   · have ne:¬G.Adj v u:=fun e=>ed e.symm;simp[edgeTrial,ed,ne]
  exact @edgeTrialSymm

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem edgeTrialSum :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let overlap(s t:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep s i && pentKeep t i then 1 else 0;
  let trial {V:Type}[Fintype V](m:V→ (Fin 5 → Bool))(i:Fin 5):Finset V:=univ.filter fun v=>pentKeep (m v) i=true;
  let edgeTrial {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](m:V→ (Fin 5 → Bool))(u v:V):ℚ:=
   if G.Adj u v then (overlap (m u) (m v):ℚ) else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (m:V→ (Fin 5 → Bool)), 2*(∑i:Fin 5,((G.induce (trial m i:Set V)).edgeSet.ncard:ℚ))=∑u:V,∑v:V,edgeTrial G m u v :=by
  intro mark energy pentCycle pentDisjoint pentKeep overlap trial edgeTrial
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R6.partCount
  have overlapMark : ∀ {V:Type} [Fintype V] [DecidableEq V] (m:V→ (Fin 5 → Bool)) (u v:V), (∑i:Fin 5,mark (trial m i) u*mark (trial m i) v)=(overlap (m u) (m v):ℚ) := @Erdos128VertexPentagon.overlapMark
  have edgeTrialSum {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](m:V→ (Fin 5 → Bool)):
   2*(∑i:Fin 5,((G.induce (trial m i:Set V)).edgeSet.ncard:ℚ))=∑u:V,∑v:V,edgeTrial G m u v:=by
   rw[mul_sum]
   simp_rw[←partCount]
   unfold energy
   rw[sum_comm];apply sum_congr rfl;intro u _;rw[sum_comm];apply sum_congr rfl;intro v _
   by_cases ed:G.Adj u v
   · simp only[ed,if_true,edgeTrial,overlapMark]
   · simp[edgeTrial,ed]
  exact @edgeTrialSum

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem localCost :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5 → Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5 → Bool)):ℕ:=pentSlots m-2;
  let present(s:(Fin 5 → Bool)):Bool:=decide (∃i:Fin 5,s i=true);
  let primary(s:(Fin 5 → Bool))(a:Fin 5):(Fin 5 → Bool):=if present s then s else fun j=>j==a;
  let virt(s:(Fin 5 → Bool)):ℕ:=if present s then 0 else 1;
  let overlap(s t:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep s i && pentKeep t i then 1 else 0;
  ∀ (n b:ℕ) (q d:Fin 5→ ℕ) (p s:(Fin 5 → Bool)) (a:Fin 5) (_ok:pentLegal p=true) (_sup:∀j,p j=true ↔ 0<d j) (_strong:∀j,s j=true ↔ q j<2*d j) (_best:∀i,d i≤ d a) (_bound:∀j,5*q j≤ n+5*b) (_pair:∀i j:Fin 5,i≠j→ pentCycle i j=false→5*(q i+q j)≤2*n), 20*(∑i:Fin 5,d i*overlap (primary s a) (pentCycle i))+10*b*virt s≤
   (2*n+10*b)*pentCharge (primary s a) :=by
  intro mark energy pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge present primary virt overlap
  have away : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A C:Finset V) (f:V→ℚ) (_support:∀x,x∉C→ f x=0) (_ac:∀x∈A,∀y∈C,¬G.Adj x y), energy G (mark A) f=0 := @Erdos128VertexPentagon.away
  have lowerMask : ∀s t:(Fin 5 → Bool),pentLegal t=true→(∀j,s j=true→ t j=true)→ pentLegal s=true := @Erdos128VertexPentagon.lowerMask
  have virtualLe : ∀s:(Fin 5 → Bool),∀a:Fin 5,pentLegal s=true→ virt s≤ pentCharge (primary s a) := @Erdos128VertexPentagon.virtualLe
  have oneOther : ∀p s:(Fin 5 → Bool),pentLegal p=true→(∀j,s j=true→ p j=true)→∀a:Fin 5,(p a=true ∨ present p=false)→
     ((∀j,p j=true→ overlap (primary s a) (pentCycle j)=0) ∨
     (∃j t:Fin 5,j≠t ∧ p j=true ∧ p t=true ∧ pentCycle j t=false ∧
       s j=false ∧ (present s=true ∨ t=a) ∧ pentCharge (primary s a)=1 ∧
       (∀u:Fin 5,p u=true→ u≠j→ overlap (primary s a) (pentCycle u)=0) ∧ overlap (primary s a) (pentCycle j)=1)) := @Erdos128VertexPentagon.oneOther
  have localCost (n b:ℕ)(q d:Fin 5→ ℕ)(p s:(Fin 5 → Bool))(a:Fin 5)(ok:pentLegal p=true)
   (sup:∀j,p j=true ↔ 0<d j)(strong:∀j,s j=true ↔ q j<2*d j)
   (best:∀i,d i≤ d a)(bound:∀j,5*q j≤ n+5*b)
   (pair:∀i j:Fin 5,i≠j→ pentCycle i j=false→5*(q i+q j)≤2*n):
   20*(∑i:Fin 5,d i*overlap (primary s a) (pentCycle i))+10*b*virt s≤
   (2*n+10*b)*pentCharge (primary s a):=by
   have sub(j:Fin 5)(hj:s j=true):p j=true:=(sup j).mpr (by have z:=(strong j).mp hj;omega)
   have legalS:=lowerMask s p ok sub
   have vs:=virtualLe s a legalS
   have ma:p a=true ∨ present p=false:=by
     by_cases e:present p=true
     · left;obtain ⟨i,hi⟩:=of_decide_eq_true e;exact (sup a).mpr ((sup i).mp hi|>.trans_le (best i))
     · right;simpa using e
   rcases oneOther p s ok sub a ma with good|⟨j,t,jt,validJ,validT,away,weak,which,slack,all1,one⟩
   · have zero(i:Fin 5):d i*overlap (primary s a) (pentCycle i)=0:=by
       by_cases h:p i=true
       · simp[good i h]
       · have h0:¬0<d i:=fun hi=>h ((sup i).mpr hi)
         have dz:d i=0:=by omega
         simp[dz]
     simp_rw[zero];simp only[sum_const_zero,mul_zero,zero_add]
     exact (Nat.mul_le_mul_left (10*b) vs).trans (Nat.mul_le_mul_right _ (by omega))
   · have sum:(∑i:Fin 5,d i*overlap (primary s a) (pentCycle i))=d j:=by
       rw[sum_eq_single j]
       · simp[one]
       · intro i _ ne
         by_cases h:p i=true
         · simp[all1 i h ne]
         · have z:¬0<d i:=fun hi=>h ((sup i).mpr hi)
           have dz:d i=0:=by omega
           simp[dz]
       · simp
     rw[sum,slack,Nat.mul_one]
     have weakQ:2*d j≤ q j:=by
       have z:¬q j<2*d j:=fun h=>by have t':=(strong j).mpr h;rw[weak]at t';contradiction
       omega
     by_cases real:present s=true
     · have f:virt s=0:=by simp[virt,real]
       rw[f,Nat.mul_zero,Nat.add_zero];have h:=bound j;omega
     · have virtual:virt s=1:=by simp[virt,real]
       have ta:t=a:=which.resolve_left real
       have weakT:2*d t≤ q t:=by
         by_contra! h
         have yes:present s=true:=decide_eq_true (Exists.intro t ((strong t).mpr h))
         exact real yes
       have dj:d j≤ d t:=ta ▸ best j
       have bound2:=pair j t jt away
       rw[virtual,Nat.mul_one];omega
  exact @localCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sumToCore :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let coreClass {V:Type}[Fintype V](C:V→Option (Fin 5))(j:Fin 5):Finset V:=
   univ.filter fun v=>C v=some j;
  let badSet {V:Type}[Fintype V](C:V→Option (Fin 5)):Finset V:=
   univ.filter fun v=>C v=none;
  let overlap(s t:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep s i && pentKeep t i then 1 else 0;
  let neighborCore {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):Finset V:=(coreClass C j).filter (G.Adj v);
  let neighSize {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):ℕ:=(neighborCore G C v j).card;
  let edgeTrial {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](m:V→ (Fin 5 → Bool))(u v:V):ℚ:=
   if G.Adj u v then (overlap (m u) (m v):ℚ) else 0;
  let edgeToCore {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](m:V→ (Fin 5 → Bool))
   (O:Finset V)(u v:V):ℚ:=if u∈O ∧ v∉O then edgeTrial G m u v else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→Option (Fin 5)) (m:V→(Fin 5 → Bool)) (_anchor:∀v i,C v=some i → m v=pentCycle i) (u:V), (∑v:V,edgeToCore G m (badSet C) u v)=
   if C u=none then ∑j:Fin 5,(neighSize G C u j:ℚ)*(overlap (m u) (pentCycle j):ℚ) else 0 :=by
  intro pentCycle pentDisjoint pentKeep coreClass badSet overlap neighborCore neighSize edgeTrial edgeToCore
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R6.sum_guard
  have sumToCore {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→Option (Fin 5))(m:V→(Fin 5 → Bool))(anchor:∀v i,C v=some i → m v=pentCycle i)(u:V):
   (∑v:V,edgeToCore G m (badSet C) u v)=
   if C u=none then ∑j:Fin 5,(neighSize G C u j:ℚ)*(overlap (m u) (pentCycle j):ℚ) else 0:=by
   classical
   by_cases cu:C u=none
   · rw[if_pos cu]
     let w(j:Fin 5):ℚ:=overlap (m u) (pentCycle j)
     have id(v:V):edgeToCore G m (badSet C) u v=
      ∑j:Fin 5,if C v=some j ∧ G.Adj u v then w j else 0:=by
       cases cv:C v with
       | none =>simp[edgeToCore,badSet,cv,cu]
       | some j =>
         by_cases ed:G.Adj u v
         · simp[edgeToCore,badSet,cv,cu,edgeTrial,ed,anchor v j cv,w]
         · simp[edgeToCore,badSet,cv,cu,edgeTrial,ed]
     simp_rw[id];rw[sum_comm];apply sum_congr rfl;intro j _
     have member(v:V):v∈neighborCore G C u j ↔ C v=some j ∧ G.Adj u v:=by simp[neighborCore,coreClass]
     simp_rw[←member];rw[sum_guard (neighborCore G C u j) (fun _=>w j)]
     simp[w,neighSize,nsmul_eq_mul]
   · simp[edgeToCore,badSet,cu]
  exact @sumToCore

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem trialsSmall :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let badSet {V:Type}[Fintype V](C:V→Option (Fin 5)):Finset V:=
   univ.filter fun v=>C v=none;
  let trial {V:Type}[Fintype V](m:V→ (Fin 5 → Bool))(i:Fin 5):Finset V:=univ.filter fun v=>pentKeep (m v) i=true;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) (C:V→Option (Fin 5)) (m:V→(Fin 5 → Bool)) (_anchor:∀v i,C v=some i → m v=pentCycle i) (_core:∀u v i j,C u=some i → C v=some j → (G.Adj u v ↔ pentCycle i j=true)) (_cap:∀A:Finset V,(∀u∈A,∀v∈A,¬G.Adj u v) → 5*A.card≤2*Fintype.card V) (_small:10*(badSet C).card ≤ Fintype.card V) (i:Fin 5), (trial m i).card≤ Fintype.card V/2 :=by
  intro pentCycle pentDisjoint pentKeep badSet trial
  have coreIndependent : ∀i j k:Fin 5,pentKeep (pentCycle j) i=true→ pentKeep (pentCycle k) i=true→ pentCycle j k=false := @Erdos128VertexPentagon.coreIndependent
  have trialsSmall {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)
   (C:V→Option (Fin 5))(m:V→(Fin 5 → Bool))(anchor:∀v i,C v=some i → m v=pentCycle i)
   (core:∀u v i j,C u=some i → C v=some j → (G.Adj u v ↔ pentCycle i j=true))
   (cap:∀A:Finset V,(∀u∈A,∀v∈A,¬G.Adj u v) → 5*A.card≤2*Fintype.card V)
   (small:10*(badSet C).card ≤ Fintype.card V)(i:Fin 5):(trial m i).card≤ Fintype.card V/2:=by
   classical
   let K:Finset V:=(trial m i).filter fun v=>C v≠none
   have sel(v:V)(hv:v∈K):pentKeep (m v) i=true:=(mem_filter.mp (mem_filter.mp hv).1).2
   have hK:=cap K (by
     intro u hu v hv ed
     cases cu:C u with
     | none =>exact (mem_filter.mp hu).2 cu
     | some j =>
       cases cv:C v with
       | none =>exact (mem_filter.mp hv).2 cv
       | some k =>
         have h1:=sel u hu;rw[anchor u j cu]at h1
         have h2:=sel v hv;rw[anchor v k cv]at h2
         have n:=coreIndependent i j k h1 h2
         have e:=(core u v j k cu cv).mp ed;rw[n]at e;contradiction)
   have sub:trial m i⊆K∪badSet C:=by
     intro v hv;by_cases h:C v=none
     · exact mem_union_right _ (by simp[badSet,h])
     · exact mem_union_left _ (mem_filter.mpr ⟨hv,h⟩)
   have size: (trial m i).card≤ K.card+(badSet C).card:=(card_le_card sub).trans (card_union_le _ _)
   omega
  exact @trialsSmall

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem jointRow :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let joint {V:Type}[DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](O:Finset V)(u v:V):ℚ:=
   if u∈O ∧ v∈O ∧ G.Adj u v then 1 else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (O:Finset V) (d:ℕ) (_deg:∀u∈O,(O.filter (G.Adj u)).card≤ d) (u:V), ∑v:V,joint G O u v≤(d:ℚ) :=by
  intro mark joint
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R6.sum_mark
  have jointRow {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](O:Finset V)
   (d:ℕ)(deg:∀u∈O,(O.filter (G.Adj u)).card≤ d)(u:V):∑v:V,joint G O u v≤(d:ℚ):=by
   by_cases h:u∈O
   · have mem(v:V):v∈O.filter (G.Adj u) ↔ v∈O ∧ G.Adj u v:=mem_filter
     have e(v:V):joint G O u v=mark (O.filter (G.Adj u)) v:=by simp[joint,h,mark,mem]
     simp_rw[e];rw[sum_mark];exact_mod_cast deg u h
   · simp[joint,h]
  exact @jointRow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem externalChargeDegree :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let overlap(s t:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep s i && pentKeep t i then 1 else 0;
  let trial {V:Type}[Fintype V](m:V→ (Fin 5 → Bool))(i:Fin 5):Finset V:=univ.filter fun v=>pentKeep (m v) i=true;
  let edgeTrial {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](m:V→ (Fin 5 → Bool))(u v:V):ℚ:=
   if G.Adj u v then (overlap (m u) (m v):ℚ) else 0;
  let edgeToCore {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](m:V→ (Fin 5 → Bool))
   (O:Finset V)(u v:V):ℚ:=if u∈O ∧ v∉O then edgeTrial G m u v else 0;
  let joint {V:Type}[DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](O:Finset V)(u v:V):ℚ:=
   if u∈O ∧ v∈O ∧ G.Adj u v then 1 else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (m:V→ (Fin 5 → Bool)) (O:Finset V) (q:V→ℚ) (_nn:∀v,0≤ q v) (d:ℕ) (_deg:∀u∈O,(O.filter (G.Adj u)).card≤ d) (_out:∀u∈O,∀v∈O,G.Adj u v → (overlap (m u) (m v):ℚ)≤ q u+q v) (_core:∀u,u∉O → ∀v,v∉O → G.Adj u v → overlap (m u) (m v)=0), (∑i:Fin 5,((G.induce (trial m i:Set V)).edgeSet.ncard:ℚ))≤
   (d:ℚ)*(∑v:V,q v)+∑u:V,∑v:V,edgeToCore G m O u v :=by
  intro pentCycle pentDisjoint pentKeep overlap trial edgeTrial edgeToCore joint
  have edgeTrialSymm : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (m:V→ (Fin 5 → Bool)) (u v:V), edgeTrial G m u v=edgeTrial G m v u := @Erdos128VertexPentagon.edgeTrialSymm
  have edgeTrialSum : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (m:V→ (Fin 5 → Bool)), 2*(∑i:Fin 5,((G.induce (trial m i:Set V)).edgeSet.ncard:ℚ))=∑u:V,∑v:V,edgeTrial G m u v := @Erdos128VertexPentagon.edgeTrialSum
  have jointRow : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (O:Finset V) (d:ℕ) (_deg:∀u∈O,(O.filter (G.Adj u)).card≤ d) (u:V), ∑v:V,joint G O u v≤(d:ℚ) := @Erdos128VertexPentagon.jointRow
  have externalChargeDegree {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](m:V→ (Fin 5 → Bool))
   (O:Finset V)(q:V→ℚ)(nn:∀v,0≤ q v)(d:ℕ)(deg:∀u∈O,(O.filter (G.Adj u)).card≤ d)
   (out:∀u∈O,∀v∈O,G.Adj u v → (overlap (m u) (m v):ℚ)≤ q u+q v)
   (core:∀u,u∉O → ∀v,v∉O → G.Adj u v → overlap (m u) (m v)=0):
   (∑i:Fin 5,((G.induce (trial m i:Set V)).edgeSet.ncard:ℚ))≤
   (d:ℚ)*(∑v:V,q v)+∑u:V,∑v:V,edgeToCore G m O u v:=by
   have pt(u v:V):edgeTrial G m u v≤ q u*joint G O u v+q v*joint G O v u+edgeToCore G m O u v+edgeToCore G m O v u:=by
     by_cases hu:u∈O <;>by_cases hv:v∈O
     · by_cases ed:G.Adj u v
       · simpa[joint,ed,ed.symm,hu,hv,edgeTrial,edgeToCore]using out u hu v hv ed
       · have ne:¬G.Adj v u:=fun e=>ed e.symm
         simp[joint,ed,ne,hu,hv,edgeTrial,edgeToCore]
     · simp[joint,hu,hv,edgeToCore]
     · rw[edgeTrialSymm G m u v];simp[joint,hu,hv,edgeToCore]
     · by_cases ed:G.Adj u v
       · simp[joint,hu,hv,ed,edgeTrial,edgeToCore,core u hu v hv ed]
       · simp[joint,hu,hv,ed,edgeTrial,edgeToCore]
   have tot:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>pt u v))
   have rev:(∑u:V,∑v:V,q v*joint G O v u)=∑u:V,∑v:V,q u*joint G O u v:=sum_comm
   have rev2:(∑u:V,∑v:V,edgeToCore G m O v u)=∑u:V,∑v:V,edgeToCore G m O u v:=sum_comm
   rw[←edgeTrialSum G m]at tot;simp only[sum_add_distrib]at tot
   rw[rev,rev2]at tot
   have row:(∑u:V,∑v:V,q u*joint G O u v)≤(∑u:V,q u)*(d:ℚ):=by
     rw[sum_mul];apply sum_le_sum;intro u _;rw[←mul_sum]
     exact mul_le_mul_of_nonneg_left (jointRow G O d deg u) (nn u)
   linarith only[tot,row]
  exact @externalChargeDegree

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem finishVertexDegree :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5 → Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5 → Bool)):ℕ:=pentSlots m-2;
  let overlap(s t:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep s i && pentKeep t i then 1 else 0;
  let trial {V:Type}[Fintype V](m:V→ (Fin 5 → Bool))(i:Fin 5):Finset V:=univ.filter fun v=>pentKeep (m v) i=true;
  let edgeTrial {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](m:V→ (Fin 5 → Bool))(u v:V):ℚ:=
   if G.Adj u v then (overlap (m u) (m v):ℚ) else 0;
  let edgeToCore {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](m:V→ (Fin 5 → Bool))
   (O:Finset V)(u v:V):ℚ:=if u∈O ∧ v∉O then edgeTrial G m u v else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (O:Finset V) (m:V→ (Fin 5 → Bool)) (z:V→ ℚ) (_ok:∀v,pentLegal (m v)=true) (_z0:∀v,0≤ z v) (_zb:∀v,z v≤(pentCharge (m v):ℚ)) (d:ℕ) (_deg:∀u∈O,(O.filter (G.Adj u)).card≤ d) (_small:40*d ≤ Fintype.card V) (_window:10*(O.card+2*d)≤ Fintype.card V) (_floor:∀i,(trial m i).card≤ Fintype.card V/2) (_point:∀u∈O,∀v∈O,G.Adj u v → (overlap (m u) (m v):ℚ)≤
           ((pentCharge (m u):ℚ)+z u)+((pentCharge (m v):ℚ)+z v)) (_core:∀u,u∉O → ∀v,v∉O → G.Adj u v → overlap (m u) (m v)=0) (_localB:∀u,20*(∑v:V,edgeToCore G m O u v)+10*(O.card:ℚ)*z u≤
        (2*(Fintype.card V:ℚ)+10*O.card)*(pentCharge (m u):ℚ)), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge overlap trial edgeTrial edgeToCore
  have chooseOfTrial : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (S:Fin 5→Finset V) (_large:∀i,Fintype.card V/2<(S i).card → 50*(G.induce (S i:Set V)).edgeSet.ncard≤(Fintype.card V)^2) (_avg:100*(∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))+30*(Fintype.card V:ℚ)^2≤
     15*(Fintype.card V:ℚ)*(∑i:Fin 5,((S i).card:ℚ))), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R6.chooseOfTrial
  have trialMass : ∀ {V:Type} [Fintype V] [DecidableEq V] (m:V→ (Fin 5 → Bool)) (_ok:∀v,pentLegal (m v)=true), (∑i:Fin 5,((trial m i).card:ℚ))=2*(Fintype.card V:ℚ)+∑v:V,(pentCharge (m v):ℚ) := @Erdos128VertexPentagon.trialMass
  have externalChargeDegree : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (m:V→ (Fin 5 → Bool)) (O:Finset V) (q:V→ℚ) (_nn:∀v,0≤ q v) (d:ℕ) (_deg:∀u∈O,(O.filter (G.Adj u)).card≤ d) (_out:∀u∈O,∀v∈O,G.Adj u v → (overlap (m u) (m v):ℚ)≤ q u+q v) (_core:∀u,u∉O → ∀v,v∉O → G.Adj u v → overlap (m u) (m v)=0), (∑i:Fin 5,((G.induce (trial m i:Set V)).edgeSet.ncard:ℚ))≤
     (d:ℚ)*(∑v:V,q v)+∑u:V,∑v:V,edgeToCore G m O u v := @Erdos128VertexPentagon.externalChargeDegree
  have finishVertexDegree {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(O:Finset V)(m:V→ (Fin 5 → Bool))(z:V→ ℚ)
   (ok:∀v,pentLegal (m v)=true)(z0:∀v,0≤ z v)(zb:∀v,z v≤(pentCharge (m v):ℚ))
   (d:ℕ)(deg:∀u∈O,(O.filter (G.Adj u)).card≤ d)
   (small:40*d ≤ Fintype.card V)(window:10*(O.card+2*d)≤ Fintype.card V)(floor:∀i,(trial m i).card≤ Fintype.card V/2)
   (point:∀u∈O,∀v∈O,G.Adj u v → (overlap (m u) (m v):ℚ)≤
           ((pentCharge (m u):ℚ)+z u)+((pentCharge (m v):ℚ)+z v))
   (core:∀u,u∉O → ∀v,v∉O → G.Adj u v → overlap (m u) (m v)=0)
   (localB:∀u,20*(∑v:V,edgeToCore G m O u v)+10*(O.card:ℚ)*z u≤
        (2*(Fintype.card V:ℚ)+10*O.card)*(pentCharge (m u):ℚ)):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let c(v:V):ℚ:=pentCharge (m v)
   let n:ℚ:=Fintype.card V
   let b:ℚ:=O.card
   let C:ℚ:=∑v:V,c v
   let Z:ℚ:=∑v:V,z v
   let E:ℚ:=∑i:Fin 5,((G.induce (trial m i:Set V)).edgeSet.ncard:ℚ)
   let L:ℚ:=∑u:V,∑v:V,edgeToCore G m O u v
   have non(v:V):0≤ c v:=by dsimp[c];positivity
   have h:=externalChargeDegree G m O (fun v=>c v+z v) (fun v=>add_nonneg (non v) (z0 v)) d deg point core
   rw[sum_add_distrib]at h
   change E≤(d:ℚ)*(C+Z)+L at h
   have lo:=sum_le_sum (s:=(univ:Finset V)) (fun v _=>localB v)
   simp only[sum_add_distrib,←mul_sum]at lo
   change 20*L+10*b*Z≤(2*n+10*b)*C at lo
   have c0:0≤ C:=sum_nonneg (fun v _=>non v)
   have b0:0≤ b:=by dsimp[b];positivity
   have zn:Z≤ C:=sum_le_sum (fun v _=>zb v)
   have sd:40*(d:ℚ)≤ n:=by dsimp[n];exact_mod_cast small
   have sw:10*(b+2*(d:ℚ))≤ n:=by dsimp[b,n];exact_mod_cast window
   have zpos:0≤ Z:=sum_nonneg (fun v _=>z0 v)
   have bound:100*E≤15*n*C:=by
     by_cases e:2*(d:ℚ)≤ b
     · nlinarith only[h,lo,mul_nonneg (sub_nonneg.mpr e) zpos,mul_nonneg (sub_nonneg.mpr sw) c0]
     · have ed:b≤2*(d:ℚ):=le_of_lt (lt_of_not_ge e)
       nlinarith only[h,lo,mul_nonneg (sub_nonneg.mpr ed) (sub_nonneg.mpr zn),mul_nonneg (sub_nonneg.mpr sd) c0]
   apply chooseOfTrial G tri (trial m) (fun i hi=>False.elim ((not_lt_of_ge (floor i)) hi))
   rw[trialMass m ok]
   change 100*E+30*n^2≤15*n*(2*n+C)
   nlinarith only[bound]
  exact @finishVertexDegree

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem vertexPentagonDegree :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5 → Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5 → Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5 → Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5 → Bool)):ℕ:=pentSlots m-2;
  let coreClass {V:Type}[Fintype V](C:V→Option (Fin 5))(j:Fin 5):Finset V:=
   univ.filter fun v=>C v=some j;
  let badSet {V:Type}[Fintype V](C:V→Option (Fin 5)):Finset V:=
   univ.filter fun v=>C v=none;
  let present(s:(Fin 5 → Bool)):Bool:=decide (∃i:Fin 5,s i=true);
  let primary(s:(Fin 5 → Bool))(a:Fin 5):(Fin 5 → Bool):=if present s then s else fun j=>j==a;
  let virt(s:(Fin 5 → Bool)):ℕ:=if present s then 0 else 1;
  let outCharge(s:(Fin 5 → Bool))(a:Fin 5):ℕ:=pentCharge (primary s a)+virt s;
  let overlap(s t:(Fin 5 → Bool)):ℕ:=∑i:Fin 5,if pentKeep s i && pentKeep t i then 1 else 0;
  let neighborCore {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):Finset V:=(coreClass C j).filter (G.Adj v);
  let neighSize {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):ℕ:=(neighborCore G C v j).card;
  let supportMask {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):Bool:=decide (0<neighSize G C v j);
  let strongMask {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Option (Fin 5))
   (v:V)(j:Fin 5):Bool:=decide ((coreClass C j).card<2*neighSize G C v j);
  let trial {V:Type}[Fintype V](m:V→ (Fin 5 → Bool))(i:Fin 5):Finset V:=univ.filter fun v=>pentKeep (m v) i=true;
  let edgeTrial {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](m:V→ (Fin 5 → Bool))(u v:V):ℚ:=
   if G.Adj u v then (overlap (m u) (m v):ℚ) else 0;
  let edgeToCore {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](m:V→ (Fin 5 → Bool))
   (O:Finset V)(u v:V):ℚ:=if u∈O ∧ v∉O then edgeTrial G m u v else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (C:V→ Option (Fin 5)) (_core:∀u v i j,C u=some i → C v=some j → (G.Adj u v ↔ pentCycle i j=true)) (d:ℕ) (_deg:∀u∈badSet C,((badSet C).filter (G.Adj u)).card≤ d) (_small:40*d ≤ Fintype.card V) (_window:10*((badSet C).card+2*d)≤ Fintype.card V), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge coreClass badSet present primary virt outCharge overlap neighborCore neighSize supportMask strongMask trial edgeTrial edgeToCore
  have zeroCore : ∀j:Fin 5,pentCharge (pentCycle j)=0 := @Erdos128VertexPentagon.zeroCore
  have independentCap : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (_no:¬∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2) (A:Finset V) (_ind:∀u∈A,∀v∈A,¬G.Adj u v), 5*A.card<2*Fintype.card V := @Erdos128VertexPentagon.independentCap
  have pairCover : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→Option (Fin 5)) (_core:∀u v i j,C u=some i→C v=some j→(G.Adj u v ↔ pentCycle i j=true)) (_cap:∀A:Finset V,(∀u∈A,∀v∈A,¬G.Adj u v)→5*A.card≤2*Fintype.card V) (i j:Fin 5) (_ne:i≠j) (_nc:pentCycle i j=false), 5*((coreClass C i).card+(coreClass C j).card)≤2*Fintype.card V := @Erdos128VertexPentagon.pairCover
  have classBound : ∀ {V:Type} [Fintype V] (C:V→Option (Fin 5)) (_pairs:∀i j:Fin 5,i≠j→pentCycle i j=false→5*((coreClass C i).card+(coreClass C j).card)≤2*Fintype.card V) (j:Fin 5), 5*(coreClass C j).card≤ Fintype.card V+5*(badSet C).card := @Erdos128VertexPentagon.classBound
  have lowerMask : ∀s t:(Fin 5 → Bool),pentLegal t=true→(∀j,s j=true→ t j=true)→ pentLegal s=true := @Erdos128VertexPentagon.lowerMask
  have chosenOK : ∀s:(Fin 5 → Bool),∀a:Fin 5,pentLegal s=true→ pentLegal (primary s a)=true := @Erdos128VertexPentagon.chosenOK
  have virtualLe : ∀s:(Fin 5 → Bool),∀a:Fin 5,pentLegal s=true→ virt s≤ pentCharge (primary s a) := @Erdos128VertexPentagon.virtualLe
  have chargedOverlap : ∀s t:(Fin 5 → Bool),pentLegal s=true→ pentLegal t=true→ pentDisjoint s t=true→∀a b:Fin 5,
     overlap (primary s a) (primary t b)≤ outCharge s a+outCharge t b := @Erdos128VertexPentagon.chargedOverlap
  have supportLegal : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Option (Fin 5)) (_core:∀u v i j,C u=some i→ C v=some j→(G.Adj u v ↔ pentCycle i j=true)) (v:V), pentLegal (supportMask G C v)=true := @Erdos128VertexPentagon.supportLegal
  have strongIncluded : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Option (Fin 5)) (v:V) (j:Fin 5) (_hj:strongMask G C v j=true), supportMask G C v j=true := @Erdos128VertexPentagon.strongIncluded
  have strongDisjoint : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Option (Fin 5)) (u v:V) (_ed:G.Adj u v), pentDisjoint (strongMask G C u) (strongMask G C v)=true := @Erdos128VertexPentagon.strongDisjoint
  have localCost : ∀ (n b:ℕ) (q d:Fin 5→ ℕ) (p s:(Fin 5 → Bool)) (a:Fin 5) (_ok:pentLegal p=true) (_sup:∀j,p j=true ↔ 0<d j) (_strong:∀j,s j=true ↔ q j<2*d j) (_best:∀i,d i≤ d a) (_bound:∀j,5*q j≤ n+5*b) (_pair:∀i j:Fin 5,i≠j→ pentCycle i j=false→5*(q i+q j)≤2*n), 20*(∑i:Fin 5,d i*overlap (primary s a) (pentCycle i))+10*b*virt s≤
     (2*n+10*b)*pentCharge (primary s a) := @Erdos128VertexPentagon.localCost
  have sumToCore : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→Option (Fin 5)) (m:V→(Fin 5 → Bool)) (_anchor:∀v i,C v=some i → m v=pentCycle i) (u:V), (∑v:V,edgeToCore G m (badSet C) u v)=
     if C u=none then ∑j:Fin 5,(neighSize G C u j:ℚ)*(overlap (m u) (pentCycle j):ℚ) else 0 := @Erdos128VertexPentagon.sumToCore
  have trialsSmall : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) (C:V→Option (Fin 5)) (m:V→(Fin 5 → Bool)) (_anchor:∀v i,C v=some i → m v=pentCycle i) (_core:∀u v i j,C u=some i → C v=some j → (G.Adj u v ↔ pentCycle i j=true)) (_cap:∀A:Finset V,(∀u∈A,∀v∈A,¬G.Adj u v) → 5*A.card≤2*Fintype.card V) (_small:10*(badSet C).card ≤ Fintype.card V) (i:Fin 5), (trial m i).card≤ Fintype.card V/2 := @Erdos128VertexPentagon.trialsSmall
  have finishVertexDegree : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (O:Finset V) (m:V→ (Fin 5 → Bool)) (z:V→ ℚ) (_ok:∀v,pentLegal (m v)=true) (_z0:∀v,0≤ z v) (_zb:∀v,z v≤(pentCharge (m v):ℚ)) (d:ℕ) (_deg:∀u∈O,(O.filter (G.Adj u)).card≤ d) (_small:40*d ≤ Fintype.card V) (_window:10*(O.card+2*d)≤ Fintype.card V) (_floor:∀i,(trial m i).card≤ Fintype.card V/2) (_point:∀u∈O,∀v∈O,G.Adj u v → (overlap (m u) (m v):ℚ)≤
             ((pentCharge (m u):ℚ)+z u)+((pentCharge (m v):ℚ)+z v)) (_core:∀u,u∉O → ∀v,v∉O → G.Adj u v → overlap (m u) (m v)=0) (_localB:∀u,20*(∑v:V,edgeToCore G m O u v)+10*(O.card:ℚ)*z u≤
          (2*(Fintype.card V:ℚ)+10*O.card)*(pentCharge (m u):ℚ)), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @Erdos128VertexPentagon.finishVertexDegree
  have vertexPentagonDegree {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
   (C:V→ Option (Fin 5))(core:∀u v i j,C u=some i → C v=some j → (G.Adj u v ↔ pentCycle i j=true))
   (d:ℕ)(deg:∀u∈badSet C,((badSet C).filter (G.Adj u)).card≤ d)
   (small:40*d ≤ Fintype.card V)(window:10*((badSet C).card+2*d)≤ Fintype.card V):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   by_contra no
   have cap(A:Finset V)(ind:∀u∈A,∀v∈A,¬G.Adj u v):5*A.card≤2*Fintype.card V:=le_of_lt (independentCap G tri no A ind)
   have pair:=pairCover G C core cap
   have bound:=classBound C pair
   have ex(v:V):∃a:Fin 5,∀j:Fin 5,neighSize G C v j≤ neighSize G C v a:=by
     obtain ⟨a,_,hh⟩:=Finset.exists_max_image (univ:Finset (Fin 5)) (neighSize G C v) univ_nonempty
     exact ⟨a,fun j=>hh j (mem_univ _)⟩
   let a(v:V):Fin 5:=Classical.choose (ex v)
   have best(v:V)(j:Fin 5):neighSize G C v j≤ neighSize G C v (a v):=Classical.choose_spec (ex v) j
   let s (v:V):(Fin 5 → Bool):=strongMask G C v
   let m(v:V):(Fin 5 → Bool):=match C v with
      | none=>primary (s v) (a v)
      | some j=>pentCycle j
   let z(v:V):ℚ:=if C v=none then (virt (s v):ℚ) else 0
   have anchor(v:V)(j:Fin 5)(e:C v=some j):m v=pentCycle j:=by simp[m,e]
   have bad(v:V)(e:C v=none):m v=primary (s v) (a v):=by simp[m,e]
   have es(v:V):pentLegal (s v)=true:=lowerMask _ _ (supportLegal G tri C core v) (strongIncluded G C v)
   have good(v:V):pentLegal (m v)=true:=by
     cases cv:C v with
     | some j =>rw[anchor v j cv];exact (by decide +kernel :∀j:Fin 5,pentLegal (pentCycle j)=true) j
     | none =>rw[bad v cv];exact chosenOK _ _ (es v)
   have z0(v:V):0≤ z v:=by by_cases cv:C v=none <;>simp[z,cv]
   have zb(v:V):z v≤(pentCharge (m v):ℚ):=by
     cases cv:C v with
     | some j =>simp[z,cv]
     | none =>
       rw[bad v cv];simp only[z,cv,if_true]
       exact_mod_cast virtualLe (s v) (a v) (es v)
   have oo(u:V)(hu:u∈badSet C)(v:V)(hv:v∈badSet C)(ed:G.Adj u v):
       (overlap (m u) (m v):ℚ)≤((pentCharge (m u):ℚ)+z u)+((pentCharge (m v):ℚ)+z v):=by
     have cu:C u=none:=(mem_filter.mp hu).2
     have cv:C v=none:=(mem_filter.mp hv).2
     rw[bad u cu,bad v cv];simp only[z,cu,cv,if_true]
     exact_mod_cast chargedOverlap (s u) (s v) (es u) (es v) (strongDisjoint G tri C u v ed) (a u) (a v)
   have cc(u:V)(hu:u∉badSet C)(v:V)(hv:v∉badSet C)(ed:G.Adj u v):overlap (m u) (m v)=0:=by
     cases cu:C u with
     | none=>exact False.elim (hu (by simp[badSet,cu]))
     | some j=>
       cases cv:C v with
       | none=>exact False.elim (hv (by simp[badSet,cv]))
       | some k=>
         rw[anchor u j cu,anchor v k cv]
         have adj:pentCycle j k=true:=(core u v j k cu cv).mp ed
         have calc5:∀j k:Fin 5,pentCycle j k=true → overlap (pentCycle j) (pentCycle k)=0:=by decide +kernel
         exact calc5 j k adj
   have localB(u:V):20*(∑v:V,edgeToCore G m (badSet C) u v)+10*((badSet C).card:ℚ)*z u≤
        (2*(Fintype.card V:ℚ)+10*(badSet C).card)*(pentCharge (m u):ℚ):=by
     rw[sumToCore G C m anchor u]
     cases cu:C u with
     | some j=>simp[cu,z,anchor u j cu,zeroCore]
     | none=>
       rw[bad u cu];simp only[cu,z,if_true]
       have h:=localCost (Fintype.card V) (badSet C).card (fun j=>(coreClass C j).card) (neighSize G C u)
          (supportMask G C u) (s u) (a u) (supportLegal G tri C core u)
          (fun _=>decide_eq_true_iff) (fun _=>decide_eq_true_iff) (best u) bound pair
       exact_mod_cast h
   have lo:10*(badSet C).card≤ Fintype.card V:=by omega
   exact no (finishVertexDegree G tri (badSet C) m z good z0 zb d deg small window (trialsSmall G C m anchor core cap lo) oo cc localB)
  exact @vertexPentagonDegree

end Erdos128VertexPentagon
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R6.H1 :=by
  classical
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val
  let badSet {V:Type}[Fintype V](C:V→Option (Fin 5)):Finset V:=
   univ.filter fun v=>C v=none
  have result : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (C:V→ Option (Fin 5)) (_core:∀u v i j,C u=some i → C v=some j → (G.Adj u v ↔ pentCycle i j=true)) (d:ℕ) (_deg:∀u∈badSet C,((badSet C).filter (G.Adj u)).card≤ d) (_small:40*d ≤ Fintype.card V) (_window:10*((badSet C).card+2*d)≤ Fintype.card V), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @Erdos128VertexPentagon.vertexPentagonDegree
  intro V _ G tri close _
  obtain ⟨C,O,small,mem,core⟩:=close
  have eq:O=badSet C:=by ext v;simp only[badSet,Finset.mem_filter,Finset.mem_univ,true_and];exact mem v
  rw[eq]at small
  have w:10*((badSet C).card+2*(badSet C).card)≤ Fintype.card V:=by omega
  exact result G tri C core (badSet C).card (fun u _=>card_le_card (filter_subset _ _)) small w
