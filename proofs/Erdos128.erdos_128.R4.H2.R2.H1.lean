import OMAReductions.R_Erdos128_erdos_128_R4_H2_R2
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-! # Cut expansion from genuine local sparse halves

Take low-cost halves of the two induced blocks. Comparing both opposed ways to
glue them bounds the number of crossing edges in terms of block sizes and
total deviation of their internal degree sequences. For odd shores a triangle-free
ceiling-half lemma costs at most half the floor-half size; diameter two forces
enough omitted crossing edges to recoup more than this loss. -/
-- Credit: @damred
namespace Erdos128CorrelatedCuts25

namespace ErdosRegularCut25
open Finset SimpleGraph
variable {V:Type}[DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
noncomputable def edges(A:Finset V):ℕ:=(G.induce (A:Set V)).edgeSet.ncard
def on(A:Finset V)(x:V):ℕ:=(A.filter (G.Adj x)).card
def cross(A B:Finset V):ℕ:=∑x∈A,on G B x
def dev(A T:Finset V)(c:ℕ):ℕ:=∑x∈T,Nat.dist (on G A x) c
/-- The merged R4 handshake theorem, originally in @iskamag's R2. -/
lemma twice(A:Finset V):2*edges G A=cross G A A:=OMA.R_Erdos128_erdos_128_R4.two_mul_induce_edgeSet_ncard G A
omit [DecidableEq V] in
lemma crossComm(A B:Finset V):cross G A B=cross G B A:=by
 unfold cross on;simp_rw[Finset.card_filter];rw[Finset.sum_comm];apply sum_congr rfl;intro b _;apply sum_congr rfl;intro a _;simp [G.adj_comm]
lemma crossL(A B C:Finset V)(h:Disjoint A B):cross G (A∪B) C=cross G A C+cross G B C:=Finset.sum_union h
lemma crossR(A B C:Finset V)(h:Disjoint B C):cross G A (B∪C)=cross G A B+cross G A C:=by
 rw[crossComm G A (B∪C),crossL G _ _ _ h,crossComm G B A,crossComm G C A]
lemma devUnion(A X Y:Finset V)(c:ℕ)(d:Disjoint X Y):dev G A (X∪Y) c=dev G A X c+dev G A Y c:=Finset.sum_union d
lemma splitEdges(A B:Finset V)(h:Disjoint A B):edges G (A∪B)=edges G A+edges G B+cross G A B:=by
 have u:=twice G (A∪B);rw[crossL G _ _ _ h,crossR G _ _ _ h,crossR G _ _ _ h,crossComm G B A,←twice G A,←twice G B]at u;omega
omit [DecidableEq V] in
lemma mono(A B C D:Finset V)(ab:A⊆B)(cd:C⊆D):cross G A C≤ cross G B D:=by
 calc _ ≤ cross G A D:=by apply sum_le_sum;intro x _;exact card_le_card (filter_subset_filter _ cd)
      _ ≤ cross G B D:=sum_le_sum_of_subset_of_nonneg ab fun _ _ _=>Nat.zero_le _
lemma edgesMono(A B:Finset V)(ab:A⊆B):edges G A≤ edges G B:=by
 have m:=mono G A B A B ab ab;rw[←twice,←twice]at m;omega
lemma exactSmall(A:Finset V)(m:ℕ)(sz:A.card=2*m)(localH:∃S⊆A,2*S.card+1≥ A.card ∧ 50*edges G S≤ A.card^2):
 ∃X⊆A,X.card=m ∧ 50*edges G X≤ A.card^2:=by
 obtain ⟨S,inc,large,good⟩:=localH;obtain ⟨X,xs,xm⟩:=Finset.exists_subset_card_eq (s:=S) (show m≤ S.card from by omega)
 exact ⟨X,xs.trans inc,xm,(Nat.mul_le_mul_left 50 (edgesMono G X S xs)).trans good⟩
/-- The price of flipping any *balanced* block choice is at most half the total absolute deviation of the block's own degrees from any chosen centre. -/
lemma flip(A X Y:Finset V)(c:ℕ)(d:Disjoint X Y)(u:X∪Y=A)(sz:X.card=Y.card):2*edges G Y≤2*edges G X+dev G A A c:=by
 have lo:X.card*c≤ cross G X A+dev G A X c:=by
  calc _ = ∑x∈X,c:=by simp
       _ ≤ ∑x∈X,(on G A x+Nat.dist (on G A x) c):=by apply sum_le_sum;intro x _;unfold Nat.dist;omega
       _ = _:=by simp only[cross,dev,sum_add_distrib]
 have hi:cross G Y A≤ Y.card*c+dev G A Y c:=by
  calc _ ≤∑x∈Y,(c+Nat.dist (on G A x) c):=by apply sum_le_sum;intro x _;unfold Nat.dist;omega
       _ = _:=by simp[dev,sum_add_distrib]
 have a:=crossR G X X Y d;have b:=crossR G Y X Y d;have v:=devUnion G A X Y c d
 rw[u,←twice G X]at a;rw[u,crossComm G Y X,←twice G Y]at b;rw[u]at v;rw[sz]at lo;omega
variable [Fintype V]
/-- Both possible orientation correlations produce actual global halves. Internal costs are never inferred from edge-density heuristics. -/
lemma opposite(A B X X' Y Y':Finset V)(bad:∀S:Finset V,2*S.card=Fintype.card V→ Fintype.card V^2<50*edges G S)
 (hab:Disjoint A B)(hu:A∪B=univ)(dx:Disjoint X X')(ux:X∪X'=A)(sx:X.card=X'.card)
 (dy:Disjoint Y Y')(uy:Y∪Y'=B)(sy:Y.card=Y'.card)(gx:50*edges G X≤ A.card^2)(gy:50*edges G Y≤ B.card^2)(c d:ℕ):
 A.card*B.card<25*cross G X Y ∧
 4*(A.card*B.card)<25*(dev G A A c+dev G B B d)+50*(cross G X Y+cross G X' Y') ∧
 4*(A.card*B.card)<25*(dev G A A c+dev G B B d)+50*(cross G X Y'+cross G X' Y):=by
 have ar:=card_union_of_disjoint dx;have br:=card_union_of_disjoint dy;have nn:=card_union_of_disjoint hab
 rw[ux]at ar;rw[uy]at br;rw[hu,card_univ]at nn
 have xx:X⊆A:=ux ▸ subset_union_left;have xx':X'⊆A:=ux ▸ subset_union_right
 have yy:Y⊆B:=uy ▸ subset_union_left;have yy':Y'⊆B:=uy ▸ subset_union_right
 have test(P Q:Finset V)(p:P⊆A)(q:Q⊆B)(sp:P.card=X.card)(sq:Q.card=Y.card):Fintype.card V^2<50*(edges G P+edges G Q+cross G P Q):=by
  have dq:=hab.mono p q;have yes:=bad (P∪Q) (by rw[card_union_of_disjoint dq];omega);rwa[splitEdges G _ _ dq]at yes
 have h00:=test X Y xx yy rfl rfl;have h11:=test X' Y' xx' yy' sx.symm sy.symm
 have h01:=test X Y' xx yy' rfl sy.symm;have h10:=test X' Y xx' yy sx.symm rfl
 have f1:=flip G A X X' c dx ux sx;have f2:=flip G B Y Y' d dy uy sy
 have power:Fintype.card V^2=A.card^2+B.card^2+2*(A.card*B.card):=by rw[nn];ring
 constructor
 · omega
 constructor <;> omega
end ErdosRegularCut25

namespace ErdosCutAssembly25
open Finset SimpleGraph ErdosRegularCut25
variable {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
/-- There are three genuine ways to glue the block solutions. No joint distribution or independence between the two block halves is assumed. -/
def Cheap(A B X U Y W:Finset V)(c d:ℕ):Prop:=
 25*cross G X Y≤ A.card*B.card ∨
 25*(dev G A A c+dev G B B d)+50*(cross G X Y+cross G U W)≤4*(A.card*B.card) ∨
 25*(dev G A A c+dev G B B d)+50*(cross G X W+cross G U Y)≤4*(A.card*B.card)
def Glue:Prop:=∀A B X U Y W:Finset V,Disjoint A B→ A∪B=univ→ Disjoint X U→ X∪U=A→ X.card=U.card→
 Disjoint Y W→ Y∪W=B→ Y.card=W.card→50*edges G X≤ A.card^2→50*edges G Y≤ B.card^2→∀c d:ℕ,Cheap G A B X U Y W c d→
 ∃S:Finset V,2*S.card=Fintype.card V ∧ 50*edges G S≤ Fintype.card V^2
theorem glue:Glue G:=by
 intro A B X U Y W h u dx ux sx dy uy sy gx gy c d ch
 by_contra no;have bad(S:Finset V)(sz:2*S.card=Fintype.card V):Fintype.card V^2<50*edges G S:=lt_of_not_ge (fun m=>no ⟨S,sz,m⟩)
 have x:=opposite G A B X U Y W bad h u dx ux sx dy uy sy gx gy c d
 rcases ch with t|t|t
 · exact (not_lt_of_ge t) x.1
 · exact (not_lt_of_ge t) x.2.1
 · exact (not_lt_of_ge t) x.2.2
/-- The positivity condition on each block is needed only for obtaining its local solution by minimality. For regular blocks the two deviation sums vanish. -/
def Coherent:Prop:=∀(A B:Finset V)(m k:ℕ),Disjoint A B→ A∪B=univ→ A.card=2*m→ B.card=2*k→0< m→0< k→
 A.card*B.card<25*cross G A B ∧
 (∀c d:ℕ,4*(A.card*B.card)<25*(cross G A B+dev G A A c+dev G B B d)) ∧
 ∃X⊆A,X.card=m ∧ 50*edges G X≤ A.card^2 ∧ ∃Y⊆B,Y.card=k ∧ 50*edges G Y≤ B.card^2 ∧
 ∀c d:ℕ,¬Cheap G A B X (A\X) Y (B\Y) c d
theorem cohere (gl:Glue G)(localH:∀A:Finset V,A.card< Fintype.card V→∃S⊆A,2*S.card+1≥ A.card ∧ 50*edges G S≤ A.card^2)
 (bad:∀S:Finset V,2*S.card=Fintype.card V→ Fintype.card V^2<50*edges G S):Coherent G:=by
 intro A B m k hab hu am bk mp kp
 have n:=card_union_of_disjoint hab;rw[hu,card_univ]at n
 obtain ⟨X,xa,xm,gx⟩:=exactSmall G A m am (localH A (by omega))
 obtain ⟨Y,yb,yk,gy⟩:=exactSmall G B k bk (localH B (by omega))
 let U:=A\X;let W:=B\Y
 have dx:Disjoint X U:=Finset.disjoint_sdiff
 have dy:Disjoint Y W:=Finset.disjoint_sdiff
 have ux:X∪U=A:=Finset.union_sdiff_of_subset xa
 have uy:Y∪W=B:=Finset.union_sdiff_of_subset yb
 have sx:X.card=U.card:=by dsimp only[U];rw[card_sdiff_of_subset xa];omega
 have sy:Y.card=W.card:=by dsimp only[W];rw[card_sdiff_of_subset yb];omega
 have sep(c d:ℕ):¬Cheap G A B X U Y W c d:=by
  intro low;obtain ⟨S,sz,le⟩:=gl A B X U Y W hab hu dx ux sx dy uy sy gx gy c d low
  exact (not_lt_of_ge le) (bad S sz)
 have whole:cross G X Y+cross G X W+(cross G U Y+cross G U W)=cross G A B:=by rw[←ux,←uy,crossL G _ _ _ dx,crossR G _ _ _ dy,crossR G _ _ _ dy]
 have basic:A.card*B.card<25*cross G X Y:=lt_of_not_ge fun contrary=>sep 0 0 (Or.inl contrary)
 refine ⟨by omega,?_,X,xa,xm,gx,Y,yb,yk,gy,sep⟩
 intro c d
 have h:4*(A.card*B.card)<25*(dev G A A c+dev G B B d)+50*(cross G X Y+cross G U W):=lt_of_not_ge fun b=>sep c d (Or.inr (Or.inl b))
 have k':4*(A.card*B.card)<25*(dev G A A c+dev G B B d)+50*(cross G X W+cross G U Y):=lt_of_not_ge fun b=>sep c d (Or.inr (Or.inr b))
 omega
end ErdosCutAssembly25

namespace ErdosCeilHalf25
open Finset SimpleGraph ErdosRegularCut25
variable {V:Type}[DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
theorem cheap(A X:Finset V)(k:ℕ)(sz:A.card=2*k+1)(xa:X⊆A)(xs:X.card=k)
 (tf:∀{a b c:V},G.Adj a b → G.Adj b c → G.Adj a c → False):
 ∃Z⊆A,Z.card=k+1 ∧ edges G Z≤ edges G X+k/2:=by
 classical
 let U:=A\X
 have ux:Disjoint X U:=Finset.disjoint_sdiff
 have card:U.card=k+1:=by rw[show U=A\X from rfl,card_sdiff_of_subset xa,sz,xs];omega
 have ins(v)(vU:v∈U)(cheapv:2*on G X v≤ k):∃Z⊆A,Z.card=k+1 ∧ edges G Z≤ edges G X+k/2:=by
  have va:v∈A:=(mem_sdiff.mp vU).1
  have vx:v∉X:=(mem_sdiff.mp vU).2
  have d:Disjoint X {v}:=by simpa using vx
  refine ⟨X∪{v},union_subset xa (singleton_subset_iff.mpr va),by rw[card_union_of_disjoint d,card_singleton,xs],?_⟩
  have loop:on G {v} v=0:=by simp [on]
  have z:=twice G {v};simp only[cross,sum_singleton,loop]at z
  have c:cross G X {v}=on G X v:=by rw[crossComm];simp [cross]
  rw[splitEdges G X {v} d,c];omega
 by_cases yes:∃p∈U,∃q∈U,G.Adj p q
 · obtain ⟨p,hp,q,hq,pq⟩:=yes
   have d:Disjoint (X.filter (G.Adj p)) (X.filter (G.Adj q)):=Finset.disjoint_left.mpr fun t ph qh=>tf pq (mem_filter.mp qh).2 (mem_filter.mp ph).2
   have sum:=card_le_card (Finset.union_subset (filter_subset (G.Adj p) X) (filter_subset (G.Adj q) X))
   rw[card_union_of_disjoint d,xs]at sum
   change on G X p+on G X q≤ k at sum
   by_cases sc:2*on G X p≤ k
   · exact ins p hp sc
   · exact ins q hq (by omega)
 · refine ⟨U,sdiff_subset,card,?_⟩
   have zero:cross G U U=0:=by
    apply Finset.sum_eq_zero;intro p ph
    apply Finset.card_eq_zero.mpr;apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q qh;exact yes ⟨p,ph,q,(mem_filter.mp qh).1,(mem_filter.mp qh).2⟩
   have z:=twice G U;omega
end ErdosCeilHalf25

namespace ErdosDiameterCuts25
open Finset SimpleGraph ErdosRegularCut25
variable {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
theorem covered(A B:Finset V)(dis:Disjoint A B)(full:A∪B=univ)
 (diam:∀u v:V,u≠v→¬G.Adj u v→∃z,G.Adj u z ∧ G.Adj v z):
 (∀u∈A,0< on G B u) ∨ (∀v∈B,0< on G A v):=by
 classical
 by_cases done:∀u∈A,0< on G B u
 · exact Or.inl done
 · right;push Not at done;obtain ⟨u,ua,uz⟩:=done
   have un(z)(hb:z∈B):¬G.Adj u z:=by
    intro ed;have p:0< on G B u:=card_pos.mpr ⟨z,mem_filter.mpr ⟨hb,ed⟩⟩;omega
   intro v vb;have ne:u≠v:=fun e=>Finset.disjoint_left.mp dis ua (e ▸ vb)
   obtain ⟨z,uz',vz⟩:=diam u v ne (un v vb)
   have whole:z∈A∪B:=full ▸ mem_univ z
   rcases mem_union.mp whole with za|zb
   · exact card_pos.mpr ⟨z,mem_filter.mpr ⟨za,vz⟩⟩
   · exact (un z zb uz').elim
omit [Fintype V] [DecidableEq V] in
theorem many(A B:Finset V)(hit:∀u∈A,0< on G B u):A.card≤ cross G A B:=by
 calc _=∑_∈A,(1:ℕ):=by simp
      _≤_:=sum_le_sum fun u hu=>hit u hu
theorem minle(A B:Finset V)(dis:Disjoint A B)(full:A∪B=univ)(diam:∀u v:V,u≠v→¬G.Adj u v→∃z,G.Adj u z ∧ G.Adj v z):min A.card B.card≤ cross G A B:=by
 rcases covered G A B dis full diam with a|b
 · exact (min_le_left ..).trans (many G A B a)
 · rw[crossComm];exact (min_le_right ..).trans (many G B A b)
end ErdosDiameterCuts25

namespace ErdosCutOmissions25
open Finset SimpleGraph ErdosRegularCut25 ErdosDiameterCuts25
variable {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
theorem bound(A B X Y:Finset V)(k:ℕ)(xa:X⊆A)(yb:Y⊆B)(left:k+X.card≤ A.card)(right:k+Y.card≤ B.card)
 (d:Disjoint A B)(full:A∪B=univ)(diam:∀u v:V,u≠v → ¬G.Adj u v → ∃z,G.Adj u z ∧ G.Adj v z):
 cross G X Y+k≤ cross G A B:=by
 have side(P Q U W:Finset V)(inc:U⊆P)(inn:W⊆Q)(om:k+U.card≤ P.card)(hit:∀u∈P,0< on G Q u):
   cross G U W+k≤ cross G P Q:=by
  have h:=many G (P\U) Q (fun u hu=>hit u (mem_sdiff.mp hu).1)
  have old:=crossL G U (P\U) Q Finset.disjoint_sdiff
  rw[Finset.union_sdiff_of_subset inc]at old
  rw[card_sdiff_of_subset inc]at h
  have mm:=mono G U U W Q Subset.rfl inn;omega
 rcases covered G A B d full diam with l|r
 · exact side A B X Y xa yb left l
 · rw[crossComm G X Y,crossComm G A B];exact side B A Y X yb xa right r
end ErdosCutOmissions25

namespace ErdosUniformCut25
open Finset SimpleGraph ErdosRegularCut25
variable {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
def SparseProper:Prop:=∀R:Finset V,R.card< Fintype.card V → ∃S⊆R,2*S.card+1≥ R.card ∧ 50*edges G S≤ R.card^2
private theorem choose(P:Finset V)(small:P.card< Fintype.card V)(localH:SparseProper G):∃X⊆P,X.card=P.card/2 ∧ 50*edges G X≤ P.card^2:=by
 obtain ⟨S,inc,large,good⟩:=localH P small
 obtain ⟨X,xs,xm⟩:=Finset.exists_subset_card_eq (s:=S) (show P.card/2≤ S.card from by omega)
 exact ⟨X,xs.trans inc,xm,(Nat.mul_le_mul_left 50 (edgesMono G X S xs)).trans good⟩
theorem ordered(A B:Finset V)(d:Disjoint A B)(full:A∪B=univ)(ap:0< A.card)(ab:A.card≤ B.card)
 (even:Even (Fintype.card V))(localH:SparseProper G)
 (bad:∀S:Finset V,2*S.card=Fintype.card V → Fintype.card V^2<50*edges G S)
 (diam:∀u v:V,u≠v → ¬G.Adj u v → ∃z,G.Adj u z ∧ G.Adj v z)
 (tf:∀{a b c:V},G.Adj a b → G.Adj b c → G.Adj a c → False):
 let k:=A.card/2
 let toll:=if A.card%2=0 then 0 else k/2
 A.card*B.card+25*(k-toll)<25*cross G A B:=by
 dsimp only
 have n:=card_union_of_disjoint d;rw[full,card_univ]at n
 obtain ⟨m,hm⟩:=even
 obtain ⟨X,xa,xs,xc⟩:=choose G A (by omega) localH
 obtain ⟨Y,yb,ys,yc⟩:=choose G B (by omega) localH
 let k:=A.card/2;let pay:=if A.card%2=0 then 0 else k/2
 have ext':∃Z⊆A,Z.card=A.card-k ∧ 50*edges G Z≤ A.card^2+50*pay:=by
  by_cases e:A.card%2=0
  · refine ⟨X,xa,by dsimp only[k];omega,?_⟩;simpa only[pay,if_pos e,mul_zero,add_zero]using xc
  · obtain ⟨Z,za,zs,cheap⟩:=ErdosCeilHalf25.cheap G A X k (by dsimp only[k];omega) xa xs tf
    refine ⟨Z,za,by dsimp only[k]at *;omega,?_⟩
    have mul:=Nat.mul_le_mul_left 50 cheap;rw[mul_add]at mul
    simpa only[pay,if_neg e]using mul.trans (Nat.add_le_add_right xc _)
 obtain ⟨Z,za,zs,zc⟩:=ext'
 have kleft:k+Z.card≤ A.card:=by dsimp only[k] at *;omega
 have kright:k+Y.card≤ B.card:=by dsimp only[k] at *;omega
 have spare:=ErdosCutOmissions25.bound G A B Z Y k za yb kleft kright d full diam
 have dd:=d.mono za yb
 have big:=bad (Z∪Y) (by rw[card_union_of_disjoint dd,zs,ys];dsimp only[k];omega)
 rw[splitEdges G Z Y dd]at big
 have power:Fintype.card V^2=A.card^2+B.card^2+2*(A.card*B.card):=by rw[n];ring
 rw[power]at big
 have pp:pay≤ k:=by dsimp only[pay];split_ifs <;> omega
 change A.card*B.card+25*(k-pay)<25*cross G A B
 omega
theorem allCuts(A B:Finset V)(d:Disjoint A B)(full:A∪B=univ)(ap:0< A.card)(bp:0< B.card)
 (even:Even (Fintype.card V))(localH:SparseProper G)
 (bad:∀S:Finset V,2*S.card=Fintype.card V → Fintype.card V^2<50*edges G S)
 (diam:∀u v:V,u≠v → ¬G.Adj u v → ∃z,G.Adj u z ∧ G.Adj v z)
 (tf:∀{a b c:V},G.Adj a b → G.Adj b c → G.Adj a c → False):A.card*B.card<25*cross G A B:=by
 rcases le_total A.card B.card with h|h
 · have m:=ordered G A B d full ap h even localH bad diam tf;dsimp only at m;omega
 · have m:=ordered G B A d.symm (union_comm B A ▸ full) bp h even localH bad diam tf
   dsimp only at m;rw[crossComm G B A,mul_comm B.card A.card]at m;omega
end ErdosUniformCut25
end Erdos128CorrelatedCuts25
open Finset Erdos128CorrelatedCuts25
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R4_H2_R2.H1 := by
 intro V inst de G rel tf even diam localH bad
 have h : ErdosCutAssembly25.Coherent G := ErdosCutAssembly25.cohere G (ErdosCutAssembly25.glue G) localH bad
 constructor
 · intro A B m k dis eq ma kb mp kp
   have c := h A B m k dis eq ma kb mp kp
   exact ⟨c.1,c.2.1⟩
 · intro A B dis eq aa bb
   exact ErdosUniformCut25.ordered G A B dis eq aa bb even localH bad diam (fun x y z => OMA.R_Erdos128_erdos_128_R4.not_adj_of_cliqueFree_three tf x y z)
