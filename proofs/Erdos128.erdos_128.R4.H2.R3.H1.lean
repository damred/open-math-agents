import OMAReductions.R_Erdos128_erdos_128_R4_H2_R3
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
/-! # Refilling sparse halves outside a vertex cut

Proves the universal finite graph/vertex separator profile in H1. Adjacent
vertices on either shore have disjoint neighbourhoods. Diameter two provides
four different separating vertices for the four cross pairs of two edges.
Use a cheap floor or ceiling half on each shore, add the missing vertices on
the smaller shore, and bound the induced edges exactly. This proof assumes
neither regularity nor spectral bounds. Credit to @iskamag for the induced
degree-sum identity as used by @faddat in the merged R4. -/
-- Credit: @damred
namespace Erdos128SeparatedHalves25

namespace ErdosRegularCut25
open Finset SimpleGraph
variable {V:Type}[DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
noncomputable def edges(A:Finset V):ℕ:=(G.induce (A:Set V)).edgeSet.ncard
def on(A:Finset V)(x:V):ℕ:=(A.filter (G.Adj x)).card
def cross(A B:Finset V):ℕ:=∑x∈A,on G B x
def dev(A T:Finset V)(c:ℕ):ℕ:=∑x∈T,Nat.dist (on G A x) c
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
end ErdosRegularCut25
namespace ErdosUniformCut25
open Finset SimpleGraph ErdosRegularCut25
variable {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
def SparseProper:Prop:=∀R:Finset V,R.card< Fintype.card V → ∃T⊆R,2*T.card+1≥ R.card ∧ 50*edges G T≤ R.card^2
end ErdosUniformCut25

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


namespace ErdosSeparatorBasics25
open Finset SimpleGraph ErdosRegularCut25 ErdosUniformCut25
variable {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
def SparseBad:Prop:=∀T:Finset V,2*T.card=Fintype.card V → Fintype.card V^2<50*edges G T
def Apart(A B:Finset V):Prop:=∀u∈A,∀v∈B,¬G.Adj u v
omit [Fintype V] [DecidableEq V] in
theorem zero(A B:Finset V)(no:Apart G A B):cross G A B=0:=by
 apply sum_eq_zero;intro u au;apply card_eq_zero.mpr;apply eq_empty_iff_forall_notMem.mpr
 intro v hv;exact no u au v (mem_filter.mp hv).1 (mem_filter.mp hv).2
end ErdosSeparatorBasics25


namespace ErdosSeparatorGeometry25
open Finset SimpleGraph ErdosRegularCut25 ErdosSeparatorBasics25
variable {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
abbrev TF:Prop:=∀{x y z:V},G.Adj x y → G.Adj y z → G.Adj x z → False
abbrev D2:Prop:=∀x y:V,x≠y → ¬G.Adj x y → ∃z,G.Adj x z ∧ G.Adj y z
theorem inside(A B S:Finset V)(x:V)(ax:x∈A)(all:A∪(B∪S)=univ)(no:Apart G A B):
 univ.filter (G.Adj x)⊆A∪S:=by
 intro v hv;have vU:v∈A∪(B∪S):=all ▸ mem_univ v
 rcases mem_union.mp vU with va|vbs
 · exact mem_union_left _ va
 rcases mem_union.mp vbs with vb|vs
 · exact False.elim (no x ax v vb (mem_filter.mp hv).2)
 · exact mem_union_right _ vs
theorem internal(A B S:Finset V)(ap:0< A.card)(all:A∪(B∪S)=univ)(no:Apart G A B)
 (high:∀x:V,S.card< on G univ x):∃u∈A,∃v∈A,G.Adj u v:=by
 obtain ⟨u,au⟩:=card_pos.mp ap
 by_contra! h
 have inc:univ.filter (G.Adj u)⊆S:=by
  intro v hv;rcases mem_union.mp (inside G A B S u au all no hv) with a|s
  · exact False.elim (h u au v a (mem_filter.mp hv).2)
  · exact s
 exact (not_le_of_gt (high u)) (card_le_card inc)
theorem more(A B S:Finset V)(ap:0< A.card)(ds:Disjoint A S)(all:A∪(B∪S)=univ)(no:Apart G A B)
 (high:∀x:V,S.card< on G univ x)(tf:TF G):S.card< A.card:=by
 obtain ⟨u,au,v,av,uv⟩:=internal G A B S ap all no high
 have dis:Disjoint (univ.filter (G.Adj u)) (univ.filter (G.Adj v)):=disjoint_left.mpr fun w u' v'=>tf uv (mem_filter.mp v').2 (mem_filter.mp u').2
 have m:=card_le_card (union_subset (inside G A B S u au all no) (inside G A B S v av all no))
 rw[card_union_of_disjoint dis,card_union_of_disjoint ds]at m
 change on G univ u+on G univ v≤ A.card+S.card at m
 have hu:=high u;have hv:=high v;omega
theorem four(A B S:Finset V)(dap:Disjoint A B)(ap:0< A.card)(bp:0< B.card)
 (all:A∪(B∪S)=univ)(no:Apart G A B)(high:∀x:V,S.card< on G univ x)(tf:TF G)(dia:D2 G):4≤ S.card:=by
 have flip:B∪(A∪S)=univ:=by calc _=A∪(B∪S):=by ac_rfl
                                  _=univ:=all
 have no':Apart G B A:=fun v bv u au uv=>no u au v bv uv.symm
 obtain ⟨u,au,v,av,uv⟩:=internal G A B S ap all no high
 obtain ⟨w,bw,y,by',wy⟩:=internal G B A S bp flip no' high
 have joint(a)(aa:a∈A)(b)(bb:b∈B):∃z∈S,G.Adj a z ∧ G.Adj b z:=by
  have ne:a≠b:=fun e=>disjoint_left.mp dap aa (e ▸ bb)
  obtain ⟨z,az,bz⟩:=dia a b ne (no a aa b bb)
  obtain za|zs:=mem_union.mp (inside G A B S a aa all no (mem_filter.mpr ⟨mem_univ _,az⟩))
  · exact False.elim (no z za b bb bz.symm)
  · exact ⟨z,zs,az,bz⟩
 obtain ⟨p,ps,up,wp⟩:=joint u au w bw;obtain ⟨q,qs,uq,yq⟩:=joint u au y by'
 obtain ⟨r,rs,vr,wr⟩:=joint v av w bw;obtain ⟨t,ts,vt,yt⟩:=joint v av y by'
 have pq:p≠q:=by rintro rfl;exact tf wy yq wp
 have pr:p≠r:=by rintro rfl;exact tf uv vr up
 have pt:p≠t:=by rintro rfl;exact tf uv vt up
 have qr:q≠r:=by rintro rfl;exact tf uv vr uq
 have qt:q≠t:=by rintro rfl;exact tf uv vt uq
 have rt:r≠t:=by rintro rfl;exact tf wy yt wr
 have setsub:({p,q,r,t}:Finset V)⊆S:=by
  intro x hx
  simp only[mem_insert,mem_singleton]at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ps
  · exact qs
  · exact rs
  · exact ts
 have c:=card_le_card setsub
 simpa [pq,pr,pt,qr,qt,rt]using c
end ErdosSeparatorGeometry25


namespace ErdosSeparatedHalf25
open Finset SimpleGraph ErdosRegularCut25 ErdosUniformCut25
variable {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
theorem half(P:Finset V)(small:P.card< Fintype.card V)(localH:SparseProper G)
 (tf:∀{a b c:V},G.Adj a b → G.Adj b c → G.Adj a c → False)(up:Bool):
 ∃X⊆P,2*X.card+P.card%2=P.card+2*(if up then P.card%2 else 0) ∧
 200*edges G X≤4*P.card^2+50*(if up then P.card%2 else 0)*P.card:=by
 obtain ⟨S,ss,sz,sc⟩:=localH P small
 obtain ⟨X,xs,xm⟩:=Finset.exists_subset_card_eq (s:=S) (show P.card/2≤ S.card from by omega)
 have xc:50*edges G X≤ P.card^2:=(Nat.mul_le_mul_left 50 (edgesMono G X S xs)).trans sc
 by_cases h:up=true ∧ P.card%2=1
 · obtain ⟨Z,zp,zm,zc⟩:=ErdosCeilHalf25.cheap G P X (P.card/2) (by omega) (xs.trans ss) xm tf
   rw[h.1,h.2];simp only[ite_true,mul_one]
   refine ⟨Z,zp,by omega,?_⟩
   omega
 · have e:(if up then P.card%2 else 0)=0:=by
    cases up with
    | false=>rfl
    | true=>exact (Nat.mod_two_eq_zero_or_one P.card).resolve_right (fun m=>h ⟨rfl,m⟩)
   rw[e];simp only[mul_zero,zero_mul,add_zero]
   exact ⟨X,xs.trans ss,by omega,by omega⟩
omit [Fintype V] in
theorem finiteCapacity(R:Finset V):2*edges G R+R.card≤ R.card^2:=by
 have q:∑p∈R,(on G R p+1)≤∑_∈R,R.card:=by
  apply sum_le_sum;intro p pr
  have din:Disjoint (R.filter (G.Adj p)) {p}:=by simp
  have inc:=card_le_card (union_subset (filter_subset (G.Adj p) R) (singleton_subset_iff.mpr pr))
  rw[card_union_of_disjoint din,card_singleton]at inc;exact inc
 rw[sum_add_distrib]at q;simp only[sum_const,nsmul_eq_mul,mul_one]at q
 rw[twice G R];simpa [cross,sq]using q
omit [Fintype V] in
theorem fill(P X:Finset V)(inc:X⊆P)(r:ℕ)(room:r+X.card≤ P.card):
 ∃Z⊆P,Z.card=X.card+r ∧ 2*edges G Z+r≤2*edges G X+2*r*X.card+r^2:=by
 obtain ⟨R,rr,rc⟩:=Finset.exists_subset_card_eq (s:=P\X) (show r≤(P\X).card from by rw[card_sdiff_of_subset inc];omega)
 have d:Disjoint X R:=Finset.disjoint_sdiff.mono_right rr
 have cap:=finiteCapacity G R;rw[rc]at cap
 have cr:cross G X R≤ X.card*r:=by
  calc _≤∑_∈X,R.card:=by apply sum_le_sum;intro v _;exact card_le_card (filter_subset _ _)
       _=X.card*r:=by simp [rc]
 refine ⟨X∪R,union_subset inc (rr.trans sdiff_subset),by rw[card_union_of_disjoint d,rc],?_⟩
 rw[splitEdges G X R d];nlinarith
end ErdosSeparatedHalf25


namespace ErdosSeparatorFillCosts25
theorem far(a b s x r α β i j z:ℝ)(pa:α=0 ∨ α=1)(pb:β=0 ∨ β=1)(ap:0≤ a)(sp:4≤ s)
 (xx:2*x=a+α)(rr:2*r=s-α+β)(xc:200*i≤4*a^2+50*α*a)(yc:200*j≤4*b^2)
 (refill:2*z+r≤2*i+2*r*x+r^2):
 400*(z+j)≤8*(a^2+b^2)+50*(2*a*s+s^2+2*a):=by
 have x':x=(a+α)/2:=by linarith
 have r':r=(s-α+β)/2:=by linarith
 rw[x',r']at refill
 rcases pa with h|h <;> rcases pb with g|g <;> subst α <;> subst β <;> nlinarith
theorem near(a b s x r α β i j z:ℝ)(pa:α=0 ∨ α=1)(pb:β=0 ∨ β=1)(ab:a≤ b)(sp:4≤ s)
 (xx:2*x=a+α)(rr:2*r=s-α-β)(xc:200*i≤4*a^2+50*α*a)(yc:200*j≤4*b^2+50*β*b)
 (refill:2*z+r≤2*i+2*r*x+r^2):
 400*(z+j)≤8*(a^2+b^2)+50*(2*a*s+s^2+2*(b-a)):=by
 have x':x=(a+α)/2:=by linarith
 have r':r=(s-α-β)/2:=by linarith
 rw[x',r']at refill
 rcases pa with h|h <;> rcases pb with g|g <;> subst α <;> subst β <;> nlinarith
theorem budgetFar(a b s n:ℝ)(ap:0≤ a)(s4:4≤ s)(ns:n=a+b+s)(large:11*s≤ n)(far:2*a≤ b):
 8*(a^2+b^2)+50*(2*a*s+s^2+2*a)≤8*n^2:=by
 rw[ns]
 have g:16*b-106*s≥0:=by linarith
 nlinarith [mul_nonneg ap g,mul_nonneg (show 0≤ s by linarith) (show 0≤2*b-3*a by linarith),
   mul_nonneg (show 0≤ s by linarith) (show 0≤ b-3*s by linarith),mul_nonneg ap (show 0≤ s-4 by linarith)]
theorem budgetNear(a b s n:ℝ)(ab:a≤ b)(s4:4≤ s)(ns:n=a+b+s)(large:11*s≤ n)(near:b≤2*a):
 8*(a^2+b^2)+50*(2*a*s+s^2+2*(b-a))≤8*n^2:=by
 rw[ns]
 have hs:=mul_nonneg (sub_nonneg.mpr ab) (show 0≤ s-4 by linarith)
 have hp:0≤ s:=by linarith
 by_cases big:5*s≤ a
 · nlinarith [mul_nonneg (show 0≤ a by linarith) (show 0≤ b-5*s by linarith),
    mul_nonneg (show 0≤ b by linarith) (show 0≤ a-5*s by linarith),
    mul_nonneg hp (show 0≤ a+11*b-42*s by linarith)]
 · nlinarith [mul_nonneg (show 0≤16*a-9*s by linarith) (show 0≤ a+b-10*s by linarith),
    mul_nonneg (show 0≤ a-3*s by linarith) (show 0≤5*s-a by linarith),mul_nonneg hp (show 0≤5*s-a by linarith),sq_nonneg s]
end ErdosSeparatorFillCosts25

namespace ErdosSeparatorFillNat25
open ErdosSeparatorFillCosts25
private theorem parity(k:ℕ):((k%2:ℕ):ℝ)=0 ∨ ((k%2:ℕ):ℝ)=1:=by
 rcases Nat.mod_two_eq_zero_or_one k with z|o
 · exact Or.inl (by rw[z];norm_num)
 · exact Or.inr (by rw[o];norm_num)
theorem sufficient(a b s n x y r i j z:ℕ)(ap:a≤ b)(sp:4≤ s)(ns:n=a+b+s)(large:11*s≤ n)
 (xsz:2*x=a+a%2)(mass:2*(x+y+r)=n)
 (ys:2*y+b%2=b+2*(if 2*a≤ b then 0 else b%2))
 (xc:200*i≤4*a^2+50*(a%2)*a)
 (yc:200*j≤4*b^2+50*(if 2*a≤ b then 0 else b%2)*b)
 (fc:2*z+r≤2*i+2*r*x+r^2):50*(z+j)≤ n^2:=by
 have x':2*(x:ℝ)=a+(a%2:ℕ):=by exact_mod_cast xsz
 have v:400*((z:ℝ)+j)≤8*(n:ℝ)^2:=by
  by_cases dis:2*a≤ b
  · rw[if_pos dis]at ys yc;simp only[mul_zero,zero_mul,add_zero]at ys yc
    have rr:2*r+(a%2)=s+(b%2):=by omega
    have er:2*(r:ℝ)+(a%2:ℕ)=s+(b%2:ℕ):=by exact_mod_cast rr
    exact (far (a:ℝ) b s x r (a%2:ℕ) (b%2:ℕ) i j z (parity a) (parity b) (by positivity)
      (by exact_mod_cast sp) x' (by linarith) (by exact_mod_cast xc) (by exact_mod_cast yc) (by exact_mod_cast fc)).trans
      (budgetFar a b s n (by positivity) (by exact_mod_cast sp) (by exact_mod_cast ns) (by exact_mod_cast large) (by exact_mod_cast dis))
  · rw[if_neg dis]at ys yc
    have rr:2*r+(a%2)+(b%2)=s:=by omega
    have er:2*(r:ℝ)+(a%2:ℕ)+(b%2:ℕ)=s:=by exact_mod_cast rr
    have op:b≤2*a:=by omega
    exact (near (a:ℝ) b s x r (a%2:ℕ) (b%2:ℕ) i j z (parity a) (parity b) (by exact_mod_cast ap)
      (by exact_mod_cast sp) x' (by linarith) (by exact_mod_cast xc) (by exact_mod_cast yc) (by exact_mod_cast fc)).trans
      (budgetNear a b s n (by exact_mod_cast ap) (by exact_mod_cast sp) (by exact_mod_cast ns) (by exact_mod_cast large) (by exact_mod_cast op))
 have q:50*((z:ℝ)+j)≤(n:ℝ)^2:=by linarith
 exact_mod_cast q
end ErdosSeparatorFillNat25


namespace ErdosSeparatorGlue25
open Finset SimpleGraph ErdosRegularCut25 ErdosUniformCut25 ErdosSeparatorBasics25 ErdosSeparatorGeometry25
variable {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
theorem build(A B S:Finset V)(da:Disjoint A (B∪S))(d:Disjoint B S)(all:A∪(B∪S)=univ)
 (as':S.card< A.card)(ab:A.card≤ B.card)(four:4≤ S.card)(large:11*S.card≤ Fintype.card V)
 (ev:Even (Fintype.card V))(lc:SparseProper G)(no:Apart G A B)(tf:TF G):
 ∃T:Finset V,2*T.card=Fintype.card V ∧ 50*edges G T≤ Fintype.card V^2:=by
 have n:=card_union_of_disjoint da;rw[all,card_univ,card_union_of_disjoint d]at n
 obtain ⟨k,km⟩:=ev
 obtain ⟨X,xa,xs,xc⟩:=ErdosSeparatedHalf25.half G A (by omega) lc tf true
 simp only[ite_true]at xs xc
 obtain ⟨Y,yb,ys,yc⟩:=ErdosSeparatedHalf25.half G B (by omega) lc tf (decide (¬ 2*A.card≤ B.card))
 have yjump:(if decide (¬ 2*A.card≤ B.card)=true then B.card%2 else 0)=(if 2*A.card≤ B.card then 0 else B.card%2):=by
  by_cases h:2*A.card≤ B.card <;> simp [h]
 rw[yjump]at ys yc
 have small:X.card+Y.card≤ k:=by split_ifs at ys <;> omega
 let r:=k-(X.card+Y.card)
 have rm:r+X.card≤ A.card:=by dsimp only[r];split_ifs at ys <;> omega
 obtain ⟨Z,za,zm,zc⟩:=ErdosSeparatedHalf25.fill G A X xa r rm
 have dz:Disjoint Z Y:=(da.mono_right subset_union_left).mono za yb
 have no':Apart G Z Y:=fun u zu v yv=>no u (za zu) v (yb yv)
 have fm:2*(X.card+Y.card+r)=Fintype.card V:=by dsimp only[r];omega
 refine ⟨Z∪Y,by rw[card_union_of_disjoint dz,zm];omega,?_⟩
 rw[splitEdges G Z Y dz,zero G Z Y no',add_zero]
 exact ErdosSeparatorFillNat25.sufficient A.card B.card S.card (Fintype.card V) X.card Y.card r (edges G X) (edges G Y) (edges G Z)
   ab four (by omega) large (by omega) fm ys xc yc zc
theorem smallIsDegreeCut(A B S:Finset V)(da:Disjoint A (B∪S))(db:Disjoint B S)(all:A∪(B∪S)=univ)
 (ap:0< A.card)(bp:0< B.card)(no:Apart G A B)(ev:Even (Fintype.card V))(lc:SparseProper G)(bad:SparseBad G)
 (tf:TF G)(dia:D2 G):Fintype.card V<11*S.card ∨ ∃x:V,on G univ x≤ S.card:=by
 by_cases low:∃x:V,on G univ x≤ S.card
 · exact Or.inr low
 apply Or.inl;by_contra! large
 have high:∀x:V,S.card< on G univ x:=by simpa only[not_exists,not_le]using low
 have dab:Disjoint A B:=da.mono_right subset_union_left
 have ds:Disjoint A S:=da.mono_right subset_union_right
 have four:=ErdosSeparatorGeometry25.four G A B S dab ap bp all no high tf dia
 have get:∃T:Finset V,2*T.card=Fintype.card V ∧ 50*edges G T≤ Fintype.card V^2:=by
  rcases le_total A.card B.card with h|h
  · exact build G A B S da db all (more G A B S ap ds all no high tf) h four large ev lc no tf
  · have b1:Disjoint B (A∪S):=by rw[disjoint_union_right];exact ⟨dab.symm,db⟩
    have flip:B∪(A∪S)=univ:=by calc _=A∪(B∪S):=by ac_rfl
                                     _=univ:=all
    have no':Apart G B A:=fun v bv u au uv=>no u au v bv uv.symm
    exact build G B A S b1 ds flip (more G B A S bp db flip no' high tf) h four large ev lc no' tf
 obtain ⟨T,tm,tc⟩:=get;exact (not_le_of_gt (bad T tm)) tc
theorem linear(A B S:Finset V)(da:Disjoint A (B∪S))(db:Disjoint B S)(all:A∪(B∪S)=univ)
 (ap:0< A.card)(bp:0< B.card)(no:Apart G A B)(ev:Even (Fintype.card V))(lc:SparseProper G)(bad:SparseBad G)
 (tf:TF G)(dia:D2 G)(md:∀x:V,2*(Fintype.card V)<25*on G univ x):2*(Fintype.card V)<25*S.card:=by
 rcases smallIsDegreeCut G A B S da db all ap bp no ev lc bad tf dia with big|⟨u,du⟩
 · omega
 · have m:=md u;omega
end ErdosSeparatorGlue25
end Erdos128SeparatedHalves25
open Erdos128SeparatedHalves25 Finset
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R4_H2_R3.H1 := by
 intro V inst de G rel tri ev lc dia md bad A B S da db all ap bp no
 have tf:ErdosSeparatorGeometry25.TF G:=fun {a b c} ab bc ac=>OMA.R_Erdos128_erdos_128_R4.not_adj_of_cliqueFree_three tri ab bc ac
 exact ⟨ErdosSeparatorGlue25.linear G A B S da db all ap bp no ev lc bad tf dia md,
  ErdosSeparatorGlue25.smallIsDegreeCut G A B S da db all ap bp no ev lc bad tf dia⟩
