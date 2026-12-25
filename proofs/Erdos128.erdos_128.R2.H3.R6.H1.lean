import OMAReductions.R_Erdos128_erdos_128_R2_H3_R6
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sharp sparse halves of the thirteen-site Ramsey graph under a one-third independence cap

This gives 3/169, not just 1/50, for **arbitrary nonnegative real fibre capacities**.
The 26 six-arcs in the two cyclic orderings split the simplex into two exhaustive
cases. Each finite certificate is a positive combination of legal exact-half
pivots plus nonnegative quota products and actual squares; all coefficients
and the 52 relabellings are checked inside the Lean kernel. The coefficient
identity in the central case is exactly zero in all 91 monomials. This is a
weighted host theorem, not unrestricted Erdős #128 or a prize claim.
-/
-- Proof of Erdos128.erdos_128.R2.H3.R6.H1
-- Credit: @damred

namespace Erdos128Ramsey169
section

namespace H14Moment
open Finset
variable {n:ℕ}
abbrev Vec (n:ℕ):=Fin n→ℤ
abbrev Mat (n:ℕ):=Fin n→ Fin n→ℤ
def lval (a:Vec n)(w:Fin n→ℝ):ℝ:=∑i,(a i:ℝ)*w i
def qval (A:Mat n)(w:Fin n→ℝ):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
def out (a b:Vec n):Mat n:=fun i j=>a i*b j
def sym (a b:Vec n):Mat n:=fun i j=>a i*b j+a j*b i
theorem valAdd (A B:Mat n)(w:Fin n→ℝ):
 qval (fun i j=>A i j+B i j) w=qval A w+qval B w:=by
 simp [qval,add_mul,sum_add_distrib]
theorem valScale (a:ℤ)(A:Mat n)(w:Fin n→ℝ):
 qval (fun i j=>a*A i j) w=(a:ℝ)*qval A w:=by
 simp only [qval,Int.cast_mul,Finset.mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem valOut (a b:Vec n)(w:Fin n→ℝ):qval (out a b) w=lval a w*lval b w:=by
 unfold qval out lval
 rw[Finset.sum_mul]
 apply sum_congr rfl;intro i _;rw[Finset.mul_sum];apply sum_congr rfl;intro j _;push_cast;ring
theorem valSym (a b:Vec n)(w:Fin n→ℝ):
 qval (sym a b) w=2*lval a w*lval b w:=by
 have h:sym a b=fun i j=>out a b i j+out b a i j:=by funext i j;simp [out,sym,mul_comm]
 rw[h,valAdd,valOut,valOut];ring
theorem valMono (A B:Mat n)(w:Fin n→ℝ)(h:∀i j,A i j≤ B i j)(hw:∀i,0≤ w i):
 qval A w≤ qval B w:=by
 apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h i j) (hw i)) (hw j)
def lsum {K:Type} (t:List K)(g:K→ Vec n):Vec n:=fun i=>(t.map (fun k=>g k i)).sum
def qsum {K:Type} (t:List K)(g:K→ Mat n):Mat n:=fun i j=>(t.map (fun k=>g k i j)).sum
theorem qsumEval {K:Type}(t:List K)(g:K→ Mat n)(w:Fin n→ℝ):
 qval (qsum t g) w=(t.map fun k=>qval (g k) w).sum:=by
 induction t with
 | nil =>simp [qsum,qval]
 | cons x t ih =>
   have h:qsum (x::t) g=fun i j=>g x i j+qsum t g i j:=by rfl
   rw[h,valAdd,ih];rfl
theorem lsumEval {K:Type}(t:List K)(g:K→ Vec n)(w:Fin n→ℝ):
 lval (lsum t g) w=(t.map fun k=>lval (g k) w).sum:=by
 induction t with
 | nil =>simp [lsum,lval]
 | cons x t ih =>
   have h:lval (lsum (x::t) g) w=lval (g x) w+lval (lsum t g) w:=by
    simp [lsum,lval,add_mul,sum_add_distrib]
   rw[h,ih];rfl
theorem capProof (D:ℕ)(d0:0<D)(S U:Vec n)(w:Fin n→ℝ)(hw:∀i,0≤ w i)
 (U0:0≤ lval U w)(h:∀i,2*((D:ℤ)*S i+U i)≤ D):
 2*lval S w ≤ ∑i,w i:=by
 have pt(i):2*((D:ℝ)*(S i:ℝ)+U i)*w i≤(D:ℝ)*w i:=by
  apply mul_le_mul_of_nonneg_right _ (hw i);exact_mod_cast h i
 have su:=sum_le_sum (s:=univ) (fun i _=>pt i)
 have eq: (∑i,2*((D:ℝ)*(S i:ℝ)+U i)*w i)=2*D*lval S w+2*lval U w:=by
  simp only [lval,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
 rw[eq,←mul_sum] at su
 have pos:0<(D:ℝ):=by exact_mod_cast d0
 by_contra! bad;nlinarith [mul_pos pos (sub_pos.mpr bad)]
end H14Moment
end

section
namespace H14Moment
open Finset
variable {n:ℕ}
abbrev Wt (n:ℕ):=Fin n→ℝ
def form (A:Mat n)(x y:Wt n):ℝ:=∑i,∑j,(A i j:ℝ)*x i*y j
def dotA (A:Mat n)(k:Fin n)(x:Wt n):ℝ:=∑j,(A k j:ℝ)*x j
def spike (k:Fin n)(t:ℝ):Wt n:=fun i=>if i=k then t else 0
theorem formSwap (A:Mat n)(s:∀i j,A i j=A j i)(x y:Wt n):form A x y=form A y x:=by
 unfold form;rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw[s j i];ring
theorem formAddL (A:Mat n)(x y z:Wt n):form A (fun i=>x i+y i) z=form A x z+form A y z:=by
 simp [form,mul_add,add_mul,sum_add_distrib]
theorem formAddR (A:Mat n)(x y z:Wt n):form A x (fun i=>y i+z i)=form A x y+form A x z:=by
 simp [form,mul_add,sum_add_distrib]
theorem formSpike (A:Mat n)(k:Fin n)(t:ℝ)(y:Wt n):form A (spike k t) y=t*dotA A k y:=by
 unfold form spike dotA
 rw[Finset.sum_eq_single k]
 · simp only[ite_true,mul_sum];apply sum_congr rfl;intro j _;ring
 · intro i _ ne;simp [ne]
 · simp
theorem dotSpike (A:Mat n)(k:Fin n)(t:ℝ):dotA A k (spike k t)=(A k k:ℝ)*t:=by
 simp [dotA,spike,mul_ite]
theorem quadraticFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(kk:A k k=0)(t:ℝ)(x:Wt n):
 qval A (fun i=>x i+spike k t i)=qval A x+2*t*dotA A k x:=by
 change form A (fun i=>x i+spike k t i) (fun i=>x i+spike k t i)=form A x x+_
 rw[formAddL,formAddR,formAddR,formSwap A sy x (spike k t),formSpike,formSpike,dotSpike,kk]
 simp;ring
def indicator (S:Finset (Fin n)):Vec n:=fun i=>if i∈S then 1 else 0
def restrict (S:Finset (Fin n))(w:Wt n):Wt n:=fun i=>if i∈S then w i else 0
lemma indicatorL (S:Finset (Fin n))(w:Wt n):
 lval (indicator S) w=∑i,restrict S w i:=by simp [lval,indicator,restrict,ite_mul]
def masked (A:Mat n)(S:Finset (Fin n)):Mat n:=fun i j=>if i∈S ∧ j∈S then A i j else 0
lemma maskQ (A:Mat n)(S:Finset (Fin n))(w:Wt n):qval (masked A S) w=qval A (restrict S w):=by
 unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 by_cases a:i∈S <;> by_cases b:j∈S <;> simp [masked,restrict,a,b]
def nbrMask (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Vec n:=fun j=>if j∈S then A k j else 0
lemma nbrL (A:Mat n)(k:Fin n)(S:Finset (Fin n))(w:Wt n):
 lval (nbrMask A k S) w=dotA A k (restrict S w):=by
 unfold lval dotA;apply sum_congr rfl;intro j _;by_cases b:j∈S <;> simp [nbrMask,restrict,b]
def cand (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Mat n:=
 fun i j=> 2*masked A S i j+sym (fun _=>1) (nbrMask A k S) i j+(-2)*sym (indicator S) (nbrMask A k S) i j
noncomputable def fillWeight (k:Fin n)(S:Finset (Fin n))(w:Wt n):Wt n:=
 fun i=>restrict S w i+spike k ((∑j,w j)/2-lval (indicator S) w) i
theorem costFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(hkk:A k k=0)(S:Finset (Fin n))(w:Wt n):
 qval (cand A k S) w=2*qval A (fillWeight k S w):=by
 unfold cand fillWeight
 rw[valAdd,valAdd,valScale,valScale,valSym,valSym,maskQ,nbrL,quadraticFill A sy k hkk]
 simp only[lval,Int.cast_one,one_mul,Int.cast_ofNat,Int.cast_neg];ring
theorem capsFill (k:Fin n)(S:Finset (Fin n))(notin:k∉S)(w:Wt n)(w0:∀i,0≤ w i)
 (lo:2*lval (indicator S) w≤∑i,w i)(hi:(∑i,w i)≤2*(lval (indicator S) w+w k)):
 (∀i,0≤ fillWeight k S w i ∧ fillWeight k S w i≤ w i) ∧ (∑i,fillWeight k S w i)=(∑i,w i)/2:=by
 constructor
 · intro i;by_cases e:i=k
   · subst i;simp [fillWeight,restrict,spike,notin];constructor <;> linarith
   · by_cases s:i∈S <;> simp [fillWeight,restrict,spike,e,s,w0]
 · simp only[fillWeight,sum_add_distrib,spike,Finset.sum_ite_eq',Finset.mem_univ,if_true]
   rw[←indicatorL];ring
end H14Moment
end

section
namespace H14Moment
open Finset
variable {n:ℕ}
abbrev totalW (w:Wt n):ℝ:=∑i,w i
def normMat (n:ℕ):Mat n:=fun _ _=>1
theorem valNorm (w:Wt n):qval (normMat n) w=(totalW w)^2:=by
 have eq:normMat n=out (fun _=>1) (fun _=>1):=by funext i j;rfl
 rw[eq,valOut];simp [lval,pow_two]
theorem cubeContradiction {g:Vec n}(w:Wt n)(hw:∀i,0≤ w i)(pos:0<lval g w)(neg:∀i,g i≤0):False:=by
 have h:lval g w≤0:=by apply sum_nonpos;intro i _;exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg i) (hw i)
 exact (not_lt_of_ge h) pos
structure Pivot (n:ℕ) where
 s:Finset (Fin n)
 k:Fin n
 m:ℕ
def feasible (w:Wt n)(p:Pivot n):Prop:=p.k∉p.s ∧ 2*lval (indicator p.s) w≤ totalW w ∧ totalW w≤2*(lval (indicator p.s) w + w p.k)
def folded (A:Mat n)(l:List (Pivot n))(P:Mat n):Mat n:=fun i j=>qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v) i j+P i j
theorem pivSum (A:Mat n)(w:Wt n)(l:List (Pivot n)):
 qval (qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v)) w=
 (l.map fun p=>(p.m:ℝ)*qval (cand A p.k p.s) w).sum:=by
 rw[qsumEval];congr 1;apply List.map_congr_left;intro p _;rw[valScale];norm_cast
lemma sumBelow (F:Pivot n→ℝ)(l:List (Pivot n))(t:ℝ)
 (ne:l≠[])(mp:∀p∈l,0<p.m)(hs:∀p∈l,t<F p):
 ((l.map Pivot.m).sum:ℝ)*t < (l.map (fun p=>(p.m:ℝ)*F p)).sum:=by
 induction l with
 | nil =>exact False.elim (ne rfl)
 | cons p l ih =>
  have hp:(p.m:ℝ)*t<p.m*F p:=mul_lt_mul_of_pos_left (hs p (by simp)) (by exact_mod_cast mp p (by simp))
  cases l with
  | nil =>simpa using hp
  | cons q l =>
    have tail:=ih (by simp) (fun x mem=>mp x (List.mem_cons_of_mem _ mem)) (fun x mem=>hs x (List.mem_cons_of_mem _ mem))
    simp only[List.map_cons,List.sum_cons,Nat.cast_add]at *;nlinarith
theorem leafSound (A:Mat n)(symm:∀i j,A i j=A j i)(loop:∀i,A i i=0)(w:Wt n)(hw:∀i,0≤ w i)
 (l:List (Pivot n))(P:Mat n)(ok:∀p∈l,feasible w p)(Ppos:0≤ qval P w)(ne:l≠[])(mp:∀p∈l,0<p.m)
 (lim:∀i j,25*folded A l P i j ≤ (2*((l.map Pivot.m).sum:ℤ))*normMat n i j):
 ∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2:=by
 have cert:=valMono (fun i j=>25*folded A l P i j) (fun i j=>(2*((l.map Pivot.m).sum:ℤ))*normMat n i j) w lim hw
 rw[valScale,valScale,valNorm]at cert;unfold folded at cert;rw[valAdd,pivSum]at cert
 by_contra! h
 have bad (p)(mem:p∈l): (totalW w)^2/25*2<qval (cand A p.k p.s) w:=by
   obtain ⟨ni,lo,hi⟩:=ok p mem
   obtain ⟨caps,sz⟩:=capsFill p.k p.s ni w hw lo hi
   have u:=h _ caps sz
   rw[costFill A symm _ (loop _)];linarith
 have u:=sumBelow (fun p=>qval (cand A p.k p.s) w) l ((totalW w)^2/25*2) ne mp bad
 simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at cert
 nlinarith only [cert,u,Ppos]
end H14Moment
end

section

namespace ErdosRamseyArc
open Finset H14Moment
abbrev W:=Wt 13
abbrev M:=Mat 13
abbrev V:=Vec 13
def mask(m:ℕ):Finset (Fin 13):=univ.filter fun i=>m.testBit i.val
def bit(m:ℕ):V:=indicator (mask m)
def rs(a:Array ℤ):V:=fun i=>a[i.val]?.getD 0
def row(R:Array (Array ℤ))(k:ℕ):V:=rs (R[k]?.getD #[])
def minus(a b:V):V:=fun i=>a i-b i
def graph:M:=fun i j=>if (i.val+13-j.val)%13∈([4,6,7,9]:List ℕ) then 1 else 0
theorem sy:∀i j,graph i j=graph j i:=by decide +kernel
theorem diag:∀i,graph i i=0:=by decide +kernel
abbrev sz(m:ℕ)(w:W):ℝ:=lval (bit m) w
def Conclusion(B C:ℕ)(w:W):Prop:=∃x:W,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧
 2*(B:ℝ)*qval graph x≤(C:ℝ)*(totalW w)^2
theorem lscale(a:ℤ)(v:V)(w:W):lval (fun i=>a*v i) w=(a:ℝ)*lval v w:=by
 simp only[lval,Int.cast_mul,mul_sum];apply sum_congr rfl;intro i _;ring
theorem oneVal(w:W):lval (fun _=>1) w=totalW w:=by simp[lval]
theorem diffVal(a b:V)(w:W):lval (minus a b) w=lval a w-lval b w:=by simp[minus,lval,sub_mul,sum_sub_distrib]
theorem width(w:W)(m:ℕ)(one:ℤ):lval (fun i=>one-2*bit m i) w=(one:ℝ)*totalW w-2*sz m w:=by
 change lval (minus (fun _=>one) (fun i=>2*bit m i)) w=_
 rw[diffVal,lscale];simp[lval,Finset.mul_sum]
structure Bound where
 mask:ℕ
 den:ℕ
 terms: List (ℕ×ℕ)
def lin(R:Array (Array ℤ))(b:Bound):V:=lsum b.terms (fun p i=>(p.2:ℤ)*row R p.1 i)
def BoundOK(R:Array (Array ℤ))(b:Bound):Prop:=0<b.den ∧ ∀i,lin R b i ≤ (b.den:ℤ)*(1-2*bit b.mask i)
instance(R:Array (Array ℤ))(b:Bound):Decidable (BoundOK R b):=by unfold BoundOK;infer_instance
def InZone(R:Array (Array ℤ))(w:W):Prop:=∀k,0≤ lval (row R k) w
theorem smallOK(R:Array (Array ℤ))(w:W)(hw:∀i,0≤ w i)(hz:InZone R w)(b:Bound)(ok:BoundOK R b):2*sz b.mask w≤ totalW w:=by
 have plus:0≤ lval (lin R b) w:=by
  unfold lin;rw[lsumEval];apply List.sum_nonneg;intro z mem;obtain ⟨p,_,rfl⟩:=List.mem_map.mp mem
  rw[lscale];exact mul_nonneg (by positivity) (hz _)
 have small:=sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_right (show (lin R b i:ℝ)≤((b.den:ℤ)*(1-2*bit b.mask i):ℤ) by exact_mod_cast ok.2 i) (hw i))
 change lval (lin R b) w≤ lval (fun i=>(b.den:ℤ)*(1-2*bit b.mask i)) w at small
 rw[lscale,width]at small;have pos:(0:ℝ)<b.den:=by exact_mod_cast ok.1
 simp only[Int.cast_one,one_mul,Int.cast_natCast]at small
 by_contra! h;exact (not_lt_of_ge (plus.trans small)) (mul_neg_of_pos_of_neg pos (sub_neg.mpr h))
structure Candidate where
 b:Bound
 other:Bound
 k:Fin 13
 m:ℕ
def pivot(c:Candidate):Pivot 13:=⟨mask c.b.mask,c.k,c.m⟩
def CandidateOK(R:Array (Array ℤ))(c:Candidate):Prop:=BoundOK R c.b ∧ BoundOK R c.other ∧ c.k∉mask c.b.mask ∧
 mask c.other.mask=(insert c.k (mask c.b.mask))ᶜ ∧ 0<c.m
instance(R:Array (Array ℤ))(c:Candidate):Decidable (CandidateOK R c):=by unfold CandidateOK;infer_instance
theorem capCandidate(R:Array (Array ℤ))(w:W)(hw:∀i,0≤ w i)(hz:InZone R w)(c:Candidate)(ok:CandidateOK R c):feasible w (pivot c):=by
 obtain ⟨p,q,notin,eq,_⟩:=ok;have lo:=smallOK R w hw hz c.b p;have hi:=smallOK R w hw hz c.other q
 have poles(i:Fin 13):((bit c.b.mask i:ℤ):ℝ)*w i+((bit c.other.mask i:ℤ):ℝ)*w i+(if i=c.k then w i else 0)=w i:=by
  unfold bit;rw[eq];by_cases e:i=c.k
  · subst i;simp[indicator,notin]
  · by_cases s:i∈mask c.b.mask <;> simp[indicator,e,s]
 have h:=sum_congr (s₁:=univ) rfl (fun i _=>poles i);simp only[sum_add_distrib,sum_ite_eq',mem_univ,if_true]at h
 change sz c.b.mask w+sz c.other.mask w+w c.k=totalW w at h
 exact ⟨notin,lo,by change totalW w≤2*(sz c.b.mask w+w c.k);linarith only[h,hi]⟩
structure Cone where
 products:List ((ℕ×ℕ)×ℕ)
 squares:List ((Array ℤ)×ℕ)
def coneMat(R:Array (Array ℤ))(q:Cone):M:=fun i j=>
 qsum q.products (fun p u v=>(p.2:ℤ)*sym (row R p.1.1) (row R p.1.2) u v) i j+
 qsum q.squares (fun p u v=>(p.2:ℤ)*sym (rs p.1) (rs p.1) u v) i j
theorem conePos(R:Array (Array ℤ))(q:Cone)(w:W)(hz:InZone R w):0≤ qval (coneMat R q) w:=by
 unfold coneMat;rw[valAdd,qsumEval,qsumEval];apply add_nonneg
 · apply List.sum_nonneg;intro z mem;obtain ⟨p,_,rfl⟩:=List.mem_map.mp mem
   rw[valScale,valSym];exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) (hz _)) (hz _))
 · apply List.sum_nonneg;intro z mem;obtain ⟨p,_,rfl⟩:=List.mem_map.mp mem
   rw[valScale,valSym];have h:=mul_self_nonneg (lval (rs p.1) w);exact mul_nonneg (by positivity) (by nlinarith only[h])
structure Data where
 ps:List Candidate
 cone:Cone
def matrix(R:Array (Array ℤ))(d:Data)(B C:ℕ):M:=fun i j=>
 (B:ℤ)*qsum (d.ps.map pivot) (fun p u v=>(p.m:ℤ)*cand graph p.k p.s u v) i j+
 coneMat R d.cone i j + (-((C*((d.ps.map Candidate.m).sum):ℕ):ℤ))*normMat 13 i j
def Valid(R:Array (Array ℤ))(d:Data)(B C:ℕ):Prop:=d.ps.all (fun c=>decide (CandidateOK R c))=true ∧ 0<d.ps.length ∧ 0<B ∧ ∀i j,matrix R d B C i j≤0
instance(R:Array (Array ℤ))(d:Data)(B C:ℕ):Decidable (Valid R d B C):=by unfold Valid;infer_instance
theorem sound(R:Array (Array ℤ))(d:Data)(B C:ℕ)(ok:Valid R d B C)(w:W)(hw:∀i,0≤ w i)(hz:InZone R w):Conclusion B C w:=by
 obtain ⟨test,ne,bp,lim⟩:=ok
 have h:=valMono (matrix R d B C) (fun _ _=>0) w lim hw
 unfold matrix at h;rw[valAdd,valAdd,valScale,valScale,pivSum,valNorm]at h
 have candOK(c)(mc:c∈d.ps):CandidateOK R c:=of_decide_eq_true (List.all_eq_true.mp test c mc)
 have z:qval (fun _ _:Fin 13=>0) w=0:=by simp[qval]
 rw[z]at h
 let l:=d.ps.map pivot
 have pos(p)(m:p∈l):0<p.m:=by obtain ⟨c,mc,rfl⟩:=List.mem_map.mp m;exact (candOK _ mc).2.2.2.2
 have nz:l≠[]:=by intro e;have eq:=congrArg List.length e;simp only[l,List.length_map,List.length_nil]at eq;omega
 have den:0<(B:ℝ):=by exact_mod_cast bp
 unfold Conclusion;by_contra! bad
 have each(p)(m:p∈l): (C:ℝ)*(totalW w)^2/(B:ℝ)<qval (cand graph p.k p.s) w:=by
  obtain ⟨c,mc,rfl⟩:=List.mem_map.mp m;obtain ⟨no,lo,hi⟩:=capCandidate R w hw hz c (candOK _ mc)
  obtain ⟨caps,size⟩:=capsFill (pivot c).k (pivot c).s no w hw lo hi
  have t:=bad _ caps size;rw[costFill graph sy _ (diag _)];apply (div_lt_iff₀ den).mpr;nlinarith only[t]
 have s:=sumBelow (fun p=>qval (cand graph p.k p.s) w) l ((C:ℝ)*(totalW w)^2/B) nz pos each
 have mp:=mul_lt_mul_of_pos_left s den
 have mEq:(l.map Pivot.m).sum=(d.ps.map Candidate.m).sum:=by simp only[l,List.map_map];rfl
 rw[mEq]at mp
 have v:=conePos R d.cone w hz;simp only[Int.cast_neg,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]at h
 have eqs:(B:ℝ)*(((d.ps.map Candidate.m).sum:ℝ)*((C:ℝ)*(totalW w)^2/B))=((d.ps.map Candidate.m).sum:ℝ)*(C:ℝ)*(totalW w)^2:=by field_simp
 rw[eqs]at mp;dsimp only[l]at mp
 nlinarith only[h,mp,v]
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
open Finset H14Moment
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
abbrev Site:=Fin 13
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
abbrev Auto:=Fin 52
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
abbrev Ind:=Fin 39
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
abbrev Arc:=Fin 26
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def atD {T:Type}[Inhabited T](a:Array T)(i:ℕ):T:=a[i]?.getD default
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def p(d:Auto)(i:Site):Site:=atD (atD (#[#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[1,2,3,4,5,6,7,8,9,10,11,12,0],#[2,3,4,5,6,7,8,9,10,11,12,0,1],#[3,4,5,6,7,8,9,10,11,12,0,1,2],#[4,5,6,7,8,9,10,11,12,0,1,2,3],#[5,6,7,8,9,10,11,12,0,1,2,3,4],#[6,7,8,9,10,11,12,0,1,2,3,4,5],#[7,8,9,10,11,12,0,1,2,3,4,5,6],#[8,9,10,11,12,0,1,2,3,4,5,6,7],#[9,10,11,12,0,1,2,3,4,5,6,7,8],#[10,11,12,0,1,2,3,4,5,6,7,8,9],#[11,12,0,1,2,3,4,5,6,7,8,9,10],#[12,0,1,2,3,4,5,6,7,8,9,10,11],#[0,5,10,2,7,12,4,9,1,6,11,3,8],#[1,6,11,3,8,0,5,10,2,7,12,4,9],#[2,7,12,4,9,1,6,11,3,8,0,5,10],#[3,8,0,5,10,2,7,12,4,9,1,6,11],#[4,9,1,6,11,3,8,0,5,10,2,7,12],#[5,10,2,7,12,4,9,1,6,11,3,8,0],#[6,11,3,8,0,5,10,2,7,12,4,9,1],#[7,12,4,9,1,6,11,3,8,0,5,10,2],#[8,0,5,10,2,7,12,4,9,1,6,11,3],#[9,1,6,11,3,8,0,5,10,2,7,12,4],#[10,2,7,12,4,9,1,6,11,3,8,0,5],#[11,3,8,0,5,10,2,7,12,4,9,1,6],#[12,4,9,1,6,11,3,8,0,5,10,2,7],#[0,8,3,11,6,1,9,4,12,7,2,10,5],#[1,9,4,12,7,2,10,5,0,8,3,11,6],#[2,10,5,0,8,3,11,6,1,9,4,12,7],#[3,11,6,1,9,4,12,7,2,10,5,0,8],#[4,12,7,2,10,5,0,8,3,11,6,1,9],#[5,0,8,3,11,6,1,9,4,12,7,2,10],#[6,1,9,4,12,7,2,10,5,0,8,3,11],#[7,2,10,5,0,8,3,11,6,1,9,4,12],#[8,3,11,6,1,9,4,12,7,2,10,5,0],#[9,4,12,7,2,10,5,0,8,3,11,6,1],#[10,5,0,8,3,11,6,1,9,4,12,7,2],#[11,6,1,9,4,12,7,2,10,5,0,8,3],#[12,7,2,10,5,0,8,3,11,6,1,9,4],#[0,12,11,10,9,8,7,6,5,4,3,2,1],#[1,0,12,11,10,9,8,7,6,5,4,3,2],#[2,1,0,12,11,10,9,8,7,6,5,4,3],#[3,2,1,0,12,11,10,9,8,7,6,5,4],#[4,3,2,1,0,12,11,10,9,8,7,6,5],#[5,4,3,2,1,0,12,11,10,9,8,7,6],#[6,5,4,3,2,1,0,12,11,10,9,8,7],#[7,6,5,4,3,2,1,0,12,11,10,9,8],#[8,7,6,5,4,3,2,1,0,12,11,10,9],#[9,8,7,6,5,4,3,2,1,0,12,11,10],#[10,9,8,7,6,5,4,3,2,1,0,12,11],#[11,10,9,8,7,6,5,4,3,2,1,0,12],#[12,11,10,9,8,7,6,5,4,3,2,1,0]]:Array (Array Site)) d.val) i.val
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def iv(d:Auto)(i:Site):Site:=atD (atD (#[#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[12,0,1,2,3,4,5,6,7,8,9,10,11],#[11,12,0,1,2,3,4,5,6,7,8,9,10],#[10,11,12,0,1,2,3,4,5,6,7,8,9],#[9,10,11,12,0,1,2,3,4,5,6,7,8],#[8,9,10,11,12,0,1,2,3,4,5,6,7],#[7,8,9,10,11,12,0,1,2,3,4,5,6],#[6,7,8,9,10,11,12,0,1,2,3,4,5],#[5,6,7,8,9,10,11,12,0,1,2,3,4],#[4,5,6,7,8,9,10,11,12,0,1,2,3],#[3,4,5,6,7,8,9,10,11,12,0,1,2],#[2,3,4,5,6,7,8,9,10,11,12,0,1],#[1,2,3,4,5,6,7,8,9,10,11,12,0],#[0,8,3,11,6,1,9,4,12,7,2,10,5],#[5,0,8,3,11,6,1,9,4,12,7,2,10],#[10,5,0,8,3,11,6,1,9,4,12,7,2],#[2,10,5,0,8,3,11,6,1,9,4,12,7],#[7,2,10,5,0,8,3,11,6,1,9,4,12],#[12,7,2,10,5,0,8,3,11,6,1,9,4],#[4,12,7,2,10,5,0,8,3,11,6,1,9],#[9,4,12,7,2,10,5,0,8,3,11,6,1],#[1,9,4,12,7,2,10,5,0,8,3,11,6],#[6,1,9,4,12,7,2,10,5,0,8,3,11],#[11,6,1,9,4,12,7,2,10,5,0,8,3],#[3,11,6,1,9,4,12,7,2,10,5,0,8],#[8,3,11,6,1,9,4,12,7,2,10,5,0],#[0,5,10,2,7,12,4,9,1,6,11,3,8],#[8,0,5,10,2,7,12,4,9,1,6,11,3],#[3,8,0,5,10,2,7,12,4,9,1,6,11],#[11,3,8,0,5,10,2,7,12,4,9,1,6],#[6,11,3,8,0,5,10,2,7,12,4,9,1],#[1,6,11,3,8,0,5,10,2,7,12,4,9],#[9,1,6,11,3,8,0,5,10,2,7,12,4],#[4,9,1,6,11,3,8,0,5,10,2,7,12],#[12,4,9,1,6,11,3,8,0,5,10,2,7],#[7,12,4,9,1,6,11,3,8,0,5,10,2],#[2,7,12,4,9,1,6,11,3,8,0,5,10],#[10,2,7,12,4,9,1,6,11,3,8,0,5],#[5,10,2,7,12,4,9,1,6,11,3,8,0],#[0,12,11,10,9,8,7,6,5,4,3,2,1],#[1,0,12,11,10,9,8,7,6,5,4,3,2],#[2,1,0,12,11,10,9,8,7,6,5,4,3],#[3,2,1,0,12,11,10,9,8,7,6,5,4],#[4,3,2,1,0,12,11,10,9,8,7,6,5],#[5,4,3,2,1,0,12,11,10,9,8,7,6],#[6,5,4,3,2,1,0,12,11,10,9,8,7],#[7,6,5,4,3,2,1,0,12,11,10,9,8],#[8,7,6,5,4,3,2,1,0,12,11,10,9],#[9,8,7,6,5,4,3,2,1,0,12,11,10],#[10,9,8,7,6,5,4,3,2,1,0,12,11],#[11,10,9,8,7,6,5,4,3,2,1,0,12],#[12,11,10,9,8,7,6,5,4,3,2,1,0]]:Array (Array Site)) d.val) i.val
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def iAct(d:Auto)(i:Ind):Ind:=atD (atD (#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38],#[1,3,4,5,6,7,9,10,11,12,13,15,17,18,20,22,23,24,26,28,29,30,31,33,34,36,38,0,2,8,14,16,19,21,25,27,32,35,37],#[3,5,6,7,9,10,12,13,15,17,18,22,24,26,29,31,33,34,38,2,8,14,16,21,25,32,37,1,4,11,20,23,28,30,36,0,19,27,35],#[5,7,9,10,12,13,17,18,22,24,26,31,34,38,8,16,21,25,37,4,11,20,23,30,36,19,35,3,6,15,29,33,2,14,32,1,28,0,27],#[7,10,12,13,17,18,24,26,31,34,38,16,25,37,11,23,30,36,35,6,15,29,33,14,32,28,27,5,9,22,8,21,4,20,19,3,2,1,0],#[10,13,17,18,24,26,34,38,16,25,37,23,36,35,15,33,14,32,27,9,22,8,21,20,19,2,0,7,12,31,11,30,6,29,28,5,4,3,1],#[13,18,24,26,34,38,25,37,23,36,35,33,32,27,22,21,20,19,0,12,31,11,30,29,28,4,1,10,17,16,15,14,9,8,2,7,6,5,3],#[18,26,34,38,25,37,36,35,33,32,27,21,19,0,31,30,29,28,1,17,16,15,14,8,2,6,3,13,24,23,22,20,12,11,4,10,9,7,5],#[26,38,25,37,36,35,32,27,21,19,0,30,28,1,16,14,8,2,3,24,23,22,20,11,4,9,5,18,34,33,31,29,17,15,6,13,12,10,7],#[38,37,36,35,32,27,19,0,30,28,1,14,2,3,23,20,11,4,5,34,33,31,29,15,6,12,7,26,25,21,16,8,24,22,9,18,17,13,10],#[37,35,32,27,19,0,28,1,14,2,3,20,4,5,33,29,15,6,7,25,21,16,8,22,9,17,10,38,36,30,23,11,34,31,12,26,24,18,13],#[35,27,19,0,28,1,2,3,20,4,5,29,6,7,21,8,22,9,10,36,30,23,11,31,12,24,13,37,32,14,33,15,25,16,17,38,34,26,18],#[27,0,28,1,2,3,4,5,29,6,7,8,9,10,30,11,31,12,13,32,14,33,15,16,17,34,18,35,19,20,21,22,36,23,24,37,25,38,26],#[14,15,32,33,6,29,34,31,27,28,30,7,12,11,37,38,35,36,23,2,3,0,1,5,4,19,20,16,17,18,10,13,25,26,24,8,9,21,22],#[20,22,19,21,9,8,25,16,0,2,14,10,17,15,35,37,27,32,33,4,5,1,3,7,6,28,29,23,24,26,13,18,36,38,34,11,12,30,31],#[29,31,28,30,12,11,36,23,1,4,20,13,24,22,27,35,0,19,21,6,7,3,5,10,9,2,8,33,34,38,18,26,32,37,25,15,17,14,16],#[8,16,2,14,17,15,32,33,3,6,29,18,34,31,0,27,1,28,30,9,10,5,7,13,12,4,11,21,25,37,26,38,19,35,36,22,24,20,23],#[11,23,4,20,24,22,19,21,5,9,8,26,25,16,1,0,3,2,14,12,13,7,10,18,17,6,15,30,36,35,38,37,28,27,32,31,34,29,33],#[15,33,6,29,34,31,28,30,7,12,11,38,36,23,3,1,5,4,20,17,18,10,13,26,24,9,22,14,32,27,37,35,2,0,19,16,25,8,21],#[22,21,9,8,25,16,2,14,10,17,15,37,32,33,5,3,7,6,29,24,26,13,18,38,34,12,31,20,19,0,35,27,4,1,28,23,36,11,30],#[31,30,12,11,36,23,4,20,13,24,22,35,19,21,7,5,10,9,8,34,38,18,26,37,25,17,16,29,28,1,27,0,6,3,2,33,32,15,14],#[16,14,17,15,32,33,6,29,18,34,31,27,28,30,10,7,13,12,11,25,37,26,38,35,36,24,23,8,2,3,0,1,9,5,4,21,19,22,20],#[23,20,24,22,19,21,9,8,26,25,16,0,2,14,13,10,18,17,15,36,35,38,37,27,32,34,33,11,4,5,1,3,12,7,6,30,28,31,29],#[33,29,34,31,28,30,12,11,38,36,23,1,4,20,18,13,26,24,22,32,27,37,35,0,19,25,21,15,6,7,3,5,17,10,9,14,2,16,8],#[21,8,25,16,2,14,17,15,37,32,33,3,6,29,26,18,38,34,31,19,0,35,27,1,28,36,30,22,9,10,5,7,24,13,12,20,4,23,11],#[30,11,36,23,4,20,24,22,35,19,21,5,9,8,38,26,37,25,16,28,1,27,0,3,2,32,14,31,12,13,7,10,34,18,17,29,6,33,15],#[21,22,19,20,24,23,4,11,35,36,30,13,12,31,0,1,27,28,29,25,26,37,38,18,34,32,33,8,9,5,10,7,2,3,6,16,17,14,15],#[30,31,28,29,34,33,6,15,27,32,14,18,17,16,1,3,0,2,8,36,38,35,37,26,25,19,21,11,12,7,13,10,4,5,9,23,24,20,22],#[14,16,2,8,25,21,9,22,0,19,20,26,24,23,3,5,1,4,11,32,37,27,35,38,36,28,30,15,17,10,18,13,6,7,12,33,34,29,31],#[20,23,4,11,36,30,12,31,1,28,29,38,34,33,5,7,3,6,15,19,35,0,27,37,32,2,14,22,24,13,26,18,9,10,17,21,25,8,16],#[29,33,6,15,32,14,17,16,3,2,8,37,25,21,7,10,5,9,22,28,27,1,0,35,19,4,20,31,34,18,38,26,12,13,24,30,36,11,23],#[8,21,9,22,19,20,24,23,5,4,11,35,36,30,10,13,7,12,31,2,0,3,1,27,28,6,29,16,25,26,37,38,17,18,34,14,32,15,33],#[11,30,12,31,28,29,34,33,7,6,15,27,32,14,13,18,10,17,16,4,1,5,3,0,2,9,8,23,36,38,35,37,24,26,25,20,19,22,21],#[15,14,17,16,2,8,25,21,10,9,22,0,19,20,18,26,13,24,23,6,3,7,5,1,4,12,11,33,32,37,27,35,34,38,36,29,28,31,30],#[22,20,24,23,4,11,36,30,13,12,31,1,28,29,26,38,18,34,33,9,5,10,7,3,6,17,15,21,19,35,0,27,25,37,32,8,2,16,14],#[31,29,34,33,6,15,32,14,18,17,16,3,2,8,38,37,26,25,21,12,7,13,10,5,9,24,22,30,28,27,1,0,36,35,19,11,4,23,20],#[16,8,25,21,9,22,19,20,26,24,23,5,4,11,37,35,38,36,30,17,10,18,13,7,12,34,31,14,2,0,3,1,32,27,28,15,6,33,29],#[23,11,36,30,12,31,28,29,38,34,33,7,6,15,35,27,37,32,14,24,13,26,18,10,17,25,16,20,4,1,5,3,19,0,2,22,9,21,8],#[33,15,32,14,17,16,2,8,37,25,21,10,9,22,27,0,35,19,20,34,18,38,26,13,24,36,23,29,6,3,7,5,28,1,4,31,12,30,11],#[37,38,25,26,34,18,24,13,16,17,10,31,12,7,21,22,8,9,5,32,33,14,15,29,6,2,3,35,36,23,30,11,19,20,4,27,28,0,1],#[35,37,36,38,25,26,34,18,23,24,13,16,17,10,30,31,11,12,7,19,21,20,22,8,9,4,5,27,32,33,14,15,28,29,6,0,2,1,3],#[27,35,32,37,36,38,25,26,33,34,18,23,24,13,14,16,15,17,10,28,30,29,31,11,12,6,7,0,19,21,20,22,2,8,9,1,4,3,5],#[0,27,19,35,32,37,36,38,21,25,26,33,34,18,20,23,22,24,13,2,14,8,16,15,17,9,10,1,28,30,29,31,4,11,12,3,6,5,7],#[1,0,28,27,19,35,32,37,30,36,38,21,25,26,29,33,31,34,18,4,20,11,23,22,24,12,13,3,2,14,8,16,6,15,17,5,9,7,10],#[3,1,2,0,28,27,19,35,14,32,37,30,36,38,8,21,16,25,26,6,29,15,33,31,34,17,18,5,4,20,11,23,9,22,24,7,12,10,13],#[5,3,4,1,2,0,28,27,20,19,35,14,32,37,11,30,23,36,38,9,8,22,21,16,25,24,26,7,6,29,15,33,12,31,34,10,17,13,18],#[7,5,6,3,4,1,2,0,29,28,27,20,19,35,15,14,33,32,37,12,11,31,30,23,36,34,38,10,9,8,22,21,17,16,25,13,24,18,26],#[10,7,9,5,6,3,4,1,8,2,0,29,28,27,22,20,21,19,35,17,15,16,14,33,32,25,37,13,12,11,31,30,24,23,36,18,34,26,38],#[13,10,12,7,9,5,6,3,11,4,1,8,2,0,31,29,30,28,27,24,22,23,20,21,19,36,35,18,17,15,16,14,34,33,32,26,25,38,37],#[18,13,17,10,12,7,9,5,15,6,3,11,4,1,16,8,14,2,0,34,31,33,29,30,28,32,27,26,24,22,23,20,25,21,19,38,36,37,35],#[26,18,24,13,17,10,12,7,22,9,5,15,6,3,23,11,20,4,1,25,16,21,8,14,2,19,0,38,34,31,33,29,36,30,28,37,32,35,27],#[38,26,34,18,24,13,17,10,31,12,7,22,9,5,33,15,29,6,3,36,23,30,11,20,4,28,1,37,25,16,21,8,32,14,2,35,19,27,0]]:Array (Array Ind)) d.val) i.val
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def aAct(d:Auto)(i:Arc):Arc:=atD (atD (#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],#[1,2,3,4,5,6,7,8,9,10,11,12,0,21,22,23,24,25,13,14,15,16,17,18,19,20],#[2,3,4,5,6,7,8,9,10,11,12,0,1,16,17,18,19,20,21,22,23,24,25,13,14,15],#[3,4,5,6,7,8,9,10,11,12,0,1,2,24,25,13,14,15,16,17,18,19,20,21,22,23],#[4,5,6,7,8,9,10,11,12,0,1,2,3,19,20,21,22,23,24,25,13,14,15,16,17,18],#[5,6,7,8,9,10,11,12,0,1,2,3,4,14,15,16,17,18,19,20,21,22,23,24,25,13],#[6,7,8,9,10,11,12,0,1,2,3,4,5,22,23,24,25,13,14,15,16,17,18,19,20,21],#[7,8,9,10,11,12,0,1,2,3,4,5,6,17,18,19,20,21,22,23,24,25,13,14,15,16],#[8,9,10,11,12,0,1,2,3,4,5,6,7,25,13,14,15,16,17,18,19,20,21,22,23,24],#[9,10,11,12,0,1,2,3,4,5,6,7,8,20,21,22,23,24,25,13,14,15,16,17,18,19],#[10,11,12,0,1,2,3,4,5,6,7,8,9,15,16,17,18,19,20,21,22,23,24,25,13,14],#[11,12,0,1,2,3,4,5,6,7,8,9,10,23,24,25,13,14,15,16,17,18,19,20,21,22],#[12,0,1,2,3,4,5,6,7,8,9,10,11,18,19,20,21,22,23,24,25,13,14,15,16,17],#[13,14,15,16,17,18,19,20,21,22,23,24,25,8,7,6,5,4,3,2,1,0,12,11,10,9],#[21,22,23,24,25,13,14,15,16,17,18,19,20,9,8,7,6,5,4,3,2,1,0,12,11,10],#[16,17,18,19,20,21,22,23,24,25,13,14,15,10,9,8,7,6,5,4,3,2,1,0,12,11],#[24,25,13,14,15,16,17,18,19,20,21,22,23,11,10,9,8,7,6,5,4,3,2,1,0,12],#[19,20,21,22,23,24,25,13,14,15,16,17,18,12,11,10,9,8,7,6,5,4,3,2,1,0],#[14,15,16,17,18,19,20,21,22,23,24,25,13,0,12,11,10,9,8,7,6,5,4,3,2,1],#[22,23,24,25,13,14,15,16,17,18,19,20,21,1,0,12,11,10,9,8,7,6,5,4,3,2],#[17,18,19,20,21,22,23,24,25,13,14,15,16,2,1,0,12,11,10,9,8,7,6,5,4,3],#[25,13,14,15,16,17,18,19,20,21,22,23,24,3,2,1,0,12,11,10,9,8,7,6,5,4],#[20,21,22,23,24,25,13,14,15,16,17,18,19,4,3,2,1,0,12,11,10,9,8,7,6,5],#[15,16,17,18,19,20,21,22,23,24,25,13,14,5,4,3,2,1,0,12,11,10,9,8,7,6],#[23,24,25,13,14,15,16,17,18,19,20,21,22,6,5,4,3,2,1,0,12,11,10,9,8,7],#[18,19,20,21,22,23,24,25,13,14,15,16,17,7,6,5,4,3,2,1,0,12,11,10,9,8],#[21,20,19,18,17,16,15,14,13,25,24,23,22,0,1,2,3,4,5,6,7,8,9,10,11,12],#[16,15,14,13,25,24,23,22,21,20,19,18,17,1,2,3,4,5,6,7,8,9,10,11,12,0],#[24,23,22,21,20,19,18,17,16,15,14,13,25,2,3,4,5,6,7,8,9,10,11,12,0,1],#[19,18,17,16,15,14,13,25,24,23,22,21,20,3,4,5,6,7,8,9,10,11,12,0,1,2],#[14,13,25,24,23,22,21,20,19,18,17,16,15,4,5,6,7,8,9,10,11,12,0,1,2,3],#[22,21,20,19,18,17,16,15,14,13,25,24,23,5,6,7,8,9,10,11,12,0,1,2,3,4],#[17,16,15,14,13,25,24,23,22,21,20,19,18,6,7,8,9,10,11,12,0,1,2,3,4,5],#[25,24,23,22,21,20,19,18,17,16,15,14,13,7,8,9,10,11,12,0,1,2,3,4,5,6],#[20,19,18,17,16,15,14,13,25,24,23,22,21,8,9,10,11,12,0,1,2,3,4,5,6,7],#[15,14,13,25,24,23,22,21,20,19,18,17,16,9,10,11,12,0,1,2,3,4,5,6,7,8],#[23,22,21,20,19,18,17,16,15,14,13,25,24,10,11,12,0,1,2,3,4,5,6,7,8,9],#[18,17,16,15,14,13,25,24,23,22,21,20,19,11,12,0,1,2,3,4,5,6,7,8,9,10],#[13,25,24,23,22,21,20,19,18,17,16,15,14,12,0,1,2,3,4,5,6,7,8,9,10,11],#[8,7,6,5,4,3,2,1,0,12,11,10,9,21,20,19,18,17,16,15,14,13,25,24,23,22],#[9,8,7,6,5,4,3,2,1,0,12,11,10,16,15,14,13,25,24,23,22,21,20,19,18,17],#[10,9,8,7,6,5,4,3,2,1,0,12,11,24,23,22,21,20,19,18,17,16,15,14,13,25],#[11,10,9,8,7,6,5,4,3,2,1,0,12,19,18,17,16,15,14,13,25,24,23,22,21,20],#[12,11,10,9,8,7,6,5,4,3,2,1,0,14,13,25,24,23,22,21,20,19,18,17,16,15],#[0,12,11,10,9,8,7,6,5,4,3,2,1,22,21,20,19,18,17,16,15,14,13,25,24,23],#[1,0,12,11,10,9,8,7,6,5,4,3,2,17,16,15,14,13,25,24,23,22,21,20,19,18],#[2,1,0,12,11,10,9,8,7,6,5,4,3,25,24,23,22,21,20,19,18,17,16,15,14,13],#[3,2,1,0,12,11,10,9,8,7,6,5,4,20,19,18,17,16,15,14,13,25,24,23,22,21],#[4,3,2,1,0,12,11,10,9,8,7,6,5,15,14,13,25,24,23,22,21,20,19,18,17,16],#[5,4,3,2,1,0,12,11,10,9,8,7,6,23,22,21,20,19,18,17,16,15,14,13,25,24],#[6,5,4,3,2,1,0,12,11,10,9,8,7,18,17,16,15,14,13,25,24,23,22,21,20,19],#[7,6,5,4,3,2,1,0,12,11,10,9,8,13,25,24,23,22,21,20,19,18,17,16,15,14]]:Array (Array Arc)) d.val) i.val
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def inds(j:Ind):ℕ:=atD (#[15,30,45,60,90,120,180,240,297,360,480,594,720,960,1061,1188,1313,1440,1920,2059,2122,2313,2376,2626,2880,3329,3840,4103,4118,4244,4626,4752,5125,5252,5760,6147,6658,7169,7680]:Array ℕ) j.val
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def arc(j:Arc):ℕ:=atD (#[63,126,252,504,1008,2016,4032,8064,7937,7683,7175,6159,4127,5285,5300,5780,4758,4818,6738,2650,2890,2379,2409,3369,1325,1445]:Array ℕ) j.val
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def star(v:Site)(j:Fin 4):Site:=atD (atD (#[#[1,5,8,12],#[2,6,9,0],#[3,7,10,1],#[4,8,11,2],#[5,9,12,3],#[6,10,0,4],#[7,11,1,5],#[8,12,2,6],#[9,0,3,7],#[10,1,4,8],#[11,2,5,9],#[12,3,6,10],#[0,4,7,11]]:Array (Array Site)) v.val) j.val
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def tune(v:Site)(k:Fin 4):Auto:=⟨k.val*13+v.val,by omega⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def place(a:Arc):Auto:=atD (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,18,23,15,20,25,17,22,14,19,24,16,21]:Array Auto) a.val
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def other(k:Fin 3):Site:=atD (#[5,8,12]:Array Site) k.val
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def bf(m:ℕ)(j:Site):ℤ:=if m.testBit j.val then 1 else 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem bfEq(m:ℕ)(j:Site):bf m j=bit m j:=by simp[bf,bit,mask,indicator]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def SomeChecks(d:Auto):Prop:=
 (∀i,iv d (p d i)=i) ∧ (∀i,p d (iv d i)=i) ∧
 (∀i j,graph (p d i) (p d j)=graph i j) ∧
 (∀i j,bf (inds (iAct d i)) (p d j)=bf (inds i) j) ∧
 (∀i j,bf (arc (aAct d i)) (p d j)=bf (arc i) j)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
instance(d:Auto):Decidable (SomeChecks d):=by unfold SomeChecks;infer_instance
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check0:SomeChecks 0:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check1:SomeChecks 1:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check2:SomeChecks 2:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check3:SomeChecks 3:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check4:SomeChecks 4:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check5:SomeChecks 5:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check6:SomeChecks 6:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check7:SomeChecks 7:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check8:SomeChecks 8:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check9:SomeChecks 9:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check10:SomeChecks 10:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check11:SomeChecks 11:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check12:SomeChecks 12:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check13:SomeChecks 13:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check14:SomeChecks 14:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check15:SomeChecks 15:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check16:SomeChecks 16:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check17:SomeChecks 17:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check18:SomeChecks 18:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check19:SomeChecks 19:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check20:SomeChecks 20:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check21:SomeChecks 21:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check22:SomeChecks 22:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check23:SomeChecks 23:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check24:SomeChecks 24:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check25:SomeChecks 25:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check26:SomeChecks 26:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check27:SomeChecks 27:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check28:SomeChecks 28:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check29:SomeChecks 29:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check30:SomeChecks 30:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check31:SomeChecks 31:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check32:SomeChecks 32:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check33:SomeChecks 33:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check34:SomeChecks 34:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check35:SomeChecks 35:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check36:SomeChecks 36:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check37:SomeChecks 37:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check38:SomeChecks 38:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check39:SomeChecks 39:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check40:SomeChecks 40:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check41:SomeChecks 41:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check42:SomeChecks 42:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check43:SomeChecks 43:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check44:SomeChecks 44:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check45:SomeChecks 45:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check46:SomeChecks 46:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check47:SomeChecks 47:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check48:SomeChecks 48:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check49:SomeChecks 49:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check50:SomeChecks 50:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem check51:SomeChecks 51:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
open Finset H14Moment
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem checks(d:Auto):SomeChecks d:=by
 fin_cases d
 · exact check0
 · exact check1
 · exact check2
 · exact check3
 · exact check4
 · exact check5
 · exact check6
 · exact check7
 · exact check8
 · exact check9
 · exact check10
 · exact check11
 · exact check12
 · exact check13
 · exact check14
 · exact check15
 · exact check16
 · exact check17
 · exact check18
 · exact check19
 · exact check20
 · exact check21
 · exact check22
 · exact check23
 · exact check24
 · exact check25
 · exact check26
 · exact check27
 · exact check28
 · exact check29
 · exact check30
 · exact check31
 · exact check32
 · exact check33
 · exact check34
 · exact check35
 · exact check36
 · exact check37
 · exact check38
 · exact check39
 · exact check40
 · exact check41
 · exact check42
 · exact check43
 · exact check44
 · exact check45
 · exact check46
 · exact check47
 · exact check48
 · exact check49
 · exact check50
 · exact check51
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem leftInv:∀d i,iv d (p d i)=i:=fun d=>(checks d).1
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem rightInv:∀d i,p d (iv d i)=i:=fun d=>(checks d).2.1
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def eqv(d:Auto):Site≃Site:=⟨p d,iv d,leftInv d,rightInv d⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem graphAct:∀d i j,graph (p d i) (p d j)=graph i j:=fun d=>(checks d).2.2.1
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem indAct:∀d i j,bit (inds (iAct d i)) (p d j)=bit (inds i) j:=by
 intro d i j;simpa only[bfEq]using (checks d).2.2.2.1 i j
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem arcAct:∀d i j,bit (arc (aAct d i)) (p d j)=bit (arc i) j:=by
 intro d i j;simpa only[bfEq]using (checks d).2.2.2.2 i j
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem positions:∀v k,p (tune v k) 0=v ∧ p (tune v k) 1=star v k ∧ ∀j:Fin 3,∃l:Fin 4,p (tune v k) (other j)=star v l:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem pickArc:∀j,aAct (place j) 0=j:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def transformed(d:Auto)(w:W):W:=fun i=>w (p d i)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem totalT(d:Auto)(w:W):totalW (transformed d w)=totalW w:=(eqv d).sum_comp w
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem sizeT(d:Auto)(s t:ℕ)(hm:∀i,bit t (p d i)=bit s i)(w:W):sz s (transformed d w)=sz t w:=by
 calc
  _=∑i,(bit t (p d i):ℝ)*w (p d i):=by unfold sz lval transformed;apply sum_congr rfl;intro i _;rw[hm]
  _=_:=(eqv d).sum_comp (fun i=>(bit t i:ℝ)*w i)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem indT(d:Auto)(i:Ind)(w:W):sz (inds i) (transformed d w)=sz (inds (iAct d i)) w:=sizeT _ _ _ (indAct _ _) _
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem arcT(d:Auto)(i:Arc)(w:W):sz (arc i) (transformed d w)=sz (arc (aAct d i)) w:=sizeT _ _ _ (arcAct _ _) _
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem costT(d:Auto)(w:W):qval graph (transformed d w)=qval graph w:=by
 calc
  _=∑i,∑j,(graph (p d i) (p d j):ℝ)*w (p d i)*w (p d j):=by
   unfold qval transformed;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw[graphAct]
  _=∑i,∑j,(graph (p d i) j:ℝ)*w (p d i)*w j:=by
   apply sum_congr rfl;intro i _;exact (eqv d).sum_comp (fun j=>(graph (p d i) j:ℝ)*w (p d i)*w j)
  _=_:=(eqv d).sum_comp (fun i=>∑j,(graph i j:ℝ)*w i*w j)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem back(d:Auto)(w:W){B C:ℕ}(h:Conclusion B C (transformed d w)):Conclusion B C w:=by
 obtain ⟨x,box,m,cost⟩:=h;let y:W:=fun i=>x (iv d i)
 have eq:transformed d y=x:=by funext i;change x (iv d (p d i))=x i;rw[leftInv]
 refine ⟨y,?_,?_,?_⟩
 · intro i;simpa only[y,transformed,rightInv]using box (iv d i)
 · rw[←totalT d y,eq,m,totalT]
 · rw[←costT d y,eq];simpa only[totalT]using cost
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem reduce{B C:ℕ}
 (central:∀w:W,(∀i,0≤ w i)→(∀i,3*sz (inds i) w≤ totalW w)→(∀j,2*sz (arc j) w≤ totalW w)→
   (∀j,w j≤ w 0)→(∀j,w (other j)≤ w 1)→ Conclusion B C w)
 (heavy:∀w:W,(∀i,0≤ w i)→(∀i,3*sz (inds i) w≤ totalW w)→ totalW w≤2*sz (arc 0) w→
   (∀j,sz (arc j) w≤ sz (arc 0) w)→ Conclusion B C w)
 (w:W)(hw:∀i,0≤ w i)(hi:∀i,3*sz (inds i) w≤ totalW w):Conclusion B C w:=by
 by_cases all:∀j,2*sz (arc j) w≤ totalW w
 · obtain ⟨v,_,vg⟩:=exists_max_image (univ:Finset Site) w univ_nonempty
   obtain ⟨k,_,kg⟩:=exists_max_image (univ:Finset (Fin 4)) (fun l=>w (star v l)) univ_nonempty
   let d:=tune v k;obtain ⟨zero,one,last⟩:=positions v k
   apply back d w;apply central
   · exact fun i=>hw _
   · intro i;rw[indT,totalT];exact hi _
   · intro j;rw[arcT,totalT];exact all _
   · intro j;change w (p d j)≤ w (p (tune v k) 0);rw[zero];exact vg _ (mem_univ _)
   · intro j;obtain ⟨l,h⟩:=last j;change w (p (tune v k) (other j))≤ w (p (tune v k) 1);rw[h,one];exact kg _ (mem_univ _)
 · push Not at all;obtain ⟨j,large⟩:=all
   obtain ⟨a,_,ag⟩:=exists_max_image (univ:Finset Arc) (fun u=>sz (arc u) w) univ_nonempty
   let d:=place a;apply back d w;apply heavy
   · exact fun i=>hw _
   · intro i;rw[indT,totalT];exact hi _
   · rw[totalT,arcT,pickArc];linarith only[large,ag j (mem_univ _)]
   · intro i;rw[arcT,arcT,pickArc];exact ag _ (mem_univ _)
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
def certRowsCentral:Array (Array ℤ):=#[#[1,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,0,0,0,0,0,0,0,0,0],#[0,0,0,0,1,0,0,0,0,0,0,0,0],#[0,0,0,0,0,1,0,0,0,0,0,0,0],#[0,0,0,0,0,0,1,0,0,0,0,0,0],#[0,0,0,0,0,0,0,1,0,0,0,0,0],#[0,0,0,0,0,0,0,0,1,0,0,0,0],#[0,0,0,0,0,0,0,0,0,1,0,0,0],#[0,0,0,0,0,0,0,0,0,0,1,0,0],#[0,0,0,0,0,0,0,0,0,0,0,1,0],#[0,0,0,0,0,0,0,0,0,0,0,0,1],#[-2,-2,-2,-2,1,1,1,1,1,1,1,1,1],#[1,-2,-2,-2,-2,1,1,1,1,1,1,1,1],#[-2,1,-2,-2,1,-2,1,1,1,1,1,1,1],#[1,1,-2,-2,-2,-2,1,1,1,1,1,1,1],#[1,-2,1,-2,-2,1,-2,1,1,1,1,1,1],#[1,1,1,-2,-2,-2,-2,1,1,1,1,1,1],#[1,1,-2,1,-2,-2,1,-2,1,1,1,1,1],#[1,1,1,1,-2,-2,-2,-2,1,1,1,1,1],#[-2,1,1,-2,1,-2,1,1,-2,1,1,1,1],#[1,1,1,-2,1,-2,-2,1,-2,1,1,1,1],#[1,1,1,1,1,-2,-2,-2,-2,1,1,1,1],#[1,-2,1,1,-2,1,-2,1,1,-2,1,1,1],#[1,1,1,1,-2,1,-2,-2,1,-2,1,1,1],#[1,1,1,1,1,1,-2,-2,-2,-2,1,1,1],#[-2,1,-2,1,1,-2,1,1,1,1,-2,1,1],#[1,1,-2,1,1,-2,1,-2,1,1,-2,1,1],#[-2,1,1,1,1,-2,1,1,-2,1,-2,1,1],#[1,1,1,1,1,-2,1,-2,-2,1,-2,1,1],#[1,1,1,1,1,1,1,-2,-2,-2,-2,1,1],#[-2,-2,1,-2,1,1,1,1,1,1,1,-2,1],#[1,-2,1,-2,1,1,-2,1,1,1,1,-2,1],#[-2,1,1,-2,1,1,1,1,-2,1,1,-2,1],#[1,1,1,-2,1,1,-2,1,-2,1,1,-2,1],#[1,-2,1,1,1,1,-2,1,1,-2,1,-2,1],#[1,1,1,1,1,1,-2,1,-2,-2,1,-2,1],#[-2,1,1,1,1,1,1,1,-2,1,-2,-2,1],#[1,1,1,1,1,1,1,1,-2,-2,-2,-2,1],#[-2,-2,-2,1,1,1,1,1,1,1,1,1,-2],#[1,-2,-2,1,-2,1,1,1,1,1,1,1,-2],#[1,1,-2,1,-2,1,1,-2,1,1,1,1,-2],#[1,-2,1,1,-2,1,1,1,1,-2,1,1,-2],#[1,1,1,1,-2,1,1,-2,1,-2,1,1,-2],#[-2,1,-2,1,1,1,1,1,1,1,-2,1,-2],#[1,1,-2,1,1,1,1,-2,1,1,-2,1,-2],#[1,1,1,1,1,1,1,-2,1,-2,-2,1,-2],#[-2,-2,1,1,1,1,1,1,1,1,1,-2,-2],#[1,-2,1,1,1,1,1,1,1,-2,1,-2,-2],#[-2,1,1,1,1,1,1,1,1,1,-2,-2,-2],#[1,1,1,1,1,1,1,1,1,-2,-2,-2,-2],#[-1,-1,-1,-1,-1,-1,1,1,1,1,1,1,1],#[1,-1,-1,-1,-1,-1,-1,1,1,1,1,1,1],#[1,1,-1,-1,-1,-1,-1,-1,1,1,1,1,1],#[1,1,1,-1,-1,-1,-1,-1,-1,1,1,1,1],#[1,1,1,1,-1,-1,-1,-1,-1,-1,1,1,1],#[1,1,1,1,1,-1,-1,-1,-1,-1,-1,1,1],#[1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,1],#[1,1,1,1,1,1,1,-1,-1,-1,-1,-1,-1],#[-1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1],#[-1,-1,1,1,1,1,1,1,1,-1,-1,-1,-1],#[-1,-1,-1,1,1,1,1,1,1,1,-1,-1,-1],#[-1,-1,-1,-1,1,1,1,1,1,1,1,-1,-1],#[-1,-1,-1,-1,-1,1,1,1,1,1,1,1,-1],#[-1,1,-1,1,1,-1,1,-1,1,1,-1,1,-1],#[1,1,-1,1,-1,-1,1,-1,1,1,-1,1,-1],#[1,1,-1,1,-1,1,1,-1,1,-1,-1,1,-1],#[1,-1,-1,1,-1,1,1,-1,1,-1,1,1,-1],#[1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1],#[1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1],#[1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1],#[1,-1,1,-1,1,1,-1,1,-1,-1,1,-1,1],#[-1,-1,1,-1,1,1,-1,1,-1,1,1,-1,1],#[-1,1,1,-1,1,-1,-1,1,-1,1,1,-1,1],#[-1,1,1,-1,1,-1,1,1,-1,1,-1,-1,1],#[-1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1],#[-1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1],#[1,-1,0,0,0,0,0,0,0,0,0,0,0],#[1,0,-1,0,0,0,0,0,0,0,0,0,0],#[1,0,0,-1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,-1,0,0,0,0,0,0,0,0],#[1,0,0,0,0,-1,0,0,0,0,0,0,0],#[1,0,0,0,0,0,-1,0,0,0,0,0,0],#[1,0,0,0,0,0,0,-1,0,0,0,0,0],#[1,0,0,0,0,0,0,0,-1,0,0,0,0],#[1,0,0,0,0,0,0,0,0,-1,0,0,0],#[1,0,0,0,0,0,0,0,0,0,-1,0,0],#[1,0,0,0,0,0,0,0,0,0,0,-1,0],#[1,0,0,0,0,0,0,0,0,0,0,0,-1],#[0,1,0,0,0,-1,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,-1,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0,0,0,-1]]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
def dataCentral:Data:=⟨[⟨⟨252,1,[(54,1)]⟩,⟨7683,1,[(61,1)]⟩,8,753137082034285800261855282⟩,⟨⟨504,1,[(55,1)]⟩,⟨7175,1,[(62,1)]⟩,9,22908847454069266824227769519⟩,⟨⟨1008,1,[(56,1)]⟩,⟨7175,1,[(62,1)]⟩,3,9149056523831102551921024365⟩,⟨⟨1008,1,[(56,1)]⟩,⟨6159,1,[(63,1)]⟩,10,2010767191102853839516177812⟩,⟨⟨1325,1,[(76,1)]⟩,⟨6738,1,[(70,1)]⟩,7,2715059653450646399383338411⟩,⟨⟨1325,1,[(76,1)]⟩,⟨4818,1,[(69,1)]⟩,11,4094666312242489261393188507⟩,⟨⟨1445,1,[(77,1)]⟩,⟨2650,1,[(71,1)]⟩,12,58712361049685684897596153371⟩,⟨⟨2016,1,[(57,1)]⟩,⟨6159,1,[(63,1)]⟩,4,14119825976666108289126101523⟩,⟨⟨2379,1,[(73,1)]⟩,⟨5780,1,[(67,1)]⟩,5,28814876415809138068769066820⟩,⟨⟨2379,1,[(73,1)]⟩,⟨5300,1,[(66,1)]⟩,9,1159417308614023772503623369⟩,⟨⟨2650,1,[(71,1)]⟩,⟨5285,1,[(65,1)]⟩,8,44516375654142473879887133670⟩,⟨⟨3369,1,[(75,1)]⟩,⟨4818,1,[(69,1)]⟩,2,45925612903036988020967298102⟩,⟨⟨3369,1,[(75,1)]⟩,⟨4758,1,[(68,1)]⟩,6,8640960318826267738959442473⟩,⟨⟨4032,1,[(58,1)]⟩,⟨4127,1,[(64,1)]⟩,5,4305662961975852031956856542⟩,⟨⟨4032,1,[(58,1)]⟩,⟨63,1,[(52,1)]⟩,12,16772486755548037309429603401⟩,⟨⟨4127,1,[(64,1)]⟩,⟨4032,1,[(58,1)]⟩,5,31992031047527873118084767412⟩,⟨⟨4758,1,[(68,1)]⟩,⟨3369,1,[(75,1)]⟩,6,8430620234745364835089168182⟩,⟨⟨4818,1,[(69,1)]⟩,⟨3369,1,[(75,1)]⟩,2,65720416139833738250797622499⟩,⟨⟨4818,1,[(69,1)]⟩,⟨1325,1,[(76,1)]⟩,11,14838106667174873298612179715⟩,⟨⟨5285,1,[(65,1)]⟩,⟨2650,1,[(71,1)]⟩,8,12627741146838220954198257033⟩,⟨⟨5300,1,[(66,1)]⟩,⟨2379,1,[(73,1)]⟩,9,9251635558854184220222903952⟩,⟨⟨6159,1,[(63,1)]⟩,⟨2016,1,[(57,1)]⟩,4,17339283164997738544444001712⟩,⟨⟨6159,1,[(63,1)]⟩,⟨1008,1,[(56,1)]⟩,10,73549527911633420190377309505⟩,⟨⟨7175,1,[(62,1)]⟩,⟨504,1,[(55,1)]⟩,9,10144483958497377022631708010⟩,⟨⟨7683,1,[(61,1)]⟩,⟨252,1,[(54,1)]⟩,8,10783780121349959389696912449⟩,⟨⟨7937,1,[(60,1)]⟩,⟨252,1,[(54,1)]⟩,1,2396414433695696063080557102⟩,⟨⟨8064,1,[(59,1)]⟩,⟨63,1,[(52,1)]⟩,6,2399450315053821006643925712⟩],⟨[((13,81),1280164150151552964816248851536),((13,89),522378292178592318660850834734),((13,92),287043106657771991862574436340),((15,81),1568758155904726541017457759578),((17,79),1729421103834774670723569208926),((17,86),2251735813830384771076430270924),((17,88),3853851994515863141942846772586),((19,80),3723213558489898615789799247966),((19,87),2910026073956658959197771456334),((19,92),4394422632171869121142994632762),((21,79),721634949317480026847994911910),((21,81),38812665472571719154888549334),((21,88),107091373985420410567681659882),((22,81),62837188188474175643513206380),((22,88),305945587608667448743805209290),((23,90),2168181353930908275292064875416),((24,83),332061722284213806598866421282),((24,84),1795378948513891448859067535528),((25,83),6066113645636572126194504107706),((25,84),180307023887991558961426128144),((25,86),1874758166268923767574923584222),((27,78),3152580342524443478326811361554),((27,85),901990900348257800641671697002),((27,89),716707481557710471785222984770),((28,91),142706464664242617304118611074),((29,79),1845341460245100986942297298892),((30,90),2082579866976902014261657588432),((30,91),3614717915516745582329445256882),((31,92),2526133441187706932474136762466),((32,91),1741263353900081135114448694652),((37,84),2389602845469279917186422802544),((38,87),439237273679239933631340393982),((38,90),3070986592385675863726552822668),((39,83),629099093806100369037192431786),((39,84),268208078596010560324010037708),((41,80),942223288518644521067006594682),((42,80),84414695073450071920832053396),((42,90),1590590948969227986505838774492),((47,79),2924001760380765049625691553814),((47,81),151553725685143259553860196620),((47,84),1333934354298795471418368622216),((47,88),2656310279883235198154054999720),((47,91),2648470318479987595303856929146),((48,80),2001792411482885101599461333534),((48,87),2378200011469976048160231680046),((50,86),934400175007636067256069490024),((57,81),1609208921744315752079566552335),((57,91),3546852614179307049401057620815),((67,92),212534403756004114459042524741),((68,92),290134127306943635703845830947),((69,86),2476986735800858365271584600086),((77,90),7846699426555713365659929168153),((79,92),4333673894500742018788704721188),((82,91),3098100796666099474831266578178),((87,91),1816574042627026923602003418582),((90,91),3460870464251997158443521746982)],[(#[-1,-3,-3,1,7,-3,5,-1,-2,5,0,-1,-4],66770055823644267310387287168),(#[0,0,-1,2,-1,0,0,-1,1,-1,0,2,-1],2263760445998352473457302821284),(#[-1,1,-5,5,0,-1,0,-2,5,-3,-2,7,-4],48956325519664430034209980704),(#[-3,4,-20,23,-1,-6,-1,-8,21,-14,-7,30,-18],8061715660038613631015368242),(#[0,2,3,10,-8,-20,12,19,-10,2,-30,5,15],1669484707231152452073950946),(#[0,1,4,2,-7,0,-3,-1,4,-4,3,2,-1],243589470063752228164308930162),(#[13,13,-1,6,1,-16,-9,-18,-18,-4,-11,14,30],14030953858200363188380522194),(#[1,-13,-24,-30,-8,-14,-1,-4,21,17,23,18,14],11772825967425064258805127000)]⟩⟩
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
def certRowsHeavy:Array (Array ℤ):=#[#[1,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,0,0,0,0,0,0,0,0,0],#[0,0,0,0,1,0,0,0,0,0,0,0,0],#[0,0,0,0,0,1,0,0,0,0,0,0,0],#[0,0,0,0,0,0,1,0,0,0,0,0,0],#[0,0,0,0,0,0,0,1,0,0,0,0,0],#[0,0,0,0,0,0,0,0,1,0,0,0,0],#[0,0,0,0,0,0,0,0,0,1,0,0,0],#[0,0,0,0,0,0,0,0,0,0,1,0,0],#[0,0,0,0,0,0,0,0,0,0,0,1,0],#[0,0,0,0,0,0,0,0,0,0,0,0,1],#[-2,-2,-2,-2,1,1,1,1,1,1,1,1,1],#[1,-2,-2,-2,-2,1,1,1,1,1,1,1,1],#[-2,1,-2,-2,1,-2,1,1,1,1,1,1,1],#[1,1,-2,-2,-2,-2,1,1,1,1,1,1,1],#[1,-2,1,-2,-2,1,-2,1,1,1,1,1,1],#[1,1,1,-2,-2,-2,-2,1,1,1,1,1,1],#[1,1,-2,1,-2,-2,1,-2,1,1,1,1,1],#[1,1,1,1,-2,-2,-2,-2,1,1,1,1,1],#[-2,1,1,-2,1,-2,1,1,-2,1,1,1,1],#[1,1,1,-2,1,-2,-2,1,-2,1,1,1,1],#[1,1,1,1,1,-2,-2,-2,-2,1,1,1,1],#[1,-2,1,1,-2,1,-2,1,1,-2,1,1,1],#[1,1,1,1,-2,1,-2,-2,1,-2,1,1,1],#[1,1,1,1,1,1,-2,-2,-2,-2,1,1,1],#[-2,1,-2,1,1,-2,1,1,1,1,-2,1,1],#[1,1,-2,1,1,-2,1,-2,1,1,-2,1,1],#[-2,1,1,1,1,-2,1,1,-2,1,-2,1,1],#[1,1,1,1,1,-2,1,-2,-2,1,-2,1,1],#[1,1,1,1,1,1,1,-2,-2,-2,-2,1,1],#[-2,-2,1,-2,1,1,1,1,1,1,1,-2,1],#[1,-2,1,-2,1,1,-2,1,1,1,1,-2,1],#[-2,1,1,-2,1,1,1,1,-2,1,1,-2,1],#[1,1,1,-2,1,1,-2,1,-2,1,1,-2,1],#[1,-2,1,1,1,1,-2,1,1,-2,1,-2,1],#[1,1,1,1,1,1,-2,1,-2,-2,1,-2,1],#[-2,1,1,1,1,1,1,1,-2,1,-2,-2,1],#[1,1,1,1,1,1,1,1,-2,-2,-2,-2,1],#[-2,-2,-2,1,1,1,1,1,1,1,1,1,-2],#[1,-2,-2,1,-2,1,1,1,1,1,1,1,-2],#[1,1,-2,1,-2,1,1,-2,1,1,1,1,-2],#[1,-2,1,1,-2,1,1,1,1,-2,1,1,-2],#[1,1,1,1,-2,1,1,-2,1,-2,1,1,-2],#[-2,1,-2,1,1,1,1,1,1,1,-2,1,-2],#[1,1,-2,1,1,1,1,-2,1,1,-2,1,-2],#[1,1,1,1,1,1,1,-2,1,-2,-2,1,-2],#[-2,-2,1,1,1,1,1,1,1,1,1,-2,-2],#[1,-2,1,1,1,1,1,1,1,-2,1,-2,-2],#[-2,1,1,1,1,1,1,1,1,1,-2,-2,-2],#[1,1,1,1,1,1,1,1,1,-2,-2,-2,-2],#[1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,-1],#[1,0,0,0,0,0,-1,0,0,0,0,0,0],#[1,1,0,0,0,0,-1,-1,0,0,0,0,0],#[1,1,1,0,0,0,-1,-1,-1,0,0,0,0],#[1,1,1,1,0,0,-1,-1,-1,-1,0,0,0],#[1,1,1,1,1,0,-1,-1,-1,-1,-1,0,0],#[1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,0],#[1,1,1,1,1,1,0,-1,-1,-1,-1,-1,-1],#[0,1,1,1,1,1,0,0,-1,-1,-1,-1,-1],#[0,0,1,1,1,1,0,0,0,-1,-1,-1,-1],#[0,0,0,1,1,1,0,0,0,0,-1,-1,-1],#[0,0,0,0,1,1,0,0,0,0,0,-1,-1],#[0,0,0,0,0,1,0,0,0,0,0,0,-1]]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
def dataHeavy:Data:=⟨[⟨⟨47,6,[(13,1),(15,4),(17,1),(30,2),(36,2),(41,1),(48,1)]⟩,⟨8128,1,[(52,1)]⟩,4,1289224⟩,⟨⟨252,3,[(14,2),(15,2),(20,2),(52,3)]⟩,⟨7937,3,[(15,2),(38,2),(43,2),(52,3)]⟩,1,1729050⟩,⟨⟨252,3,[(14,2),(15,2),(20,2),(52,3)]⟩,⟨7683,3,[(27,1),(32,1),(43,1),(61,3)]⟩,8,1650544⟩,⟨⟨6159,3,[(15,1),(32,1),(41,1),(63,3)]⟩,⟨2016,3,[(15,2),(24,2),(30,2),(52,3)]⟩,4,1718839⟩,⟨⟨6159,3,[(15,1),(32,1),(41,1),(63,3)]⟩,⟨1008,3,[(19,2),(21,2),(24,2),(52,3)]⟩,10,1665988⟩,⟨⟨8128,1,[(52,1)]⟩,⟨61,3,[(15,1),(16,1),(25,1),(29,1),(34,1),(41,1)]⟩,1,92555⟩,⟨⟨8128,1,[(52,1)]⟩,⟨59,3,[(15,1),(17,1),(20,1),(29,1),(32,1),(43,1)]⟩,2,272105⟩,⟨⟨8128,1,[(52,1)]⟩,⟨55,3,[(15,1),(19,1),(24,1),(29,1),(41,1),(48,1)]⟩,3,212153⟩,⟨⟨8128,1,[(52,1)]⟩,⟨47,6,[(13,1),(15,4),(17,1),(30,2),(36,2),(41,1),(48,1)]⟩,4,433559⟩,⟨⟨8128,1,[(52,1)]⟩,⟨31,6,[(13,3),(15,1),(17,2),(19,1),(25,2),(29,1),(34,1),(39,1),(41,2),(50,1)]⟩,5,935984⟩],⟨[((3,52),21222568),((4,29),53686533),((13,19),45098219),((13,38),4189355),((13,43),3359217),((15,29),21799407),((15,32),43313163),((16,24),3348794),((16,30),12277683),((16,32),1614569),((17,19),13219539),((17,24),17492278),((17,36),39279979),((17,38),29785580),((17,39),8026255),((17,41),4452967),((18,19),42066521),((18,24),16852259),((18,39),7830),((19,27),8970913),((19,29),389709),((19,40),3097218),((19,52),33577355),((20,52),57966204),((21,24),74558499),((21,32),5628072),((21,39),1224828),((22,38),10758418),((23,29),5581608),((24,30),37867443),((24,43),16717720),((24,47),2687204),((24,52),28166973),((24,64),34663350),((25,29),1437226),((25,49),5051796),((27,31),988541),((27,34),2018244),((27,43),70693555),((28,29),60745711),((28,38),6078185),((29,34),57925260),((29,37),986767),((29,46),696609),((29,50),7864588),((29,54),79416850),((29,60),36070898),((29,63),53742447),((30,37),3681949),((30,38),22291090),((30,41),17955657),((30,45),3643252),((30,64),49931282),((31,40),1564468),((31,41),11670378),((32,41),56956734),((32,48),1659989),((32,52),30704643),((36,44),30303413),((37,43),220898),((38,43),43224501),((38,53),15297821),((39,52),78270680),((40,43),11268916),((41,43),24478879),((41,44),33443040),((41,47),176824),((43,45),2608177),((43,53),52943239),((44,52),33904866),((49,52),99952446)],[(#[1,1,2,-2,-1,-1,0,2,0,0,0,-2,0],7548282),(#[-2,-2,1,-1,2,2,0,2,0,0,0,-2,0],68785920),(#[-30,-26,12,-12,26,30,-2,24,5,0,-5,-24,2],129691),(#[-23,-2,30,22,-3,-20,-2,-12,26,26,19,-29,-26],34177),(#[-1,-2,-1,-5,2,7,7,7,-3,-6,-3,1,-3],505674),(#[2,0,-5,4,-1,0,-2,-6,-1,1,-1,7,2],3585451),(#[5,3,-6,-7,2,2,4,3,-3,-6,-5,2,4],482254),(#[-2,0,-2,7,0,-3,-2,-7,2,-1,3,5,1],511161),(#[-7,-1,-8,28,1,-12,-7,-30,8,-6,12,22,3],67516),(#[7,8,-30,-10,9,15,12,0,-11,-30,-11,14,26],21140)]⟩⟩
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
open Finset H14Moment
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
abbrev Desc:=ℤ×ℕ×ℤ×ℕ
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def rv(d:Desc):V:=fun i=>d.1*bit d.2.1 i+d.2.2.1*bit d.2.2.2 i
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def vd(i:Site):Desc:=(1,2^i.val,0,0)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def idesc(i:Ind):Desc:=(1,8191,-3,inds i)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def ld(i:Arc):Desc:=(1,8191,-2,arc i)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def diffV(i j:Site):Desc:=(1,2^i.val,-1,2^j.val)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def lightTags:List Desc:=List.ofFn vd ++ List.ofFn idesc ++ List.ofFn ld ++
 List.ofFn (fun j:Fin 12=>diffV 0 j.succ) ++ List.ofFn (fun j:Fin 3=>diffV 1 (other j))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def heavyTags:List Desc:=List.ofFn vd ++ List.ofFn idesc ++ [((2,arc 0,-1,8191):Desc)] ++
 List.ofFn (fun j:Fin 12=>((1,arc 0,-1,arc ⟨j.val+1,by omega⟩):Desc))
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
structure Align(R:Array (Array ℤ))(tags:List Desc):Prop where
 size:R.size=tags.length
 pt:∀i:Fin R.size,∀j,row R i.val j=rv (atD tags.toArray i.val) j
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
instance(R:Array (Array ℤ))(tags:List Desc):Decidable (Align R tags):=decidable_of_iff (R.size=tags.length ∧ ∀i:Fin R.size,∀j,row R i.val j=rv (atD tags.toArray i.val) j) ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.size,h.pt⟩⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem matchL:Align certRowsCentral lightTags:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem matchH:Align certRowsHeavy heavyTags:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem sem(d:Desc)(w:W):lval (rv d) w=(d.1:ℝ)*sz d.2.1 w+(d.2.2.1:ℝ)*sz d.2.2.2 w:=by
 simp only[lval,rv,sz,Int.cast_add,Int.cast_mul,add_mul,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem fullBit:∀j,bit 8191 j=1:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem fullW(w:W):sz 8191 w=totalW w:=by unfold sz;rw[show bit 8191=fun _=>1 from funext fullBit,oneVal]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem singleBit:∀i j:Site,bit (2^i.val) j=(if j=i then 1 else 0):=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem singleW(w:W)(i:Site):sz (2^i.val) w=w i:=by simp[sz,lval,singleBit,ite_mul]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem alignZone(R:Array (Array ℤ))(tags:List Desc)(e:Align R tags)(w:W)(h:∀d∈tags,0≤ lval (rv d) w):InZone R w:=by
 intro k;by_cases hk:k<R.size
 · have kt:k<tags.toArray.size:=by simpa only[List.size_toArray,←e.size]using hk
   have m:atD tags.toArray k∈tags:=by
    have H:tags.toArray[k]∈tags.toArray:=Array.getElem_mem kt
    simpa only[atD,Array.getElem?_eq_getElem kt,Option.getD_some,List.mem_toArray] using H
   rw[show row R k=rv (atD tags.toArray k)from funext (e.pt ⟨k,hk⟩)];exact h _ m
 · rw[show row R k=fun _=>0 from by funext i;simp[row,rs,Array.getElem?_eq_none (by omega:R.size≤ k)]];simp[lval]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem zL(w:W)(hw:∀i,0≤ w i)(hi:∀i,3*sz (inds i) w≤ totalW w)(ha:∀j,2*sz (arc j) w≤ totalW w)
 (first:∀j,w j≤ w 0)(second:∀j,w (other j)≤ w 1):InZone certRowsCentral w:=by
 apply alignZone _ _ matchL;intro d hd
 simp only[lightTags,List.mem_append,List.mem_ofFn]at hd
 rcases hd with ((((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)|⟨i,rfl⟩)|⟨i,rfl⟩)
 · rw[sem];simp[vd,singleW,hw]
 · rw[sem];simp only[idesc,Int.cast_one,one_mul,fullW,Int.cast_neg,Int.cast_ofNat];linarith only[hi i]
 · rw[sem];simp only[ld,Int.cast_one,one_mul,fullW,Int.cast_neg,Int.cast_ofNat];linarith only[ha i]
 · rw[sem];simp only[diffV,Int.cast_one,Int.cast_neg,one_mul,singleW];linarith only[first i.succ]
 · rw[sem];simp only[diffV,Int.cast_one,Int.cast_neg,one_mul,singleW];linarith only[second i]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem zH(w:W)(hw:∀i,0≤ w i)(hi:∀i,3*sz (inds i) w≤ totalW w)(high:totalW w≤2*sz (arc 0) w)
 (top:∀j,sz (arc j) w≤ sz (arc 0) w):InZone certRowsHeavy w:=by
 apply alignZone _ _ matchH;intro d hd
 simp only[heavyTags,List.mem_append,List.mem_singleton,List.mem_ofFn]at hd
 rcases hd with (((⟨i,rfl⟩|⟨i,rfl⟩)|rfl)|⟨i,rfl⟩)
 · rw[sem];simp[vd,singleW,hw]
 · rw[sem];simp only[idesc,Int.cast_one,one_mul,fullW,Int.cast_neg,Int.cast_ofNat];linarith only[hi i]
 · rw[sem];simp only[Int.cast_one,Int.cast_ofNat,Int.cast_neg,fullW];linarith only[high]
 · rw[sem];simp only[Int.cast_one,Int.cast_neg,one_mul];linarith only[top ⟨i.val+1,by omega⟩]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
def IsInd(S:Finset Site):Prop:=∀i∈S,∀j∈S,graph i j=0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
instance(S:Finset Site):Decidable (IsInd S):=by unfold IsInd;infer_instance
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem indSets:∀j,IsInd (mask (inds j)):=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem atSites(m:ℕ)(w:W):sz m w=∑i∈mask m,w i:=by classical simp[sz,lval,bit,indicator,ite_mul]
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowCentral0:∀j,matrix certRowsCentral dataCentral 169 12 (0:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowCentral1:∀j,matrix certRowsCentral dataCentral 169 12 (1:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowCentral2:∀j,matrix certRowsCentral dataCentral 169 12 (2:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowCentral3:∀j,matrix certRowsCentral dataCentral 169 12 (3:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowCentral4:∀j,matrix certRowsCentral dataCentral 169 12 (4:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowCentral5:∀j,matrix certRowsCentral dataCentral 169 12 (5:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowCentral6:∀j,matrix certRowsCentral dataCentral 169 12 (6:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowCentral7:∀j,matrix certRowsCentral dataCentral 169 12 (7:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowCentral8:∀j,matrix certRowsCentral dataCentral 169 12 (8:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowCentral9:∀j,matrix certRowsCentral dataCentral 169 12 (9:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowCentral10:∀j,matrix certRowsCentral dataCentral 169 12 (10:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowCentral11:∀j,matrix certRowsCentral dataCentral 169 12 (11:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowCentral12:∀j,matrix certRowsCentral dataCentral 169 12 (12:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem validCentral:Valid certRowsCentral dataCentral 169 12:=by
 refine ⟨by decide +kernel,by decide +kernel,by decide,?_⟩
 intro i;fin_cases i
 · exact rowCentral0
 · exact rowCentral1
 · exact rowCentral2
 · exact rowCentral3
 · exact rowCentral4
 · exact rowCentral5
 · exact rowCentral6
 · exact rowCentral7
 · exact rowCentral8
 · exact rowCentral9
 · exact rowCentral10
 · exact rowCentral11
 · exact rowCentral12
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem closeCentral(w:W)(hw:∀i,0≤ w i)(h:InZone certRowsCentral w):Conclusion 169 12 w:=sound _ _ _ _ validCentral _ hw h
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowHeavy0:∀j,matrix certRowsHeavy dataHeavy 169 12 (0:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowHeavy1:∀j,matrix certRowsHeavy dataHeavy 169 12 (1:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowHeavy2:∀j,matrix certRowsHeavy dataHeavy 169 12 (2:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowHeavy3:∀j,matrix certRowsHeavy dataHeavy 169 12 (3:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowHeavy4:∀j,matrix certRowsHeavy dataHeavy 169 12 (4:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowHeavy5:∀j,matrix certRowsHeavy dataHeavy 169 12 (5:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowHeavy6:∀j,matrix certRowsHeavy dataHeavy 169 12 (6:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowHeavy7:∀j,matrix certRowsHeavy dataHeavy 169 12 (7:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowHeavy8:∀j,matrix certRowsHeavy dataHeavy 169 12 (8:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowHeavy9:∀j,matrix certRowsHeavy dataHeavy 169 12 (9:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowHeavy10:∀j,matrix certRowsHeavy dataHeavy 169 12 (10:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowHeavy11:∀j,matrix certRowsHeavy dataHeavy 169 12 (11:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem rowHeavy12:∀j,matrix certRowsHeavy dataHeavy 169 12 (12:Fin 13) j ≤ 0:=by decide +kernel
end ErdosRamseyArc
end

section
namespace ErdosRamseyArc
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem validHeavy:Valid certRowsHeavy dataHeavy 169 12:=by
 refine ⟨by decide +kernel,by decide +kernel,by decide,?_⟩
 intro i;fin_cases i
 · exact rowHeavy0
 · exact rowHeavy1
 · exact rowHeavy2
 · exact rowHeavy3
 · exact rowHeavy4
 · exact rowHeavy5
 · exact rowHeavy6
 · exact rowHeavy7
 · exact rowHeavy8
 · exact rowHeavy9
 · exact rowHeavy10
 · exact rowHeavy11
 · exact rowHeavy12
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem closeHeavy(w:W)(hw:∀i,0≤ w i)(h:InZone certRowsHeavy w):Conclusion 169 12 w:=sound _ _ _ _ validHeavy _ hw h
end ErdosRamseyArc
end

section

namespace ErdosRamseyArc
open Finset H14Moment
theorem sharp(w:W)(hw:∀i,0≤ w i)(ind:∀S:Finset Site,IsInd S→3*(∑i∈S,w i)≤∑i,w i):
 ∃x:W,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧
 169*qval graph x≤6*(totalW w)^2:=by
 have use:Conclusion 169 12 w:=reduce
  (fun w h0 hI ha one two=>closeCentral w h0 (zL w h0 hI ha one two))
  (fun w h0 hI ha top=>closeHeavy w h0 (zH w h0 hI ha top)) w hw (fun i=>by rw[atSites];exact ind _ (indSets i))
 obtain ⟨x,box,half,b⟩:=use;refine ⟨x,box,half,?_⟩;norm_num at b ⊢;linarith only[b]
end ErdosRamseyArc
end
end Erdos128Ramsey169

open Finset Erdos128Ramsey169 Erdos128Ramsey169.H14Moment Erdos128Ramsey169.ErdosRamseyArc in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R6.H1 :=by
 intro w hw ind
 have hi(S:Finset (Fin 13))(h:IsInd S):3*(∑i∈S,w i)≤∑i,w i:=by
  apply ind S;intro i hi j hj bad;have z:=h i hi j hj;unfold graph at z;rw[if_pos bad]at z;omega
 obtain ⟨x,box,mass,cost⟩:=sharp w hw hi
 refine ⟨x,box,mass,?_⟩
 have eq:qval graph x=(∑i:Fin 13,∑j:Fin 13,if (i.val+13-j.val)%13∈([4,6,7,9]:List ℕ)then x i*x j else 0):=by
  unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases a:(i.val+13-j.val)%13∈([4,6,7,9]:List ℕ)
  · simp only[graph,if_pos a,Int.cast_one,one_mul]
  · simp only[graph,if_neg a,Int.cast_zero,zero_mul]
 rw[eq]at cost;exact cost
