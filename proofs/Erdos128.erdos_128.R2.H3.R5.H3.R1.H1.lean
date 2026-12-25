import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H3_R1
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict character classification for prime two-distance Cayley templates

Nine residues in eight short bins give a small signed second step while
retaining a bounded nonzero first step. Bézout's identity places two
nondegenerate integer speeds in [2/5,3/5]; nearest-integer rounding keeps
both strictly inside the middle third. The exceptional 2:1 slopes precisely
match the forbidden triangle equations. The remaining small prime cases
are verified by ordinary Lean kernel decisions; the Ramsey graph at 13 is
explicitly outside this arithmetic character classification. This proves
one necessary graph-homomorphism lemma, not all of Erdős #128. -/
-- Credit: @damred
namespace PrimeTwoDistanceWorkspace
section
/- A simultaneous strict middle-third character, once two small
nondegenerate signed steps on a circle have been found. -/
namespace ErdosCircleTwoSpeeds25
def Mid (p z : ℤ) : Prop := ∃ q : ℤ, p < 3*(z-p*q) ∧ 3*(z-p*q) < 2*p
theorem midNeg {p z : ℤ} (h : Mid p z) : Mid p (-z) := by
 obtain ⟨q,h₁,h₂⟩:=h
 refine ⟨-q-1,?_,?_⟩ <;> linarith
theorem midShift {p x y : ℤ} (h : x ≡ y [ZMOD p]) (v : Mid p x) : Mid p y := by
 obtain ⟨q,hq⟩:=Int.modEq_iff_dvd.mp h
 obtain ⟨l,h₁,h₂⟩:=v
 refine ⟨l+q,?_,?_⟩ <;> linarith

private theorem close (p a q : ℤ) (t : ℝ) (hp : 0 < p) (ha : 0 ≤ a) (hs : 8*a < p)
 (lo : (2:ℝ)/5 ≤ a*t-q) (hi : a*t-q ≤ (3:ℝ)/5) :
 Mid p (a*⌊(p:ℝ)*t+1/2⌋) := by
 let k : ℤ := ⌊(p:ℝ)*t+1/2⌋
 have low : (p:ℝ)*t+1/2<(k:ℝ)+1:=Int.lt_floor_add_one _
 have up : (k:ℝ)≤(p:ℝ)*t+1/2:=Int.floor_le _
 have a₀ : (0:ℝ)≤ a:=by exact_mod_cast ha
 have p₀ : (0:ℝ)<p:=by exact_mod_cast hp
 have s : 8*(a:ℝ)<p:=by exact_mod_cast hs
 have left : (p:ℝ)<3*((a:ℝ)*k-p*q):=by
  nlinarith only[mul_le_mul_of_nonneg_left lo p₀.le,
    mul_le_mul_of_nonneg_left low.le a₀,s,p₀]
 have right : 3*((a:ℝ)*k-p*q)<2*p:=by
  nlinarith only[mul_le_mul_of_nonneg_left hi p₀.le,
    mul_le_mul_of_nonneg_left up a₀,s,p₀]
 exact ⟨q,by exact_mod_cast left,by exact_mod_cast right⟩

private theorem rays (A B : ℕ) (ap : 0<A) (bp : 0<B)
 (ex1 : A≠2*B) (ex2 : B≠2*A) :
 ∃ (t:ℝ) (u v:ℤ), (2:ℝ)/5≤ A*t-u ∧ A*t-u≤(3:ℝ)/5 ∧
                     (2:ℝ)/5≤ B*t-v ∧ B*t-v≤(3:ℝ)/5 := by
 let g:=Nat.gcd A B
 have gg : 0<g:=Nat.gcd_pos_of_pos_left B ap
 obtain ⟨i,ei⟩:=Nat.gcd_dvd_left A B
 obtain ⟨j,ej⟩:=Nat.gcd_dvd_right A B
 change A=g*i at ei
 change B=g*j at ej
 have ip : 0 < i:=by
  by_contra! h
  have hh : i=0:=by omega
  rw[hh,mul_zero]at ei
  omega
 have jp : 0 < j:=by
  by_contra! h
  have hh : j=0:=by omega
  rw[hh,mul_zero]at ej
  omega
 let L:=i+j
 have en : L≠3:=by
  intro hl
  have two : (i=1 ∧ j=2) ∨ (i=2 ∧ j=1):=by dsimp[L] at hl;omega
  rcases two with ⟨h1,h2⟩|⟨h1,h2⟩
  · apply ex2;rw[ei,ej,h1,h2];ring
  · apply ex1;rw[ei,ej,h1,h2];ring
 let h:=L/2
 have f₁ : 2*L≤5*h:=by
  have z:2≤ L:=by dsimp[L];omega
  dsimp only[h];omega
 have f₂ : 5*h≤3*L:=by dsimp[h];omega
 have D : A+B=g*L:=by rw[ei,ej];dsimp[L];ring
 have dpos : 0 < (A:ℝ)+B:=by positivity
 let u : ℤ := -Nat.gcdB A B *h
 let s : ℤ := (Nat.gcdA A B-Nat.gcdB A B)*h
 let v : ℤ := s-u-1
 have bez : (g:ℤ)=(A:ℤ)*Nat.gcdA A B+(B:ℤ)*Nat.gcdB A B:=Nat.gcd_eq_gcd_ab A B
 have ass : (A:ℤ)*s=((A:ℤ)+B)*u+(g:ℤ)*h:=by
  dsimp only[s,u];rw[bez];ring
 have bss : (B:ℤ)*s=((A:ℤ)+B)*v+(((A:ℤ)+B)-(g:ℤ)*h):=by
  dsimp only[v];linear_combination -ass
 have ass' : (A:ℝ)*s=((A:ℝ)+B)*u+(g:ℝ)*h:=by exact_mod_cast ass
 have bss' : (B:ℝ)*s=((A:ℝ)+B)*v+(((A:ℝ)+B)-(g:ℝ)*h):=by exact_mod_cast bss
 have bounds₁ : 2*((A:ℝ)+B) ≤ 5*((g:ℝ)*h):=by
  have z:=Nat.mul_le_mul_left g f₁
  rw[mul_left_comm g 2,mul_left_comm g 5,←D] at z
  exact_mod_cast z
 have bounds₂ : 5*((g:ℝ)*h) ≤ 3*((A:ℝ)+B):=by
  have z:=Nat.mul_le_mul_left g f₂
  rw[mul_left_comm g 5,mul_left_comm g 3,←D] at z
  exact_mod_cast z
 refine ⟨(s:ℝ)/((A:ℝ)+B),u,v,?_,?_,?_,?_⟩ <;>
  field_simp [dpos] <;> linarith only[ass',bss',bounds₁,bounds₂]

theorem simultaneous (p A B : ℕ) (ap : 0<A) (bp : 0<B) (asize : 8*A < p) (bsize : 8*B < p)
 (ex1 : A≠2*B) (ex2 : B≠2*A) :
 ∃ k : ℤ, Mid p ((A:ℤ)*k) ∧ Mid p ((B:ℤ)*k) := by
 obtain ⟨t,u,v,al,au,bl,bu⟩:=rays A B ap bp ex1 ex2
 have pp : (0:ℤ)<p:=by omega
 refine ⟨_,close p A u t pp (by positivity) (by exact_mod_cast asize) al au,
   close p B v t pp (by positivity) (by exact_mod_cast bsize) bl bu⟩
end ErdosCircleTwoSpeeds25
end

section
/- The one-dimensional pigeonhole for a prime-order two-distance template.
This step is valid on every sufficiently large cycle. -/
namespace ErdosCircleShortStep25
private theorem sameBox (p x y:ℕ)(pp:0<p)(e:8*x/p=8*y/p):
 8*(x-y)<p ∧ 8*(y-x)<p:=by
 have a:=Nat.mod_add_div (8*x) p
 have b:=Nat.mod_add_div (8*y) p
 have c:=Nat.mod_lt (8*x) pp
 have d:=Nat.mod_lt (8*y) pp
 rw[e]at a
 omega
theorem shortStep(p:ℕ)(r:ZMod p)(hp:64<p):
 ∃ (step : ℕ) (offset : ℤ), 1 ≤ step ∧ step ≤ 8 ∧ 8 * offset.natAbs < p ∧ (offset : ZMod p) = (step : ZMod p) * r:=by
 let : NeZero p:=⟨by omega⟩
 have pp:0<p:=by omega
 let u (i:Fin 9):ℕ:=((i.val:ZMod p)*r).val
 have ul(i:Fin 9):u i<p:=ZMod.val_lt _
 have cu(i:Fin 9):(u i:ZMod p)=(i.val:ZMod p)*r:=ZMod.natCast_zmod_val _
 let box(i:Fin 9):Fin 8:=⟨8*u i/p,(Nat.div_lt_iff_lt_mul pp).2 (by have z:=ul i;omega)⟩
 obtain ⟨i₀,j₀,ne,eq⟩:=Fintype.exists_ne_map_eq_of_card_lt box (by decide)
 obtain ⟨i,j,lt,e⟩:∃i j:Fin 9,i<j ∧ box i=box j:=by
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨_,_,l,eq⟩
  · exact ⟨_,_,l,eq.symm⟩
 have ij:i.val<j.val:=lt
 have m0:0<j.val-i.val:=by omega
 have ml:j.val-i.val≤8:=by have J:=j.isLt;omega
 have ab:=sameBox p (u j) (u i) pp (congrArg Fin.val e.symm)
 let b:ℤ:=(u j:ℤ)-(u i:ℤ)
 refine ⟨j.val-i.val,b,m0,ml,?_,?_⟩
 · by_cases s:u i≤ u j
   · have bb:b=((u j-u i:ℕ):ℤ):=by dsimp[b];omega
     rw[bb,Int.natAbs_natCast];exact ab.1
   · have bb:b= -((u i-u j:ℕ):ℤ):=by dsimp[b];omega
     rw[bb,Int.natAbs_neg,Int.natAbs_natCast];exact ab.2
 · dsimp only[b];push_cast;rw[cu,cu,Nat.cast_sub (by omega : i.val≤ j.val)];ring
end ErdosCircleShortStep25
end

section
/- The normalized prime-order two-distance template at large orders. -/
namespace ErdosCirclePrime25
open ErdosCircleTwoSpeeds25 ErdosCircleShortStep25
private theorem ratios {K:Type*} [Field K] (m r y:K)(mx:m≠0)(r0:r≠0)(rp:r≠2)(rm:r≠ -2)
 (rd:2*r≠1)(rn:2*r≠ -1)(y0:y=m*r ∨ y= -(m*r)) : y≠0 ∧ y≠2*m ∧ m≠2*y:=by
 rcases y0 with h|h
 · subst y
   refine ⟨mul_ne_zero mx r0,?_,?_⟩
   · intro e;apply rp;apply mul_left_cancel₀ mx;linear_combination e
   · intro e;apply rd;apply mul_left_cancel₀ mx;linear_combination -e
 · subst y
   refine ⟨neg_ne_zero.mpr (mul_ne_zero mx r0),?_,?_⟩
   · intro e;apply rm;apply mul_left_cancel₀ mx;linear_combination -e
   · intro e;apply rn;apply mul_left_cancel₀ mx;linear_combination e
theorem large(p r:ℕ)[Fact p.Prime](hp:64<p)
 (r0:(r:ZMod p)≠0)(rp:(r:ZMod p)≠2)(rm:(r:ZMod p)≠ -2)
 (rd:2*(r:ZMod p)≠1)(rn:2*(r:ZMod p)≠ -1):
 ∃ k:ℤ,Mid p k ∧ Mid p (k*r):=by
 obtain ⟨m,b,mp,ml,bs,be⟩:=shortStep p (r:ZMod p) hp
 have mx:(m:ZMod p)≠0:=by
  intro z
  have div:p∣m:=(ZMod.natCast_eq_zero_iff ..).mp z
  have le:=Nat.le_of_dvd mp div
  omega
 have choose:(b.natAbs:ℤ)=b ∨ (b.natAbs:ℤ)= -b:=by
  rw[Int.natCast_natAbs];exact abs_choice b
 have bmod:(b.natAbs:ZMod p)=(m:ZMod p)*r ∨ (b.natAbs:ZMod p)= -((m:ZMod p)*r):=by
  rcases choose with h|h
  · left;have z:=congrArg (fun q:ℤ=>(q:ZMod p)) h;simp only[Int.cast_natCast]at z;exact z.trans be
  · right;have z:=congrArg (fun q:ℤ=>(q:ZMod p)) h;simp only[Int.cast_natCast,Int.cast_neg]at z;rw[be]at z;exact z
 obtain ⟨b0,b2,d2⟩:=ratios (m:ZMod p) (r:ZMod p) (b.natAbs:ZMod p) mx r0 rp rm rd rn bmod
 have bp:0<b.natAbs:=by
  by_contra! h
  have hz:b.natAbs=0:=by omega
  apply b0;rw[hz];norm_num
 have ex1:m≠2*b.natAbs:=by intro e;apply d2;exact_mod_cast congrArg (fun q:ℕ=>(q:ZMod p)) e
 have ex2:b.natAbs≠2*m:=by intro e;apply b2;exact_mod_cast congrArg (fun q:ℕ=>(q:ZMod p)) e
 obtain ⟨j,ma,mb⟩:=simultaneous p m b.natAbs mp bp (by omega) bs ex1 ex2
 have signed:Mid p (b*j):=by
  rcases choose with h|h
  · simpa only[h] using mb
  · rw[h,neg_mul]at mb;simpa only[neg_neg] using midNeg mb
 refine ⟨(m:ℤ)*j,ma,midShift ((ZMod.intCast_eq_intCast_iff ..).mp ?_) signed⟩
 push_cast;rw[be];ring
end ErdosCirclePrime25
end

section
/- Exhaustive small prime-order audit with ordinary finite decisions; no native
decider or external code is a premise. The Ramsey 13 exception is explicit. -/
namespace ErdosCirclePrimeFinite25
open ErdosCircleTwoSpeeds25
private def tiny (p:ℕ) : Prop := Nat.Prime p → ∀r:Fin p,
 (r.val:ZMod p)≠0 → (r.val:ZMod p)≠2 → (r.val:ZMod p)≠ -2 →
 2*(r.val:ZMod p)≠1 → 2*(r.val:ZMod p)≠ -1 →
 (p≠13 ∨ (r.val≠5 ∧ r.val≠8)) →
 ∃ k:Fin p, (p < 3*k.val ∧ 3*k.val<2*p) ∧ (p < 3*((k.val*r.val)%p) ∧ 3*((k.val*r.val)%p)<2*p)
private instance(p:ℕ):Decidable (tiny p):=by unfold tiny;infer_instance
private theorem p0:tiny 0:=by decide +kernel
private theorem p1:tiny 1:=by decide +kernel
private theorem p2:tiny 2:=by decide +kernel
private theorem p3:tiny 3:=by decide +kernel
private theorem p4:tiny 4:=by decide +kernel
private theorem p5:tiny 5:=by decide +kernel
private theorem p6:tiny 6:=by decide +kernel
private theorem p7:tiny 7:=by decide +kernel
private theorem p8:tiny 8:=by decide +kernel
private theorem p9:tiny 9:=by decide +kernel
private theorem p10:tiny 10:=by decide +kernel
private theorem p11:tiny 11:=by decide +kernel
private theorem p12:tiny 12:=by decide +kernel
private theorem p13:tiny 13:=by decide +kernel
private theorem p14:tiny 14:=by decide +kernel
private theorem p15:tiny 15:=by decide +kernel
private theorem p16:tiny 16:=by decide +kernel
private theorem p17:tiny 17:=by decide +kernel
private theorem p18:tiny 18:=by decide +kernel
private theorem p19:tiny 19:=by decide +kernel
private theorem p20:tiny 20:=by decide +kernel
private theorem p21:tiny 21:=by decide +kernel
private theorem p22:tiny 22:=by decide +kernel
private theorem p23:tiny 23:=by decide +kernel
private theorem p24:tiny 24:=by decide +kernel
private theorem p25:tiny 25:=by decide +kernel
private theorem p26:tiny 26:=by decide +kernel
private theorem p27:tiny 27:=by decide +kernel
private theorem p28:tiny 28:=by decide +kernel
private theorem p29:tiny 29:=by decide +kernel
private theorem p30:tiny 30:=by decide +kernel
private theorem p31:tiny 31:=by decide +kernel
private theorem p32:tiny 32:=by decide +kernel
private theorem p33:tiny 33:=by decide +kernel
private theorem p34:tiny 34:=by decide +kernel
private theorem p35:tiny 35:=by decide +kernel
private theorem p36:tiny 36:=by decide +kernel
private theorem p37:tiny 37:=by decide +kernel
private theorem p38:tiny 38:=by decide +kernel
private theorem p39:tiny 39:=by decide +kernel
private theorem p40:tiny 40:=by decide +kernel
private theorem p41:tiny 41:=by decide +kernel
private theorem p42:tiny 42:=by decide +kernel
private theorem p43:tiny 43:=by decide +kernel
private theorem p44:tiny 44:=by decide +kernel
private theorem p45:tiny 45:=by decide +kernel
private theorem p46:tiny 46:=by decide +kernel
private theorem p47:tiny 47:=by decide +kernel
private theorem p48:tiny 48:=by decide +kernel
private theorem p49:tiny 49:=by decide +kernel
private theorem p50:tiny 50:=by decide +kernel
private theorem p51:tiny 51:=by decide +kernel
private theorem p52:tiny 52:=by decide +kernel
private theorem p53:tiny 53:=by decide +kernel
private theorem p54:tiny 54:=by decide +kernel
private theorem p55:tiny 55:=by decide +kernel
private theorem p56:tiny 56:=by decide +kernel
private theorem p57:tiny 57:=by decide +kernel
private theorem p58:tiny 58:=by decide +kernel
private theorem p59:tiny 59:=by decide +kernel
private theorem p60:tiny 60:=by decide +kernel
private theorem p61:tiny 61:=by decide +kernel
private theorem p62:tiny 62:=by decide +kernel
private theorem p63:tiny 63:=by decide +kernel
private theorem p64:tiny 64:=by decide +kernel
private theorem allTiny(p:Fin 65):tiny p.val:=by
 fin_cases p
 · exact p0
 · exact p1
 · exact p2
 · exact p3
 · exact p4
 · exact p5
 · exact p6
 · exact p7
 · exact p8
 · exact p9
 · exact p10
 · exact p11
 · exact p12
 · exact p13
 · exact p14
 · exact p15
 · exact p16
 · exact p17
 · exact p18
 · exact p19
 · exact p20
 · exact p21
 · exact p22
 · exact p23
 · exact p24
 · exact p25
 · exact p26
 · exact p27
 · exact p28
 · exact p29
 · exact p30
 · exact p31
 · exact p32
 · exact p33
 · exact p34
 · exact p35
 · exact p36
 · exact p37
 · exact p38
 · exact p39
 · exact p40
 · exact p41
 · exact p42
 · exact p43
 · exact p44
 · exact p45
 · exact p46
 · exact p47
 · exact p48
 · exact p49
 · exact p50
 · exact p51
 · exact p52
 · exact p53
 · exact p54
 · exact p55
 · exact p56
 · exact p57
 · exact p58
 · exact p59
 · exact p60
 · exact p61
 · exact p62
 · exact p63
 · exact p64
private theorem residue (p z:ℕ)(v: p<3*(z%p) ∧ 3*(z%p)<2*p) : Mid p z:=by
 have de:=Nat.mod_add_div z p
 have e:(z:ℤ)-(p:ℤ)*((z/p:ℕ):ℤ)=((z%p:ℕ):ℤ):=by
  have zz : ((z%p:ℕ):ℤ)+(p:ℤ)*((z/p:ℕ):ℤ)=z:=by exact_mod_cast de
  omega
 refine ⟨(z/p:ℕ),?_,?_⟩ <;> rw[e] <;> omega
theorem all (p:ℕ)[Fact p.Prime](r:Fin p)
 (r0:(r.val:ZMod p)≠0)(rp:(r.val:ZMod p)≠2)(rm:(r.val:ZMod p)≠ -2)
 (rd:2*(r.val:ZMod p)≠1)(rn:2*(r.val:ZMod p)≠ -1)
 (exception:p≠13 ∨ (r.val≠5 ∧ r.val≠8)):
 ∃k:ℤ,Mid p k ∧ Mid p (k*r.val):=by
 by_cases h:64<p
 · exact ErdosCirclePrime25.large p r.val h r0 rp rm rd rn
 · obtain ⟨k,ha,hb⟩:=allTiny ⟨p,by omega⟩ Fact.out r r0 rp rm rd rn exception
   refine ⟨k.val,⟨0,?_,?_⟩,?_⟩
   · simp only[mul_zero,sub_zero];exact_mod_cast ha.1
   · simp only[mul_zero,sub_zero];exact_mod_cast ha.2
   · exact_mod_cast residue p (k.val*r.val) hb
end ErdosCirclePrimeFinite25
end
end PrimeTwoDistanceWorkspace
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R1.H1 := by
 intro p hp r
 exact PrimeTwoDistanceWorkspace.ErdosCirclePrimeFinite25.all p r
