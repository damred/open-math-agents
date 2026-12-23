import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
/- Bound the centered score on the two mixed-corner classes in @sbkoth's
reduction. The passage from the original grid to centered divisor moments is
due to @thehalvo. Once the labels 48, 24 and 30 occupy three specified corners,
the remaining corner carries 36 or 42. Each case uses real integer prices on
divisor groups and the 49 positions. A local bound earmarks at most one
additional rebate for a specified label and square; an assignment violating
that square's price margin cannot exceed the target. Terminal price books
bound all survivors. The actual numerical winner is not claimed as new. -/

open scoped BigOperators
open Finset

namespace SevenRadialMass
def labels (d : ℕ) : Finset (Fin 49) := univ.filter (fun i => d ∣ i.val+1)
def mass (i : Fin 49) : ℤ := (#[49,73,81,97,85,121,91,121,111,125,89,161,85,133,141,145,81,163,85,165,147,133,93,201,85,109,111,157,49,197,49,145,121,105,127,203,49,109,117,189,49,205,49,157,171,117,49,225,91] : Array ℤ)[i.val]?.getD 0
theorem count : ∀ d : Fin 25, (labels d.val).card=49/d.val := by
  dsimp only [labels]; decide +kernel
theorem massExact (i : Fin 49) :
    (∑ d ∈ Icc 1 24, if i ∈ labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0)=mass i := by
  have cheap : ∀ j : Fin 49,
      (∑ d ∈ Icc 1 24, if d ∣ j.val+1 then (d.totient:ℤ)*((49/d:ℕ):ℤ) else 0)=mass j := by
    dsimp only [mass]; decide +kernel
  rw [← cheap i]
  apply Finset.sum_congr rfl
  intro d hd
  have le := (Finset.mem_Icc.mp hd).2
  have c : (labels d).card=49/d := count ⟨d,by omega⟩
  rw [c]
  simp only [labels,Finset.mem_filter,Finset.mem_univ,true_and]
end SevenRadialMass



/-! The seven-square Delacorte grid: a corner 48 cannot attain the target
when 24 is not its antipode. One radial price table handles all positions except
the two neighbors of the antipode. A second table and bounded original
divisor centroids close those positions, which form one square-symmetry orbit.
The radial/centroid approach and eight-pair correction are precedented; see
Magicalliuning’s DelacorteSevenCoupled and the geometric reductions of @thehalvo.
These local inequalities, physical registration and two-price certificate were
derived independently. -/
namespace SevenNearOriginalMessages
def x (s:ℕ) : ℤ := ((s/7:ℕ):ℤ)-3
def y (s:ℕ) : ℤ := ((s%7:ℕ):ℤ)-3
def r (s:ℕ) : ℤ := (x s)^2+(y s)^2
def value (a:Array ℤ) (i:ℕ) : ℤ := a[i]?.getD (-10000000)
def W : Array ℤ := #[49,73,81,97,85,121,91,121,111,125,89,161,85,133,141,145,81,163,85,165,147,133,93,201,85,109,111,157,49,197,49,145,121,105,127,203,49,109,117,189,49,205,49,157,171,117,49,225,91]
abbrev Cell := Fin 49
def st (d:ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def trueCost (q:Cell→Cell) (d:ℕ) : ℤ := (d.totient:ℤ)*
    ((∑ i ∈ st d, x (q i).val)^2+(∑ i ∈ st d, y (q i).val)^2)
def gross (q:Cell→Cell) : ℤ := ∑ i, value W i.val*r (q i).val
def trueScore (q:Cell→Cell) : ℤ := gross q - ∑ d ∈ Icc 1 24, trueCost q d
end SevenNearOriginalMessages

namespace SevenPhysicalActions
abbrev Cell := Fin 49
def x (s:Cell) : ℤ := ((s.val/7:ℕ):ℤ)-3
def y (s:Cell) : ℤ := ((s.val%7:ℕ):ℤ)-3
def r (s:Cell) : ℤ := (x s)^2+(y s)^2
def anti (c b:Cell) : ℤ := (x c+x b)^2+(y c+y b)^2
def table (k:Fin 8) : Array (Fin 49) := (#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48],#[42,43,44,45,46,47,48,35,36,37,38,39,40,41,28,29,30,31,32,33,34,21,22,23,24,25,26,27,14,15,16,17,18,19,20,7,8,9,10,11,12,13,0,1,2,3,4,5,6],#[6,5,4,3,2,1,0,13,12,11,10,9,8,7,20,19,18,17,16,15,14,27,26,25,24,23,22,21,34,33,32,31,30,29,28,41,40,39,38,37,36,35,48,47,46,45,44,43,42],#[48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0],#[0,7,14,21,28,35,42,1,8,15,22,29,36,43,2,9,16,23,30,37,44,3,10,17,24,31,38,45,4,11,18,25,32,39,46,5,12,19,26,33,40,47,6,13,20,27,34,41,48],#[6,13,20,27,34,41,48,5,12,19,26,33,40,47,4,11,18,25,32,39,46,3,10,17,24,31,38,45,2,9,16,23,30,37,44,1,8,15,22,29,36,43,0,7,14,21,28,35,42],#[42,35,28,21,14,7,0,43,36,29,22,15,8,1,44,37,30,23,16,9,2,45,38,31,24,17,10,3,46,39,32,25,18,11,4,47,40,33,26,19,12,5,48,41,34,27,20,13,6],#[48,41,34,27,20,13,6,47,40,33,26,19,12,5,46,39,32,25,18,11,4,45,38,31,24,17,10,3,44,37,30,23,16,9,2,43,36,29,22,15,8,1,42,35,28,21,14,7,0]] : Array (Array (Fin 49)))[k.val]?.getD #[]
def act (k:Fin 8) (s:Cell) : Cell := ((table k)[s.val]?).getD 0
theorem choose : ∀ c b:Cell, r c=18 → anti c b=1 → ∃ k:Fin 8, act k c=0 ∧ act k b=41 := by decide +kernel
theorem invertible : ∀ k:Fin 8, ∀ a b:Cell, act k a = act k b → a=b := by
  let back (k : Fin 8) : Fin 8 := ((#[0,1,2,3,4,6,5,7] : Array (Fin 8))[k.val]?).getD 0
  have inv : ∀ k : Fin 8, ∀ s : Cell, act (back k) (act k s) = s := by
    dsimp only [back]; decide +kernel
  intro k a b h
  exact (inv k a).symm.trans ((congrArg (act (back k)) h).trans (inv k b))
theorem x0 : ∀ s:Cell, x (act 0 s) = x s := by decide +kernel
theorem y0 : ∀ s:Cell, y (act 0 s) = y s := by decide +kernel
theorem x1 : ∀ s:Cell, x (act 1 s) = -(x s) := by decide +kernel
theorem y1 : ∀ s:Cell, y (act 1 s) = y s := by decide +kernel
theorem x2 : ∀ s:Cell, x (act 2 s) = x s := by decide +kernel
theorem y2 : ∀ s:Cell, y (act 2 s) = -(y s) := by decide +kernel
theorem x3 : ∀ s:Cell, x (act 3 s) = -(x s) := by decide +kernel
theorem y3 : ∀ s:Cell, y (act 3 s) = -(y s) := by decide +kernel
theorem x4 : ∀ s:Cell, x (act 4 s) = y s := by decide +kernel
theorem y4 : ∀ s:Cell, y (act 4 s) = x s := by decide +kernel
theorem x5 : ∀ s:Cell, x (act 5 s) = y s := by decide +kernel
theorem y5 : ∀ s:Cell, y (act 5 s) = -(x s) := by decide +kernel
theorem x6 : ∀ s:Cell, x (act 6 s) = -(y s) := by decide +kernel
theorem y6 : ∀ s:Cell, y (act 6 s) = x s := by decide +kernel
theorem x7 : ∀ s:Cell, x (act 7 s) = -(y s) := by decide +kernel
theorem y7 : ∀ s:Cell, y (act 7 s) = -(x s) := by decide +kernel
theorem radial (k:Fin 8) (s:Cell) : r (act k s) = r s := by
  revert k s
  decide +kernel

/-- Entire centroid loss, not only individual radial distances, is invariant. -/
theorem centroid (k:Fin 8) {ι:Type*} (I:Finset ι) (g:ι→Cell) :
    (∑ i ∈ I, x (act k (g i)))^2+(∑ i ∈ I, y (act k (g i)))^2 =
    (∑ i ∈ I, x (g i))^2+(∑ i ∈ I, y (g i))^2 := by
  have casesAll : ∀ t : Fin 8, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by decide
  rcases casesAll k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hx : (∑ i ∈ I, x (act (0 : Fin 8) (g i))) = ∑ i ∈ I, (x (g i)) :=
      Finset.sum_congr rfl (fun i _ => x0 (g i))
    have hy : (∑ i ∈ I, y (act (0 : Fin 8) (g i))) = ∑ i ∈ I, (y (g i)) :=
      Finset.sum_congr rfl (fun i _ => y0 (g i))
    rw [hx, hy] <;> simp only [Finset.sum_neg_distrib] <;> ring
  · have hx : (∑ i ∈ I, x (act (1 : Fin 8) (g i))) = ∑ i ∈ I, -(x (g i)) :=
      Finset.sum_congr rfl (fun i _ => x1 (g i))
    have hy : (∑ i ∈ I, y (act (1 : Fin 8) (g i))) = ∑ i ∈ I, (y (g i)) :=
      Finset.sum_congr rfl (fun i _ => y1 (g i))
    rw [hx, hy] <;> simp only [Finset.sum_neg_distrib] <;> ring
  · have hx : (∑ i ∈ I, x (act (2 : Fin 8) (g i))) = ∑ i ∈ I, (x (g i)) :=
      Finset.sum_congr rfl (fun i _ => x2 (g i))
    have hy : (∑ i ∈ I, y (act (2 : Fin 8) (g i))) = ∑ i ∈ I, -(y (g i)) :=
      Finset.sum_congr rfl (fun i _ => y2 (g i))
    rw [hx, hy] <;> simp only [Finset.sum_neg_distrib] <;> ring
  · have hx : (∑ i ∈ I, x (act (3 : Fin 8) (g i))) = ∑ i ∈ I, -(x (g i)) :=
      Finset.sum_congr rfl (fun i _ => x3 (g i))
    have hy : (∑ i ∈ I, y (act (3 : Fin 8) (g i))) = ∑ i ∈ I, -(y (g i)) :=
      Finset.sum_congr rfl (fun i _ => y3 (g i))
    rw [hx, hy] <;> simp only [Finset.sum_neg_distrib] <;> ring
  · have hx : (∑ i ∈ I, x (act (4 : Fin 8) (g i))) = ∑ i ∈ I, (y (g i)) :=
      Finset.sum_congr rfl (fun i _ => x4 (g i))
    have hy : (∑ i ∈ I, y (act (4 : Fin 8) (g i))) = ∑ i ∈ I, (x (g i)) :=
      Finset.sum_congr rfl (fun i _ => y4 (g i))
    rw [hx, hy]; ring
  · have hx : (∑ i ∈ I, x (act (5 : Fin 8) (g i))) = ∑ i ∈ I, (y (g i)) :=
      Finset.sum_congr rfl (fun i _ => x5 (g i))
    have hy : (∑ i ∈ I, y (act (5 : Fin 8) (g i))) = ∑ i ∈ I, -(x (g i)) :=
      Finset.sum_congr rfl (fun i _ => y5 (g i))
    rw [hx, hy] <;> simp only [Finset.sum_neg_distrib] <;> ring
  · have hx : (∑ i ∈ I, x (act (6 : Fin 8) (g i))) = ∑ i ∈ I, -(y (g i)) :=
      Finset.sum_congr rfl (fun i _ => x6 (g i))
    have hy : (∑ i ∈ I, y (act (6 : Fin 8) (g i))) = ∑ i ∈ I, (x (g i)) :=
      Finset.sum_congr rfl (fun i _ => y6 (g i))
    rw [hx, hy] <;> simp only [Finset.sum_neg_distrib] <;> ring
  · have hx : (∑ i ∈ I, x (act (7 : Fin 8) (g i))) = ∑ i ∈ I, -(y (g i)) :=
      Finset.sum_congr rfl (fun i _ => x7 (g i))
    have hy : (∑ i ∈ I, y (act (7 : Fin 8) (g i))) = ∑ i ∈ I, -(x (g i)) :=
      Finset.sum_congr rfl (fun i _ => y7 (g i))
    rw [hx, hy] <;> simp only [Finset.sum_neg_distrib] <;> ring
end SevenPhysicalActions


/- The cheaper radial invoice covers every case except the neighbor of the antipode. -/
open scoped BigOperators
open Finset
namespace SevenMixedOriginalObjective
abbrev C := Fin 7 × Fin 7
abbrev I := Fin 49
def px (s:C) : ℤ := 2*(s.1.val:ℤ)-6
def py (s:C) : ℤ := 2*(s.2.val:ℤ)-6
def radial (s:C) : ℤ := px s ^ 2 + py s ^ 2
def antiDist (a b:C) : ℤ := (px a+px b)^2+(py a+py b)^2
def registered (g:I→C) : ℤ :=
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7:ℤ)-1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7:ℤ)-1)
  ∑ d ∈ Icc 1 (49/2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient:ℤ) * ((s.card:ℤ) * (∑ i ∈ s, ((x i)^2 + (y i)^2)) -
       (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2)

end SevenMixedOriginalObjective

open scoped BigOperators
open Finset
namespace SevenOneOriginalBoard
open SevenNearOriginalMessages
abbrev Q := Fin 49
abbrev C := Fin 7 × Fin 7
def idx (s:C) : Q := ⟨7*s.1.val+s.2.val,by have := s.1.isLt; have := s.2.isLt; omega⟩
theorem idxSep : ∀ a b:C, idx a=idx b → a=b := by decide +kernel
theorem activeWeight (i:Q) : (∑ d ∈ Icc 1 24,
    if i∈st d then (d.totient:ℤ)*((st d).card:ℤ) else 0) = value W i.val := by
  have tab : ∀ j : Q, SevenRadialMass.mass j = value W j.val := by decide +kernel
  exact (SevenRadialMass.massExact i).trans (tab i)
theorem expanded (q:Q→Q) : gross q =
    ∑ d ∈ Icc 1 24, (d.totient:ℤ)*((st d).card:ℤ)*(∑ i ∈ st d, r (q i).val) := by
  unfold gross
  simp only [←activeWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  rw [show st d = univ.filter (fun i => i∈st d) by ext; simp]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases H:i∈st d <;> simp [H]

theorem scale (g:Q→C) : SevenMixedOriginalObjective.registered g =
    4*trueScore (fun i => idx (g i)) := by
  let q := fun i => idx (g i)
  have ex : ∀ s:C, SevenMixedOriginalObjective.px s = 2*x (idx s).val := by decide +kernel
  have ey : ∀ s:C, SevenMixedOriginalObjective.py s = 2*y (idx s).val := by decide +kernel
  have er : ∀ s:C, (SevenMixedOriginalObjective.px s)^2+(SevenMixedOriginalObjective.py s)^2=4*r (idx s).val := by decide +kernel
  change (∑ d ∈ Icc 1 24, (d.totient:ℤ)*(((st d).card:ℤ)*
      (∑ i ∈ st d, ((SevenMixedOriginalObjective.px (g i))^2+(SevenMixedOriginalObjective.py (g i))^2))-
      (∑ i ∈ st d, SevenMixedOriginalObjective.px (g i))^2-
      (∑ i ∈ st d, SevenMixedOriginalObjective.py (g i))^2)) = 4*trueScore q
  rw [trueScore,expanded,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [er]
  simp only [ex,ey,←Finset.mul_sum,trueCost,q]
  ring

theorem symmetry (q:Q→Q) (k:Fin 8) :
    trueScore (fun i => SevenPhysicalActions.act k (q i))=trueScore q := by
  have aa : ∀ s:Q, r (SevenPhysicalActions.act k s).val = r s.val :=
    SevenPhysicalActions.radial k
  have bb : ∀ d:ℕ, trueCost (fun i => SevenPhysicalActions.act k (q i)) d=trueCost q d := by
    intro d
    unfold trueCost
    have H := SevenPhysicalActions.centroid k (st d) q
    change (∑ i ∈ st d, x (SevenPhysicalActions.act k (q i)).val)^2+
      (∑ i ∈ st d, y (SevenPhysicalActions.act k (q i)).val)^2 =
      (∑ i ∈ st d, x (q i).val)^2+(∑ i ∈ st d, y (q i).val)^2 at H
    rw [H]
  simp only [trueScore,gross,aa,bb]

end SevenOneOriginalBoard

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
abbrev Cell := Fin 49
abbrev Seats := Cell → List Cell
def component (axis : Bool) (s : Cell) : ℕ := if axis then s.val%7 else s.val/7
theorem component_lt (a : Bool) (s : Cell) : component a s < 7 := by
  cases a <;> simp only [component,Bool.false_eq_true,if_false,if_true]
  · have := s.isLt; omega
  · omega
def listedCells (d : ℕ) : List Cell := (List.finRange 49).filter (fun i => decide (d ∣ i.val + 1))
theorem listFinsetSum (d : ℕ) (f : Cell → ℤ) :
    ((listedCells d).map f).sum = ∑ i ∈ st d,f i := by
  have nd : (listedCells d).Nodup := (List.nodup_finRange _).filter _
  have g : (listedCells d).toFinset=st d := by
    ext i
    simp [listedCells,st]
  rw [←g,List.sum_toFinset f nd]
structure Market where
  d : ℕ
  axis : Bool
  card : Cell → ℕ → ℤ
  reserve : ℕ → ℕ → ℤ
def validPath (sc : ℕ) (M : Seats) (g : Market) : List Cell → ℕ → Bool
  | [],k => (List.range (6*k+1)).all (fun u =>
      decide (g.reserve k u ≤ (sc:ℤ)*(g.d.totient:ℤ)*((u:ℤ)-3*k)^2))
  | i::js,k => (List.range (6*k+1)).all (fun u => (M i).all (fun s =>
      decide (g.reserve k u ≤ g.card i (component g.axis s)+g.reserve (k+1) (u+component g.axis s)))) &&
      validPath sc M g js (k+1)
theorem pathSound (sc : ℕ) (M : Seats) (g : Market) (q : Equiv.Perm Cell)
    (fit : ∀ i,q i∈M i) (js : List Cell) (k u : ℕ) (small : u≤6*k)
    (safe : validPath sc M g js k=true) :
    g.reserve k u ≤ (js.map (fun i => g.card i (component g.axis (q i)))).sum+
      (sc:ℤ)*(g.d.totient:ℤ)*((u:ℤ) + (js.map (fun i => (component g.axis (q i):ℤ)-3)).sum - 3*k)^2 := by
  induction js generalizing k u with
  | nil =>
    have got := of_decide_eq_true (List.all_eq_true.mp safe u (List.mem_range.mpr (by omega)))
    simpa using got
  | cons i js ih =>
    have hr := Bool.and_eq_true_iff.mp safe
    have single := List.all_eq_true.mp hr.1 u (List.mem_range.mpr (by omega))
    have edge := of_decide_eq_true (List.all_eq_true.mp single (q i) (fit i))
    have below := component_lt g.axis (q i)
    have tail := ih (k+1) (u+component g.axis (q i)) (by omega) hr.2
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one] at tail ⊢
    have ident : (u:ℤ) + (component g.axis (q i) + (-3:ℤ) +
      (js.map (fun i => (component g.axis (q i):ℤ)-3)).sum)-3*k =
      (u:ℤ)+component g.axis (q i)+(js.map (fun i => (component g.axis (q i):ℤ)-3)).sum-3*((k:ℤ)+1) := by ring
    simp only [sub_eq_add_neg] at ident tail ⊢
    rw [ident]
    linarith
def takeComponent (a : Bool) (s : Cell) := (component a s:ℤ)-3
def axisBill (g : Market) (q : Equiv.Perm Cell) : ℤ :=
  (g.d.totient:ℤ)*(∑ i ∈ st g.d,takeComponent g.axis (q i))^2
def quotedRent (g : Market) (i s : Cell) := if g.d ∣ i.val+1 then g.card i (component g.axis s) else 0
theorem billSound (sc : ℕ) (M : Seats) (g : Market) (q : Equiv.Perm Cell)
    (fit : ∀ i,q i∈M i) (safe : validPath sc M g (listedCells g.d) 0=true) :
    g.reserve 0 0 ≤ (∑i : Cell,quotedRent g i (q i))+(sc:ℤ)*axisBill g q := by
  have h := pathSound sc M g q fit (listedCells g.d) 0 0 (by decide) safe
  rw [listFinsetSum,listFinsetSum] at h
  have rent : (∑i : Cell,quotedRent g i (q i))=∑i∈st g.d,g.card i (component g.axis (q i)) := by
    simp only [quotedRent,st,Finset.sum_filter]
  rw [rent]
  simpa only [Nat.cast_zero,zero_add,mul_zero,sub_zero,takeComponent,axisBill,mul_assoc] using h
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
abbrev Book := ℕ → Bool → Option Market
def cellFee (book : Book) (d : ℕ) (a : Bool) (i s : Cell) :=
  match book d a with | none => 0 | some g => quotedRent g i s
def floorFee (book : Book) (d : ℕ) (a : Bool) :=
  match book d a with | none => 0 | some g => g.reserve 0 0
def oneTrueAxis (d : ℕ) (a : Bool) (q : Equiv.Perm Cell) : ℤ :=
  (d.totient:ℤ)*(∑ i∈st d,takeComponent a (q i))^2
theorem trueCostIsBothAxes (d : ℕ) (q : Equiv.Perm Cell) :
    oneTrueAxis d false q+oneTrueAxis d true q=trueCost q d := by
  simp only [oneTrueAxis,takeComponent,component,Bool.false_eq_true,if_false,if_true,trueCost,x,y,mul_add]
def safeEntry (sc : ℕ) (avail : Seats) (d : ℕ) (a : Bool) : Option Market → Bool
  | none => true
  | some g => decide (g.d=d ∧ g.axis=a) && validPath sc avail g (listedCells d) 0
theorem singleSafe (sc : ℕ) (avail : Seats) (book : Book) (d : ℕ) (a : Bool) (q : Equiv.Perm Cell)
    (fit : ∀ i,q i∈avail i) (ok : safeEntry sc avail d a (book d a)=true) :
    floorFee book d a ≤ (∑i : Cell,cellFee book d a i (q i))+(sc:ℤ)*oneTrueAxis d a q := by
  cases Eq : book d a with
  | none =>
    simp only [floorFee,cellFee,Eq,Finset.sum_const_zero,zero_add]
    unfold oneTrueAxis; positivity
  | some g =>
    rw [Eq] at ok
    have H := Bool.and_eq_true_iff.mp ok
    obtain ⟨hd,ha⟩ := of_decide_eq_true H.1
    have safe : validPath sc avail g (listedCells g.d) 0=true := by simpa only [hd] using H.2
    have R := billSound sc avail g q fit safe
    simpa only [floorFee,cellFee,Eq,oneTrueAxis,axisBill,hd,ha] using R
def totalRent (book : Book) (i s : Cell) : ℤ :=
  ∑ d∈Icc 1 24,(cellFee book d false i s+cellFee book d true i s)
def totalFloor (book : Book) : ℤ :=
  ∑ d∈Icc 1 24,(floorFee book d false+floorFee book d true)
theorem allBills (sc : ℕ) (avail : Seats) (book : Book) (q : Equiv.Perm Cell)
    (fit : ∀ i,q i∈avail i) (safe : ∀d∈Icc 1 24,∀ a,safeEntry sc avail d a (book d a)=true) :
    totalFloor book ≤ (∑i : Cell,totalRent book i (q i))+(sc:ℤ)*∑ d∈Icc 1 24,trueCost q d := by
  have one (d : ℕ) (hd : d∈Icc 1 24) : floorFee book d false+floorFee book d true ≤
      (∑ i : Cell,(cellFee book d false i (q i)+cellFee book d true i (q i)))+
      (sc:ℤ)*trueCost q d := by
    have h := add_le_add (singleSafe sc avail book d false q fit (safe d hd false))
      (singleSafe sc avail book d true q fit (safe d hd true))
    rw [←trueCostIsBothAxes,Finset.sum_add_distrib,mul_add]
    linarith
  unfold totalFloor totalRent
  calc
    _ ≤ ∑ d∈Icc 1 24,((∑ i : Cell,(cellFee book d false i (q i)+cellFee book d true i (q i)))+
      (sc:ℤ)*trueCost q d) := Finset.sum_le_sum one
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
theorem trueBoardUpper (sc : ℕ) (avail : Seats) (book : Book) (row col : Cell → ℤ) (bound : ℤ)
    (safe : ∀ d ∈ Icc 1 24,∀ a,safeEntry sc avail d a (book d a)=true)
    (point : ∀i,∀s∈avail i,(sc:ℤ)*value W i.val*r s.val+totalRent book i s ≤ row i+col s)
    (number : (∑i,row i)+(∑s,col s)-totalFloor book < (sc:ℤ)*(bound+1)) (pos : 0<(sc:ℤ))
    (q : Equiv.Perm Cell) (fit : ∀i,q i∈avail i) : trueScore q ≤ bound := by
  have A := allBills sc avail book q fit safe
  have B := Finset.sum_le_sum (s:=univ) (fun i _ => point i (q i) (fit i))
  have C : (∑i,col (q i))=∑i,col i := Equiv.sum_comp q col
  simp only [Finset.sum_add_distrib,C] at B
  have R : (∑i : Cell,(sc:ℤ)*value W i.val*r (q i).val)=(sc:ℤ)*gross q := by
    simp only [gross,Finset.mul_sum,mul_assoc]
  rw [R] at B
  have endPay : (sc:ℤ)*trueScore q < (sc:ℤ)*(bound+1) := by
    unfold trueScore
    rw [mul_sub]
    linarith
  have H := lt_of_mul_lt_mul_left endPay (le_of_lt pos)
  omega
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
abbrev ProjectionMenu := Bool → Cell → List ℕ
def compressedPath (sc : ℕ) (p : ProjectionMenu) (g : Market) : List Cell → ℕ → Bool
  | [],k => (List.range (6*k+1)).all (fun u =>
      decide (g.reserve k u ≤ (sc:ℤ)*(g.d.totient:ℤ)*((u:ℤ)-3*k)^2))
  | i::js,k => (List.range (6*k+1)).all (fun u => (p g.axis i).all (fun c =>
      decide (g.reserve k u ≤ g.card i c+g.reserve (k+1) (u+c)))) &&
      compressedPath sc p g js (k+1)
theorem projectionPathSound (sc : ℕ) (p : ProjectionMenu) (M : Seats) (g : Market)
    (project : ∀ a i s,s∈M i → component a s∈p a i) (js : List Cell) (k : ℕ)
    (ok : compressedPath sc p g js k=true) : validPath sc M g js k=true := by
  induction js generalizing k with
  | nil => exact ok
  | cons i js ih =>
    have got := Bool.and_eq_true_iff.mp ok
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,ih (k+1) got.2⟩
    apply List.all_eq_true.mpr
    intro u hu
    apply List.all_eq_true.mpr
    intro s hs
    exact List.all_eq_true.mp (List.all_eq_true.mp got.1 u hu)
      (component g.axis s) (project g.axis i s hs)
def compressedEntry (sc : ℕ) (p : ProjectionMenu) (d : ℕ) (a : Bool) : Option Market → Bool
  | none => true
  | some g => decide (g.d=d ∧ g.axis=a) && compressedPath sc p g (listedCells d) 0
theorem projectionEntrySound (sc : ℕ) (p : ProjectionMenu) (M : Seats)
    (project : ∀ a i s,s∈M i → component a s∈p a i) (d : ℕ) (a : Bool) (g : Option Market)
    (ok : compressedEntry sc p d a g=true) : safeEntry sc M d a g=true := by
  cases g with
  | none => rfl
  | some g =>
    have split := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨split.1,projectionPathSound sc p M g project (listedCells d) 0 split.2⟩
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
/-- Each row function posts an unrestricted, integral rent for a physical chair.
The exact enumerator charges a real two-dimensional squared centroid at its leaf. -/
def jointCheck (M : Seats) (fee : Cell → Cell → ℤ) (p cut : ℤ) :
    List Cell → List Cell → ℤ → ℤ → ℤ → Bool
  | [],_,x,y,c => decide (cut≤c+p*(x^2+y^2))
  | i::js,occupied,x,y,c => (M i).all fun s =>
    decide (s∈occupied) ||
      jointCheck M fee p cut js (s::occupied)
        (x+takeComponent false s) (y+takeComponent true s) (c+fee i s)
theorem jointPhysicalPath (M : Seats) (fee : Cell → Cell → ℤ) (p cut : ℤ)
    (q : Equiv.Perm Cell) (fit : ∀i,q i∈M i)
    (js occupied : List Cell) (x y c : ℤ) (unique : js.Nodup)
    (available : ∀j∈js,q j∉occupied)
    (h : jointCheck M fee p cut js occupied x y c=true) :
    cut ≤ c+(js.map (fun i => fee i (q i))).sum+
      p*((x+(js.map (fun i => takeComponent false (q i))).sum)^2+
         (y+(js.map (fun i => takeComponent true (q i))).sum)^2) := by
  induction js generalizing occupied x y c with
  | nil => simpa [jointCheck] using h
  | cons i js ih =>
    have step := List.all_eq_true.mp h (q i) (fit i)
    have fresh : q i∉occupied := available i (by simp)
    simp only [decide_eq_false fresh,Bool.false_or] at step
    have nd := List.nodup_cons.mp unique
    have remain : ∀j∈js,q j∉q i::occupied := by
      intro j hj hq
      rcases List.mem_cons.mp hq with e|e
      · exact nd.1 (q.injective e ▸ hj)
      · exact available j (by simp [hj]) e
    have recurBound := ih (q i::occupied) (x+takeComponent false (q i))
      (y+takeComponent true (q i)) (c+fee i (q i)) nd.2 remain step
    simpa only [List.map_cons,List.sum_cons,add_assoc] using recurBound
theorem trueJointDivisor (sc d : ℕ) (M : Seats) (fee : Cell → Cell → ℤ) (cut : ℤ)
    (q : Equiv.Perm Cell) (fit : ∀i,q i∈M i)
    (h : jointCheck M fee ((sc:ℤ)*(d.totient:ℤ)) cut (listedCells d) [] 0 0 0=true) :
    cut ≤ (∑i∈st d,fee i (q i))+(sc:ℤ)*trueCost q d := by
  have nd : (listedCells d).Nodup := (List.nodup_finRange _).filter _
  have g := jointPhysicalPath M fee ((sc:ℤ)*(d.totient:ℤ)) cut q fit (listedCells d) []
    0 0 0 nd (by simp) h
  simp only [listFinsetSum,zero_add] at g
  simpa only [trueCost,takeComponent,component,Bool.false_eq_true,if_false,if_true,
    SevenNearOriginalMessages.x,SevenNearOriginalMessages.y,mul_assoc] using g
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
structure JointOffer where
  rent : Cell → Cell → ℤ
  reserve : ℤ
abbrev JointBook := ℕ → Option JointOffer
def mixedRent (book : Book) (joint : JointBook) (d : ℕ) (i s : Cell) : ℤ :=
  match joint d with
  | none => cellFee book d false i s+cellFee book d true i s
  | some g => if i∈st d then g.rent i s else 0
def mixedFloor (book : Book) (joint : JointBook) (d : ℕ) : ℤ :=
  match joint d with
  | none => floorFee book d false+floorFee book d true
  | some g => g.reserve
def mixedPaid (sc : ℕ) (M : Seats) (book : Book) (joint : JointBook) (d : ℕ) :=
  match joint d with
  | none => safeEntry sc M d false (book d false) && safeEntry sc M d true (book d true)
  | some g => jointCheck M g.rent ((sc:ℤ)*(d.totient:ℤ)) g.reserve (listedCells d) [] 0 0 0
theorem singleMixed (sc : ℕ) (M : Seats) (book : Book) (joint : JointBook) (d : ℕ)
    (q : Equiv.Perm Cell) (fit : ∀ i,q i∈M i) (paid : mixedPaid sc M book joint d=true) :
    mixedFloor book joint d ≤ (∑i,mixedRent book joint d i (q i))+(sc:ℤ)*trueCost q d := by
  cases eqj : joint d with
  | none =>
    simp only [mixedPaid,eqj,Bool.and_eq_true] at paid
    simp only [mixedFloor,mixedRent,eqj,Finset.sum_add_distrib,←trueCostIsBothAxes,mul_add]
    have p := singleSafe sc M book d false q fit paid.1
    have r := singleSafe sc M book d true q fit paid.2
    linarith
  | some g =>
    simp only [mixedPaid,eqj] at paid
    have p := trueJointDivisor sc d M g.rent g.reserve q fit paid
    simpa [mixedRent,mixedFloor,eqj,Finset.sum_ite_mem] using p
def mixedTotalRent (book : Book) (joint : JointBook) (i s : Cell) : ℤ :=
  ∑d∈Icc 1 24,mixedRent book joint d i s
def mixedTotalFloor (book : Book) (joint : JointBook) : ℤ :=
  ∑d∈Icc 1 24,mixedFloor book joint d
theorem mixedAllBills (sc : ℕ) (M : Seats) (book : Book) (joint : JointBook) (q : Equiv.Perm Cell)
    (fit : ∀i,q i∈M i) (safe : ∀d∈Icc 1 24,mixedPaid sc M book joint d=true) :
    mixedTotalFloor book joint ≤ (∑i,mixedTotalRent book joint i (q i))+
      (sc:ℤ)*∑d∈Icc 1 24,trueCost q d := by
  unfold mixedTotalFloor mixedTotalRent
  calc
    _ ≤ ∑d∈Icc 1 24,((∑i,mixedRent book joint d i (q i))+(sc:ℤ)*trueCost q d) :=
      Finset.sum_le_sum (fun d hd => singleMixed sc M book joint d q fit (safe d hd))
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
theorem mixedBoardUpper (sc : ℕ) (avail : Seats) (book : Book) (joint : JointBook) (row col : Cell → ℤ) (bound : ℤ)
    (safe : ∀ d ∈ Icc 1 24,mixedPaid sc avail book joint d=true)
    (point : ∀i,∀s∈avail i,(sc:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ row i+col s)
    (number : (∑i,row i)+(∑s,col s)-mixedTotalFloor book joint < (sc:ℤ)*(bound+1)) (pos : 0<(sc:ℤ))
    (q : Equiv.Perm Cell) (fit : ∀i,q i∈avail i) : trueScore q ≤ bound := by
  have A := mixedAllBills sc avail book joint q fit safe
  have B := Finset.sum_le_sum (s:=univ) (fun i _ => point i (q i) (fit i))
  have C : (∑i,col (q i))=∑i,col i := Equiv.sum_comp q col
  simp only [Finset.sum_add_distrib,C] at B
  have R : (∑i : Cell,(sc:ℤ)*value W i.val*r (q i).val)=(sc:ℤ)*gross q := by
    simp only [gross,Finset.mul_sum,mul_assoc]
  rw [R] at B
  have endPay : (sc:ℤ)*trueScore q < (sc:ℤ)*(bound+1) := by
    unfold trueScore
    rw [mul_sub]
    linarith
  have H := lt_of_mul_lt_mul_left endPay (le_of_lt pos)
  omega
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
theorem integerQuadraticAtItsDiscreteMinimum (weight p k : ℤ)
    (pos : 0 ≤ weight)
    (left : weight*(2*k-1)+p ≤ 0) (right : 0 ≤ weight*(2*k+1)+p) (z : ℤ) :
    weight*k^2+p*k ≤ weight*z^2+p*z := by
  by_cases same : z=k
  · rw [same]
  by_cases h : k<z
  · have e : 2*k+1 ≤ z+k := by omega
    have r := mul_le_mul_of_nonneg_left e pos
    have f : 0 ≤ weight*(z+k)+p := by linarith
    have t := mul_nonneg (sub_nonneg.mpr (le_of_lt h)) f
    nlinarith
  · have e : z+k ≤ 2*k-1 := by omega
    have r := mul_le_mul_of_nonneg_left e pos
    have f : weight*(z+k)+p ≤ 0 := by linarith
    have t := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_gt h)) f
    nlinarith

end GridPrices
end

open Finset SevenNearOriginalMessages
open scoped BigOperators
namespace GridPrices
/-- Lines on a divisor centroid have no dynamic-program states: the true
integer square supports every partial sum, irrespective of allowed chairs. -/
def linearPostedMarket (d : ℕ) (a : Bool) (slope deposit : ℤ) : Market :=
  ⟨d,a,fun _ u => (-slope)*((u:ℤ)-3),
    fun k u => deposit+slope*((u:ℤ)-3*(k:ℤ))⟩
theorem straightPriceValid (sc d : ℕ) (proj : ProjectionMenu) (a : Bool)
    (slope deposit center : ℤ)
    (left : (sc:ℤ)*(d.totient:ℤ)*(2*center-1)-slope ≤ 0)
    (right : 0 ≤ (sc:ℤ)*(d.totient:ℤ)*(2*center+1)-slope)
    (atCenter : deposit ≤ (sc:ℤ)*(d.totient:ℤ)*center^2-slope*center)
    (js : List Cell) (k : ℕ) :
    compressedPath sc proj (linearPostedMarket d a slope deposit) js k=true := by
  induction js generalizing k with
  | nil =>
    apply List.all_eq_true.mpr
    intro u _
    apply decide_eq_true
    let z : ℤ := (u:ℤ)-3*(k:ℤ)
    change deposit+slope*z ≤ (sc:ℤ)*(d.totient:ℤ)*z^2
    have H := integerQuadraticAtItsDiscreteMinimum ((sc:ℤ)*(d.totient:ℤ)) (-slope) center
      (by positivity) (by linarith) (by linarith) z
    linarith
  | cons i js ih =>
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,ih (k+1)⟩
    apply List.all_eq_true.mpr
    intro u _
    apply List.all_eq_true.mpr
    intro c _
    apply decide_eq_true
    change deposit+slope*((u:ℤ)-3*(k:ℤ)) ≤ -slope*((c:ℤ)-3)+
      (deposit+slope*(((u+c:ℕ):ℤ)-3*((k+1:ℕ):ℤ)))
    push_cast
    apply le_of_eq
    ring
theorem straightPriceReceipt (sc d : ℕ) (proj : ProjectionMenu) (a : Bool)
    (slope deposit center : ℤ)
    (left : (sc:ℤ)*(d.totient:ℤ)*(2*center-1)-slope ≤ 0)
    (right : 0 ≤ (sc:ℤ)*(d.totient:ℤ)*(2*center+1)-slope)
    (atCenter : deposit ≤ (sc:ℤ)*(d.totient:ℤ)*center^2-slope*center) :
    compressedEntry sc proj d a (some (linearPostedMarket d a slope deposit))=true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨decide_eq_true ⟨rfl,rfl⟩,straightPriceValid sc d proj a slope deposit center left right atCenter _ _⟩
end GridPrices

open Finset SevenNearOriginalMessages
open scoped BigOperators
namespace GridPrices
def genuineDivisorStatement (sc : ℕ) (avail : Seats) (book : Book) (joint : JointBook) (d : ℕ) :=
  ∀ q : Equiv.Perm Cell,(∀ i,q i∈avail i) →
    mixedFloor book joint d≤(∑i,mixedRent book joint d i (q i))+(sc:ℤ)*trueCost q d
end GridPrices

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
structure SeatRule where
  label : Cell
  seat : Cell
  must : Bool
def livesIn (q : Equiv.Perm Cell) (v : SeatRule) : Prop := if v.must then q v.label=v.seat else q v.label≠v.seat
def permits (v : SeatRule) (i s : Cell) : Bool := if i=v.label then if v.must then decide (s=v.seat) else decide (s≠v.seat) else if v.must then decide (s≠v.seat) else true
theorem permitted (q : Equiv.Perm Cell) (v : SeatRule) (ok : livesIn q v) (i : Cell) : permits v i (q i)=true := by
  rcases v with ⟨j,s,b⟩
  cases b <;> by_cases e : i=j
  · subst i; simpa [permits,livesIn] using ok
  · simp [permits,e]
  · subst i; simpa [permits,livesIn] using ok
  · have eq : q j=s := by simpa [livesIn] using ok
    have ne : q i≠s := fun H => e (q.injective (H.trans eq.symm))
    simp [permits,e,ne]
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
theorem admittedByRealRules (rules : List SeatRule) (M : Seats)
    (test : (List.finRange 49).all (fun i => (List.finRange 49).all (fun s =>
      !(rules).all (fun v => permits v i s) || decide (s ∈ M i)))=true)
    (q : Equiv.Perm Cell) (ok : ∀v∈rules,livesIn q v) (i : Cell) : q i∈M i := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp test i (List.mem_finRange i)) (q i) (List.mem_finRange (q i))
  have b : (rules).all (fun v => permits v i (q i))=true :=
    List.all_eq_true.mpr (fun v hv => permitted q v (ok v hv) i)
  simpa only [b,Bool.not_true,Bool.false_or,decide_eq_true_eq] using a

def compressedMixedBill (sc : ℕ) (p : ProjectionMenu) (M : Seats)
    (book : Book) (joint : JointBook) (d : ℕ) :=
  match joint d with
  | none => compressedEntry sc p d false (book d false) && compressedEntry sc p d true (book d true)
  | some g => jointCheck M g.rent ((sc:ℤ)*(d.totient:ℤ)) g.reserve (listedCells d) [] 0 0 0
theorem compactMixedSound (sc : ℕ) (p : ProjectionMenu) (M : Seats)
    (book : Book) (joint : JointBook) (d : ℕ)
    (project : ∀ a i s,s∈M i → component a s∈p a i)
    (ok : compressedMixedBill sc p M book joint d=true) :
    mixedPaid sc M book joint d=true := by
  cases h : joint d with
  | none =>
    simp only [compressedMixedBill,h,Bool.and_eq_true] at ok
    simp only [mixedPaid,h,Bool.and_eq_true]
    exact ⟨projectionEntrySound sc p M project _ _ _ ok.1,projectionEntrySound sc p M project _ _ _ ok.2⟩
  | some g => simpa only [mixedPaid,compressedMixedBill,h] using ok
end GridPrices
end

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
/-- Each complete tuple is visited once. No two actual tiles share a chair.
Any one of the recorded individual rebates must be met by the true group. -/
def jointMaxCheck (M : Seats) (fee credit : Cell → Cell → ℤ) (p cut : ℤ) :
    List Cell → List Cell → ℤ → ℤ → ℤ → ℤ → Bool
  | [],_,x,y,c,best => decide (cut+best ≤ c+p*(x^2+y^2))
  | i::js,occupied,x,y,c,best => (M i).all fun s =>
    decide (s∈occupied) ||
      jointMaxCheck M fee credit p cut js (s::occupied)
        (x+takeComponent false s) (y+takeComponent true s) (c+fee i s)
        (max best (credit i s))

theorem allCreditsOnActualPath (M : Seats) (fee credit : Cell → Cell → ℤ) (p cut : ℤ)
    (q : Equiv.Perm Cell) (fit : ∀i,q i∈M i)
    (js occupied : List Cell) (x y c best wanted : ℤ) (unique : js.Nodup)
    (available : ∀j∈js,q j∉occupied)
    (supports : wanted≤best ∨ ∃j∈js,wanted≤credit j (q j))
    (ok : jointMaxCheck M fee credit p cut js occupied x y c best=true) :
    cut+wanted ≤ c+(js.map (fun i => fee i (q i))).sum+
      p*((x+(js.map (fun i => takeComponent false (q i))).sum)^2+
         (y+(js.map (fun i => takeComponent true (q i))).sum)^2) := by
  induction js generalizing occupied x y c best with
  | nil =>
    have w : wanted≤best := by simpa using supports
    have chk : cut+best≤c+p*(x^2+y^2) := of_decide_eq_true ok
    simp only [List.map_nil,List.sum_nil,add_zero]
    linarith
  | cons i js ih =>
    have step := List.all_eq_true.mp ok (q i) (fit i)
    have fresh : q i∉occupied := available i (by simp)
    simp only [decide_eq_false fresh,Bool.false_or] at step
    have nd := List.nodup_cons.mp unique
    have remain : ∀j∈js,q j∉q i::occupied := by
      intro j hj hq
      rcases List.mem_cons.mp hq with e|e
      · exact nd.1 (q.injective e ▸ hj)
      · exact available j (by simp [hj]) e
    have bound : wanted ≤ max best (credit i (q i)) ∨ ∃j∈js,wanted≤credit j (q j) := by
      rcases supports with hu|⟨j,hj,hv⟩
      · exact Or.inl (le_trans hu (le_max_left _ _))
      · rcases List.mem_cons.mp hj with eq|other
        · subst j; exact Or.inl (le_trans hv (le_max_right _ _))
        · exact Or.inr ⟨j,other,hv⟩
    have g := ih (q i::occupied) (x+takeComponent false (q i))
      (y+takeComponent true (q i)) (c+fee i (q i)) (max best (credit i (q i)))
      nd.2 remain bound step
    simpa only [List.map_cons,List.sum_cons,add_assoc] using g

theorem singleDivisorAllSelectedSeatRebates (sc d : ℕ) (avail : Seats) (book : Book) (joint : JointBook)
    (g : JointOffer) (hg : joint d=some g) (credit : Cell → Cell → ℤ)
    (h : jointMaxCheck avail g.rent credit ((sc:ℤ)*(d.totient:ℤ)) g.reserve
      (listedCells d) [] 0 0 0 0=true) (q : Equiv.Perm Cell) (fit : ∀j,q j∈avail j)
    (wanted : ℤ) (matchOne : wanted≤0 ∨ ∃j∈listedCells d,wanted≤credit j (q j)) :
    mixedFloor book joint d+wanted ≤ (∑j,mixedRent book joint d j (q j))+(sc:ℤ)*trueCost q d := by
  have nd : (listedCells d).Nodup := (List.nodup_finRange _).filter _
  have g₁ := allCreditsOnActualPath avail g.rent credit ((sc:ℤ)*(d.totient:ℤ)) g.reserve
    q fit (listedCells d) [] 0 0 0 0 wanted nd (by simp) matchOne h
  simp only [listFinsetSum,zero_add] at g₁
  simpa only [mixedFloor,mixedRent,hg,Finset.sum_ite_mem,Finset.univ_inter,
    trueCost,takeComponent,component,Bool.false_eq_true,if_false,if_true,
    SevenNearOriginalMessages.x,SevenNearOriginalMessages.y,mul_assoc] using g₁
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
/-- Reduce the physical rent paid on at most one label. Anyone actually using
that label and chair must fund the additional amount in this same divisor. -/
def billLessOne (fee : Cell → Cell → ℤ) (i : Cell) (repay : Cell → ℤ) (j s : Cell) : ℤ :=
  fee j s - (if j=i then repay s else 0)

theorem oneLocalJointRebate (sc d : ℕ) (avail : Seats) (book : Book) (joint : JointBook)
    (g : JointOffer) (hg : joint d=some g) (i : Cell) (hi : i∈st d) (repay : Cell → ℤ)
    (paid : jointCheck avail (billLessOne g.rent i repay) ((sc:ℤ)*(d.totient:ℤ)) g.reserve
      (listedCells d) [] 0 0 0=true) (q : Equiv.Perm Cell) (fit : ∀j,q j∈avail j) :
    mixedFloor book joint d+repay (q i) ≤ (∑j,mixedRent book joint d j (q j))+(sc:ℤ)*trueCost q d := by
  have H := trueJointDivisor sc d avail (billLessOne g.rent i repay) g.reserve q fit paid
  have pay : (∑j∈st d, (if j=i then repay (q j) else 0))=repay (q i) := by simp [hi]
  simp only [billLessOne, Finset.sum_sub_distrib, pay] at H
  simp only [mixedFloor,mixedRent,hg, Finset.sum_ite_mem, Finset.univ_inter]
  linarith

theorem everySeatPaysOneDivisorAndItsActualMatchingSlack (sc : ℕ) (avail : Seats) (book : Book) (joint : JointBook)
    (row col : Cell → ℤ) (bound : ℤ)
    (safe : ∀ d ∈ Icc 1 24,genuineDivisorStatement sc avail book joint d)
    (point : ∀i,∀s∈avail i,(sc:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ row i+col s)
    (pos : 0<(sc:ℤ)) (q : Equiv.Perm Cell) (fit : ∀ i,q i∈avail i) (above : bound < trueScore q) (i : Cell)
    (d₀ : ℕ) (hd₀ : d₀ ∈ Icc 1 24) (rebate : ℤ)
    (special : mixedFloor book joint d₀+rebate ≤
      (∑j,mixedRent book joint d₀ j (q j))+(sc:ℤ)*trueCost q d₀) :
    rebate + row i + col (q i) - ((sc:ℤ)*value W i.val*r (q i).val+mixedTotalRent book joint i (q i))
    ≤ (∑j,row j)+(∑s,col s)-mixedTotalFloor book joint-(sc:ℤ)*(bound+1) := by
  let earnings : Cell → ℤ := fun j => (sc:ℤ)*value W j.val*r (q j).val+mixedTotalRent book joint j (q j)
  let row2 : Cell → ℤ := fun j => if j=i then earnings i-col (q i) else row j
  have P : ∀ j,earnings j ≤ row2 j+col (q j) := by
    intro j
    by_cases h : j=i
    · subst j
      simp [row2]
    · simpa [row2,h,earnings] using point j (q j) (fit j)
  have A : mixedTotalFloor book joint+rebate ≤ (∑j,mixedTotalRent book joint j (q j))+
      (sc:ℤ)*∑d∈Icc 1 24,trueCost q d := by
    have H (d : ℕ) (hd : d∈Icc 1 24) :
        mixedFloor book joint d+(if d=d₀ then rebate else 0) ≤
          (∑j,mixedRent book joint d j (q j))+(sc:ℤ)*trueCost q d := by
      by_cases eq : d=d₀
      · subst d; simpa using special
      · simpa [eq] using safe d hd q fit
    have S := Finset.sum_le_sum H
    have e : (∑d∈Icc 1 24,(if d=d₀ then rebate else 0))=rebate := by simp [hd₀]
    simp only [Finset.sum_add_distrib,e,← Finset.mul_sum] at S
    unfold mixedTotalFloor mixedTotalRent
    calc
      _ ≤ _ := S
      _ = _ := by congr 1; exact Finset.sum_comm
  have B := Finset.sum_le_sum (s:=univ) (fun j _ => P j)
  have C : (∑j,col (q j))=∑j,col j := Equiv.sum_comp q col
  have S2 : (∑j,row2 j)=(∑j,row j)+(earnings i-col (q i)-row i) := by
    have pt (j : Cell) : row2 j=row j+(if j=i then earnings i-col (q i)-row i else 0) := by
      by_cases h : j=i
      · subst j
        simp [row2]
      · simp [row2,h]
    simp_rw [pt]
    simp [Finset.sum_add_distrib]
  simp only [earnings,Finset.sum_add_distrib,C,S2] at B
  have R : (∑j : Cell,(sc:ℤ)*value W j.val*r (q j).val)=(sc:ℤ)*gross q := by
    simp only [gross,Finset.mul_sum,mul_assoc]
  rw [R] at B
  have bound' : bound+1≤trueScore q := by omega
  have best := mul_le_mul_of_nonneg_left bound' pos.le
  unfold trueScore at best
  rw [mul_sub] at best
  linarith
end GridPrices

open Finset SevenNearOriginalMessages
open scoped BigOperators
namespace GridPrices
abbrev Credits := ℕ → Cell → Cell → ℤ
def actualPaidCredit (sc : ℕ) (p : ProjectionMenu) (M : Seats)
    (book : Book) (joint : JointBook) (cr : Credits) (d : ℕ) : Bool :=
  match joint d with
  | none => compressedMixedBill sc p M book joint d
  | some g => jointMaxCheck M g.rent (cr d) ((sc:ℤ)*(d.totient:ℤ)) g.reserve (listedCells d) [] 0 0 0 0
def claimOneCredit (joint : JointBook) (cr : Credits) (d : ℕ) (i s : Cell) :=
  match joint d with
  | none => (0:ℤ)
  | some _ => if i∈listedCells d then cr d i s else 0
theorem physicalLedger (sc : ℕ) (p : ProjectionMenu) (M : Seats) (book : Book) (joint : JointBook)
    (cr : Credits) (d : ℕ) (project : ∀ a i s,s∈M i → component a s∈p a i)
    (paid : actualPaidCredit sc p M book joint cr d=true) (q : Equiv.Perm Cell) (fit : ∀i,q i∈M i)
    (wanted : ℤ) (whenNone : joint d=none → wanted≤0)
    (occurs : wanted≤0 ∨ ∃i∈listedCells d,wanted≤cr d i (q i)) :
    mixedFloor book joint d+wanted ≤ (∑j,mixedRent book joint d j (q j))+(sc:ℤ)*trueCost q d := by
  cases h : joint d with
  | none =>
    have ok : compressedMixedBill sc p M book joint d=true := by simpa only [actualPaidCredit,h] using paid
    have H := singleMixed sc M book joint d q fit (compactMixedSound sc p M book joint d project ok)
    have z := whenNone h
    linarith
  | some g =>
    apply singleDivisorAllSelectedSeatRebates sc d M book joint g h (cr d) _ q fit wanted occurs
    simpa only [actualPaidCredit,h] using paid
theorem highBoardFitsNextActualMenu (sc : ℕ) (p : ProjectionMenu) (M next : Seats)
    (book : Book) (joint : JointBook) (cr : Credits) (row col : Cell → ℤ) (id : Cell → Cell → ℕ)
    (target room : ℤ) (project : ∀ a i s,s∈M i → component a s∈p a i)
    (paid : ∀ d ∈ Icc 1 24,actualPaidCredit sc p M book joint cr d=true)
    (funded : ∀i,∀s∈M i,(sc:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s≤row i+col s)
    (roomEq : (∑j,row j)+(∑s,col s)-mixedTotalFloor book joint-(sc:ℤ)*(target+1)=room)
    (gates : ∀i,∀s∈M i,s∉next i → id i s∈Icc 1 24 ∧
       room < claimOneCredit joint cr (id i s) i s+row i+col s-
         ((sc:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s))
    (pos : 0<(sc:ℤ)) (q : Equiv.Perm Cell) (fit : ∀i,q i∈M i)
    (big : target<trueScore q) (i : Cell) : q i∈next i := by
  by_contra miss
  let d := id i (q i)
  let want := claimOneCredit joint cr d i (q i)
  have e := gates i (q i) (fit i) miss
  have hd : d∈Icc 1 24 := e.1
  have safe : ∀ n∈Icc 1 24,genuineDivisorStatement sc M book joint n := by
    intro n hn v hv
    simpa only [add_zero] using physicalLedger sc p M book joint cr n project (paid n hn) v hv 0
      (fun _ => le_rfl) (Or.inl le_rfl)
  have wnone : joint d=none → want≤0 := by intro h; simp [want,claimOneCredit,h]
  have wocc : want≤0 ∨ ∃k∈listedCells d,want≤cr d k (q k) := by
    cases h : joint d with
    | none => exact Or.inl (wnone h)
    | some g =>
      by_cases mem : i∈listedCells d
      · exact Or.inr ⟨i,mem,by simp [want,claimOneCredit,h,mem]⟩
      · exact Or.inl (by simp [want,claimOneCredit,h,mem])
  have spec := physicalLedger sc p M book joint cr d project (paid d hd) q fit want wnone wocc
  have small := everySeatPaysOneDivisorAndItsActualMatchingSlack sc M book joint row col target
    safe funded pos q fit big i d hd want spec
  rw [roomEq] at small
  exact (not_lt_of_ge small) e.2
end GridPrices

open Finset SevenNearOriginalMessages
namespace GridPrices
def everyActualRow (f : Cell → Bool) (p : Fin 7) : Bool :=
  (List.finRange 7).all fun k => f ⟨7*p.val+k.val, by have := p.isLt; have := k.isLt; omega⟩

theorem coveredBySevenActualRows (f : Cell → Bool)
    (allRows : ∀ p : Fin 7,everyActualRow f p=true) (i : Cell) : f i=true := by
  let p : Fin 7 := ⟨i.val/7,by have := i.isLt; omega⟩
  let k : Fin 7 := ⟨i.val%7,Nat.mod_lt _ (by decide)⟩
  have H := List.all_eq_true.mp (allRows p) k (List.mem_finRange k)
  have e : (⟨7*p.val+k.val, by have := p.isLt; have := k.isLt; omega⟩ : Cell)=i := by
    apply Fin.ext
    dsimp [p,k]
    omega
  simpa only [e] using H
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenMixedTwoOriginalMarkets
theorem entireFromTheTwoPhysicalMarkets
    (first : ∀ q : Equiv.Perm Cell,q 47=0 → q 23=48 → q 29=42 → q 35=6 → trueScore q ≤ 57192)
    (second : ∀ q : Equiv.Perm Cell,q 47=0 → q 23=48 → q 29=42 → q 41=6 → trueScore q ≤ 57192) : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro g inj corner anti h30
  let idx := SevenOneOriginalBoard.idx
  have idxSep := SevenOneOriginalBoard.idxSep
  let act := SevenPhysicalActions.act
  let perm (q : Fin 49 → Fin 49) (h : Function.Injective q) : Equiv.Perm (Fin 49) :=
    Equiv.ofBijective q ⟨h,(Finite.injective_iff_surjective_of_equiv (Equiv.refl (Fin 49))).mp h⟩
  let move (k : Fin 8) := perm (act k) (fun _ _ h => SevenPhysicalActions.invertible k _ _ h)
  have same (q:Equiv.Perm Cell)(k:Fin 8) : trueScore (q.trans (move k))=trueScore q :=
    SevenOneOriginalBoard.symmetry (fun i:Cell => q i) k
  have corners49 : ∀ a : Fin 7 × Fin 7,
      (2*(a.1.val:ℤ)-6)^2+(2*(a.2.val:ℤ)-6)^2=72 →
      idx a=0 ∨ idx a=6 ∨ idx a=42 ∨ idx a=48 := by
    dsimp only [idx,SevenOneOriginalBoard.idx]; decide +kernel
  have nrm : ∀ a b : Fin 7 × Fin 7,
      (2*(a.1.val:ℤ)-6)^2+(2*(a.2.val:ℤ)-6)^2=72 →
      (a.1.val+b.1.val=6 ∧ a.2.val+b.2.val=6) →
      ∃ k : Fin 8, act k (idx a)=0 ∧ act k (idx b)=48 := by
    intro a b ca cp
    obtain ⟨cx,cy⟩ := cp
    have sm : (idx a).val + (idx b).val = 48 := by
      change 7*a.1.val+a.2.val+(7*b.1.val+b.2.val)=48
      omega
    rcases corners49 a ca with h|h|h|h
    · have h2 : idx b = 48 := by
        apply Fin.ext
        rw [h] at sm
        omega
      exact ⟨0,by rw [h]; decide +kernel,by rw [h2]; decide +kernel⟩
    · have h2 : idx b = 42 := by
        apply Fin.ext
        rw [h] at sm
        omega
      exact ⟨2,by rw [h]; decide +kernel,by rw [h2]; decide +kernel⟩
    · have h2 : idx b = 6 := by
        apply Fin.ext
        rw [h] at sm
        omega
      exact ⟨1,by rw [h]; decide +kernel,by rw [h2]; decide +kernel⟩
    · have h2 : idx b = 0 := by
        apply Fin.ext
        rw [h] at sm
        omega
      exact ⟨3,by rw [h]; decide +kernel,by rw [h2]; decide +kernel⟩
  have pick : ∀ s : Fin 49, s=6 ∨ s=42 → ∃ k : Fin 8, act k 0=0 ∧ act k 48=48 ∧ act k s=42 := by
    intro s h
    rcases h with rfl | rfl
    · exact ⟨4,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨0,by decide +kernel,by decide +kernel,by decide +kernel⟩

  change SevenMixedOriginalObjective.registered g ≤ 4*(57192:ℤ)
  by_contra no
  let q0:=perm (fun i=>idx (g i)) (fun _ _ e=>inj (idxSep _ _ e))
  have sg:SevenMixedOriginalObjective.registered g=4*trueScore q0 := SevenOneOriginalBoard.scale g
  have hi0:57192 < trueScore q0 := by omega
  obtain ⟨j,a0,b0⟩:=nrm (g 47) (g 23) corner anti
  let s:=q0.trans (move j)
  have a48:s 47=0:=a0
  have a24:s 23=48:=b0
  have high:57192 < trueScore s := by rw [same q0 j];exact hi0
  have preserved : ∀ t : Fin 8, ∀ u : Fin 49, (u=0 ∨ u=6 ∨ u=42 ∨ u=48) →
      (act t u=0 ∨ act t u=6 ∨ act t u=42 ∨ act t u=48) := by
    dsimp only [act]; decide +kernel
  have original := corners49 (g 29) h30.1
  have turned : s 29=0 ∨ s 29=6 ∨ s 29=42 ∨ s 29=48 := preserved j (idx (g 29)) original
  have few : s 29=6 ∨ s 29=42 := by
    rcases turned with h|h|h|h
    · exact False.elim ((by decide : (29 : Cell) ≠ 47) (s.injective (h.trans a48.symm)))
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim ((by decide : (29 : Cell) ≠ 23) (s.injective (h.trans a24.symm)))
  obtain ⟨k,c0,c48,c42⟩ := pick (s 29) few
  let q:=s.trans (move k)
  have p48:q 47=0 := by change act k (s 47)=0;rw [a48,c0]
  have p24:q 23=48 := by change act k (s 23)=48;rw [a24,c48]
  have p30:q 29=42 := c42
  have strong:57192 < trueScore q := by rw [same s k];exact high
  have other (i:Cell) (a:i≠47) (b:i≠29) (c:i≠23)
      (cornerI : (2*((g i).1.val:ℤ)-6)^2+(2*((g i).2.val:ℤ)-6)^2=72) : q i=6 := by
    have raw := corners49 (g i) cornerI
    have stage := preserved j (idx (g i)) raw
    have finalI : q i=0 ∨ q i=6 ∨ q i=42 ∨ q i=48 := preserved k (s i) stage
    rcases finalI with v|v|v|v
    · exact False.elim (a (q.injective (v.trans p48.symm)))
    · exact v
    · exact False.elim (b (q.injective (v.trans p30.symm)))
    · exact False.elim (c (q.injective (v.trans p24.symm)))
  rcases h30.2 with v|v
  · have z := first q p48 p24 p30 (other 35 (by decide) (by decide) (by decide) v)
    omega
  · have z := second q p48 p24 p30 (other 41 (by decide) (by decide) (by decide) v)
    omega
end SevenMixedTwoOriginalMarkets

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
def permittedChairs : Array (List Cell) := #[[1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47],[48],[42],[6],[0]]
def seatRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,4,0]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[0,1,2,3,4,5,6],[6],[0]]
def viewRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,2,0]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 158*((u:ℤ)-3),fun k u => 0+(-158)*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a4v0 : Market := ⟨4,false,fun _ u => 709*((u:ℤ)-3),fun k u => 0+(-709)*((u:ℤ)-3*(k:ℤ))⟩
def a4v1 : Market := ⟨4,true,fun _ u => (-721)*((u:ℤ)-3),fun k u => 0+721*((u:ℤ)-3*(k:ℤ))⟩
def a5v0 : Market := ⟨5,false,fun _ u => 940*((u:ℤ)-3),fun k u => 0+(-940)*((u:ℤ)-3*(k:ℤ))⟩
def a5v1 : Market := ⟨5,true,fun _ u => (-751)*((u:ℤ)-3),fun k u => 0+751*((u:ℤ)-3*(k:ℤ))⟩
def a6v0 : Market := ⟨6,false,fun _ u => (-840)*((u:ℤ)-3),fun k u => 0+840*((u:ℤ)-3*(k:ℤ))⟩
def a6v1 : Market := ⟨6,true,fun _ u => 852*((u:ℤ)-3),fun k u => (-12)+(-852)*((u:ℤ)-3*(k:ℤ))⟩
def a7v0 : Market := ⟨7,false,fun _ u => 630*((u:ℤ)-3),fun k u => 0+(-630)*((u:ℤ)-3*(k:ℤ))⟩
def a7v1 : Market := ⟨7,true,fun _ u => (-472)*((u:ℤ)-3),fun k u => 0+472*((u:ℤ)-3*(k:ℤ))⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,520,2327,919,2726,1319,2021],#[0,9693,399,5728,799,1319,1198],#[0,0,0,0,0,0,0],#[0,9693,399,5728,799,1319,1198],#[0,(-121),399,279,799,678,1198],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[2395],#[2396,1876,1996,1476,1597,1077,1197],#[2396,1876,1997,1477,1597,1077,1198,678,798,278,399,(-121),0],#[62876,44396,29276,17516,9116,4076,2396,1876,1997,1477,1597,1077,1198,678,798,278,399,(-121),0],#[243118,204478,169198,137278,108718,83518,61678,43198,28078,16318,7918,2878,1198,678,799,279,399,(-121),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,121,(-399),(-279),1295,62,(-668)],#[0,19162,(-399),3153,(-799),3973,(-1198)],#[0,0,0,0,0,0,0],#[0,19162,(-399),3153,(-799),3973,(-1198)],#[0,(-520),(-399),(-919),(-799),(-1319),(-1198)],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[(-2397)],#[(-2397),(-2517),(-1997),(-2118),(-1598),(-1718),(-1198)],#[(-2396),(-2517),(-1997),(-2118),(-1598),(-1718),(-1198),(-1319),(-799),(-919),(-399),(-520),0],#[58084,39604,24484,12724,4324,(-716),(-2396),(-2517),(-1997),(-2118),(-1598),(-1718),(-1198),(-1319),(-799),(-919),(-399),(-520),0],#[240722,202082,166802,134882,106322,81122,59282,40802,25682,13922,5522,482,(-1198),(-1319),(-799),(-919),(-399),(-520),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v0Fees : Array (Array ℤ) := #[#[0,547,10470,5515,11572,3613,6060],#[0,(-2520),(-1830),618,3065,3613,1163],#[0,547,10470,5515,11572,3613,6060],#[0,0,0,0,0,0,0],#[0,547,19213,35057,20158,3613,6060]]
def a9v0Reserve : Array (Array ℤ) := #[#[10837],#[10839,10290,7770,5323,4706,7225,4777],#[34800,22200,14640,12120,9673,7226,9746,9127,6607,4160,3613,6062,3614],#[210180,167340,129540,96780,69060,46380,28740,16140,8580,6060,3613,6133,10627,3067,547,0,2520,10080,22680],#[210180,167340,129540,96780,69060,46380,28740,16140,8580,6060,3613,6133,10627,3067,547,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v0 : Market := ⟨9,false,fun i u => ((a9v0Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v1Fees : Array (Array ℤ) := #[#[0,(-1334),5301,(-231),5522,(-4338),(-4977)],#[0,2438,1103,(-231),(-1818),(-4338),(-1900)],#[0,(-1334),5301,(-231),5522,(-4338),(-4977)],#[0,0,0,0,0,0,0],#[0,(-1587),14243,5742,13904,(-4338),(-5925)]]
def a9v1Reserve : Array (Array ℤ) := #[#[(-6156)],#[(-6156),(-4822),(-7259),(-5925),(-4338),(-1818),(-484)],#[(-6156),(-4739),(-7259),(-5925),(-4338),(-1818),(-401),(-2921),(-1587),0,2520,10080,22680],#[16755,4155,(-3405),(-5925),(-4338),(-1818),5742,933,(-1587),0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[198195,155355,117555,84795,57075,34395,16755,4155,(-3405),(-5925),(-4338),(-1818),5742,933,(-1587),0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v1 : Market := ⟨9,true,fun i u => ((a9v1Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a10v0Fees : Array (Array ℤ) := #[#[0,(-1680),(-3578),(-3520),(-3640),(-1742),638],#[0,(-1680),(-3578),(-8618),(-17018),(-28778),(-30458)],#[0,0,0,0,0,0,0],#[0,(-1898),(-3578),(-8618),(-17018),(-28778),(-30676)]]
def a10v0Reserve : Array (Array ℤ) := #[#[(-30676)],#[(-30676),(-28996),(-27098),(-22058),(-13658),(-1898),(-218)],#[(-30676),(-28996),(-27098),(-22058),(-13658),(-1898),(-218),1680,6720,15120,26880,42000,60480],#[29804,11324,(-3796),(-15556),(-23956),(-28996),(-30676),(-28996),(-27098),(-22058),(-13658),(-1898),(-218),1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a10v0 : Market := ⟨10,false,fun i u => ((a10v0Fees[(i.val+1)/10-1]?.getD #[])[u]?).getD 0,fun j u => ((a10v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a10v1Fees : Array (Array ℤ) := #[#[0,9180,3360,5191,5114,9180,8655],#[0,1680,3541,5221,6901,6975,8655],#[0,0,0,0,0,0,0],#[0,1861,3541,5221,5295,6975,8836]]
def a10v1Reserve : Array (Array ℤ) := #[#[17310],#[17310,15630,13950,12270,12196,10335,8655],#[69316,50836,35716,23956,15556,10516,8655,6975,5295,5221,3541,1680,0],#[69316,50836,35716,23956,15556,10516,8655,6975,5295,5221,3541,1680,0,1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a10v1 : Market := ⟨10,true,fun i u => ((a10v1Fees[(i.val+1)/10-1]?.getD #[])[u]?).getD 0,fun j u => ((a10v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,962,1984,2888,3403,4366,37662],#[0,963,1479,2441,3404,4367,4881],#[0,1302,3281,2441,4783,4367,5329],#[0,963,1926,2888,3404,4367,5329]]
def a11v0Reserve : Array (Array ℤ) := #[#[10210],#[10210,9248,8285,7322,6807,5844,4881],#[10658,9696,8733,7770,6808,5845,5329,4367,3404,2441,1926,963,0],#[156529,110329,72529,43129,22129,9529,5329,4367,3404,2888,1926,963,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,(-1011),(-1974),(-2403),(-2919),(-4014),26606],#[0,(-429),(-1030),(-1993),(-3003),(-3433),(-4033)],#[0,(-963),(-1974),(-2574),(-1721),(-3967),(-4977)],#[0,(-963),(-1974),(-2403),(-3003),(-3967),(-4977)]]
def a11v1Reserve : Array (Array ℤ) := #[#[(-9955)],#[(-9954),(-8944),(-7981),(-7551),(-6951),(-5941),(-4978)],#[(-9954),(-8944),(-7980),(-7551),(-6951),(-5941),(-4977),(-4548),(-3948),(-2937),(-1974),(-963),0],#[146223,100023,62223,32823,11823,(-777),(-4977),(-3967),(-3003),(-2403),(-1974),(-963),0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a12v0Fees : Array (Array ℤ) := #[#[0,50300,65018,81093,68104,58800,60480],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a12v0Reserve : Array (Array ℤ) := #[#[60480],#[60480,42000,26880,15120,6720,1680,0],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a12v0 : Market := ⟨12,false,fun i u => ((a12v0Fees[(i.val+1)/12-1]?.getD #[])[u]?).getD 0,fun j u => ((a12v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a12v1Fees : Array (Array ℤ) := #[#[0,(-1680),8146,20925,6041,(-8940),(-13846)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a12v1Reserve : Array (Array ℤ) := #[#[0],#[0,1680,6720,15120,26880,42000,60480],#[60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a12v1 : Market := ⟨12,true,fun i u => ((a12v1Fees[(i.val+1)/12-1]?.getD #[])[u]?).getD 0,fun j u => ((a12v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,1827,5103,4823,5103,5523,46927],#[0,279,7839,3749,9257,3976,6276],#[0,910,5796,3276,7298,3976,5329]]
def a13v0Reserve : Array (Array ℤ) := #[#[9078],#[9078,7252,5608,4255,3976,3555,3276],#[50689,25489,10369,5329,3976,7298,3276,5796,910,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,2014,2249,1692,2249,(-990),38030],#[0,(-557),4724,1692,3780,(-3561),(-1547)],#[0,557,2515,235,2768,(-2446),(-3003)]]
def a13v1Reserve : Array (Array ℤ) := #[#[(-1312)],#[(-1312),(-3326),(-3560),(-3004),(-3561),(-322),235],#[42357,17157,2037,(-3003),(-2446),2594,235,2515,557,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a14v0Fees : Array (Array ℤ) := #[#[0,10712,12895,16606,13452,10932,5673],#[0,6096,14462,27544,14923,8193,6230],#[0,7356,13452,15972,13452,10932,6230]]
def a14v0Reserve : Array (Array ℤ) := #[#[21645],#[21645,14846,8750,6230,8193,10713,15972],#[28910,16310,8750,6230,8750,13452,15972,9876,2520,0,2520,10080,22680],#[204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120]]
def a14v0 : Market := ⟨14,false,fun i u => ((a14v0Fees[(i.val+1)/14-1]?.getD #[])[u]?).getD 0,fun j u => ((a14v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a14v1Fees : Array (Array ℤ) := #[#[0,10249,9514,11247,8727,10091,(-2159)],#[0,2148,9239,21663,9784,1167,(-4743)],#[0,3994,8727,11247,8727,2817,(-4743)]]
def a14v1Reserve : Array (Array ℤ) := #[#[6503],#[6504,(-75),(-2595),(-4743),(-2223),3687,8662],#[17937,5337,(-2223),(-4743),(-2223),5337,11247,6514,2520,0,2520,10080,22680],#[204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120]]
def a14v1 : Market := ⟨14,true,fun i u => ((a14v1Fees[(i.val+1)/14-1]?.getD #[])[u]?).getD 0,fun j u => ((a14v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a15v0Fees : Array (Array ℤ) := #[#[0,17493,27257,33878,26880,16800,0],#[0,0,0,0,0,0,0],#[0,16800,26880,30240,26880,16800,0]]
def a15v0Reserve : Array (Array ℤ) := #[#[30240],#[30240,13440,3360,0,3360,13440,30240],#[30240,13440,3360,0,3360,13440,30240,13440,3360,0,3360,13440,30240],#[272160,215040,164640,120960,84000,53760,30240,13440,3360,0,3360,13440,30240,53760,84000,120960,164640,215040,272160]]
def a15v0 : Market := ⟨15,false,fun i u => ((a15v0Fees[(i.val+1)/15-1]?.getD #[])[u]?).getD 0,fun j u => ((a15v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a15v1Fees : Array (Array ℤ) := #[#[0,26809,26880,35122,28634,26809,1024],#[0,0,0,0,0,0,0],#[0,16800,26880,53243,26880,16800,1024]]
def a15v1Reserve : Array (Array ℤ) := #[#[31264],#[31264,14464,4384,1024,4384,14464,30240],#[31264,14464,4384,1024,4384,14464,30240,13440,3360,0,3360,13440,30240],#[272160,215040,164640,120960,84000,53760,30240,13440,3360,0,3360,13440,30240,53760,84000,120960,164640,215040,272160]]
def a15v1 : Market := ⟨15,true,fun i u => ((a15v1Fees[(i.val+1)/15-1]?.getD #[])[u]?).getD 0,fun j u => ((a15v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a16v0Fees : Array (Array ℤ) := #[#[0,16800,26880,30240,26880,29793,26433],#[0,16800,26880,30240,26880,29793,26433],#[0,0,0,0,0,0,0]]
def a16v0Reserve : Array (Array ℤ) := #[#[56673],#[56673,39873,29793,26433,29793,26880,30240],#[272160,215040,164640,120960,84000,53760,30240,13440,3360,0,3360,13440,30240],#[272160,215040,164640,120960,84000,53760,30240,13440,3360,0,3360,13440,30240,53760,84000,120960,164640,215040,272160]]
def a16v0 : Market := ⟨16,false,fun i u => ((a16v0Fees[(i.val+1)/16-1]?.getD #[])[u]?).getD 0,fun j u => ((a16v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a16v1Fees : Array (Array ℤ) := #[#[0,16800,26880,30240,26880,28139,24779],#[0,16800,26880,30240,26880,28139,24779],#[0,0,0,0,0,0,0]]
def a16v1Reserve : Array (Array ℤ) := #[#[55019],#[55019,38219,28139,24779,28139,26880,30240],#[272160,215040,164640,120960,84000,53760,30240,13440,3360,0,3360,13440,30240],#[272160,215040,164640,120960,84000,53760,30240,13440,3360,0,3360,13440,30240,53760,84000,120960,164640,215040,272160]]
def a16v1 : Market := ⟨16,true,fun i u => ((a16v1Fees[(i.val+1)/16-1]?.getD #[])[u]?).getD 0,fun j u => ((a16v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g17Bonuses : Array (Array ℤ) := #[#[0,1,66673,49485,67871,146782,0,156014,26523,1,2048,1,27479,147114,71156,0,1419,22682,3467,159,68211,49208,2794,20109,53394,22209,1891,49208,73036,159,1,19794,946,1,68611,161881,27479,1,2857,1,21220,145569,0,162039,73716,49485,59380,138610,0],#[0,1,16274,6401,17471,73105,0,83292,4201,1,2857,1,4201,73436,20757,1,20267,50507,20267,159,17811,8508,2795,50349,80747,50507,2794,6534,22636,159,20267,50033,20267,0,18210,90639,6479,1,2856,1,1,73950,0,90639,23317,8980,18001,66990,0]]
def g17Credit (i v : Cell) : ℤ := ((g17Bonuses[(i.val+1)/17-1]?.getD #[])[v.val]?).getD 0
def g17Rent : Array (Array ℤ) := #[#[0,0,64372,46972,64625,143778,0,156013,33242,4420,(-253),3475,31195,144110,69958,5522,221,13661,221,3633,64965,52460,3066,13661,27101,13661,63,47483,73098,6941,221,13661,221,4893,66783,164621,36939,6941,3444,5996,33935,151564,0,164779,73936,53248,72095,158045,0],#[0,0,22993,15672,23245,72159,0,84394,12023,13440,18848,12495,9975,72490,28579,14543,39481,63001,39481,12653,23585,21160,22167,63001,86521,63001,19163,16183,31718,15961,39481,63001,39481,13913,25403,93001,15719,15961,22544,15016,12716,79945,0,93159,32557,21948,30716,86425,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,19435⟩
def g18Bonuses : Array (Array ℤ) := #[#[0,0,98745,128866,130453,130635,0,55276,103935,186474,229324,216986,165733,130878,49854,156847,262908,323870,294364,218803,132366,47390,169426,291382,352344,322838,230268,129918,19222,124495,229137,290099,260593,186293,100412,0,43748,125111,169137,155623,104590,74449,0,0,20519,47353,50135,57112,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g18Credit (i v : Cell) : ℤ := ((g18Bonuses[(i.val+1)/18-1]?.getD #[])[v.val]?).getD 0
def g18Rent : Array (Array ℤ) := #[#[0,0,91185,108706,92653,70155,0,85516,131655,206634,236884,206906,132973,70398,102774,207247,305748,354110,306964,208723,94566,117950,237466,351862,400224,353078,237828,109758,102382,205135,302217,350579,303433,206453,92852,90720,131948,205751,237177,206023,132310,74449,0,90720,103679,117913,103055,87352,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,93240⟩
def g19Bonuses : Array (Array ℤ) := #[#[0,1,58853,36045,59578,129142,0,138374,16443,1,4568,1,17399,129474,59126,0,7299,31082,9347,159,59130,35768,2334,28719,66361,30609,4308,35768,60448,1,5881,28561,6826,1,59127,144241,17399,1,2201,1,15340,132129,0,144399,60946,36045,50140,123490,0],#[0,1,8714,2201,9911,61345,0,71532,1,1,6217,1,1,61676,13197,1,30347,62970,30347,159,10251,4308,6155,59589,95867,62592,6154,2334,15076,159,30347,59273,30347,0,10650,78879,2279,1,6216,1,1,66390,0,78879,15757,4780,14641,57750,0]]
def g19Credit (i v : Cell) : ℤ := ((g19Bonuses[(i.val+1)/19-1]?.getD #[])[v.val]?).getD 0
def g19Rent : Array (Array ℤ) := #[#[0,0,51772,36052,52025,126138,0,138373,24002,220,(-2773),(-725),21955,126470,57358,1322,1061,16181,1061,(-567),52365,41540,546,16181,31301,16181,(-2457),36563,60498,2741,1061,16181,1061,693,54183,146981,27699,2741,924,1796,24695,133924,0,147139,61336,42328,59495,140405,0],#[0,0,16273,10632,16525,60399,0,72634,8663,15120,22208,14175,6615,60730,21859,16223,46201,71401,46201,14333,16865,16120,25527,71401,96601,71401,22523,11143,24998,17641,46201,71401,46201,15593,18683,81241,12359,17641,25904,16696,9356,68185,0,81399,25837,16908,23996,74665,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,16915⟩
def g20Bonuses : Array (Array ℤ) := #[#[0,1,23651,51403,28649,0,0,1,56782,143490,183969,147290,67190,137,23335,138450,248679,313991,258974,147863,29228,27707,157865,283990,349110,294285,166165,33617,9737,123131,231750,290341,235516,132386,14308,2171,53849,132661,174316,135483,55620,1,0,1960,19928,44391,21854,1,0],#[0,1,53951,92303,61935,1960,0,1,107521,224529,275608,231315,119907,2171,51819,217674,358203,434115,371520,229084,59746,66393,247290,403715,479472,417032,257586,74336,37822,201955,340911,410103,347663,213208,44427,137,102591,211704,263958,217510,106322,1,0,0,48269,83332,53179,1,0]]
def g20Credit (i v : Cell) : ℤ := ((g20Bonuses[(i.val+1)/20-1]?.getD #[])[v.val]?).getD 0
def g20Rent : Array (Array ℤ) := #[#[0,0,20290,37962,20126,(-5163),0,6720,60141,136769,167168,135407,58685,(-5008),26755,138510,238659,287171,238243,137212,21937,47927,174725,290770,339282,290354,172314,43126,40037,150071,248802,297313,248385,148615,33897,35831,84341,159793,191368,158432,81929,22950,0,35812,50420,64803,48163,29670,0],#[0,0,50590,78862,52432,(-4183),0,6720,110880,217808,258807,218452,110404,(-3991),56256,218751,349200,408312,350789,218433,52455,87630,265167,411512,470624,413101,263735,83845,69139,229912,358943,418055,360532,229437,64016,34814,134063,239816,281990,240459,132631,22950,0,34832,79741,104724,79488,29670,0]]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,29669⟩
def g21Bonuses : Array (Array ℤ) := #[#[0,0,3512,29424,11785,3211,0,1166,22507,86411,125051,93487,32943,2690,2523,82199,175650,236457,187188,92792,10957,22990,117708,227055,293681,237440,126035,30287,0,77955,169780,226533,173399,87237,5959,2534,18758,77432,117248,80106,20318,1753,0,2170,0,22624,1778,0,0],#[0,0,66127,102947,66515,0,0,1753,140048,264310,313858,263502,145345,0,65061,261690,422635,493087,425356,262939,66011,101972,313644,490485,577399,491884,312457,101617,68062,262970,422497,489251,420831,262739,66369,2690,136058,260720,310246,257818,136577,1166,0,3211,67030,99364,63232,0,0]]
def g21Credit (i v : Cell) : ℤ := ((g21Bonuses[(i.val+1)/21-1]?.getD #[])[v.val]?).getD 0
def g21Rent : Array (Array ℤ) := #[#[0,0,(-1528),9264,(-331),(-3865),0,5220,21521,76331,99851,76331,21364,(-3849),1537,76173,154504,196137,155449,76173,(-622),10971,100649,194876,236509,195821,99536,8828,3101,76016,152928,194561,153873,75858,(-380),10675,22066,75700,100396,75700,20952,454,0,10518,3308,10812,2412,5674,0],#[0,0,69389,101169,68881,(-2674),0,6973,140228,262532,307040,260828,137838,(-2467),71115,262704,408529,471149,407769,260472,68584,103228,309860,471581,534201,470821,306514,100714,74358,264226,408633,471253,407873,261836,70506,12213,140557,261685,307368,259980,137211,1620,0,12750,73035,101526,70434,5674,0]]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,5674⟩
def g22Bonuses : Array (Array ℤ) := #[#[0,0,0,12899,3074,12937,0,16851,7910,52484,78111,54361,12619,12734,1,49394,122813,169629,128539,54261,2794,14765,79201,168516,223793,168523,77235,11855,0,47672,119282,167724,121123,51229,319,20840,6597,46919,78424,47815,6464,14418,0,20523,1,14313,0,16660,0],#[0,0,8131,25783,10723,1,0,319,43032,110306,140686,111701,47741,0,4152,105200,209990,261287,213330,111479,10743,20405,136496,257182,323379,260597,140323,25675,4504,103830,207202,255794,207555,108630,8451,2794,40596,103998,135545,103298,41362,1,0,3074,5522,19878,3927,0,0]]
def g22Credit (i v : Cell) : ℤ := ((g22Bonuses[(i.val+1)/22-1]?.getD #[])[v.val]?).getD 0
def g22Rent : Array (Array ℤ) := #[#[0,0,(-4200),1203,(-1974),12089,0,19928,6787,44084,62215,45113,7743,12058,(-1122),44071,104890,141133,106863,45185,(-2082),2257,62493,139208,175451,141181,62493,1313,92,43564,102964,139208,104938,44520,(-2190),25132,7079,43201,62508,44230,7079,16109,0,25205,483,2597,615,21475,0],#[0,0,12331,28001,15055,133,0,3124,41637,110306,138704,111833,45477,523,11157,108005,200195,246705,202666,112002,15466,23907,135798,243884,290394,246355,138681,28233,11401,106527,197299,243809,199770,110367,14388,5491,39093,106587,136160,108113,41977,1738,0,5663,12311,24693,12942,4815,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,4815⟩
def g23Bonuses : Array (Array ℤ) := #[#[0,0,33652,17564,35746,102261,0,111493,4682,220,4779,2278,5638,102593,33925,1322,20381,56281,23384,2436,35247,17287,2333,53918,99960,55808,4307,17287,35247,0,17640,53760,19688,0,33926,117360,5638,0,2200,0,3579,105248,0,117518,35745,17564,31659,93249,0],#[0,0,1993,2200,3190,46224,0,56411,0,8400,21336,8400,0,46555,6476,8400,57698,89849,58906,8558,3530,4307,21274,86468,134506,89471,21273,2333,8355,8558,56280,86152,57225,8399,3929,63758,2278,8400,21335,8400,0,51269,0,63758,9036,4779,7920,39269,0]]
def g23Credit (i v : Cell) : ℤ := ((g23Bonuses[(i.val+1)/23-1]?.getD #[])[v.val]?).getD 0
def g23Rent : Array (Array ℤ) := #[#[0,0,34972,22612,35225,99258,0,111493,13922,220,587,(-725),11875,99590,40558,1322,11141,29621,11141,(-567),35565,28100,3906,29621,48101,29621,903,23123,43698,2741,11141,29621,11141,693,37383,120101,17619,2741,4284,1796,14615,107044,0,120259,44536,28888,42695,113525,0],#[0,0,11233,8952,11485,45279,0,57514,10343,26880,37328,25935,8295,45610,16819,27983,68041,96601,68041,26093,11825,14440,40647,96601,125161,96601,37643,9463,19958,29401,68041,96601,68041,27353,13643,66121,14039,29401,41024,28456,11036,53065,0,66279,20797,15228,18956,59545,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,20276⟩
def g24Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24Credit (i v : Cell) : ℤ := ((g24Bonuses[(i.val+1)/24-1]?.getD #[])[v.val]?).getD 0
def g24Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,some a6v0,some a6v1,some a7v0,some a7v1,some a8v0,some a8v1,some a9v0,some a9v1,some a10v0,some a10v1,some a11v0,some a11v1,some a12v0,some a12v1,some a13v0,some a13v1,some a14v0,some a14v1,some a15v0,some a15v1,some a16v0,some a16v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def allDonorRows : Array (Array ℕ) := #[#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,17,17,17,17,17,1,17,17,17,17,17,17,17,17,1,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,1,17,17,17,17,17,1],#[1,1,18,18,18,18,1,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,1,18,18,18,18,18,18,1,1,18,18,18,18,1],#[1,19,19,19,19,19,1,19,19,19,19,19,19,19,19,1,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,1,19,19,19,19,19,1],#[1,20,20,20,20,1,1,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,1,20,20,20,20,20,1],#[1,1,21,21,21,21,1,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,1,21,21,21,21,21,21,21,21,21,21,21,21,21,1,21,1,21,21,1,1],#[1,1,1,22,22,22,1,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,1,22,22,22,22,22,22,22,22,22,22,22,22,22,1,22,22,22,1,22,1],#[1,1,23,23,23,23,1,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,1,23,23,23,1,23,23,23,1,23,1,23,23,1,23,23,23,23,23,1],#[1,17,17,17,17,17,1,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,1,17,17,17,17,17,17,17,17,1,17,17,17,17,17,1],#[1,19,19,19,19,19,1,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,1,19,19,19,19,19,19,19,19,1,19,19,19,19,19,1],#[1,20,20,20,20,20,1,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,1,1,20,20,20,20,1],#[1,1,21,21,21,1,1,21,21,21,21,21,21,1,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,1,21,21,21,21,1,1],#[1,1,22,22,22,22,1,22,22,22,22,22,22,1,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,1,22,22,22,22,1,1],#[1,1,23,23,23,23,1,23,1,23,23,23,1,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,1,23,1,23,23,23,23,23,1]]
def donorRows : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,8,0,0,0,9,0,10,0,11,0,12,0,13,0,0,0]
def donor (i v : Cell) : ℕ := ((allDonorRows[donorRows[i.val]?.getD 0]?.getD #[])[v.val]?).getD 1
def groupCredits : Array (Cell → Cell → ℤ) := #[fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,g17Credit,g18Credit,g19Credit,g20Credit,g21Credit,g22Credit,g23Credit,g24Credit]
def credit (d : ℕ) (i v : Cell) : ℤ := ((groupCredits[d]?).getD (fun _ _ => 0)) i v
def postedRow : Cell → ℤ := fun i => (#[579938,600098,606976,635849,612194,713312,622832,708861,673494,728759,619290,937679,617530,769163,819006,858862,607039,980551,611239,915825,816448,755837,628039,1520034,612194,667598,673494,872984,579938,1489791,579938,858862,708220,666459,732380,1534992,579938,676539,695909,1046526,579938,1141359,579938,870818,962330,705099,579938,1700526,622832] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-15246),(-202466),(-253886),(-202214),(-21000),0,(-8765),(-301636),(-432519),(-471211),(-433464),(-303684),(-20668),(-196880),(-431416),(-538778),(-559358),(-538778),(-433306),(-201873),(-248399),(-467892),(-559358),(-579938),(-559358),(-470896),(-253376),(-193741),(-429998),(-538778),(-559358),(-538778),(-432046),(-200056),(-158),(-297939),(-429998),(-467514),(-430942),(-300943),(-13214),0,0,(-192902),(-247610),(-194743),(-6734),0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[16,18,30,32],[10,16,18,22,26,30,32,38],[9,10,11,15,19,29,33,37,39],[9,10,11,15,16,19,22,26,29,30,32,33,37,38,39],[2,3,4,12,20,27,34],[9,10,11,15,19,22,26,29,33,37,38,39],[2,3,4,8,12,14,20,21,27,28,34,36,40,44,45,46],[2,3,4,8,9,11,12,14,15,19,20,21,27,28,29,33,34,36,37,39,40,44,45,46],[2,3,4,8,12,20,27,34,36,40,44,45,46],[9,10,11,15,19,22,26,27,29,33,37,38,39,45],[7,13,14,21,28,35,41,43,44,45,46,47],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[13,20,27,34,41,43,44,45,46,47],[35,43],[9,11,15,19,22,29,33,37,38,39],[1,5,7,13,35,41,43,47],[1,5,7,13,14,28,35,41,43,44,46,47],[2,4,14,20,28,34,44,46],[48],[2,3,8,9,11,12,15,19,20,27,29,33,34,36,37,39,40,45],[1,5,7,13,14,21,28,35,41,43,44,45,46,47],[42],[9,10,11,15,19,22,26,29,33,37,38,39,40],[2,3,4,14,20,21,27,28,34,36,44,45,46],[6],[3,8,9,11,12,15,19,27,29,33,36,37,39,40],[5,7,13,35,41,43,47],[1,2,5,7,13,14,21,28,34,41,43,44,45,46,47],[2,3,4,8,12,27,36,40],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,7,7,13,4,14,15,16,17,18,15,19,4,20,8,21,0,22,0,13,7,23,24,25,0,26,7,16,0,27,0,16,28,29,0,30,6]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[2,4],[1,2,3,4,5],[1,2,4,5],[0,1,2,3,4],[0,1,2,3,4,5,6],[1,2,3,4,5,6],[5,6],[0,1,5,6],[0,1,2,4,5,6],[0,2,4,6],[6],[0,2,3,4,5,6],[0],[0,1,2,3,4,5],[0,1,3,5],[2,3,4,5,6],[0,1],[0,1,2,3,4,6]]
def viewRow : Array ℕ := #[0,1,2,3,2,4,2,5,5,5,6,6,6,5,5,6,2,7,2,8,9,10,2,11,2,5,5,5,0,11,0,6,5,2,12,13,0,14,5,8,0,8,0,8,5,15,0,13,2,0,1,2,2,2,16,2,5,5,6,6,5,6,5,5,6,2,17,2,8,9,10,2,11,2,6,5,5,0,13,0,6,5,2,18,11,0,6,5,8,0,8,0,8,5,6,0,13,2]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 86*((u:ℤ)-3),fun k u => 0+(-86)*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => (-86)*((u:ℤ)-3),fun k u => 0+86*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 319*((u:ℤ)-3),fun k u => 0+(-319)*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => (-216)*((u:ℤ)-3),fun k u => 0+216*((u:ℤ)-3*(k:ℤ))⟩
def a4v0 : Market := ⟨4,false,fun _ u => 757*((u:ℤ)-3),fun k u => 0+(-757)*((u:ℤ)-3*(k:ℤ))⟩
def a4v1 : Market := ⟨4,true,fun _ u => (-840)*((u:ℤ)-3),fun k u => 0+840*((u:ℤ)-3*(k:ℤ))⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,2856,1855,3028,3711,0],#[0,928,1855,4885,3711,4638,5566],#[0,928,1855,2783,3711,4638,5566],#[0,928,0,0,0,4638,5566],#[0,0,3396,1855,3568,3711,0],#[0,0,0,0,0,0,0],#[0,0,1855,3173,3711,7352,5566],#[0,928,0,0,0,4638,5566],#[0,928,1855,3535,3711,4638,5566]]
def a5v0Reserve : Array (Array ℤ) := #[#[17624],#[18551,17624,16696,15769,14841,13913,12986],#[18552,17624,16696,15769,14841,13914,12986,12058,11131,10203,9276,8348,7420],#[18552,17624,16697,15769,14841,13914,12986,12059,11131,10203,9276,8348,7421,6493,5565,4638,3710,2783,1855],#[18553,17625,16697,15770,14842,13914,12986,12059,11131,10203,9276,8348,7421,6493,5565,4638,3710,2783,1855,928,0,1680,6720,15120,26880],#[31818,23418,18378,16698,15770,14842,13915,12987,12059,11131,10204,9276,8348,7421,6493,5566,4638,3710,2783,1855,928,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[152778,124218,99018,77178,58698,43578,31818,23418,18378,16698,15770,14842,13915,12987,12059,11131,10204,9276,8348,7421,6493,5566,4638,3710,2783,1855,928,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[389132,340412,295052,253052,214412,179132,147212,118652,93452,71612,53132,38012,26252,17852,12812,11132,10204,9276,8349,7421,6493,5566,4638,3711,2783,1855,928,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[746446,677566,612046,549886,491086,435646,383566,334846,289486,247486,208846,173566,141646,113086,87886,66046,47566,32446,20686,12286,7246,5566,4638,3711,3535,1855,928,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,(-143),(-1648),(-315),(-3296),0],#[0,0,(-824),(-1648),(-2472),(-3296),(-4120)],#[0,(-824),(-1648),(-2472),(-3296),(-4120),(-4944)],#[0,(-824),0,0,0,(-4120),(-4944)],#[0,0,(-683),(-1648),(-855),(-3296),0],#[0,0,0,0,0,0,0],#[0,(-824),(-1648),(-2472),(-2558),0,(-4081)],#[0,(-824),0,0,0,(-4120),(-4944)],#[0,(-824),(-1648),77058,(-3296),(-4120),(-4944)]]
def a5v1Reserve : Array (Array ℤ) := #[#[(-19776)],#[(-20600),(-19776),(-18952),(-18128),(-17304),(-16480),(-15656)],#[(-21424),(-20600),(-19776),(-18952),(-18128),(-17304),(-16480),(-15656),(-14832),(-14008),(-13184),(-12360),(-11536)],#[(-20686),(-20600),(-19776),(-18952),(-18128),(-17304),(-16480),(-15656),(-14832),(-14008),(-13184),(-12360),(-11536),(-10712),(-9888),(-9064),(-8240),(-7416),(-6592)],#[9615,(-2145),(-10545),(-15585),(-17265),(-16441),(-15742),(-15656),(-14832),(-14008),(-13184),(-12360),(-11536),(-10712),(-9888),(-9064),(-8240),(-7416),(-6592),(-5768),(-4944),(-4120),(-3296),(-2472),(-1648)],#[122111,93551,68351,46511,28031,12911,1151,(-7249),(-12289),(-13969),(-13145),(-12446),(-12360),(-11536),(-10712),(-9888),(-9064),(-8240),(-7416),(-6592),(-5768),(-4944),(-4120),(-3296),(-2472),(-1648),(-824),0,1680,6720,15120],#[122111,93551,68351,46511,28031,12911,1151,(-7249),(-12289),(-13969),(-13145),(-12446),(-12360),(-11536),(-10712),(-9888),(-9064),(-8240),(-7416),(-6592),(-5768),(-4944),(-4120),(-3296),(-2472),(-1648),(-824),0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[368112,319392,274032,232032,193392,158112,126192,97632,72432,50592,32112,16992,5232,(-3168),(-8208),(-9888),(-9064),(-8240),(-7416),(-6592),(-5768),(-4944),(-4120),(-3296),(-2472),(-1648),(-824),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[735936,667056,601536,539376,480576,425136,373056,324336,278976,236976,198336,163056,131136,102576,77376,55536,37056,21936,10176,1776,(-3264),(-4944),(-4120),(-3296),(-1616),(-1648),(-824),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a6v0Fees : Array (Array ℤ) := #[#[0,(-840),(-1680),(-2520),(-654),0,0],#[0,0,(-840),(-1680),(-7560),(-13440),(-14280)],#[0,0,0,0,0,0,(-840)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,(-840),0,0,0,(-9240),(-15120)],#[0,0,0,0,0,0,0]]
def a6v0Reserve : Array (Array ℤ) := #[#[(-15120)],#[(-15120),(-14280),(-13440),(-12600),(-10080),(-5880),0],#[(-15960),(-15120),(-14280),(-11760),(-7560),(-1680),(-840),0,840,3360,7560,13440,21000],#[15120,5880,(-1680),(-7560),(-11760),(-14280),(-15120),(-14280),(-11760),(-7560),(-1680),(-840),0,840,3360,7560,13440,21000,30240],#[105840,86520,68880,52920,38640,26040,15120,5880,(-1680),(-7560),(-11760),(-14280),(-15120),(-14280),(-11760),(-7560),(-1680),(-840),0,840,3360,7560,13440,21000,30240],#[257040,227640,199920,173880,149520,126840,105840,86520,68880,52920,38640,26040,15120,5880,(-1680),(-7560),(-11760),(-14280),(-15120),(-14280),(-11760),(-7560),(-1680),(-840),0,840,3360,7560,13440,21000,30240],#[257040,227640,199920,173880,149520,126840,105840,86520,68880,52920,38640,26040,15120,5880,(-1680),(-7560),(-11760),(-14280),(-15120),(-14280),(-11760),(-7560),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840]]
def a6v0 : Market := ⟨6,false,fun i u => ((a6v0Fees[(i.val+1)/6-1]?.getD #[])[u]?).getD 0,fun j u => ((a6v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a6v1Fees : Array (Array ℤ) := #[#[0,0,0,2520,3360,4200,5040],#[0,840,7139,10920,13440,14280,15120],#[0,840,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,26000,0,0,0,14280,15120],#[0,0,0,0,0,0,0]]
def a6v1Reserve : Array (Array ℤ) := #[#[20160],#[30240,24360,20160,17640,16800,15960,15120],#[36960,29400,23520,19320,16800,15960,15120,14280,8400,4200,1680,840,0],#[45360,36120,28560,22680,18480,15960,15120,14280,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240],#[136080,116760,99120,83160,68880,56280,45360,36120,28560,22680,18480,15960,15120,14280,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240],#[136080,116760,99120,83160,68880,56280,45360,36120,28560,22680,18480,15960,15120,14280,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[287280,257880,230160,204120,179760,157080,136080,116760,99120,83160,68880,56280,45360,36120,28560,22680,18480,15960,15120,14280,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840]]
def a6v1 : Market := ⟨6,true,fun i u => ((a6v1Fees[(i.val+1)/6-1]?.getD #[])[u]?).getD 0,fun j u => ((a6v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,0,744,1489,2233,3086,0],#[0,744,1489,2233,2978,3722,4467],#[0,744,11570,0,2978,3722,4467],#[0,744,11399,2233,2978,3722,4467],#[0,0,1489,2233,2978,3722,4467],#[0,744,0,0,0,3722,4467],#[0,0,744,1489,2233,3086,0]]
def a7v0Reserve : Array (Array ℤ) := #[#[14142],#[14887,14143,13398,12654,11909,11165,10420],#[14888,14143,13399,12654,11910,11165,10421,9676,8932,8187,7443,6698,5954],#[14889,14144,13399,12655,11910,11166,10421,9677,8932,8188,7443,6699,5954,5210,4465,3721,2977,2232,1488],#[52340,34700,22100,14540,12020,11167,10422,9677,8933,8188,7444,6699,5955,5210,4466,3721,2977,2233,1488,744,0,2520,10080,22680,40320],#[259553,211673,168833,131033,98273,70553,47873,30233,17633,10073,7553,6700,5955,5211,4466,3722,2977,2233,1488,744,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[648206,570086,497006,428966,365966,308006,255086,207206,164366,126566,93806,66086,43406,25766,13166,5606,3086,2233,1489,744,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,0,(-329),(-1281),(-1843),(-2563),0],#[0,(-562),(-1123),(-1843),(-2405),(-3125),(-3686)],#[0,(-562),(-1281),0,36143,(-3125),(-3686)],#[0,1783,8939,(-1843),12273,(-3125),(-3686)],#[0,(-562),(-1281),(-1843),(-2405),0,(-3686)],#[0,(-562),0,0,0,(-3125),(-3686)],#[0,0,(-329),(-1281),(-1843),(-2563),0]]
def a7v1Reserve : Array (Array ℤ) := #[#[(-11938)],#[(-12500),(-11938),(-11375),(-10656),(-10094),(-9375),(-8813)],#[(-12500),(-11938),(-11375),(-10656),(-10094),(-9375),(-8813),(-8250),(-7531),(-6969),(-6250),(-5688),(-5125)],#[(-12499),(-11779),(-11218),(-10656),(-10094),(-9375),(-8813),(-8093),(-7531),(-6969),(-6250),(-5688),(-4968),(-4406),(-3844),(-3125),(-2563),(-1843),(-1281)],#[30385,12745,145,(-7415),(-9935),(-9374),(-8654),(-8093),(-7531),(-6969),(-6250),(-5688),(-4968),(-4406),(-3844),(-3125),(-2563),(-1843),(-1281),(-562),0,2520,10080,22680,40320],#[245751,197871,155031,117231,84471,56751,34071,16431,3831,(-3729),(-6249),(-5688),(-4968),(-4406),(-3686),(-3125),(-2563),(-1843),(-1281),(-562),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[642557,564437,491357,423317,360317,302357,249437,201557,158717,120917,88157,60437,37757,20117,7517,(-43),(-2563),(-1843),(-1281),(-329),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,1322,2486,1208,2637,2017,1802],#[0,0,(-528),151,(-377),4405,(-226)],#[0,0,0,0,0,0,0],#[0,0,(-528),151,(-377),680,(-226)],#[0,(-906),0,0,0,(-226),454],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[(-452)],#[(-452),(-1509),(-981),(-1660),(-1132),(-1811),(-1283)],#[228,(-452),77,(-603),(-75),(-1132),(-226),(-1283),(-755),(-1434),(-906),0,1680],#[60708,42228,27108,15348,6948,1908,228,(-452),77,(-603),(-75),(-1132),(-226),(-1283),(-755),(-1434),(-906),0,1680],#[242374,203734,168454,136534,107974,82774,60934,42454,27334,15574,7174,2134,454,(-226),1454,5814,774,(-906),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,194,(-227),(-33),1432,(-168),(-680)],#[0,0,(-421),(-227),(-648),6635,(-875)],#[0,0,0,0,0,0,0],#[0,0,(-421),(-227),(-648),6635,(-875)],#[0,(-421),0,0,0,(-875),(-680)],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[(-1750)],#[(-1750),(-1944),(-1523),(-1717),(-1296),(-1490),(-1069)],#[(-1555),(-1750),(-1328),(-1523),(-1102),(-1296),(-875),(-1069),(-648),(-842),(-421),0,1680],#[58925,40445,25325,13565,5165,125,(-1555),(-1750),(-1328),(-1523),(-1102),(-1296),(-875),(-1069),(-648),(-842),(-421),0,1680],#[241240,202600,167320,135400,106840,81640,59800,41320,26200,14440,6040,1000,(-680),(-875),805,5845,1259,(-421),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v0Fees : Array (Array ℤ) := #[#[0,1068,10286,5309,11484,3857,5690],#[0,0,0,0,0,0,(-2520)],#[0,1068,10286,5309,11484,3857,5690],#[0,0,0,0,0,0,0],#[0,1068,3476,5309,6377,3857,5578]]
def a9v0Reserve : Array (Array ℤ) := #[#[7714],#[7714,6646,4126,2405,1337,3857,2024],#[33948,21348,13788,11268,9435,7714,10234,9166,6646,4925,3857,6377,4544],#[209698,166858,129058,96298,68578,45898,28258,15658,8098,5578,3857,6377,5309,3476,1068,0,2520,10080,22680],#[209698,166858,129058,96298,68578,45898,28258,15658,8098,5578,3857,6377,5309,3476,1068,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v0 : Market := ⟨9,false,fun i u => ((a9v0Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v1Fees : Array (Array ℤ) := #[#[0,(-1409),5082,(-381),5319,(-4613),(-4966)],#[0,2437,0,0,0,0,0],#[0,(-1409),5082,(-381),5319,(-4613),(-4966)],#[0,0,0,0,0,0,0],#[0,(-1712),(-330),(-684),(-2093),(-4613),(-6324)]]
def a9v1Reserve : Array (Array ℤ) := #[#[(-6706)],#[(-6706),(-5297),(-7733),(-6325),(-4613),(-2093),(-1739)],#[(-6706),(-5297),(-7733),(-6325),(-4613),(-2093),(-1739),(-3121),(-1712),0,2520,10080,22680],#[16356,3756,(-3804),(-6324),(-4613),(-2093),(-684),(-330),(-1712),0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[197796,154956,117156,84396,56676,33996,16356,3756,(-3804),(-6324),(-4613),(-2093),(-684),(-330),(-1712),0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v1 : Market := ⟨9,true,fun i u => ((a9v1Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g10Rent : Array (Array ℤ) := #[#[0,0,0,13672,13440,0,0,0,16762,0,0,0,16800,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,11570,0,0,0,0,0,0,13250,0,16773,0,0,0,16347,0,0,0,15810,14448,15551,0,0],#[0,0,0,0,0,45012,0,(-3360),0,0,0,0,0,52296,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-10270),0,0,0,0,0,9890,0,5409,0,0,0,6530,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,20160,0,(-3360),0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-26812),0,0,0,0,0,9890,0,(-20350),0,0,0,6530,0]]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,26690⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,0,1716,1855,3402,3711,36973],#[0,0,1233,0,3088,0,4944],#[0,1846,3533,2779,4732,4635,4944],#[0,1547,0,0,0,4635,5566]]
def a11v0Reserve : Array (Array ℤ) := #[#[9578],#[9888,9578,8032,7723,6177,5867,4944],#[10510,9579,9270,8345,7414,6491,4944,4635,4326,2779,3393,1547,0],#[156766,110566,72766,43366,22366,9766,5566,4635,8835,18347,5747,1547,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,0,(-309),(-1648),(-1995),(-3296),26922],#[0,0,(-1648),0,(-3296),0,(-4944)],#[0,(-516),(-1648),(-2164),(-1410),(-3720),(-4944)],#[0,(-516),0,0,0,(-3812),(-4944)]]
def a11v1Reserve : Array (Array ℤ) := #[#[(-8756)],#[(-9888),(-8756),(-8240),(-7108),(-6592),(-5460),(-4944)],#[(-9888),(-8756),(-7532),(-7108),(-6592),(-5460),(-4944),(-3812),(-2680),(-2164),(-1648),(-516),0],#[146256,100056,62256,32856,11856,(-744),(-4944),(-3812),388,12988,3684,(-516),0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,(-17223),27540,0,0,0,0,0,0,43560,0,0,0,0,0,0,35280,0,0,0,0,0,0,40320,0,0,0,0,0,(-655),0,40320,35280,45490,29184,5602,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,42000⟩
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-3008),(-1050),0,0,0,2036,1353,0,1353,(-1025),0,0,495,0,0,0,(-2801),35817,0,3722,1525,0,1353,464,0,0,0,3722,703,2036,0,0,0,0,0,42365,0,0,0],#[0,0,0,256,0,0,0,0,(-798),5363,0,4021,(-4055),0,0,6762,0,0,0,4046,6128,0,0,0,0,0,0,568,0,8276,0,0,0,5363,7793,0,2924,8276,0,6762,(-798),0,0,0,0,6599,0,0,0],#[0,0,0,(-2196),238,0,0,0,(-383),0,0,0,(-3122),0,5204,0,0,0,0,0,238,2747,0,0,0,0,0,(-2196),7910,0,0,0,0,0,1436,0,2406,0,0,0,(-798),0,0,0,8163,2747,6515,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,727⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,0,15690,11837,0,0,0,22691,0,0,0,21996,0,13894,0,0,0,0,0,11837,17646,0,0,0,0,0,15611,15577,0,0,0,0,0,12013,0,23434,0,0,0,22275,0,0,0,15672,17566,15046,0,0],#[0,0,0,0,0,1353,0,5665,0,0,0,0,0,1839,12873,0,0,0,0,0,0,35858,0,0,0,0,0,0,22953,0,0,0,0,0,0,26727,0,0,0,0,0,3266,0,24303,13152,36029,9591,7071,0],#[0,0,0,0,0,0,0,4080,0,0,0,0,0,253,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17699,0,0,0,0,0,532,0,14086,0,0,0,5718,0]]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,26004⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,0,8708,1885,0,0,0,18026,0,0,0,18582,0,1701,0,0,0,0,0,1678,8396,0,0,0,0,0,8396,2551,0,0,0,0,0,1021,0,17104,0,0,0,17196,0,0,0,2597,8085,2597,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,36325,0,0,0,0,1529,0,0,0,0,0,1021,34220,0,0,0,0,0,0,50930,0,0,0,0,0,0,32169,0,0,0,0,0,36963,0,0,0,0,0,0,1021,0,20968,33344,(-27744),35107,2183,0]]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,17821⟩
def g16Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,0,0,0,0,0,0,18203,0,0,0,0,0,0,10080,0,0,0,0,0,0,0,0,31008,12313,19173,12313,2233,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,0,0,0,0,0,0,18203,0,0,0,0,0,0,10080,0,0,0,0,0,0,3725,0,31008,12313,19173,12313,2233,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,29113⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-5152),(-1514),0,0,0,1572,(-4151),0,0,(-1489),0,0,(-1649),0,0,0,(-4944),0,0,3258,(-3979),0,(-4151),0,0,0,0,3258,(-1441),1572,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,5186,(-1169),0,0,0,1572,0,0,0,(-1145),0,0,8345,0,0,0,5394,0,0,3086,0,0,0,172,0,0,0,3086,8553,1572,(-948),0,0,0,0,0,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,1572⟩
def g18Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,(-1514),0,0,0,1572,0,0,0,(-1489),0,0,31,0,0,0,0,0,0,3258,0,0,0,0,0,0,0,3258,239,1572,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,239,6399,0,5057,(-3019),0,0,7799,0,0,0,5082,0,0,0,0,0,0,0,1604,0,9312,0,0,0,6399,0,0,3960,9312,0,7799,239,0,0,0,0,0,0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,7798⟩
def g20Rent : Array (Array ℤ) := #[#[0,0,0,0,0,(-45271),0,6235,0,0,0,0,0,(-51991),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33475,0,0,0,0,0,(-8890),0,17795,0,0,0,(-2170),0],#[0,0,0,0,0,(-19965),0,6720,0,0,0,0,0,(-15329),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49821,0,0,0,0,0,(-8405),0,43101,0,0,0,(-2170),0]]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,(-2170)⟩
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,(-1987),0,6402,0,0,0,0,0,(-1688),1362,0,0,0,0,0,0,0,0,0,0,0,0,0,12660,0,0,0,0,0,0,29558,0,0,0,0,0,1833,0,29292,12705,0,(-26367),6873,0],#[0,0,0,0,0,0,0,18912,0,0,0,0,0,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36505,0,0,0,0,0,11344,0,19732,0,0,0,17745,0]]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,17745⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,0,0,1626,0,0,0,0,0,0,0,0,0,3049,0,0,0,0,0,2249,0,0,0,0,0,0,0,4366,0,0,0,0,0,2059,0,0,0,0,0,0,0,0,0,4619,0,4360,0,0],#[0,0,0,0,0,(-259),0,2564,0,0,0,0,0,(-6),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23515,0,0,0,0,0,1311,0,23204,0,0,0,4360,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,8560⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,(-1514),0,0,0,1572,0,0,0,(-1489),0,0,3391,0,0,0,0,0,0,3258,0,0,0,0,0,0,0,3258,3599,1572,0,0,0,0,0,0,0,0,0],#[0,0,0,(-734),1570,0,0,0,1572,0,0,0,(-1686),0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-423),0,0,0,0,0,0,0,0,5294,0,0,0,1572,0,0,0,0,0,0,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,10812⟩
def g24Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,some a6v0,some a6v1,some a7v0,some a7v1,some a8v0,some a8v1,some a9v0,some a9v1,none,none,some a11v0,some a11v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,none,none,none,none,some g10,none,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[589585,609745,616828,645351,622538,723057,632985,719191,683361,748638,629258,911710,621178,780702,802631,826863,612314,891716,620714,933227,837207,769601,637514,1519620,622538,676391,683361,892155,589585,1491441,589585,826863,718631,662800,743291,1527768,589585,677427,703479,1063847,589585,1169723,589585,889855,964626,705640,589585,1700940,632985] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-33828),(-212820),(-264372),(-213014),(-41087),0,(-27431),(-310947),(-442214),(-481386),(-443727),(-314550),(-40502),(-206546),(-440642),(-548425),(-569005),(-548425),(-443703),(-212806),(-257824),(-477883),(-569005),(-589585),(-569005),(-481178),(-264061),(-203202),(-438956),(-548253),(-569005),(-548425),(-442214),(-210969),(-20),(-306882),(-438956),(-477675),(-440642),(-310948),(-32725),0,0,(-202742),(-257513),(-204821),(-25844),0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end SixTrueLocalCornerOffers36Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
def nextRoom : ℤ := 3348
def certifiedAccount (d : ℕ) := actualPaidCredit 420 proj allowed book joint credit d
def gate (i : Cell) := (allowed i).all fun s => decide (s∈SixTrueLocalCornerOffers36Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem cashRemaining : (∑j,postedRow j)+(∑s,postedChair s)-mixedTotalFloor book joint-(420:ℤ)*(57192+1)=nextRoom := by decide +kernel
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount1 : certifiedAccount 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount2 : certifiedAccount 2=true := by
  change (compressedEntry 420 proj 2 false (book 2 false) && compressedEntry 420 proj 2 true (book 2 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 2 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 2 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount3 : certifiedAccount 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false (-158) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount4 : certifiedAccount 4=true := by
  change (compressedEntry 420 proj 4 false (book 4 false) && compressedEntry 420 proj 4 true (book 4 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 4 proj false (-709) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 4 proj true 721 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount5 : certifiedAccount 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount6 : certifiedAccount 6=true := by decide +kernel
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount7 : certifiedAccount 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount8 : certifiedAccount 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount9 : certifiedAccount 9=true := by decide +kernel
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount10 : certifiedAccount 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount11 : certifiedAccount 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount12 : certifiedAccount 12=true := by decide +kernel
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount13 : certifiedAccount 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount14 : certifiedAccount 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount15 : certifiedAccount 15=true := by decide +kernel
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount16 : certifiedAccount 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount17 : certifiedAccount 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount18 : certifiedAccount 18=true := by decide +kernel
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount19 : certifiedAccount 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount20 : certifiedAccount 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount21 : certifiedAccount 21=true := by decide +kernel
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount22 : certifiedAccount 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount23 : certifiedAccount 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount24 : certifiedAccount 24=true := by decide +kernel
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts0 : everyActualRow (fun j => matched j && gate j) 0=true := by decide +kernel
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts1 : everyActualRow (fun j => matched j && gate j) 1=true := by decide +kernel
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts2 : everyActualRow (fun j => matched j && gate j) 2=true := by decide +kernel
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts3 : everyActualRow (fun j => matched j && gate j) 3=true := by decide +kernel
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts4 : everyActualRow (fun j => matched j && gate j) 4=true := by decide +kernel
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts5 : everyActualRow (fun j => matched j && gate j) 5=true := by decide +kernel
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts6 : everyActualRow (fun j => matched j && gate j) 6=true := by decide +kernel
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
theorem actualAccountOnRow (i : Cell) : matched i=true ∧ gate i=true := by
  apply Bool.and_eq_true_iff.mp
  apply coveredBySevenActualRows (fun j => matched j && gate j) _ i
  intro j
  fin_cases j
  · exact rowAccounts0
  · exact rowAccounts1
  · exact rowAccounts2
  · exact rowAccounts3
  · exact rowAccounts4
  · exact rowAccounts5
  · exact rowAccounts6

theorem coversEveryPhysicalBoard (q : Equiv.Perm Cell) (fit : ∀j,q j∈allowed j) (high : 57192 < trueScore q) (i : Cell) : q i∈SixTrueLocalCornerOffers36Terminal.allowed i := by
  apply highBoardFitsNextActualMenu 420 proj allowed SixTrueLocalCornerOffers36Terminal.allowed book joint credit postedRow postedChair donor 57192 nextRoom projects _ _ cashRemaining _ (by norm_num) q fit high i
  · intro d hd
    obtain ⟨l,u⟩:=Finset.mem_Icc.mp hd
    interval_cases d
    · exact actualAccount1
    · exact actualAccount2
    · exact actualAccount3
    · exact actualAccount4
    · exact actualAccount5
    · exact actualAccount6
    · exact actualAccount7
    · exact actualAccount8
    · exact actualAccount9
    · exact actualAccount10
    · exact actualAccount11
    · exact actualAccount12
    · exact actualAccount13
    · exact actualAccount14
    · exact actualAccount15
    · exact actualAccount16
    · exact actualAccount17
    · exact actualAccount18
    · exact actualAccount19
    · exact actualAccount20
    · exact actualAccount21
    · exact actualAccount22
    · exact actualAccount23
    · exact actualAccount24
  · intro j s hs
    have e := (actualAccountOnRow j).1
    exact of_decide_eq_true (List.all_eq_true.mp e s hs)
  · intro j s hs miss
    have e := (actualAccountOnRow j).2
    have hh := List.all_eq_true.mp e s hs
    simp only [decide_eq_false miss,Bool.false_or] at hh
    exact of_decide_eq_true hh
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor1 : paid 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor2 : paid 2=true := by
  change (compressedEntry 420 proj 2 false (book 2 false) && compressedEntry 420 proj 2 true (book 2 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 2 proj false (-86) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 2 proj true 86 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor3 : paid 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false (-319) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true 216 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end SixTrueLocalCornerOffers36Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by
  change (compressedEntry 420 proj 4 false (book 4 false) && compressedEntry 420 proj 4 true (book 4 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 4 proj false (-757) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 4 proj true 840 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end SixTrueLocalCornerOffers36Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end SixTrueLocalCornerOffers36Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end SixTrueLocalCornerOffers36Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end SixTrueLocalCornerOffers36Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end SixTrueLocalCornerOffers36Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end SixTrueLocalCornerOffers36Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end SixTrueLocalCornerOffers36Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem allEdges : ∀ i,matched i=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem income : (∑ i,postedRow i)+(∑ s,postedChair s)-mixedTotalFloor book joint < (420:ℤ)*(57192+1) := by decide +kernel
end SixTrueLocalCornerOffers36Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36Terminal
theorem capOnEveryMatchingGrid (q : Equiv.Perm Cell) (fit : ∀ i,q i∈allowed i): trueScore q ≤ 57192 := by
  apply mixedBoardUpper 420 allowed book joint postedRow postedChair 57192 _ _ income (by norm_num) q fit
  · intro d hd
    apply compactMixedSound 420 proj allowed book joint d projects
    have bounds:=Finset.mem_Icc.mp hd
    obtain ⟨lo,hi⟩:=bounds
    interval_cases d
    · exact actualDivisor1
    · exact actualDivisor2
    · exact actualDivisor3
    · exact actualDivisor4
    · exact actualDivisor5
    · exact actualDivisor6
    · exact actualDivisor7
    · exact actualDivisor8
    · exact actualDivisor9
    · exact actualDivisor10
    · exact actualDivisor11
    · exact actualDivisor12
    · exact actualDivisor13
    · exact actualDivisor14
    · exact actualDivisor15
    · exact actualDivisor16
    · exact actualDivisor17
    · exact actualDivisor18
    · exact actualDivisor19
    · exact actualDivisor20
    · exact actualDivisor21
    · exact actualDivisor22
    · exact actualDivisor23
    · exact actualDivisor24
  · intro i s hs
    exact of_decide_eq_true (List.all_eq_true.mp (allEdges i) s hs)
end SixTrueLocalCornerOffers36Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers36First
def initialFourCorners : List SeatRule := [⟨47,0,true⟩,⟨23,48,true⟩,⟨29,42,true⟩,⟨35,6,true⟩]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem initialAdmission : (List.finRange 49).all (fun i => (List.finRange 49).all (fun s => !initialFourCorners.all (fun v => permits v i s) || decide (s∈allowed i)))=true := by decide +kernel
theorem normalizedBound (q : Equiv.Perm Cell) (p48:q 47=0) (p24:q 23=48) (p30:q 29=42) (last:q 35=6) : trueScore q ≤ 57192 := by
  by_contra ng
  have high : 57192 < trueScore q := lt_of_not_ge ng
  have h0 := admittedByRealRules initialFourCorners allowed initialAdmission q (by simp [initialFourCorners,livesIn,p48,p24,p30,last])
  have h1 := SixTrueLocalCornerOffers36First.coversEveryPhysicalBoard q h0 high
  exact (not_le_of_gt high) (SixTrueLocalCornerOffers36Terminal.capOnEveryMatchingGrid q h1)
end SixTrueLocalCornerOffers36First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
def permittedChairs : Array (List Cell) := #[[1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47],[48],[42],[6],[0]]
def seatRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,4,0]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[0,1,2,3,4,5,6],[6],[0]]
def viewRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 88*((u:ℤ)-3),fun k u => 0+(-88)*((u:ℤ)-3*(k:ℤ))⟩
def a4v0 : Market := ⟨4,false,fun _ u => (-158)*((u:ℤ)-3),fun k u => 0+158*((u:ℤ)-3*(k:ℤ))⟩
def a4v1 : Market := ⟨4,true,fun _ u => 158*((u:ℤ)-3),fun k u => 0+(-158)*((u:ℤ)-3*(k:ℤ))⟩
def a5v0 : Market := ⟨5,false,fun _ u => 502*((u:ℤ)-3),fun k u => 0+(-502)*((u:ℤ)-3*(k:ℤ))⟩
def a5v1 : Market := ⟨5,true,fun _ u => 53*((u:ℤ)-3),fun k u => 0+(-53)*((u:ℤ)-3*(k:ℤ))⟩
def a6v0 : Market := ⟨6,false,fun _ u => 206*((u:ℤ)-3),fun k u => 0+(-206)*((u:ℤ)-3*(k:ℤ))⟩
def a6v1 : Market := ⟨6,true,fun _ u => 133*((u:ℤ)-3),fun k u => 0+(-133)*((u:ℤ)-3*(k:ℤ))⟩
def a7v0 : Market := ⟨7,false,fun _ u => (-113)*((u:ℤ)-3),fun k u => 0+113*((u:ℤ)-3*(k:ℤ))⟩
def a7v1 : Market := ⟨7,true,fun _ u => 202*((u:ℤ)-3),fun k u => 0+(-202)*((u:ℤ)-3*(k:ℤ))⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,1472,1416,1451,2082,3179,2183],#[0,18547,(-21),1451,(-42),6850,(-63)],#[0,0,0,0,0,0,0],#[0,1472,(-21),5367,(-42),6850,(-63)],#[0,(-1493),(-21),(-1514),(-42),(-1535),(-63)],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[(-126)],#[(-126),(-1598),(-105),(-1577),(-84),(-1556),(-63)],#[(-126),(-1598),(-105),(-1577),(-84),(-1556),(-63),(-1535),(-42),(-1514),(-21),(-1493),0],#[60354,41874,26754,14994,6594,1554,(-126),(-1598),(-105),(-1577),(-84),(-1556),(-63),(-1535),(-42),(-1514),(-21),(-1493),0],#[241857,203217,167937,136017,107457,82257,60417,41937,26817,15057,6657,1617,(-63),(-1535),(-42),(-1514),(-21),(-1493),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,291,88,69,282,(-25),(-100)],#[0,17222,(-94),4150,(-6),6477,(-100)],#[0,0,0,0,0,0,0],#[0,17222,(-94),4150,(-6),6477,(-100)],#[0,(-75),88,14,(-6),(-80),(-100)],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[(-200)],#[(-200),(-181),(-288),(-269),(-194),(-175),(-100)],#[(-200),(-180),(-106),(-86),(-194),(-175),(-100),(-81),(-6),(-169),(-94),(-75),0],#[60280,41800,26680,14920,6520,1480,(-200),(-180),(-106),(-86),(-194),(-175),(-100),(-81),(-6),(-169),(-94),(-75),0],#[241820,203180,167900,135980,107420,82220,60380,41900,26780,15020,6620,1580,(-100),(-80),(-6),14,88,(-75),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v0Fees : Array (Array ℤ) := #[#[0,(-385),6072,1749,6423,692,1237],#[0,(-673),1847,1462,1077,692,949],#[0,(-385),6072,1749,6423,692,1237],#[0,(-385),1204,1749,1364,692,306],#[0,1589,2135,30769,13780,692,3212]]
def a9v0Reserve : Array (Array ℤ) := #[#[2074],#[2074,2459,(-60),325,711,1382,837],#[2076,2747,3132,613,998,1384,2055,1510,(-79),306,692,1364,819],#[26198,13598,6038,3518,998,1384,2056,2441,1895,306,692,1364,1749,1204,(-385),0,2520,10080,22680],#[207332,164492,126692,93932,66212,43532,25892,13292,5732,3212,692,3212,4655,2135,1589,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v0 : Market := ⟨9,false,fun i u => ((a9v0Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v1Fees : Array (Array ℤ) := #[#[0,(-1369),5198,1048,5530,(-1408),315],#[0,(-206),1934,1944,575,(-512),1478],#[0,(-1369),5198,1048,5530,(-1408),315],#[0,(-952),1038,1048,575,(-1408),732],#[0,(-1983),11769,434,11995,(-1408),(-2011)]]
def a9v1Reserve : Array (Array ℤ) := #[#[(-4224)],#[(-4224),(-2855),(-4994),(-5272),(-4799),(-2816),(-4538)],#[(-4224),(-2371),(-2648),(-4788),(-4799),(-2816),(-2343),(-4332),(-4760),(-3391),(-2304),(-2314),(-4304)],#[21401,8801,1241,(-1279),(-3419),(-2816),(-963),(-974),(-2963),(-3391),(-1408),(-935),(-945),(-2935),(-1983),0,2520,10080,22680],#[202109,159269,121469,88709,60989,38309,20669,8069,509,(-2011),(-1408),1112,434,537,(-1983),0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v1 : Market := ⟨9,true,fun i u => ((a9v1Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a10v0Fees : Array (Array ℤ) := #[#[0,(-1680),(-5478),(-5790),(-6819),(-2613),(-1778)],#[0,(-1680),(-5478),(-10518),(-18918),(-30678),(-34433)],#[0,0,0,0,0,0,0],#[0,(-1722),(-5478),(-10518),(-18918),(-30678),(-34475)]]
def a10v0Reserve : Array (Array ℤ) := #[#[(-34476)],#[(-34476),(-32795),(-28998),(-23958),(-15558),(-3798),(-42)],#[(-34475),(-32795),(-28998),(-23958),(-15558),(-3798),(-42),1680,6720,15120,26880,42000,60480],#[26005,7525,(-7595),(-19355),(-27755),(-32795),(-34475),(-32795),(-28998),(-23958),(-15558),(-3798),(-42),1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a10v0 : Market := ⟨10,false,fun i u => ((a10v0Fees[(i.val+1)/10-1]?.getD #[])[u]?).getD 0,fun j u => ((a10v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a10v1Fees : Array (Array ℤ) := #[#[0,11379,5430,7196,5834,11484,12603],#[0,2919,6769,8449,7173,8853,12603],#[0,0,0,0,0,0,0],#[0,3019,6769,8449,10129,8853,12703]]
def a10v1Reserve : Array (Array ℤ) := #[#[23136],#[23136,19386,17706,16026,17302,13452,10533],#[73183,54703,39583,27823,19423,14383,10533,8853,10129,8449,4699,1680,0],#[73183,54703,39583,27823,19423,14383,10533,8853,10129,8449,4699,1680,0,1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a10v1 : Market := ⟨10,true,fun i u => ((a10v1Fees[(i.val+1)/10-1]?.getD #[])[u]?).getD 0,fun j u => ((a10v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,306,911,378,684,632,32218],#[0,605,552,859,326,931,1237],#[0,1253,981,859,1332,2330,1237],#[0,(-53),254,859,806,1112,579]]
def a11v0Reserve : Array (Array ℤ) := #[#[1815],#[1816,1510,905,1438,1131,1184,579],#[1816,2349,1911,1438,1491,1184,579,1112,806,859,254,(-53),0],#[151779,105579,67779,38379,17379,4779,579,1112,806,859,254,(-53),0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,53,105,158,420,263,32043],#[0,53,105,158,210,263,315],#[0,301,108,158,439,263,315],#[0,53,105,158,210,263,315]]
def a11v1Reserve : Array (Array ℤ) := #[#[630],#[630,578,525,473,420,368,315],#[630,578,525,473,420,368,315,263,210,158,105,53,0],#[151515,105315,67515,38115,17115,4515,315,263,210,158,105,53,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a12v0Fees : Array (Array ℤ) := #[#[0,1680,13005,28407,12712,2598,1694],#[0,0,0,0,0,0,0],#[0,(-904),(-2584),(-6706),(-1666),14,1694],#[0,0,0,0,0,0,0]]
def a12v0Reserve : Array (Array ℤ) := #[#[1694],#[1694,14,(-5026),(-6706),(-5026),(-904),0],#[62174,43694,28574,16814,8414,3374,1694,14,(-5026),(-6706),(-5026),(-904),0],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a12v0 : Market := ⟨12,false,fun i u => ((a12v0Fees[(i.val+1)/12-1]?.getD #[])[u]?).getD 0,fun j u => ((a12v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a12v1Fees : Array (Array ℤ) := #[#[0,654,11648,27459,11399,278,(-200)],#[0,0,0,0,0,0,0],#[0,(-478),(-2158),(-7198),(-2533),(-853),(-200)],#[0,0,0,0,0,0,0]]
def a12v1Reserve : Array (Array ℤ) := #[#[(-200)],#[(-200),(-853),(-5518),(-7198),(-5518),(-478),0],#[60280,41800,26680,14920,6520,1480,(-200),(-853),(-5518),(-7198),(-5518),(-478),0],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a12v1 : Market := ⟨12,true,fun i u => ((a12v1Fees[(i.val+1)/12-1]?.getD #[])[u]?).getD 0,fun j u => ((a12v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,967,3992,2729,3992,2044,41279],#[0,(-1103),6142,2729,5915,(-26),1237],#[0,1263,4827,3025,5178,2340,1237]]
def a13v0Reserve : Array (Array ℤ) := #[#[3966],#[3966,2999,134,1237,(-26),1922,2729],#[46597,21397,6277,1237,2340,5178,3025,4827,1263,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,498,2717,2293,2717,708,40888],#[0,(-424),5517,2293,5833,(-108),846],#[0,778,3954,2324,4286,739,315]]
def a13v1Reserve : Array (Array ℤ) := #[#[2608],#[2608,2216,(-109),315,(-108),1900,2293],#[45675,20475,5355,315,739,4286,2324,3954,778,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a14v0Fees : Array (Array ℤ) := #[#[0,12600,20160,24510,20738,14130,5214],#[0,13556,20160,34748,21053,15752,5214],#[0,0,0,0,0,0,0]]
def a14v0Reserve : Array (Array ℤ) := #[#[27894],#[27894,15294,7734,5214,7734,15294,22680],#[204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680],#[204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120]]
def a14v0 : Market := ⟨14,false,fun i u => ((a14v0Fees[(i.val+1)/14-1]?.getD #[])[u]?).getD 0,fun j u => ((a14v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a14v1Fees : Array (Array ℤ) := #[#[0,17987,17992,20512,17992,17494,315],#[0,10626,18202,30750,17992,10432,(-631)],#[0,0,0,0,0,0,0]]
def a14v1Reserve : Array (Array ℤ) := #[#[20512],#[20512,10080,2520,0,2520,10080,22680],#[22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120]]
def a14v1 : Market := ⟨14,true,fun i u => ((a14v1Fees[(i.val+1)/14-1]?.getD #[])[u]?).getD 0,fun j u => ((a14v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a15v0Fees : Array (Array ℤ) := #[#[0,27628,23980,30388,22639,26695,(-1778)],#[0,0,0,0,0,0,0],#[0,12559,35625,25999,22639,12559,(-4241)]]
def a15v0Reserve : Array (Array ℤ) := #[#[25999],#[25999,13440,3360,0,3360,13440,30240],#[25999,9199,(-881),(-4241),(-881),9199,25999,13440,3360,0,3360,13440,30240],#[272160,215040,164640,120960,84000,53760,30240,13440,3360,0,3360,13440,30240,53760,84000,120960,164640,215040,272160]]
def a15v0 : Market := ⟨15,false,fun i u => ((a15v0Fees[(i.val+1)/15-1]?.getD #[])[u]?).getD 0,fun j u => ((a15v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a15v1Fees : Array (Array ℤ) := #[#[0,17049,26880,35277,27107,16800,4241],#[0,0,0,0,0,0,0],#[0,16800,26880,58463,26880,16800,4241]]
def a15v1Reserve : Array (Array ℤ) := #[#[34481],#[34481,17681,7601,4241,7601,17681,30240],#[34481,17681,7601,4241,7601,17681,30240,13440,3360,0,3360,13440,30240],#[272160,215040,164640,120960,84000,53760,30240,13440,3360,0,3360,13440,30240,53760,84000,120960,164640,215040,272160]]
def a15v1 : Market := ⟨15,true,fun i u => ((a15v1Fees[(i.val+1)/15-1]?.getD #[])[u]?).getD 0,fun j u => ((a15v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a16v0Fees : Array (Array ℤ) := #[#[0,16800,26880,34156,26880,30240,26880],#[0,33876,26880,30240,26880,30240,26880],#[0,0,0,0,0,0,0]]
def a16v0Reserve : Array (Array ℤ) := #[#[57120],#[57120,40320,30240,26880,30240,26880,30240],#[272160,215040,164640,120960,84000,53760,30240,13440,3360,0,3360,13440,30240],#[272160,215040,164640,120960,84000,53760,30240,13440,3360,0,3360,13440,30240,53760,84000,120960,164640,215040,272160]]
def a16v0 : Market := ⟨16,false,fun i u => ((a16v0Fees[(i.val+1)/16-1]?.getD #[])[u]?).getD 0,fun j u => ((a16v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a16v1Fees : Array (Array ℤ) := #[#[0,16800,26880,30240,26880,28159,24799],#[0,16800,26880,30240,26880,28159,24799],#[0,0,0,0,0,0,0]]
def a16v1Reserve : Array (Array ℤ) := #[#[55039],#[55039,38239,28159,24799,28159,26880,30240],#[272160,215040,164640,120960,84000,53760,30240,13440,3360,0,3360,13440,30240],#[272160,215040,164640,120960,84000,53760,30240,13440,3360,0,3360,13440,30240,53760,84000,120960,164640,215040,272160]]
def a16v1 : Market := ⟨16,true,fun i u => ((a16v1Fees[(i.val+1)/16-1]?.getD #[])[u]?).getD 0,fun j u => ((a16v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g17Bonuses : Array (Array ℤ) := #[#[0,0,66681,47744,66875,156032,0,155904,26819,0,2230,0,26819,157662,67693,0,2633,22478,2318,0,69276,48224,2101,22382,55772,22172,2101,48224,68271,0,3175,22205,2545,0,69167,155939,26819,0,3034,0,22619,153496,0,156116,70917,47744,57565,139405,0],#[0,0,16281,6829,16475,83013,0,83200,4200,0,3034,0,4200,84643,17293,0,22293,52533,22293,0,18877,6364,2101,52533,82773,52412,2101,7001,17871,0,22293,52445,22293,0,18767,84539,5819,0,3034,0,0,80478,0,84716,20517,6989,14787,66386,0]]
def g17Credit (i v : Cell) : ℤ := ((g17Bonuses[(i.val+1)/17-1]?.getD #[])[v.val]?).getD 0
def g17Rent : Array (Array ℤ) := #[#[0,0,65780,49119,66289,156347,0,155904,33539,5819,1644,6134,33854,157977,66477,5504,1732,15172,1732,6134,68690,49554,1611,15172,28612,15172,1821,50401,66828,5277,1732,15172,1732,5907,68354,157016,34616,5277,2721,5592,34931,159088,0,157193,69474,50356,69877,158437,0],#[0,0,23001,16420,23510,83328,0,82885,10920,13440,19345,13755,11235,84958,23698,13125,39593,63113,39593,13755,25912,16855,19312,63113,86633,63113,19522,17702,24049,12898,39593,63113,39593,13528,25575,83997,11997,12898,20422,13213,12312,86070,0,84174,26695,17657,27099,85418,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,19032⟩
def g18Bonuses : Array (Array ℤ) := #[#[0,0,14052,38598,14917,1,0,1,52341,129277,166310,129948,52694,1,13688,127420,232167,287992,233700,128203,13828,38944,165706,287786,348034,289434,166069,37718,15474,128628,233602,288447,234155,129412,14927,1,52306,126748,165294,127314,51678,1,0,1,15761,37745,16415,0,0],#[0,0,66334,112458,66259,1,0,1,137407,266333,324944,266064,137469,1,66856,265654,422474,499794,422984,266333,66997,112262,324089,498242,580173,499055,324348,111035,67109,265329,422376,498820,422010,266008,66563,1,137372,263700,324033,263534,136558,1,0,1,67833,111605,67757,0,0]]
def g18Credit (i v : Cell) : ℤ := ((g18Bonuses[(i.val+1)/18-1]?.getD #[])[v.val]?).getD 0
def g18Rent : Array (Array ℤ) := #[#[0,0,11532,29078,12957,561,0,1178,50998,124237,154270,125468,50734,446,12345,123557,220744,268392,221660,123608,11753,30041,154283,268803,316451,269719,153914,28083,13054,123688,221102,268751,222019,123740,11775,101,49886,121506,153158,122738,49622,(-631),0,(-201),13039,28129,14359,464,0],#[0,0,63814,103043,64404,666,0,1096,135982,261293,313009,261689,135614,364,65431,261709,410969,480299,411049,261656,64840,103277,312584,479177,548508,479258,312111,101318,64607,260307,409794,479124,409874,260254,63329,19,134870,258563,311897,258958,134502,(-713),0,(-96),65216,101989,65701,464,0]]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,464⟩
def g19Bonuses : Array (Array ℤ) := #[#[0,0,56845,34304,57152,138392,0,138264,16739,0,2789,0,16739,140022,56220,0,8513,30878,8198,0,56907,34784,2801,31508,68678,30878,2164,34784,56908,0,9055,31420,8425,0,56220,138299,16739,0,2629,0,16739,140056,0,138476,57152,34304,48325,124285,0],#[0,0,8721,2629,8915,71253,0,71440,0,0,6394,0,0,72883,9733,0,32373,62762,32373,0,11317,2164,5461,61862,97893,61652,5461,2801,10311,0,32373,61685,32373,0,11207,72779,1619,0,6394,0,0,72918,0,72956,12957,2789,11427,57146,0]]
def g19Credit (i v : Cell) : ℤ := ((g19Bonuses[(i.val+1)/19-1]?.getD #[])[v.val]?).getD 0
def g19Rent : Array (Array ℤ) := #[#[0,0,53180,38199,53689,138707,0,138264,24299,1619,(-876),1934,24614,140337,53877,1304,2572,17692,2572,1934,56090,38634,(-909),17692,32812,17692,(-699),39481,54228,1077,2572,17692,2572,1707,55754,139376,25376,1077,201,1392,25691,141448,0,139553,56874,39436,57277,140797,0],#[0,0,16281,11380,16790,71568,0,71125,7560,15120,22705,15435,7875,73198,16978,14805,46313,71513,46313,15435,19192,11815,22672,71513,96713,71513,22882,12662,17329,14578,46313,71513,46313,15208,18855,72237,8637,14578,23782,14893,8952,74310,0,72414,19975,12617,20379,73658,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,16512⟩
def g20Bonuses : Array (Array ℤ) := #[#[0,1,15924,42732,21034,1,0,1,54267,137058,176352,141974,58604,0,21377,137034,245123,308753,256090,142681,21517,27629,156317,281738,344909,292705,161543,26402,7598,122678,230534,287444,235240,128325,7051,1,53773,129574,170487,134595,52844,1,0,1,17422,41773,22531,1,0],#[0,1,45890,82853,48242,1,0,1,104642,218958,268408,221117,110079,1,50102,216135,354400,428185,362505,221888,50244,67928,246990,402588,476372,410693,252323,66702,36344,201800,340291,408352,343026,207553,35799,0,104607,211580,262648,213634,104673,1,0,1,47598,82104,49740,1,0]]
def g20Credit (i v : Cell) : ℤ := ((g20Bonuses[(i.val+1)/20-1]?.getD #[])[v.val]?).getD 0
def g20Rent : Array (Array ℤ) := #[#[0,0,12563,29291,12248,(-5425),0,5371,56277,130337,159551,129828,49818,(-6421),25237,137534,235543,282373,234719,131390,13586,48289,173617,288958,335788,288134,167052,35271,38338,150058,248293,295123,247469,143914,26000,34101,84972,157413,188246,156904,78513,22310,0,34560,48621,62892,48200,29030,0],#[0,0,42529,69412,39351,(-5530),0,6720,108001,212237,251607,208866,101647,(-5071),55312,217985,346170,403155,342483,211946,43662,89938,265640,411158,468142,407471,259181,76920,68434,230530,358941,415926,355255,224491,56097,35450,136697,239314,280302,235943,130342,23659,0,34455,78692,103118,75409,29030,0]]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,29029⟩
def g21Bonuses : Array (Array ℤ) := #[#[0,0,187337,223305,247745,299712,0,119395,140379,210649,259104,270864,260493,301165,67881,150258,244476,310545,304375,270687,249793,43512,138918,250469,316539,310368,258927,224056,7979,89778,184223,250292,244122,210207,189203,0,20950,89601,139674,149815,141064,181771,0,0,10271,43782,70574,121043,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g21Credit (i v : Cell) : ℤ := ((g21Bonuses[(i.val+1)/21-1]?.getD #[])[v.val]?).getD 0
def g21Rent : Array (Array ℤ) := #[#[0,0,172217,182985,172145,178752,0,179875,195819,250969,274224,250704,194973,180205,173721,251058,330156,371025,329575,250527,174193,184632,274998,371429,412299,370848,274047,183736,174299,251058,330383,371252,329802,250527,174083,181440,197350,250881,275754,250615,196504,181771,0,181440,176591,184902,176414,181523,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,186480⟩
def g22Bonuses : Array (Array ℤ) := #[#[0,0,0,12537,1,20286,0,19655,10637,52834,77857,52641,9930,20600,0,52374,126671,169558,125754,51983,1087,9785,75189,166818,221489,166334,74810,9937,0,51796,124690,165742,124286,51406,400,19863,9181,49510,74565,49421,8987,20809,0,18052,1,8494,0,18787,0],#[0,0,1923,19342,1713,1,0,400,41625,105971,135877,105568,39888,0,2384,105001,209379,257617,207748,103580,2126,20287,135933,257645,322604,256283,134361,18930,2608,104647,207508,256454,206684,102538,974,1087,40533,102544,135494,102035,39604,0,0,1,3632,20019,3211,0,0]]
def g22Credit (i v : Cell) : ℤ := ((g22Bonuses[(i.val+1)/22-1]?.getD #[])[v.val]?).getD 0
def g22Rent : Array (Array ℤ) := #[#[0,0,(-4200),926,(-3796),20689,0,19904,6686,44434,62046,44644,6791,21661,(-3951),44223,105920,141147,105815,44644,(-2052),660,61864,140893,176121,140788,61864,1191,(-3373),44223,106146,141374,106041,44644,(-2162),20690,7437,43566,62797,43776,7542,22447,0,20508,(-1743),926,(-1445),21542,0],#[0,0,6123,21171,6211,299,0,1117,38142,105971,133506,105866,37616,1928,7301,105718,197496,242646,197076,105508,8254,21851,133297,242409,287559,241989,132667,21436,7415,105254,197259,242409,196839,105044,7680,1694,38684,104895,134049,104790,38159,2506,0,2352,10183,22774,10166,2755,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,2755⟩
def g23Bonuses : Array (Array ℤ) := #[#[0,0,31847,15824,31952,111512,0,111384,4979,1619,2789,1619,4979,113142,31020,1304,21892,56078,21577,1619,31707,16304,2801,56708,102278,56078,2164,16304,31708,0,20815,56620,20500,315,31020,111419,4979,0,2629,0,4979,113176,0,111596,31952,15824,29845,94045,0],#[0,0,2001,2629,2195,56133,0,56320,0,8400,21514,8400,0,57763,3013,8400,58913,89642,58598,8400,4597,2164,20581,88742,136533,88532,20581,2801,3591,8400,59455,88565,58825,8400,4487,57659,1619,8400,21514,8400,0,57798,0,57836,6237,2789,4707,38666,0]]
def g23Credit (i v : Cell) : ℤ := ((g23Bonuses[(i.val+1)/23-1]?.getD #[])[v.val]?).getD 0
def g23Rent : Array (Array ℤ) := #[#[0,0,36380,24759,36889,111827,0,111384,14219,1619,2484,1934,14534,113457,37077,1304,12652,31132,12652,1934,39290,25194,2451,31132,49612,31132,2661,26041,37428,1077,12652,31132,12652,1707,38954,112496,15296,1077,3561,1392,15611,114568,0,112673,40074,25996,40477,113917,0],#[0,0,11241,9700,11750,56448,0,56005,9240,26880,37825,27195,9555,58078,11938,26565,68153,96713,68153,27195,14152,10135,37792,96713,125273,96713,38002,10982,12289,26338,68153,96713,68153,26968,13815,57117,10317,26338,38902,26653,10632,59190,0,57294,14935,10937,15339,58538,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,19872⟩
def g24Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24Credit (i v : Cell) : ℤ := ((g24Bonuses[(i.val+1)/24-1]?.getD #[])[v.val]?).getD 0
def g24Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,some a6v0,some a6v1,some a7v0,some a7v1,some a8v0,some a8v1,some a9v0,some a9v1,some a10v0,some a10v1,some a11v0,some a11v1,some a12v0,some a12v1,some a13v0,some a13v1,some a14v0,some a14v1,some a15v0,some a15v1,some a16v0,some a16v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def allDonorRows : Array (Array ℕ) := #[#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,17,17,17,17,1,17,17,1,17,1,17,17,17,1,17,17,17,1,17,17,17,17,17,17,17,17,17,1,17,17,17,1,17,17,17,1,17,1,17,17,1,17,17,17,17,17,1],#[1,1,18,18,18,18,1,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,1,18,18,18,18,1,1],#[1,1,19,19,19,19,1,19,19,1,19,1,19,19,19,1,19,19,19,1,19,19,19,19,19,19,19,19,19,1,19,19,19,1,19,19,19,1,19,1,19,19,1,19,19,19,19,19,1],#[1,20,20,20,20,20,1,20,20,20,20,20,20,1,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,1,20,20,20,20,20,1],#[1,1,21,21,21,21,1,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,1,21,21,21,21,21,21,1,1,21,21,21,21,1],#[1,1,1,22,22,22,1,22,22,22,22,22,22,22,1,22,22,22,22,22,22,22,22,22,22,22,22,22,1,22,22,22,22,22,22,22,22,22,22,22,22,22,1,22,22,22,1,22,1],#[1,1,23,23,23,23,1,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,1,23,23,23,23,23,23,23,1,23,1,23,23,1,23,23,23,23,23,1],#[1,1,17,17,17,17,1,17,17,1,17,1,17,17,17,1,17,17,17,1,17,17,17,17,17,17,17,17,17,1,17,17,17,1,17,17,17,1,17,1,1,17,1,17,17,17,17,17,1],#[1,1,19,19,19,19,1,19,1,1,19,1,1,19,19,1,19,19,19,1,19,19,19,19,19,19,19,19,19,1,19,19,19,1,19,19,19,1,19,1,1,19,1,19,19,19,19,19,1],#[1,20,20,20,20,20,1,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,1,20,20,20,20,20,20,1,20,20,20,20,20,1],#[1,1,22,22,22,22,1,22,22,22,22,22,22,1,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,1,1,22,22,22,22,1,1],#[1,1,23,23,23,23,1,23,1,23,23,23,1,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,1,23,1,23,23,23,23,23,1]]
def donorRows : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,8,0,2,0,9,0,10,0,0,0,11,0,12,0,0,0]
def donor (i v : Cell) : ℕ := ((allDonorRows[donorRows[i.val]?.getD 0]?.getD #[])[v.val]?).getD 1
def groupCredits : Array (Cell → Cell → ℤ) := #[fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,g17Credit,g18Credit,g19Credit,g20Credit,g21Credit,g22Credit,g23Credit,g24Credit]
def credit (d : ℕ) (i v : Cell) : ℤ := ((groupCredits[d]?).getD (fun _ _ => 0)) i v
def postedRow : Cell → ℤ := fun i => (#[572736,592896,599704,629288,606352,702811,616730,703972,666679,724239,613609,882692,609685,772940,812800,853647,601349,892595,605549,906458,985037,749874,622349,1520841,606352,660363,666679,873424,572736,1490622,572736,853647,703588,659370,727346,1110139,572736,669450,690634,1037312,572736,1550790,572736,861312,950569,698010,572736,1699719,616730] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-3880),(-195367),(-246049),(-194858),(-2739),0,(-3185),(-295649),(-425430),(-463624),(-425114),(-295333),(-1110),(-194671),(-425745),(-531576),(-552156),(-531576),(-425113),(-192457),(-245613),(-463658),(-552156),(-572736),(-552156),(-463446),(-244767),(-194320),(-425972),(-531576),(-552156),(-531576),(-425339),(-192792),(-2073),(-294572),(-425972),(-462548),(-425654),(-294257),0,0,(-1896),(-191675),(-244813),(-191271),(-651),0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[16,18,30,32],[9,10,11,15,16,18,19,22,26,29,30,32,33,37,38,39],[9,10,11,15,19,22,26,29,33,37,38,39],[2,3,4,8,12,14,20,21,27,28,34,36,40,44,45,46],[2,3,4,8,9,11,12,14,15,19,20,21,27,28,29,33,34,36,37,39,40,44,45,46],[2,3,4,8,12,20,27,34,36,40,44,45,46],[9,10,11,15,19,22,26,27,29,33,37,38,39,45],[1,2,3,4,5,7,13,14,20,21,27,28,34,35,41,43,44,45,46,47],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[8,12,13,20,27,34,36,40,41,43,44,45,46,47],[1,5,7,13,35,41,43,47],[35,43],[2,4,14,20,28,34,44,46],[8,9,10,11,12,15,19,22,26,29,33,36,37,38,39,40],[48],[42],[8,9,10,11,12,15,19,22,26,29,33,37,38,39,40],[2,3,4,14,20,21,27,28,34,40,44,45,46],[3,8,9,11,12,15,19,21,27,29,33,36,37,39,40,45],[6],[1,2,4,5,7,13,14,20,28,34,35,41,43,44,46,47],[2,3,4,8,12,14,20,21,27,28,34,36,40,45,46],[0]]
def seatRow : Array ℕ := #[0,1,2,3,2,4,3,4,5,6,7,8,9,4,4,10,2,11,3,11,12,13,14,15,2,5,5,8,0,16,0,10,4,17,18,11,0,19,4,11,0,20,0,21,8,22,0,23,3]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[2,4],[1,2,3,4,5],[0,1,2,3,4,5,6],[1,2,3,4,5,6],[0,1,5,6],[5,6],[0,2,4,6],[6],[0,2,3,4,5,6],[0],[0,1,2,4,5,6],[0,1]]
def viewRow : Array ℕ := #[0,1,2,2,2,3,2,3,3,3,4,3,4,3,3,4,2,5,2,5,6,7,2,8,2,3,3,3,0,8,0,4,3,2,9,5,0,3,3,5,0,10,0,11,3,3,0,10,2,0,1,2,2,2,3,2,3,3,4,4,3,4,3,3,4,2,5,2,5,12,7,2,8,2,3,3,3,0,10,0,4,3,2,9,5,0,3,3,5,0,8,0,11,3,3,0,10,2]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => (-99)*((u:ℤ)-3),fun k u => 0+99*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 99*((u:ℤ)-3),fun k u => 0+(-99)*((u:ℤ)-3*(k:ℤ))⟩
def a4v0 : Market := ⟨4,false,fun _ u => (-63)*((u:ℤ)-3),fun k u => 0+63*((u:ℤ)-3*(k:ℤ))⟩
def a4v1 : Market := ⟨4,true,fun _ u => 63*((u:ℤ)-3),fun k u => 0+(-63)*((u:ℤ)-3*(k:ℤ))⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,2658,873,2658,1745,0],#[0,436,873,1309,13414,2181,2618],#[0,436,873,1309,1745,2181,2618],#[0,436,0,0,0,2181,2618],#[0,0,2623,873,2623,1745,0],#[0,0,0,0,0,0,0],#[0,0,1143,1309,1745,2181,2618],#[0,436,0,0,0,2181,2618],#[0,436,873,1309,1745,2181,2618]]
def a5v0Reserve : Array (Array ℤ) := #[#[8288],#[8724,8288,7851,7415,6979,6543,6106],#[8724,8288,7852,7415,6979,6543,6107,5670,5234,4798,4362,3925,3489],#[8724,8288,7852,7416,6979,6543,6107,5671,5234,4798,4362,3926,3489,3053,2617,2181,1745,1308,872],#[8725,8288,7852,7416,6980,6543,6107,5671,5235,4798,4362,3926,3490,3053,2617,2181,1745,1309,872,436,0,1680,6720,15120,26880],#[22974,14574,9534,7854,7417,6980,6543,6107,5671,5235,4798,4362,3926,3490,3053,2617,2181,1745,1309,872,436,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[143934,115374,90174,68334,49854,34734,22974,14574,9534,7854,7417,6980,6543,6107,5671,5235,4798,4362,3926,3490,3053,2617,2181,1745,1309,872,436,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[383236,334516,289156,247156,208516,173236,141316,112756,87556,65716,47236,32116,20356,11956,6916,5236,4799,4362,3926,3490,3054,2617,2181,1745,1309,872,436,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[743498,674618,609098,546938,488138,432698,380618,331898,286538,244538,205898,170618,138698,110138,84938,63098,44618,29498,17738,9338,4298,2618,2181,1745,1309,873,436,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,912,(-135),1003,(-271),0],#[0,0,(-68),(-135),(-203),(-271),(-339)],#[0,(-68),(-135),(-203),(-271),(-339),(-406)],#[0,(-68),0,0,0,(-339),(-406)],#[0,0,912,(-135),1038,(-271),0],#[0,0,0,0,0,0,0],#[0,0,(-135),(-203),(-271),2849,(-406)],#[0,(-68),0,0,0,(-339),(-406)],#[0,(-68),(-135),(-203),(-271),(-339),(-406)]]
def a5v1Reserve : Array (Array ℤ) := #[#[(-1627)],#[(-1695),(-1627),(-1559),(-1491),(-1424),(-1356),(-1288)],#[(-1762),(-1694),(-1627),(-1559),(-1491),(-1423),(-1356),(-1288),(-1220),(-1152),(-1085),(-1017),(-949)],#[(-1761),(-1694),(-1626),(-1559),(-1491),(-1423),(-1355),(-1288),(-1220),(-1152),(-1084),(-1017),(-949),(-881),(-813),(-746),(-678),(-610),(-542)],#[25391,13631,5231,191,(-1489),(-1422),(-1355),(-1287),(-1220),(-1152),(-1084),(-1016),(-949),(-881),(-813),(-745),(-678),(-610),(-542),(-474),(-407),(-339),(-271),(-203),(-136)],#[134862,106302,81102,59262,40782,25662,13902,5502,462,(-1218),(-1151),(-1084),(-1016),(-949),(-881),(-813),(-745),(-678),(-610),(-542),(-474),(-407),(-339),(-271),(-203),(-136),(-68),0,1680,6720,15120],#[134862,106302,81102,59262,40782,25662,13902,5502,462,(-1218),(-1151),(-1084),(-1016),(-949),(-881),(-813),(-745),(-678),(-610),(-542),(-474),(-407),(-339),(-271),(-203),(-136),(-68),0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[377188,328468,283108,241108,202468,167188,135268,106708,81508,59668,41188,26068,14308,5908,868,(-812),(-745),(-678),(-610),(-542),(-474),(-407),(-339),(-271),(-203),(-136),(-68),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[740474,671594,606074,543914,485114,429674,377594,328874,283514,241514,202874,167594,135674,107114,81914,60074,41594,26474,14714,6314,1274,(-406),(-339),(-271),(-203),(-135),(-68),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a6v0Fees : Array (Array ℤ) := #[#[0,427,853,13,1227,1569,1706],#[0,427,1267,1693,2120,1280,1706],#[0,427,0,0,0,1280,1706],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,427,0,0,0,1280,1706],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a6v0Reserve : Array (Array ℤ) := #[#[3412],#[3412,2986,2560,3399,2560,2133,1706],#[3412,2986,2560,3400,2973,2133,1706,1280,2120,1694,854,427,0],#[31946,22706,15146,9266,5066,2546,1706,1280,2120,3787,1267,427,0,840,3360,7560,13440,21000,30240],#[122666,103346,85706,69746,55466,42866,31946,22706,15146,9266,5066,2546,1706,1280,2120,3787,1267,427,0,840,3360,7560,13440,21000,30240],#[273866,244466,216746,190706,166346,143666,122666,103346,85706,69746,55466,42866,31946,22706,15146,9266,5066,2546,1706,1280,2120,3787,1267,427,0,840,3360,7560,13440,21000,30240],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840]]
def a6v0 : Market := ⟨6,false,fun i u => ((a6v0Fees[(i.val+1)/6-1]?.getD #[])[u]?).getD 0,fun j u => ((a6v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a6v1Fees : Array (Array ℤ) := #[#[0,(-11),(-135),(-1111),(-271),(-282),(-293)],#[0,(-11),829,818,807,(-33),(-293)],#[0,(-11),0,0,0,(-33),(-293)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,(-11),0,0,0,(-282),(-293)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a6v1Reserve : Array (Array ℤ) := #[#[(-586)],#[(-586),(-575),(-315),525,(-315),(-304),(-293)],#[(-586),(-575),(-315),525,536,(-304),(-293),(-282),558,818,(-22),(-11),0],#[29947,20707,13147,7267,3067,547,(-293),(-282),558,3078,829,(-11),0,840,3360,7560,13440,21000,30240],#[120667,101347,83707,67747,53467,40867,29947,20707,13147,7267,3067,547,(-293),(-282),558,3078,829,(-11),0,840,3360,7560,13440,21000,30240],#[120667,101347,83707,67747,53467,40867,29947,20707,13147,7267,3067,547,(-293),(-282),558,3078,829,(-11),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840]]
def a6v1 : Market := ⟨6,true,fun i u => ((a6v1Fees[(i.val+1)/6-1]?.getD #[])[u]?).getD 0,fun j u => ((a6v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,0,88,175,(-38),(-251),0],#[0,(-213),(-426),(-339),(-251),(-464),(-677)],#[0,0,0,0,0,0,88],#[0,(-213),(-426),(-339),(-251),(-464),(-677)],#[0,0,175,450,(-251),23,(-76)],#[0,0,0,0,0,0,0],#[0,0,88,175,(-38),(-251),0]]
def a7v0Reserve : Array (Array ℤ) := #[#[(-1180)],#[(-1392),(-1180),(-1267),(-1354),(-1141),(-929),(-1016)],#[(-1091),(-1179),(-966),(-753),(-841),(-928),(-715),(-502),(-590),(-677),(-464),(-251),(-339)],#[39316,21676,9076,1516,(-1004),(-905),(-1179),(-966),(-753),(-841),(-928),(-715),(-502),(-590),(-677),(-464),(-251),(-339),(-426)],#[251673,203793,160953,123153,90393,62673,39993,22353,9753,2193,(-327),(-228),(-502),(-289),(-76),(-163),(-251),(-38),175,88,0,2520,10080,22680,40320],#[644869,566749,493669,425629,362629,304669,251749,203869,161029,123229,90469,62749,40069,22429,9829,2269,(-251),(-38),175,88,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[644869,566749,493669,425629,362629,304669,251749,203869,161029,123229,90469,62749,40069,22429,9829,2269,(-251),(-38),175,88,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,0,950,862,1075,988,0],#[0,950,862,1075,988,1937,1850],#[0,950,0,0,0,0,0],#[0,950,862,1075,988,1937,1850],#[0,0,862,1143,1060,1937,1850],#[0,0,0,0,0,0,0],#[0,0,950,862,1075,988,0]]
def a7v1Reserve : Array (Array ℤ) := #[#[3913],#[3826,3913,2964,3051,2838,2925,1976],#[3826,3913,3036,3119,2838,2925,1976,2063,1850,1937,988,1075,862],#[3826,3913,3036,3119,2838,2925,1976,2063,1850,1937,988,1075,862,950,0,2520,10080,22680,40320],#[43158,25518,12918,5358,2838,2925,2048,2131,1850,1937,988,1075,862,950,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[252988,205108,162268,124468,91708,63988,41308,23668,11068,3508,988,1075,862,950,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[646108,567988,494908,426868,363868,305908,252988,205108,162268,124468,91708,63988,41308,23668,11068,3508,988,1075,862,950,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,853,843,80,1144,2246,924],#[0,0,(-1626),(-773),(-2399),(-1546),(-3171)],#[0,0,0,0,0,0,0],#[0,0,(-1626),2003,(-2399),(-1546),(-3171)],#[0,(-1626),0,0,0,(-3171),(-2318)],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[(-6344)],#[(-6343),(-7196),(-5571),(-6424),(-4798),(-5651),(-4025)],#[(-5489),(-6342),(-4717),(-5570),(-3944),(-4797),(-3172),(-4025),(-2399),(-3252),(-1626),0,1680],#[54991,36511,21391,9631,1231,(-3809),(-5489),(-6342),(-4717),(-5570),(-3944),(-4797),(-3172),(-4025),(-2399),(-3252),(-1626),0,1680],#[239602,200962,165682,133762,105202,80002,58162,39682,24562,12802,4402,(-638),(-2318),(-3171),(-1491),3549,54,(-1626),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,(-375),0,(-375),(-63),(-897),(-188)],#[0,0,(-913),3437,(-913),(-1288),(-2201)],#[0,0,0,0,0,0,0],#[0,0,(-913),(-538),(-913),(-1288),(-2201)],#[0,(-913),0,0,0,(-2201),(-2576)],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[(-4402)],#[(-4402),(-4027),(-4402),(-4027),(-3114),(-2739),(-2364)],#[(-4777),(-4402),(-3489),(-3114),(-3489),(-3114),(-2201),(-1826),(-1451),(-1826),(-913),0,1680],#[55703,37223,22103,10343,1943,(-3097),(-4777),(-4402),(-3489),(-3114),(-3489),(-3114),(-2201),(-1826),(-1451),(-1826),(-913),0,1680],#[239344,200704,165424,133504,104944,79744,57904,39424,24304,12544,4144,(-896),(-2576),(-2201),(-521),4519,767,(-913),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v0Fees : Array (Array ℤ) := #[#[0,(-450),6731,1804,7104,1089,1142],#[0,(-450),0,0,0,1089,1142],#[0,(-450),6731,1804,7104,1089,1142],#[0,(-450),0,0,0,1089,823],#[0,2201,2254,1988,1538,1272,3792]]
def a9v0Reserve : Array (Array ℤ) := #[#[3265],#[3266,3715,1195,1461,1727,2176,2124],#[3450,3716,4165,1645,1911,2177,2626,2574,372,638,1088,1354,1301],#[27295,14695,7135,4615,2095,2361,2627,3077,3024,822,1088,1538,1804,1751,(-450),0,2520,10080,22680],#[207912,165072,127272,94512,66792,44112,26472,13872,6312,3792,1272,1538,1988,2254,2201,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v0 : Market := ⟨9,false,fun i u => ((a9v0Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v1Fees : Array (Array ℤ) := #[#[0,(-1657),5679,1131,5607,(-2325),(-406)],#[0,2065,0,0,0,(-2325),(-259)],#[0,(-1657),5679,1131,5607,(-2325),(-406)],#[0,723,0,0,0,(-2325),(-1602)],#[0,(-1798),267,990,(-667),(-2325),(-4123)]]
def a9v1Reserve : Array (Array ℤ) := #[#[(-6975)],#[(-6975),(-5317),(-7382),(-8105),(-6448),(-4650),(-2992)],#[(-6975),(-5317),(-7382),(-8105),(-6448),(-4650),(-2992),(-5057),(-5780),(-4123),(-2325),(-667),(-2732)],#[16955,4355,(-3205),(-5725),(-6448),(-4650),(-2992),(-1335),(-3400),(-4123),(-2325),(-667),990,(-1075),(-1798),0,2520,10080,22680],#[199997,157157,119357,86597,58877,36197,18557,5957,(-1603),(-4123),(-2325),(-667),990,267,(-1798),0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v1 : Market := ⟨9,true,fun i u => ((a9v1Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g10Bonuses : Array (Array ℤ) := #[#[0,0,0,6278,0,0,0,0,19811,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3130,0,0,0,0,0,0,0,0,50916,0,0,0,25928,0,0,0,42457,33498,29278,0,0],#[0,0,0,0,0,0,0,4122,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0]]
def g10Credit (i v : Cell) : ℤ := ((g10Bonuses[(i.val+1)/10-1]?.getD #[])[v.val]?).getD 0
def g10Rent : Array (Array ℤ) := #[#[0,0,0,14678,13440,0,0,0,16451,0,0,0,16847,0,0,0,0,0,0,0,15749,0,0,0,0,0,0,13839,0,0,0,0,0,0,2309,0,15848,0,0,0,15848,0,0,0,13166,12607,13427,0,0],#[0,0,0,0,0,20160,0,(-4066),0,0,0,0,0,21520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-35068),0,0,0,0,0,(-7771),0,(-35148),0,0,0,(-11131),0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,24988,0,(-3360),0,0,0,0,0,27378,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-30240),0,0,0,0,0,(-2943),0,(-29290),0,0,0,(-11131),0]]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,9029⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,0,667,436,541,740,33141],#[0,0,496,0,740,0,1142],#[0,827,1327,601,1701,1969,1142],#[0,198,396,0,799,938,1043]]
def a11v0Reserve : Array (Array ℤ) := #[#[2079],#[2185,2080,1783,1644,1538,1340,1043],#[2185,2080,1941,1644,1538,1340,1043,938,799,601,396,198,0],#[152243,106043,68243,38843,17843,5243,1043,938,799,4596,396,198,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,0,(-198),(-135),(-73),(-271),32289],#[0,0,(-135),0,(-10),0,(-406)],#[0,63,338,(-73),203,(-208),(-406)],#[0,63,125,0,(-10),(-208),(-406)]]
def a11v1Reserve : Array (Array ℤ) := #[#[(-614)],#[(-812),(-614),(-416),(-479),(-541),(-343),(-406)],#[(-812),(-614),(-416),(-479),(-281),(-343),(-406),(-208),(-10),(-73),125,63,0],#[150794,104594,66794,37394,16394,3794,(-406),(-208),(-10),4190,125,63,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Bonuses : Array (Array ℤ) := #[#[0,0,9663,31040,10450,0,0,0,0,0,0,0,0,0,11153,0,0,0,0,0,11989,31903,0,0,0,0,0,30196,11413,0,0,0,0,0,10347,1694,0,0,0,0,0,0,0,0,10457,29839,10988,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1694,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g12Credit (i v : Cell) : ℤ := ((g12Bonuses[(i.val+1)/12-1]?.getD #[])[v.val]?).getD 0
def g12Rent : Array (Array ℤ) := #[#[0,0,7983,24320,7744,(-1026),0,(-688),0,0,0,0,0,315,8785,0,0,0,0,0,10624,24495,0,0,0,0,0,24005,8431,0,0,0,0,0,9196,392,0,0,0,0,0,529,0,1013,9790,24132,9613,305,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,(-708),0,(-224),0,0,0,0,0,1607,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-10),0,0,0,0,0,993,0,1331,0,0,0,305,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,305⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,0,2647,1968,2647,1309,41541],#[0,(-679),5504,1290,5379,463,2847],#[0,679,5189,2647,5563,1821,1142]]
def a13v0Reserve : Array (Array ℤ) := #[#[3110],#[2432,3110,463,1142,463,1968,1290],#[46502,21302,6182,1142,1821,5563,2647,5189,679,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,0,2109,1397,2109,(-271),40689],#[0,(-713),4203,684,4328,(-984),1961],#[0,713,4200,2109,4065,442,(-271)]]
def a13v1Reserve : Array (Array ℤ) := #[#[1125],#[413,1125,(-984),(-271),(-984),1396,684],#[45089,19889,4769,(-271),442,4065,2109,4200,713,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g14Bonuses : Array (Array ℤ) := #[#[0,0,0,18156,21139,0,0,0,11600,0,0,0,30597,0,0,0,0,0,0,0,23448,1607,0,0,0,0,0,17687,0,0,0,0,0,0,12295,0,12692,0,0,0,11433,0,0,0,0,0,0,0,0],#[0,0,18029,40121,38000,50220,0,2173,0,0,0,0,0,50689,0,0,0,0,0,0,39272,11750,0,0,0,0,0,38613,125,0,0,0,0,0,18164,3960,0,0,0,0,0,11291,0,0,125,10142,0,1601,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g14Credit (i v : Cell) : ℤ := ((g14Bonuses[(i.val+1)/14-1]?.getD #[])[v.val]?).getD 0
def g14Rent : Array (Array ℤ) := #[#[0,0,0,15636,11059,0,0,0,21680,0,0,0,20818,0,13002,0,0,0,0,0,13669,17129,0,0,0,0,0,15468,13002,0,0,0,0,0,12596,0,23073,0,0,0,21814,0,0,0,14341,16861,14341,0,0],#[0,0,15509,30041,15320,9900,0,12253,0,0,0,0,0,11708,17640,0,0,0,0,0,17931,31910,0,0,0,0,0,29872,17765,0,0,0,0,0,16983,14040,0,0,0,0,0,12630,0,14341,19104,31641,18979,13020,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,37021⟩
def g15Bonuses : Array (Array ℤ) := #[#[0,0,0,4697,0,0,0,0,16847,0,0,0,16110,0,13421,0,0,0,0,0,1572,24018,0,0,0,0,0,3121,26362,0,0,0,0,0,0,0,42783,0,0,0,15507,0,0,0,26662,22644,13285,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,9408,25982,10342,0,0,10133,0,0,0,0,0,0,35854,0,0,0,0,0,13116,66037,0,0,0,0,0,27531,62950,0,0,0,0,0,12259,64758,0,0,0,0,0,0,0,62396,59158,60297,33275,8954,0]]
def g15Credit (i v : Cell) : ℤ := ((g15Bonuses[(i.val+1)/15-1]?.getD #[])[v.val]?).getD 0
def g15Rent : Array (Array ℤ) := #[#[0,0,0,8057,0,0,0,0,16847,0,0,0,16847,0,(-19),0,0,0,0,0,2309,7218,0,0,0,0,0,7218,(-518),0,0,0,0,0,737,0,16640,0,0,0,16244,0,0,0,519,6581,582,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,19488,39422,20422,0,0,(-4879),0,0,0,0,0,737,17482,0,0,0,0,0,23933,37585,0,0,0,0,0,41708,17698,0,0,0,0,0,23076,(-4014),0,0,0,0,0,737,0,(-4067),16215,34154,17212,(-3749),0]]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,17537⟩
def g16Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,21710,17564,0,0,0,0,0,0,0,0,0,0,0,0,0,2775,0,0,0,0,0,0,0,0,23294,0,0,0,24060,0,0,19611,0,0,0,977,0],#[0,0,0,0,0,0,0,0,0,0,0,0,21710,17564,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23294,0,0,0,24060,0,0,19611,0,3976,0,977,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g16Credit (i v : Cell) : ℤ := ((g16Bonuses[(i.val+1)/16-1]?.getD #[])[v.val]?).getD 0
def g16Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,61459,53953,0,0,0,0,0,0,46469,0,0,0,0,0,0,52604,0,0,0,0,0,0,46469,0,63235,0,0,0,64001,56170,0,56192,46661,50021,46661,57147,0],#[0,0,0,0,0,0,0,0,0,0,0,0,61459,53953,0,0,0,0,0,0,46469,0,0,0,0,0,0,49829,0,0,0,0,0,0,46469,0,63235,0,0,0,64001,56170,0,56192,46661,53997,46661,57147,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,99850⟩
def g17Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,1,2307,0,0,0,0,1,2433,0,2307,0,0,0,2503,0,0,0,2503,0,0,0,2683,0,2433,1,0,0,0,0,2939,1,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,1,1,2939,0,5452,0,0,1,0,0,0,0,0,0,2503,0,0,0,2503,0,0,0,0,0,0,1,0,0,0,0,2939,1,6323,0,0,0,0,0,0,0,0]]
def g17Credit (i v : Cell) : ℤ := ((g17Bonuses[(i.val+1)/17-1]?.getD #[])[v.val]?).getD 0
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-4288),125,0,0,0,(-125),(-4288),0,(-4288),125,0,0,(-3716),0,0,0,(-3987),0,0,(-251),(-4288),0,(-4288),0,0,0,0,(-251),(-2979),(-125),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,6720,12512,6845,5577,0,0,6595,0,0,0,6845,0,0,13084,0,0,0,12813,0,0,6469,0,0,0,6720,0,0,0,6469,13821,6595,6322,0,0,0,0,0,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,6594⟩
def g18Bonuses : Array (Array ℤ) := #[#[0,1,0,0,0,1,0,1,0,0,0,0,0,902,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0],#[0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,902,0,0,0,0,0,1,0,1,0,0,0,1,0]]
def g18Credit (i v : Cell) : ℤ := ((g18Bonuses[(i.val+1)/18-1]?.getD #[])[v.val]?).getD 0
def g18Rent : Array (Array ℤ) := #[#[0,0,0,0,0,3615,0,1702,0,0,0,0,0,3340,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,992,0,0,0,0,0,1765,0,(-505),0,0,0,3428,0],#[0,0,0,0,0,3932,0,1663,0,0,0,0,0,2436,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,989,0,0,0,0,0,1726,0,(-187),0,0,0,3428,0]]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,3427⟩
def g19Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,3691,0,0,0,0,1,0,0,0,0,0,0,3983,0,0,0,3524,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,1252,1,0,0,1251,0,0,0,0,0,0,0,0,3524,0,0,0,0,0,3983,0,0,0,0,0,1,0,0,2644,0,0,0,2123,0,0,0,0,3691,0,0,0]]
def g19Credit (i v : Cell) : ℤ := ((g19Bonuses[(i.val+1)/19-1]?.getD #[])[v.val]?).getD 0
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-2608),125,0,0,0,(-125),0,0,0,125,0,0,(-2036),0,0,0,(-2307),0,0,(-251),0,0,0,0,0,0,0,(-251),(-1299),(-125),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,78,6387,0,6512,203,0,0,6261,0,0,0,6512,0,4532,0,0,0,0,0,4720,0,6136,0,0,0,6387,0,0,1220,6136,0,6261,949,0,0,0,0,5000,0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,6261⟩
def g20Bonuses : Array (Array ℤ) := #[#[0,1,0,0,0,1,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0],#[0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,1,0]]
def g20Credit (i v : Cell) : ℤ := ((g20Bonuses[(i.val+1)/20-1]?.getD #[])[v.val]?).getD 0
def g20Rent : Array (Array ℤ) := #[#[0,0,0,0,0,(-16934),0,6720,0,0,0,0,0,(-17155),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37512,0,0,0,0,0,11061,0,38262,0,0,0,14182,0],#[0,0,0,0,0,(-24080),0,3120,0,0,0,0,0,(-23331),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31337,0,0,0,0,0,7462,0,31116,0,0,0,14182,0]]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,14181⟩
def g21Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g21Credit (i v : Cell) : ℤ := ((g21Bonuses[(i.val+1)/21-1]?.getD #[])[v.val]?).getD 0
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,5040⟩
def g22Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1955,0,0,0,0,0,0,0,1,0,0,0,0,0,139,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,73,0,0,139,0,0,0,0,0,1,914,0,0,0,0,0,1612,0,0,0,0,0,0,0,1955,0,0,0,0,0,505,2077,0,0,0,0,0,0,0,0,413,0,611,0,0]]
def g22Credit (i v : Cell) : ℤ := ((g22Bonuses[(i.val+1)/22-1]?.getD #[])[v.val]?).getD 0
def g22Rent : Array (Array ℤ) := #[#[0,0,0,0,(-63),0,0,0,0,0,0,0,0,0,(-39),0,0,0,0,0,2884,0,0,0,0,0,0,0,(-107),0,0,0,0,0,1742,0,0,0,0,0,0,0,0,0,1400,0,1400,0,0],#[0,0,4200,0,4273,0,0,(-203),0,0,0,0,0,1508,4772,0,0,0,0,0,7319,0,0,0,0,0,0,0,4671,0,0,0,0,0,6144,593,0,0,0,0,0,1439,0,1463,6076,0,6211,1400,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,5600⟩
def g23Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,996,2440,1393,6004,0,0,871,0,0,0,1393,0,0,2732,0,0,0,2273,0,0,0,0,0,0,125,0,0,6004,0,3202,0,5608,0,0,0,0,0,0,0,0],#[0,0,0,3202,2945,0,0,0,0,0,0,0,0,0,3724,0,0,0,0,0,5991,2273,0,0,0,0,0,2732,4026,0,0,0,0,0,5218,0,1393,0,0,0,0,0,0,0,0,2440,5800,0,0]]
def g23Credit (i v : Cell) : ℤ := ((g23Bonuses[(i.val+1)/23-1]?.getD #[])[v.val]?).getD 0
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,(-8244),(-7491),(-8118),5733,0,0,(-8369),0,0,0,(-8118),0,0,(-6919),0,0,0,(-7190),0,0,(-8494),0,0,0,(-8244),0,0,6750,(-8494),(-6182),(-8369),6479,0,0,0,0,0,0,0,0],#[0,0,0,1015,3070,0,0,0,0,0,0,0,125,0,3599,0,0,0,0,0,6116,1094,0,0,0,0,0,1282,3775,0,0,0,0,0,5218,0,1142,0,0,0,871,0,0,0,0,1562,5675,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,871⟩
def g24Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24Credit (i v : Cell) : ℤ := ((g24Bonuses[(i.val+1)/24-1]?.getD #[])[v.val]?).getD 0
def g24Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,some a6v0,some a6v1,some a7v0,some a7v1,some a8v0,some a8v1,some a9v0,some a9v1,none,none,some a11v0,some a11v1,none,none,some a13v0,some a13v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,none,none,none,none,some g10,none,some g12,none,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def allDonorRows : Array (Array ℕ) := #[#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,10,1,1,1,1,10,1,1,1,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,10,1,1,1,1,1,1,1,1,10,1,1,1,10,1,1,1,10,10,10,1,1],#[1,1,12,12,12,1,1,1,1,1,1,1,1,1,12,1,1,1,1,1,12,12,1,1,1,1,1,12,12,1,1,1,1,1,12,12,1,1,1,1,1,1,1,1,12,12,12,1,1],#[1,1,1,14,14,1,1,1,14,1,1,1,14,1,1,1,1,1,1,1,14,14,1,1,1,1,1,14,1,1,1,1,1,1,14,1,14,1,1,1,14,1,1,1,1,1,1,1,1],#[1,1,1,15,1,1,1,1,15,1,1,1,15,1,15,1,1,1,1,1,15,15,1,1,1,1,1,15,15,1,1,1,1,1,1,1,15,1,1,1,15,1,1,1,15,15,15,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,16,16,1,1,1,1,1,1,1,1,1,1,1,1,1,16,1,1,1,1,1,1,1,1,16,1,1,1,16,1,1,16,1,1,1,16,1],#[1,1,1,1,1,1,1,1,1,17,17,1,1,1,1,17,17,1,17,1,1,1,17,1,1,1,17,1,1,1,17,1,17,17,1,1,1,1,17,17,1,1,1,1,1,1,1,1,1],#[1,18,1,1,1,18,1,18,1,1,1,1,1,18,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,18,1,1,1,1,1,18,1,1,1,1,1,18,1],#[1,1,1,1,1,1,1,1,1,1,19,1,1,1,1,19,1,1,1,1,1,1,19,1,1,1,19,1,1,1,1,1,1,1,1,1,1,1,1,19,1,1,1,1,1,1,1,1,1],#[1,20,1,1,1,20,1,10,1,1,1,1,1,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,10,1,1,1,20,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,22,1,1,1,1,1,1,1,22,1,1,1,1,1,22,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,23,23,23,23,1,1,23,1,1,1,23,1,1,23,1,1,1,23,1,1,1,1,1,1,23,1,1,23,1,23,1,23,1,1,1,1,1,1,1,1],#[1,1,14,14,14,14,1,14,1,1,1,1,1,14,1,1,1,1,1,1,14,14,1,1,1,1,1,14,14,1,1,1,1,1,14,14,1,1,1,1,1,14,1,1,14,14,1,14,1],#[1,1,1,1,1,1,1,1,1,1,1,1,16,16,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,16,1,1,1,16,1,1,16,1,16,1,16,1],#[1,1,1,1,1,1,1,1,17,17,17,1,17,1,1,17,1,1,1,1,1,1,17,1,1,1,17,1,1,1,1,1,1,17,1,1,1,1,17,17,17,1,1,1,1,1,1,1,1],#[1,18,1,1,1,1,1,18,1,1,1,1,1,12,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,18,1,1,1,1,1,18,1,18,1,1,1,18,1],#[1,1,1,1,1,1,1,1,19,19,1,1,19,1,1,1,1,1,1,1,1,19,1,1,1,1,1,19,1,1,1,1,1,19,1,1,19,1,1,1,19,1,1,1,1,19,1,1,1],#[1,20,1,1,1,20,1,1,1,1,1,1,1,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,20,1,1,1,1,1,20,1,10,1,1,1,20,1],#[1,1,1,1,22,1,1,22,1,1,1,1,1,22,22,1,1,1,1,1,22,1,1,1,1,1,1,1,22,1,1,1,1,1,22,22,1,1,1,1,1,1,1,1,22,1,22,1,1],#[1,1,15,15,15,1,1,15,1,1,1,1,1,1,15,1,1,1,1,1,15,15,1,1,1,1,1,15,15,1,1,1,1,1,15,15,1,1,1,1,1,1,1,15,15,15,15,15,1],#[1,1,1,23,23,1,1,1,1,1,1,1,1,1,23,1,1,1,1,1,23,23,1,1,1,1,1,23,23,1,1,1,1,1,23,1,23,1,1,1,1,1,1,1,1,23,23,1,1]]
def donorRows : Array ℕ := #[0,0,0,0,0,0,0,0,0,1,0,2,0,3,4,5,6,7,8,9,0,10,11,0,0,0,0,12,0,0,0,13,0,14,0,15,0,16,0,17,0,0,0,18,19,20,0,0,0]
def donor (i v : Cell) : ℕ := ((allDonorRows[donorRows[i.val]?.getD 0]?.getD #[])[v.val]?).getD 1
def groupCredits : Array (Cell → Cell → ℤ) := #[fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,g10Credit,fun _ _ => 0,g12Credit,fun _ _ => 0,g14Credit,g15Credit,g16Credit,g17Credit,g18Credit,g19Credit,g20Credit,g21Credit,g22Credit,g23Credit,g24Credit]
def credit (d : ℕ) (i v : Cell) : ℤ := ((groupCredits[d]?).getD (fun _ _ => 0)) i v
def postedRow : Cell → ℤ := fun i => (#[575450,595610,602528,631705,609351,703887,619992,703950,667764,733798,615635,880960,610447,766208,787887,844408,598042,893883,606442,906251,803163,754089,614999,1519560,609351,661759,667764,871521,575450,1488726,575450,844408,704361,655162,729751,1111957,575450,663229,691423,1032772,575450,1550394,575450,859476,933642,690031,575450,1701000,619992] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-1749),(-195624),(-246755),(-195561),(-2149),0,(-2323),(-296911),(-427942),(-466250),(-427816),(-296785),(-641),(-195031),(-428067),(-534290),(-554870),(-534290),(-427816),(-192514),(-246677),(-465678),(-554870),(-575450),(-554870),(-465949),(-246488),(-194856),(-428193),(-534290),(-554870),(-534290),(-427942),(-193413),(-1037),(-295768),(-428193),(-464941),(-428067),(-296040),(-222),0,0,(-193081),(-246208),(-192956),(-83),0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
def nextRoom : ℤ := 5081
def certifiedAccount (d : ℕ) := actualPaidCredit 420 proj allowed book joint credit d
def gate (i : Cell) := (allowed i).all fun s => decide (s∈SixTrueLocalCornerOffers42Middle1.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem cashRemaining : (∑j,postedRow j)+(∑s,postedChair s)-mixedTotalFloor book joint-(420:ℤ)*(57192+1)=nextRoom := by decide +kernel
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount1 : certifiedAccount 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount2 : certifiedAccount 2=true := by
  change (compressedEntry 420 proj 2 false (book 2 false) && compressedEntry 420 proj 2 true (book 2 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 2 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 2 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount3 : certifiedAccount 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true (-88) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount4 : certifiedAccount 4=true := by
  change (compressedEntry 420 proj 4 false (book 4 false) && compressedEntry 420 proj 4 true (book 4 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 4 proj false 158 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 4 proj true (-158) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount5 : certifiedAccount 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount6 : certifiedAccount 6=true := by decide +kernel
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount7 : certifiedAccount 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount8 : certifiedAccount 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount9 : certifiedAccount 9=true := by decide +kernel
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount10 : certifiedAccount 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount11 : certifiedAccount 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount12 : certifiedAccount 12=true := by decide +kernel
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount13 : certifiedAccount 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount14 : certifiedAccount 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount15 : certifiedAccount 15=true := by decide +kernel
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount16 : certifiedAccount 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount17 : certifiedAccount 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount18 : certifiedAccount 18=true := by decide +kernel
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount19 : certifiedAccount 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount20 : certifiedAccount 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount21 : certifiedAccount 21=true := by decide +kernel
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount22 : certifiedAccount 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount23 : certifiedAccount 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount24 : certifiedAccount 24=true := by decide +kernel
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts0 : everyActualRow (fun j => matched j && gate j) 0=true := by decide +kernel
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts1 : everyActualRow (fun j => matched j && gate j) 1=true := by decide +kernel
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts2 : everyActualRow (fun j => matched j && gate j) 2=true := by decide +kernel
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts3 : everyActualRow (fun j => matched j && gate j) 3=true := by decide +kernel
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts4 : everyActualRow (fun j => matched j && gate j) 4=true := by decide +kernel
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts5 : everyActualRow (fun j => matched j && gate j) 5=true := by decide +kernel
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts6 : everyActualRow (fun j => matched j && gate j) 6=true := by decide +kernel
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
theorem actualAccountOnRow (i : Cell) : matched i=true ∧ gate i=true := by
  apply Bool.and_eq_true_iff.mp
  apply coveredBySevenActualRows (fun j => matched j && gate j) _ i
  intro j
  fin_cases j
  · exact rowAccounts0
  · exact rowAccounts1
  · exact rowAccounts2
  · exact rowAccounts3
  · exact rowAccounts4
  · exact rowAccounts5
  · exact rowAccounts6

theorem coversEveryPhysicalBoard (q : Equiv.Perm Cell) (fit : ∀j,q j∈allowed j) (high : 57192 < trueScore q) (i : Cell) : q i∈SixTrueLocalCornerOffers42Middle1.allowed i := by
  apply highBoardFitsNextActualMenu 420 proj allowed SixTrueLocalCornerOffers42Middle1.allowed book joint credit postedRow postedChair donor 57192 nextRoom projects _ _ cashRemaining _ (by norm_num) q fit high i
  · intro d hd
    obtain ⟨l,u⟩:=Finset.mem_Icc.mp hd
    interval_cases d
    · exact actualAccount1
    · exact actualAccount2
    · exact actualAccount3
    · exact actualAccount4
    · exact actualAccount5
    · exact actualAccount6
    · exact actualAccount7
    · exact actualAccount8
    · exact actualAccount9
    · exact actualAccount10
    · exact actualAccount11
    · exact actualAccount12
    · exact actualAccount13
    · exact actualAccount14
    · exact actualAccount15
    · exact actualAccount16
    · exact actualAccount17
    · exact actualAccount18
    · exact actualAccount19
    · exact actualAccount20
    · exact actualAccount21
    · exact actualAccount22
    · exact actualAccount23
    · exact actualAccount24
  · intro j s hs
    have e := (actualAccountOnRow j).1
    exact of_decide_eq_true (List.all_eq_true.mp e s hs)
  · intro j s hs miss
    have e := (actualAccountOnRow j).2
    have hh := List.all_eq_true.mp e s hs
    simp only [decide_eq_false miss,Bool.false_or] at hh
    exact of_decide_eq_true hh
end SixTrueLocalCornerOffers42First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[16,18,30,32],[10,16,18,22,26,30,32,38],[9,10,11,15,19,22,26,29,33,37,39],[9,10,11,15,16,18,19,22,26,29,30,32,33,37,38,39],[2,3,4,8,12,14,20,21,27,28,34,36,40,44,45,46],[9,10,11,15,19,22,26,29,33,37,38,39],[2,3,4,8,9,11,12,14,15,19,20,21,27,28,29,33,34,36,37,39,40,44,45,46],[4,12,20,27,34],[9,10,11,15,19,22,26,27,29,33,37,38,39,45],[1,5,7,13,35,41,43,47],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[14,21,28,44,45,46],[2,4,20,27,34],[20,27,34,41,44,45,46,47],[9,11,15,19,29,33,37,38,39],[5,13,35,41,43,47],[35,43],[2,4,14,20,28,34,44,46],[48],[3,8,9,11,12,15,19,21,27,29,33,34,36,37,39,40,45],[7,14,28,43,44,46,47],[42],[20,27,34,41,44,46,47],[2,3,4,14,20,21,27,28,34,40,44,45,46],[8,9,11,12,15,19,29,33,36,37,39,40],[6],[1,2,4,5,7,13,14,20,28,34,35,41,43,44,46,47],[1,5,13,41],[2,3,4,8,12,21,27,36,40,45],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,6,5,7,8,9,10,11,12,13,14,4,10,15,16,17,18,6,19,4,20,7,21,0,22,0,23,5,6,24,10,0,25,5,10,0,26,0,27,28,29,0,30,6]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[2,4],[1,2,3,4,5],[0,1,2,3,4,5,6],[0,1,2,3,4],[1,2,3,4,5,6],[0,1,5,6],[2,3,4,6],[0,2,3,4],[2,3,4,5,6],[1,2,4,5],[5,6],[0,2,4,6],[6],[1,2,4,6],[0,2,3,4,5,6],[0],[0,1,2,4,5,6],[0,1,5],[0,1,3,5,6],[4,5,6],[2,4,6],[0,1],[0,1,2,4,5],[2,4,5,6],[1,5,6]]
def viewRow : Array ℕ := #[0,1,2,2,2,3,2,3,3,4,5,6,5,7,8,9,2,6,10,6,11,12,2,13,2,3,3,14,0,13,0,9,3,2,15,6,0,10,3,6,0,16,0,17,18,19,0,16,2,0,1,2,2,2,3,2,3,3,20,5,6,5,8,21,9,2,6,2,6,22,12,2,13,2,3,3,23,0,16,0,24,3,2,15,6,0,10,3,6,0,13,0,17,25,3,0,16,2]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a4v0 : Market := ⟨4,false,fun _ u => 145*((u:ℤ)-3),fun k u => 0+(-145)*((u:ℤ)-3*(k:ℤ))⟩
def a4v1 : Market := ⟨4,true,fun _ u => (-145)*((u:ℤ)-3),fun k u => 0+145*((u:ℤ)-3*(k:ℤ))⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,3215,969,3215,1937,0],#[0,1243,969,2211,14112,0,0],#[0,0,969,4082,1937,0,0],#[0,484,0,0,0,2421,2906],#[0,0,1453,969,1453,1937,0],#[0,0,0,0,0,0,0],#[0,0,969,1792,1937,5280,2906],#[0,484,0,0,0,2421,2906],#[0,484,0,0,0,2421,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[9200],#[9685,9200,8716,8232,7748,7263,6779],#[9685,9200,8716,8232,7748,7263,6779,6295,5811,5326,4842,4358,3874],#[9685,9200,8716,8232,7748,7263,6779,6295,5811,5326,4842,4358,3874,3389,2905,2421,1937,1452,968],#[9685,9201,8716,8232,7748,7264,6779,6295,5811,5327,4842,4358,3874,3390,2905,2421,1937,1453,968,484,0,1680,6720,15120,26880],#[35113,23353,14953,9913,8233,7748,7264,6779,6296,5811,5327,4842,4358,3874,3390,2905,2421,1937,1453,968,484,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[176233,144313,115753,90553,68713,50233,35113,23353,14953,9913,8233,7748,7264,6779,6296,5811,5327,4842,4358,3874,3390,2905,2421,1937,1453,968,484,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[435407,383327,334607,289247,247247,208607,173327,141407,112847,87647,65807,47327,32207,20447,12047,7007,5327,4842,6522,5070,3390,2905,2421,4101,2648,968,484,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[815541,743301,674421,608901,546741,487941,432501,380421,331701,286341,244341,205701,170421,138501,109941,84741,62901,44421,29301,17541,9141,4101,2421,4101,7204,2164,484,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,(-145),(-291),(-145),(-582),0],#[0,0,0,0,0,(-145),(-291)],#[0,0,0,0,(-291),0,(-582)],#[0,(-145),0,0,0,(-727),(-872)],#[0,0,1616,(-291),1616,(-582),0],#[0,0,0,0,0,0,0],#[0,0,(-291),(-436),(-582),(-727),(-872)],#[0,(-145),0,0,0,(-727),(-872)],#[0,0,0,0,0,(-582),(-727)]]
def a5v1Reserve : Array (Array ℤ) := #[#[(-2619)],#[(-2764),(-2619),(-2473),(-2328),(-2182),(-2037),(-1891)],#[(-3345),(-3200),(-3055),(-2909),(-2764),(-2618),(-2473),(-2328),(-2182),(-2037),(-1891),(-1746),(-1600)],#[(-3635),(-3490),(-3345),(-3200),(-3054),(-2909),(-2763),(-2618),(-2473),(-2327),(-2182),(-2036),(-1891),(-1746),(-1600),(-1455),(-1309),(-1164),(-1018)],#[23827,12067,3667,(-1373),(-3053),(-2908),(-2763),(-2618),(-2473),(-2327),(-2182),(-2036),(-1891),(-1746),(-1600),(-1455),(-1309),(-1164),(-1018),(-873),(-727),(-582),(-436),(-291),(-145)],#[133609,105049,79849,58009,39529,24409,12649,4249,(-791),(-2471),(-2326),(-2181),(-2036),(-1891),(-1745),(-1600),(-1454),(-1309),(-1164),(-1018),(-873),(-727),(-582),(-436),(-291),(-145),0,1680,6720,15120,26880],#[133609,105049,79849,58009,39529,24409,12649,4249,(-791),(-2471),(-2326),(-2181),(-2036),(-1891),(-1745),(-1600),(-1454),(-1309),(-1164),(-1018),(-873),(-727),(-582),(-436),(-291),(-145),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],#[376401,327681,282321,240321,201681,166401,134481,105921,80721,58881,40401,25281,13521,5121,81,(-1599),(-1454),(-1309),371,808,(-872),(-727),(-582),1098,1535,(-145),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],#[740153,671273,605753,543593,484793,429353,377273,328553,283193,241193,202553,167273,135353,106793,81593,59753,41273,26153,14393,5993,953,(-727),(-582),1098,6138,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a6v0Fees : Array (Array ℤ) := #[#[0,1316,1490,650,2240,2235,2979],#[0,745,0,0,0,2235,2979],#[0,745,0,0,0,2235,2979],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,745,0,0,0,2235,2979],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a6v0Reserve : Array (Array ℤ) := #[#[5958],#[5958,5214,4470,5309,4469,3724,2979],#[5958,5214,4470,5310,4564,3724,2979,2235,3075,2330,1490,745,0],#[33219,23979,16419,10539,6339,3819,2979,2235,3075,4105,1585,745,0,840,3360,7560,13440,21000,30240],#[123939,104619,86979,71019,56739,44139,33219,23979,16419,10539,6339,3819,2979,2235,3075,4105,1585,745,0,840,3360,7560,13440,21000,30240],#[275139,245739,218019,191979,167619,144939,123939,104619,86979,71019,56739,44139,33219,23979,16419,10539,6339,3819,2979,2235,3075,4105,1585,745,0,840,3360,7560,13440,21000,30240],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840]]
def a6v0 : Market := ⟨6,false,fun i u => ((a6v0Fees[(i.val+1)/6-1]?.getD #[])[u]?).getD 0,fun j u => ((a6v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a6v1Fees : Array (Array ℤ) := #[#[0,(-73),(-364),(-1276),(-436),(-654),(-872)],#[0,(-218),0,0,0,(-654),(-872)],#[0,(-218),0,0,0,(-654),(-872)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,(-218),0,0,0,(-654),(-872)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a6v1Reserve : Array (Array ℤ) := #[#[(-1744)],#[(-1744),(-1526),(-1308),(-468),(-1308),(-1090),(-872)],#[(-1744),(-1526),(-1308),(-468),(-250),(-1090),(-872),(-654),186,404,(-436),(-218),0],#[29368,20128,12568,6688,2488,(-32),(-872),(-654),186,2706,622,(-218),0,840,3360,7560,13440,21000,30240],#[120088,100768,83128,67168,52888,40288,29368,20128,12568,6688,2488,(-32),(-872),(-654),186,2706,622,(-218),0,840,3360,7560,13440,21000,30240],#[120088,100768,83128,67168,52888,40288,29368,20128,12568,6688,2488,(-32),(-872),(-654),186,2706,622,(-218),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840]]
def a6v1 : Market := ⟨6,true,fun i u => ((a6v1Fees[(i.val+1)/6-1]?.getD #[])[u]?).getD 0,fun j u => ((a6v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,0,230,460,858,919,0],#[0,0,0,1680,750,0,919],#[0,0,0,0,0,0,230],#[0,0,230,0,689,0,1149],#[0,0,1137,689,919,1149,1379],#[0,0,0,0,0,0,0],#[0,0,230,460,858,919,0]]
def a7v0Reserve : Array (Array ℤ) := #[#[2527],#[2757,2527,2297,2068,1838,1608,1378],#[3217,2987,2757,2527,2297,2068,1838,1608,1378,1149,919,689,460],#[43767,26127,13527,5967,3447,3217,2987,2757,2527,2297,2068,1838,1608,1378,1149,919,689,460,230],#[254298,206418,163578,125778,93018,65298,42618,24978,12378,4818,2298,2068,1838,1608,1379,1149,919,689,460,230,0,2520,10080,22680,40320],#[646039,567919,494839,426799,363799,305839,252919,205039,162199,124399,91639,63919,41239,23599,10999,3439,919,858,460,230,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[646039,567919,494839,426799,363799,305839,252919,205039,162199,124399,91639,63919,41239,23599,10999,3439,919,858,460,230,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,0,1282,543,991,762,0],#[0,0,543,991,762,0,0],#[0,773,0,0,0,0,0],#[0,1898,543,0,762,1535,0],#[0,0,543,991,762,1535,1305],#[0,0,0,0,0,0,0],#[0,0,1282,543,991,762,0]]
def a7v1Reserve : Array (Array ℤ) := #[#[3058],#[2829,3058,2286,2515,2067,2296,1524],#[2829,3058,2286,2515,2067,2296,1524,1753,1305,1534,762,991,543],#[2829,3058,2286,2515,2067,2296,1524,1753,1305,1534,762,991,543,1282,0,2520,10080,22680,40320],#[42387,24747,12147,4587,2067,2296,1524,1753,1305,1534,762,991,543,1282,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[252762,204882,162042,124242,91482,63762,41082,23442,10842,3282,762,991,543,1282,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[645882,567762,494682,426642,363642,305682,252762,204882,162042,124242,91482,63762,41082,23442,10842,3282,762,991,543,1282,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,1585,1490,505,1949,1922,1391],#[0,0,0,1092,(-588),17304,(-1175)],#[0,0,0,0,0,0,0],#[0,0,0,3382,(-588),17304,(-1175)],#[0,(-1680),0,0,0,(-2855),(-1763)],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[(-2351)],#[(-2351),(-3443),(-1763),(-2856),(-1176),(-2268),(-588)],#[(-2938),(-4030),(-2351),(-3443),(-1763),(-2855),(-1175),(-2268),(-588),(-1680),0,1680,6720],#[57542,39062,23942,12182,3782,(-1258),(-2938),(-4030),(-2351),(-3443),(-1763),(-2855),(-1175),(-2268),(-588),(-1680),0,1680,6720],#[240157,201517,166237,134317,105757,80557,58717,40237,25117,13357,4957,(-83),(-1763),(-2855),(-1175),3865,0,(-1680),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,(-51),218,167,436,(-51),0],#[0,0,0,269,218,18631,(-907)],#[0,0,0,0,0,0,0],#[0,0,0,0,218,167,(-907)],#[0,(-1074),0,0,0,(-1981),(-2032)],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[(-1814)],#[(-1814),(-1763),(-2032),(-1981),(-907),(-856),(-805)],#[(-2939),(-2888),(-1814),(-1763),(-2032),(-1981),(-907),(-856),218,(-1074),0,1680,6720],#[57541,39061,23941,12181,3781,(-1259),(-2939),(-2888),(-1814),(-1763),(-2032),(-1981),(-907),(-856),218,(-1074),0,1680,6720],#[239888,201248,165968,134048,105488,80288,58448,39968,24848,13088,4688,(-352),(-2032),(-1981),(-301),4739,606,(-1074),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v0Fees : Array (Array ℤ) := #[#[0,(-620),6587,1547,7337,299,2263],#[0,(-755),0,0,0,299,2129],#[0,(-620),6587,1547,7337,299,2263],#[0,(-760),0,0,0,299,(-194)],#[0,203,0,0,0,566,0]]
def a9v0Reserve : Array (Array ℤ) := #[#[897],#[897,1517,(-1003),(-650),(-162),598,(-1366)],#[1164,1919,2272,(-248),105,598,1353,(-611),(-814),(-461),299,787,(-1177)],#[40692,23052,10452,2892,372,865,3385,2529,9,(-194),299,2819,1963,(-557),(-760),0,2520,10080,22680],#[252566,204686,161846,124046,91286,63566,40886,23246,10646,3086,566,3086,10283,2723,203,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v0 : Market := ⟨9,false,fun i u => ((a9v0Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v1Fees : Array (Array ℤ) := #[#[0,(-1440),4733,337,4661,(-2022),(-872)],#[0,996,0,0,0,(-1282),(-139)],#[0,(-1440),4733,337,4661,(-2022),(-872)],#[0,(-252),0,0,0,(-2022),(-1388)],#[0,0,0,0,0,(-363),(-1135)]]
def a9v1Reserve : Array (Array ℤ) := #[#[(-4407)],#[(-4407),(-2967),(-4110),(-4744),(-4044),(-2385),(-1832)],#[(-4407),(-2820),(-3963),(-4597),(-4044),(-2385),(-1685),(-2828),(-3462),(-2022),(-363),337,(-1692)],#[20157,7557,(-3),(-2523),(-3157),(-2385),135,1132,(-1388),(-2022),(-363),2157,2268,(-252),0,2520,10080,22680,40320],#[202985,160145,122345,89585,61865,39185,21545,8945,1385,(-1135),(-363),2157,9717,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v1 : Market := ⟨9,true,fun i u => ((a9v1Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g10Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,2286,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,56649,0]]
def g10Credit (i v : Cell) : ℤ := ((g10Bonuses[(i.val+1)/10-1]?.getD #[])[v.val]?).getD 0
def g10Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,2728,0,0,0,0,0,0,(-27),0,0,0,0,0,0,(-10712),0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1597,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-32969),0,0,0,0,0,(-27512),0,(-32695),0,0,0,(-33601),0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,(-6089),0,0,0,0,0,2453,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-32969),0,0,0,0,0,(-27512),0,(-31838),0,0,0,23047,0]]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,(-26882)⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,0,1579,969,2207,1663,33410],#[0,0,969,0,1663,0,2358],#[0,1607,2398,1558,3148,2526,2358],#[0,863,969,0,1663,2526,2358]]
def a11v0Reserve : Array (Array ℤ) := #[#[4884],#[4716,4884,4021,3916,3326,3221,2358],#[4716,4884,4021,3916,3327,3221,2358,2526,1663,1558,969,863,0],#[153558,107358,69558,40158,19158,6558,2358,2526,1663,5169,969,863,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,0,544,(-291),253,(-582),30225],#[0,0,(-291),0,(-582),0,(-872)],#[0,544,544,253,472,(-38),(-872)],#[0,544,(-291),0,(-582),(-38),(-872)]]
def a11v1Reserve : Array (Array ℤ) := #[#[(-911)],#[(-1745),(-911),(-1454),(-620),(-1164),(-329),(-873)],#[(-1744),(-910),(-1454),(-620),(-1163),(-329),(-872),(-38),(-582),253,(-291),544,0],#[150328,104128,66328,36928,15928,3328,(-872),(-38),(-582),3618,(-291),544,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g12Credit (i v : Cell) : ℤ := ((g12Bonuses[(i.val+1)/12-1]?.getD #[])[v.val]?).getD 0
def g12Rent : Array (Array ℤ) := #[#[0,0,0,0,0,73,0,(-309),0,0,0,0,0,996,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,974,0,0,0,0,0,1226,0,1450,0,0,0,1523,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,73,0,298,0,0,0,0,0,549,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,527,0,0,0,0,0,1832,0,1450,0,0,0,1523,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1523⟩
def g13Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,1,1782,0,0,0,0,716,4569,0,2912,716,0,0,2122,0,0,0,2122,41451,0,0,0,0,1568,0,0,0,0,1,2800,0,0,0,0,0,0,41876,0,0,0],#[0,0,0,0,0,0,0,0,1,8377,0,8086,0,0,0,6743,0,0,0,7033,0,3360,0,0,0,0,0,3360,0,7371,0,0,0,7662,10478,0,0,7033,0,6742,0,0,0,0,0,4076,0,0,0],#[0,0,0,0,1568,0,0,0,3360,0,0,0,3360,0,2912,0,0,0,0,0,4974,0,0,0,0,0,0,1,2743,0,0,0,0,0,3758,0,0,0,0,0,1,0,0,0,4569,716,5079,0,0]]
def g13Credit (i v : Cell) : ℤ := ((g13Bonuses[(i.val+1)/13-1]?.getD #[])[v.val]?).getD 0
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-3259),(-291),0,0,0,291,101,0,101,(-291),0,0,(-1999),0,0,0,(-2581),36625,0,919,101,0,101,337,0,0,0,919,(-1322),628,0,0,0,0,0,38551,0,0,0],#[0,0,0,0,0,0,0,0,123,7392,0,7101,(-459),0,0,7683,0,0,0,7101,0,4570,0,0,0,0,0,3697,0,8311,0,0,0,7730,11633,0,1042,8311,0,8020,460,0,0,0,0,5623,0,0,0],#[0,0,0,(-818),986,0,0,0,(-695),0,0,0,(-1277),0,2912,0,0,0,0,0,4392,392,0,0,0,0,0,(-480),3662,0,0,0,0,0,4095,0,224,0,0,0,(-357),0,0,0,5488,1445,5416,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,561⟩
def g14Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,291,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g14Credit (i v : Cell) : ℤ := ((g14Bonuses[(i.val+1)/14-1]?.getD #[])[v.val]?).getD 0
def g14Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1114,3343,823,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,7560,0,0,0,0,0,0,0,0,0,0,0,0,0,7560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,823,8383,0,8383,823,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,13423⟩
def g15Bonuses : Array (Array ℤ) := #[#[0,0,0,0,218,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1265,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g15Credit (i v : Cell) : ℤ := ((g15Bonuses[(i.val+1)/15-1]?.getD #[])[v.val]?).getD 0
def g15Rent : Array (Array ℤ) := #[#[0,0,0,0,218,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2946,0,0,0,0,0,0,5041,0,0,0,0,0,0,1681,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1681,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1681,0,0,0,0,0,0,0]]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,18481⟩
def g16Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2290,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4233,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18464,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g16Credit (i v : Cell) : ℤ := ((g16Bonuses[(i.val+1)/16-1]?.getD #[])[v.val]?).getD 0
def g16Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5650,0,0,0,0,0,0,0,0,0,0,0,0,0,(-10080),0,0,202,7795,202,(-9878),0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,(-10080),0,0,202,0,202,8586,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,6922⟩
def g17Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,1511,0,0,0,0,0,1490,0,2072,0,0,0,1512,0,0,0,1512,0,0,0,862,0,1153,0,0,0,0,0,1511,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,1511,0,0,0,0,0,0,0,0,0,0,0,1512,0,0,0,1512,0,0,0,0,0,0,0,0,0,0,0,1511,0,0,0,0,0,0,0,0,0,0]]
def g17Credit (i v : Cell) : ℤ := ((g17Bonuses[(i.val+1)/17-1]?.getD #[])[v.val]?).getD 0
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-4939),(-291),0,0,0,291,(-4939),0,(-4939),(-291),0,0,(-3679),0,0,0,(-4261),0,0,919,(-4939),0,(-4939),337,0,0,0,919,(-3002),628,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,5141,(-291),0,0,0,291,0,0,0,(-291),0,0,6401,0,0,0,5819,0,0,919,0,0,0,337,0,0,0,919,7078,628,0,0,0,0,0,0,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,628⟩
def g18Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,238,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2924,0,0,0,0,0,1,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,1,0,0,0,0,0,2924,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,238,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g18Credit (i v : Cell) : ℤ := ((g18Bonuses[(i.val+1)/18-1]?.getD #[])[v.val]?).getD 0
def g18Rent : Array (Array ℤ) := #[#[0,0,0,0,0,1769,0,1733,0,0,0,0,0,2305,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2544,0,0,0,0,0,2062,0,194,0,0,0,1963,0],#[0,0,0,0,0,1769,0,(-98),0,0,0,0,0,2343,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-104),0,0,0,0,0,230,0,194,0,0,0,1963,0]]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,1963⟩
def g19Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5319,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,291,0,0,0,0,0,0,0,0,0,0,0,0]]
def g19Credit (i v : Cell) : ℤ := ((g19Bonuses[(i.val+1)/19-1]?.getD #[])[v.val]?).getD 0
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,(-291),0,0,0,291,0,0,0,(-291),0,0,0,0,0,0,0,0,0,919,0,0,0,337,0,0,0,919,(-1322),628,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,7269,0,6978,(-582),0,0,7560,0,0,0,6978,0,0,0,0,0,0,0,0,0,8188,0,0,0,7607,0,0,919,8188,0,7897,337,0,0,0,0,0,0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,7897⟩
def g20Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,84672,0,0,0,0,0,0,0]]
def g20Credit (i v : Cell) : ℤ := ((g20Bonuses[(i.val+1)/20-1]?.getD #[])[v.val]?).getD 0
def g20Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,(-485),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33611,0,0,0,0,0,28405,0,34000,0,0,0,35125,0],#[0,0,0,0,0,1125,0,6720,0,0,0,0,0,1514,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,35611,0,0,0,0,0,32437,0,35125,0,0,0,(-18635),0]]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,35125⟩
def g21Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g21Credit (i v : Cell) : ℤ := ((g21Bonuses[(i.val+1)/21-1]?.getD #[])[v.val]?).getD 0
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,5040⟩
def g22Bonuses : Array (Array ℤ) := #[#[0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2101,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],#[0,1,3713,0,4003,0,0,0,0,0,0,0,0,0,3389,0,0,0,0,0,5309,0,0,0,0,0,0,0,4146,0,0,0,0,0,3971,2101,0,0,0,0,0,1,0,0,2840,0,3131,1,0]]
def g22Credit (i v : Cell) : ℤ := ((g22Bonuses[(i.val+1)/22-1]?.getD #[])[v.val]?).getD 0
def g22Rent : Array (Array ℤ) := #[#[0,0,0,0,218,0,0,0,0,0,0,0,0,0,594,0,0,0,0,0,2946,0,0,0,0,0,0,0,649,0,0,0,0,0,1954,0,0,0,0,0,0,0,0,0,2071,0,2290,0,0],#[0,0,7912,0,8421,218,0,335,0,0,0,0,0,1640,7924,0,0,0,0,0,11149,0,0,0,0,0,0,0,7689,0,0,0,0,0,9866,1444,0,0,0,0,0,1696,0,2071,9111,0,9620,2290,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,6489⟩
def g23Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,1904,291,0,0,0,291,0,0,0,291,0,0,1238,0,0,0,1529,0,0,0,0,0,0,0,0,0,0,0,1578,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1578,2263,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1529,0,0,0,0,0,1238,0,0,0,0,0,0,0,0,291,0,0,0,0,0,0,0,0,1904,0,0,0]]
def g23Credit (i v : Cell) : ℤ := ((g23Bonuses[(i.val+1)/23-1]?.getD #[])[v.val]?).getD 0
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,101,(-291),0,0,0,291,0,0,0,(-291),0,0,1361,0,0,0,779,0,0,919,0,0,0,337,0,0,0,919,2038,628,0,0,0,0,0,0,0,0,0],#[0,0,0,168,1972,0,0,0,291,0,0,0,(-291),0,0,0,0,0,0,0,0,1378,0,0,0,0,0,505,0,0,0,0,0,0,0,0,1210,0,0,0,628,0,0,0,0,2431,0,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,9868⟩
def g24Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24Credit (i v : Cell) : ℤ := ((g24Bonuses[(i.val+1)/24-1]?.getD #[])[v.val]?).getD 0
def g24Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,some a6v0,some a6v1,some a7v0,some a7v1,some a8v0,some a8v1,some a9v0,some a9v1,none,none,some a11v0,some a11v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,none,none,none,none,some g10,none,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def allDonorRows : Array (Array ℕ) := #[#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,10,1,1,1,1,1,1,1,10,1,1,1,1,1,1,10,1,1,1,1,1,1,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,12,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,13,13,1,1,1,1,13,13,1,13,13,1,1,13,1,1,1,13,13,1,1,1,1,13,1,1,1,1,13,13,1,1,1,1,1,1,13,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,14,1,1,1,1],#[1,1,1,1,15,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,15,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,16,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,16,1,1,1],#[1,1,1,1,1,1,1,1,1,1,17,1,1,1,1,1,17,1,17,1,1,1,17,1,1,1,17,1,1,1,17,1,17,1,1,1,1,1,17,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,18,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,18,1,1,1,1,1,18,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,19,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,19,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,10,1,1,1,1,1,1,1,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,10,1,1,1,1,1,10,1,1,1,1,1,10,1],#[1,1,22,1,1,1,1,1,1,1,1,1,1,1,22,1,1,1,1,1,22,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,22,1,1],#[1,1,1,1,1,1,1,1,1,1,23,23,1,1,1,23,1,1,1,23,1,1,23,1,1,1,23,1,1,1,1,1,1,1,1,1,1,1,23,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,13,13,1,13,1,1,1,13,1,1,1,13,1,13,1,1,1,1,1,13,1,13,1,1,1,13,13,1,1,13,1,13,1,1,1,1,1,13,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,16,1],#[1,1,1,1,1,1,1,1,1,1,17,1,1,1,1,1,1,1,1,1,1,1,17,1,1,1,17,1,1,1,1,1,1,1,1,1,1,1,17,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,12,1,1,1,1,1,18,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,18,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,19,1,1,19,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,13,1,1,1,13,1,1,1,13,1,13,1,1,1,1,1,13,1,1,1,1,1,1,13,13,1,1,1,1,1,13,1,1,1,1,1,13,1,1,1,13,13,13,1,1],#[1,10,1,1,1,10,1,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,10,1,1,1,1,1,20,1,10,1,1,1,10,1],#[1,22,22,1,22,1,1,1,1,1,1,1,1,1,22,1,1,1,1,1,22,1,1,1,1,1,1,1,22,1,1,1,1,1,22,22,1,1,1,1,1,22,1,1,22,1,22,22,1],#[1,1,1,23,23,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,23,1,1,1,1,1,23,1,1,1,1,1,1,1,1,23,1,1,1,1,1,1,1,1,23,1,1,1]]
def donorRows : Array ℕ := #[0,0,0,0,0,0,0,0,0,1,0,2,3,4,5,6,7,8,9,10,0,11,12,0,0,13,0,0,0,0,0,14,0,15,0,16,0,17,18,19,0,0,0,20,0,21,0,0,0]
def donor (i v : Cell) : ℕ := ((allDonorRows[donorRows[i.val]?.getD 0]?.getD #[])[v.val]?).getD 1
def groupCredits : Array (Cell → Cell → ℤ) := #[fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,g10Credit,fun _ _ => 0,g12Credit,g13Credit,g14Credit,g15Credit,g16Credit,g17Credit,g18Credit,g19Credit,g20Credit,g21Credit,g22Credit,g23Credit,g24Credit]
def credit (d : ℕ) (i v : Cell) : ℤ := ((groupCredits[d]?).getD (fun _ _ => 0)) i v
def postedRow : Cell → ℤ := fun i => (#[574450,594610,601330,629847,607760,704024,618674,704316,667121,721260,614480,883998,604792,752934,788387,800366,596392,896060,604792,905692,803623,754496,621592,1519560,607760,662584,667121,861815,574450,1489320,574450,800366,704932,646792,729840,1113065,574450,662461,688646,1035876,574450,1549800,574450,862919,938960,689632,574450,1701000,618674] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-5300),(-196187),(-247204),(-196260),(-6244),0,(-4355),(-296221),(-426292),(-465250),(-426582),(-296802),(-4793),(-194333),(-426001),(-533290),(-553870),(-533290),(-426582),(-192853),(-245994),(-463991),(-553870),(-574450),(-553870),(-464572),(-246866),(-193584),(-425373),(-533290),(-553870),(-533290),(-425954),(-193151),(-1002),(-295302),(-425373),(-463314),(-425664),(-295883),(-2494),0,0,(-191758),(-244940),(-191830),(-943),0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
def nextRoom : ℤ := 3372
def certifiedAccount (d : ℕ) := actualPaidCredit 420 proj allowed book joint credit d
def gate (i : Cell) := (allowed i).all fun s => decide (s∈SixTrueLocalCornerOffers42Middle2.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem cashRemaining : (∑j,postedRow j)+(∑s,postedChair s)-mixedTotalFloor book joint-(420:ℤ)*(57192+1)=nextRoom := by decide +kernel
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount1 : certifiedAccount 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount2 : certifiedAccount 2=true := by
  change (compressedEntry 420 proj 2 false (book 2 false) && compressedEntry 420 proj 2 true (book 2 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 2 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 2 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount3 : certifiedAccount 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false 99 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true (-99) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount4 : certifiedAccount 4=true := by
  change (compressedEntry 420 proj 4 false (book 4 false) && compressedEntry 420 proj 4 true (book 4 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 4 proj false 63 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 4 proj true (-63) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount5 : certifiedAccount 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount6 : certifiedAccount 6=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount7 : certifiedAccount 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount8 : certifiedAccount 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount9 : certifiedAccount 9=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount10 : certifiedAccount 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount11 : certifiedAccount 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount12 : certifiedAccount 12=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount13 : certifiedAccount 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount14 : certifiedAccount 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount15 : certifiedAccount 15=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount16 : certifiedAccount 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount17 : certifiedAccount 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount18 : certifiedAccount 18=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount19 : certifiedAccount 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount20 : certifiedAccount 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount21 : certifiedAccount 21=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount22 : certifiedAccount 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount23 : certifiedAccount 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount24 : certifiedAccount 24=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts0 : everyActualRow (fun j => matched j && gate j) 0=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts1 : everyActualRow (fun j => matched j && gate j) 1=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts2 : everyActualRow (fun j => matched j && gate j) 2=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts3 : everyActualRow (fun j => matched j && gate j) 3=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts4 : everyActualRow (fun j => matched j && gate j) 4=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts5 : everyActualRow (fun j => matched j && gate j) 5=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts6 : everyActualRow (fun j => matched j && gate j) 6=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle1
theorem actualAccountOnRow (i : Cell) : matched i=true ∧ gate i=true := by
  apply Bool.and_eq_true_iff.mp
  apply coveredBySevenActualRows (fun j => matched j && gate j) _ i
  intro j
  fin_cases j
  · exact rowAccounts0
  · exact rowAccounts1
  · exact rowAccounts2
  · exact rowAccounts3
  · exact rowAccounts4
  · exact rowAccounts5
  · exact rowAccounts6

theorem coversEveryPhysicalBoard (q : Equiv.Perm Cell) (fit : ∀j,q j∈allowed j) (high : 57192 < trueScore q) (i : Cell) : q i∈SixTrueLocalCornerOffers42Middle2.allowed i := by
  apply highBoardFitsNextActualMenu 420 proj allowed SixTrueLocalCornerOffers42Middle2.allowed book joint credit postedRow postedChair donor 57192 nextRoom projects _ _ cashRemaining _ (by norm_num) q fit high i
  · intro d hd
    obtain ⟨l,u⟩:=Finset.mem_Icc.mp hd
    interval_cases d
    · exact actualAccount1
    · exact actualAccount2
    · exact actualAccount3
    · exact actualAccount4
    · exact actualAccount5
    · exact actualAccount6
    · exact actualAccount7
    · exact actualAccount8
    · exact actualAccount9
    · exact actualAccount10
    · exact actualAccount11
    · exact actualAccount12
    · exact actualAccount13
    · exact actualAccount14
    · exact actualAccount15
    · exact actualAccount16
    · exact actualAccount17
    · exact actualAccount18
    · exact actualAccount19
    · exact actualAccount20
    · exact actualAccount21
    · exact actualAccount22
    · exact actualAccount23
    · exact actualAccount24
  · intro j s hs
    have e := (actualAccountOnRow j).1
    exact of_decide_eq_true (List.all_eq_true.mp e s hs)
  · intro j s hs miss
    have e := (actualAccountOnRow j).2
    have hh := List.all_eq_true.mp e s hs
    simp only [decide_eq_false miss,Bool.false_or] at hh
    exact of_decide_eq_true hh
end SixTrueLocalCornerOffers42Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[16,18,30,32],[10,16,18,22,26,30,32],[9,11,15,19,29,33,37,39],[10,15,16,18,19,22,26,29,30,32,33,38],[2,3,4,8,12,14,21,27,28,34,36,40,44,45,46],[9,10,11,15,19,22,26,29,33,37,38,39],[2,3,4,8,12,14,21,27,28,34,36,40,45],[4,12,20,34],[9,10,11,15,19,22,26,27,29,33,37,38,39,45],[1,5,7,13,35,41,43,47],[9,11,15,19,29,30,32,33,37,39],[14,21,28,44,45,46],[2,4,20,27,34],[20,34,41,44,46,47],[9,10,11,15,16,19,22,26,29,30,32,33,37,38,39],[1,5,7,13,41,43,47],[5,13,35,41,43,47],[35,43],[2,4,14,28,34,44,46],[9,11,15,19,22,26,29,33,37,38,39],[48],[9,10,11,16,18,22,26,30,32,37,38,39],[8,12,36,40],[7,14,28,43,44,46,47],[42],[20,27,34,41,44,46],[2,4,14,20,21,27,28,34,40,44,45,46],[1,5,7,35,41,43,47],[8,9,11,12,15,19,29,33,36,37,39,40],[2,3,4,21,27,36,40,45],[1,5,7,13,35,43],[6],[1,5,13,41],[3,8,12,21,27,36,40],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,6,7,7,8,9,10,11,12,13,14,15,16,3,17,18,19,20,21,22,23,7,24,0,25,0,26,7,6,27,28,0,29,30,31,0,32,0,16,33,34,0,35,6]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[2,4],[1,2,3,4],[1,2,4,5],[1,2,3,4,5],[0,1,2,3,4,5,6],[0,1,2,4],[1,2,3,4,5,6],[0,1,5,6],[2,3,4,6],[0,2,3,4],[2,4,5,6],[5,6],[0,2,4,6],[6],[1,5],[1,2,4,6],[2,3,4,5,6],[0,2,3,4,5,6],[0,3,5,6],[0],[0,1,5],[0,1,3,5],[4,5,6],[2,4,6],[0,1],[0,1,2,4,5],[1,5,6],[0,1,3,5,6]]
def viewRow : Array ℕ := #[0,1,2,3,4,5,4,5,5,6,7,8,3,9,10,11,4,8,3,8,12,13,4,14,4,15,5,16,0,14,0,17,5,4,18,8,0,3,19,8,0,20,0,8,21,22,0,20,4,0,1,4,3,4,5,4,5,5,23,7,8,3,10,24,11,4,8,3,8,25,13,4,14,4,15,5,26,0,20,0,24,5,4,18,8,0,3,5,8,0,14,0,8,27,28,0,20,4]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 192*((u:ℤ)-3),fun k u => 0+(-192)*((u:ℤ)-3*(k:ℤ))⟩
def a4v0 : Market := ⟨4,false,fun _ u => 102*((u:ℤ)-3),fun k u => 0+(-102)*((u:ℤ)-3*(k:ℤ))⟩
def a4v1 : Market := ⟨4,true,fun _ u => (-102)*((u:ℤ)-3),fun k u => 0+102*((u:ℤ)-3*(k:ℤ))⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,3209,790,3209,1581,0],#[0,395,790,0,14277,0,0],#[0,0,790,1185,1581,0,0],#[0,395,0,0,0,1976,2371],#[0,0,1185,790,1185,1581,0],#[0,0,0,0,0,0,0],#[0,0,790,1185,1581,4678,2371],#[0,395,0,0,0,1976,2371],#[0,395,0,0,0,1976,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[7506],#[7902,7506,7111,6716,6321,5926,5530],#[7902,7507,7112,6716,6321,5926,5531,5136,4740,4345,3950,3555,3160],#[7903,7507,7112,6717,6322,5927,5531,5136,4741,4346,3951,3555,3160,2765,2370,1975,1580,1185,790],#[7903,7508,7113,6717,6322,5927,5532,5136,4741,4346,3951,3556,3160,2765,2370,1975,1580,1185,790,395,0,1680,6720,15120,26880],#[33598,21838,13438,8398,6718,6323,5928,5532,5137,4742,4347,3951,3556,3161,2766,2371,1975,1580,1185,790,395,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[174718,142798,114238,89038,67198,48718,33598,21838,13438,8398,6718,6323,5928,5532,5137,4742,4347,3951,3556,3161,2766,2371,1975,1580,1185,790,395,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[434427,382347,333627,288267,246267,207627,172347,140427,111867,86667,64827,46347,31227,19467,11067,6027,4347,3952,5632,4446,2766,2371,1976,3656,2470,790,395,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[815096,742856,673976,608456,546296,487496,432056,379976,331256,285896,243896,205256,169976,138056,109496,84296,62456,43976,28856,17096,8696,3656,1976,3656,7115,2075,395,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,139,(-204),139,(-407),0],#[0,0,0,0,0,(-102),(-204)],#[0,0,0,0,(-204),0,(-407)],#[0,(-102),0,0,0,(-509),(-611)],#[0,0,2162,(-204),2162,(-407),0],#[0,0,0,0,0,0,0],#[0,0,(-204),(-306),(-407),(-509),(-611)],#[0,(-102),0,0,0,(-509),(-611)],#[0,0,0,0,0,(-407),(-509)]]
def a5v1Reserve : Array (Array ℤ) := #[#[(-1835)],#[(-1936),(-1834),(-1732),(-1631),(-1529),(-1427),(-1325)],#[(-2343),(-2241),(-2139),(-2037),(-1936),(-1834),(-1732),(-1630),(-1528),(-1427),(-1325),(-1223),(-1121)],#[(-2546),(-2444),(-2342),(-2241),(-2139),(-2037),(-1935),(-1833),(-1732),(-1630),(-1528),(-1426),(-1324),(-1223),(-1121),(-1019),(-917),(-815),(-714)],#[24742,12982,4582,(-458),(-2138),(-2036),(-1935),(-1833),(-1731),(-1630),(-1528),(-1426),(-1324),(-1222),(-1121),(-1019),(-917),(-815),(-713),(-612),(-510),(-408),(-306),(-204),(-102)],#[134349,105789,80589,58749,40269,25149,13389,4989,(-51),(-1731),(-1629),(-1527),(-1426),(-1324),(-1222),(-1120),(-1018),(-917),(-815),(-713),(-611),(-509),(-408),(-306),(-204),(-102),0,1680,6720,15120,26880],#[134349,105789,80589,58749,40269,25149,13389,4989,(-51),(-1731),(-1629),(-1527),(-1426),(-1324),(-1222),(-1120),(-1018),(-917),(-815),(-713),(-611),(-509),(-408),(-306),(-204),(-102),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],#[376880,328160,282800,240800,202160,166880,134960,106400,81200,59360,40880,25760,14000,5600,560,(-1120),(-1018),(-916),764,1069,(-611),(-509),(-407),1273,1578,(-102),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],#[740371,671491,605971,543811,485011,429571,377491,328771,283411,241411,202771,167491,135571,107011,81811,59971,41491,26371,14611,6211,1171,(-509),(-407),1273,6313,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a6v0Fees : Array (Array ℤ) := #[#[0,578,1672,317,2079,1735,2313],#[0,578,0,0,0,1735,2313],#[0,578,0,0,0,1735,2313],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,578,0,0,0,1735,2313],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a6v0Reserve : Array (Array ℤ) := #[#[4626],#[4626,4048,3470,4309,3469,2891,2313],#[4626,4048,3470,4310,3731,2891,2313,1735,2575,1996,1156,578,0],#[32553,23313,15753,9873,5673,3153,2313,1735,2575,3938,1418,578,0,840,3360,7560,13440,21000,30240],#[123273,103953,86313,70353,56073,43473,32553,23313,15753,9873,5673,3153,2313,1735,2575,3938,1418,578,0,840,3360,7560,13440,21000,30240],#[274473,245073,217353,191313,166953,144273,123273,103953,86313,70353,56073,43473,32553,23313,15753,9873,5673,3153,2313,1735,2575,3938,1418,578,0,840,3360,7560,13440,21000,30240],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840]]
def a6v0 : Market := ⟨6,false,fun i u => ((a6v0Fees[(i.val+1)/6-1]?.getD #[])[u]?).getD 0,fun j u => ((a6v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a6v1Fees : Array (Array ℤ) := #[#[0,715,515,(-1146),312,(-458),(-611)],#[0,(-153),0,0,0,(-458),(-611)],#[0,(-153),0,0,0,(-458),(-611)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,(-153),0,0,0,(-458),(-611)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a6v1Reserve : Array (Array ℤ) := #[#[(-1223)],#[(-1222),(-1069),(-916),(-77),(-917),(-764),(-611)],#[(-1222),(-1069),(-916),(-76),76,(-764),(-611),(-458),382,534,(-306),(-153),0],#[29629,20389,12829,6949,2749,229,(-611),(-458),382,2902,687,(-153),0,840,3360,7560,13440,21000,30240],#[120349,101029,83389,67429,53149,40549,29629,20389,12829,6949,2749,229,(-611),(-458),382,2902,687,(-153),0,840,3360,7560,13440,21000,30240],#[120349,101029,83389,67429,53149,40549,29629,20389,12829,6949,2749,229,(-611),(-458),382,2902,687,(-153),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840]]
def a6v1 : Market := ⟨6,true,fun i u => ((a6v1Fees[(i.val+1)/6-1]?.getD #[])[u]?).getD 0,fun j u => ((a6v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,0,102,203,1055,1157,0],#[0,0,0,102,407,0,407],#[0,0,0,0,0,0,102],#[0,0,102,0,305,0,508],#[0,0,790,305,407,508,610],#[0,0,0,0,0,0,0],#[0,0,102,203,1055,1157,0]]
def a7v0Reserve : Array (Array ℤ) := #[#[1118],#[1219,1118,1016,915,813,711,610],#[1423,1321,1219,1118,1016,915,813,711,610,508,407,305,203],#[42595,24955,12355,4795,2275,2173,1321,1219,1118,1016,915,813,711,610,508,407,305,203,102],#[253767,205887,163047,125247,92487,64767,42087,24447,11847,4287,1767,1665,813,711,610,508,407,305,203,102,0,2520,10080,22680,40320],#[646277,568157,495077,427037,364037,306077,253157,205277,162437,124637,91877,64157,41477,23837,11237,3677,1157,1055,203,102,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[646277,568157,495077,427037,364037,306077,253157,205277,162437,124637,91877,64157,41477,23837,11237,3677,1157,1055,203,102,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,0,1699,1010,1495,1394,0],#[0,0,1010,1495,1394,0,0],#[0,1112,0,0,0,0,0],#[0,840000,1010,0,1394,840000,0],#[0,0,1010,1495,1394,2506,2404],#[0,0,0,0,0,0,0],#[0,0,1699,1010,1495,1394,0]]
def a7v1Reserve : Array (Array ℤ) := #[#[5293],#[5192,5293,4182,4283,3798,3899,2788],#[5192,5293,4182,4283,3798,3899,2788,2889,2404,2505,1394,1495,1010],#[5192,5293,4182,4283,3798,3899,2788,2889,2404,2505,1394,1495,1010,1699,0,2520,10080,22680,40320],#[44118,26478,13878,6318,3798,3899,2788,2889,2404,2505,1394,1495,1010,1699,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[253394,205514,162674,124874,92114,64394,41714,24074,11474,3914,1394,1495,1010,1699,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[646514,568394,495314,427274,364274,306314,253394,205514,162674,124874,92114,64394,41714,24074,11474,3914,1394,1495,1010,1699,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g8Rent : Array (Array ℤ) := #[#[0,0,0,(-1266),383,0,0,0,383,0,0,0,383,0,366,0,0,0,0,0,0,(-1091),0,0,0,0,0,58,570,0,0,0,0,0,2973,0,1132,0,0,0,1132,0,0,0,0,335,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-157),0,0,0,0,0,0,840000,0,0,(-174),0,209,840000,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3648,0,0,0,0,0,0,(-157),0,0,0,0,0,0,840000,0,0,(-174),0,209,0,0],#[0,0,0,0,0,383,0,366,0,0,0,0,0,(-3357),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,209,0,0,0,0,0,0,0,(-3182),0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,2098⟩
def a9v0Fees : Array (Array ℤ) := #[#[0,(-250),7553,1998,7960,907,2664],#[0,(-859),0,0,0,907,2055],#[0,(-250),7553,1998,7960,907,2664],#[0,(-250),0,0,0,907,674],#[0,490,0,0,0,924,0]]
def a9v0Reserve : Array (Array ℤ) := #[#[2719],#[2721,2969,489,722,955,1813,55],#[2738,3596,3828,1348,1581,1814,2672,914,424,657,907,1748,(-10)],#[41918,24278,11678,4118,1598,1831,4351,3684,1164,674,907,3427,2760,240,(-250),0,2520,10080,22680],#[252924,205044,162204,124404,91644,63924,41244,23604,11004,3444,924,3444,10570,3010,490,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v0 : Market := ⟨9,false,fun i u => ((a9v0Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v1Fees : Array (Array ℤ) := #[#[0,(-975),6396,185,6193,(-2149),(-611)],#[0,39,0,0,0,(-2149),(-1123)],#[0,(-975),6396,185,6193,(-2149),(-611)],#[0,(-854),0,0,0,(-2149),(-2015)],#[0,0,0,0,0,(-791),(-1162)]]
def a9v1Reserve : Array (Array ℤ) := #[#[(-5089)],#[(-5089),(-4114),(-5140),(-5273),(-4298),(-2940),(-2952)],#[(-5089),(-3126),(-4152),(-4286),(-4298),(-2940),(-1964),(-2991),(-3124),(-2149),(-791),185,(-1829)],#[19503,6903,(-657),(-3177),(-3311),(-2940),(-420),504,(-2016),(-2149),(-791),1729,1666,(-854),0,2520,10080,22680,40320],#[202958,160118,122318,89558,61838,39158,21518,8918,1358,(-1162),(-791),1729,9289,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v1 : Market := ⟨9,true,fun i u => ((a9v1Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g10Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,3067,0,0,0,0,0,0,0,2161,0,0,0,0,0,0,0,0,0,0,0,0,0,(-11279),0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,(-499),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-34259),0,0,0,0,0,(-28079),0,(-35165),0,0,0,(-35458),0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,(-293),0,(-7379),0,0,0,0,0,2773,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-34553),0,0,0,0,0,0,0,(-31893),0,0,0,0,0]]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,(-29032)⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,0,1529,790,2482,1581,840000],#[0,0,790,0,1171,0,1961],#[0,1527,3249,1893,3656,2683,2371],#[0,1103,0,0,0,2683,1961]]
def a11v0Reserve : Array (Array ℤ) := #[#[4644],#[3922,4644,3132,3854,2751,3064,1961],#[4332,4644,5366,3854,4576,3474,1961,2683,2996,1893,2630,1103,0],#[153161,106961,69161,39761,18761,6161,1961,2683,6883,17903,5303,1103,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,0,901,(-204),697,(-407),840000],#[0,0,(-204),0,(-407),0,(-611)],#[0,1343,2092,373,1888,170,(-611)],#[0,577,0,0,0,170,(-611)]]
def a11v1Reserve : Array (Array ℤ) := #[#[(-442)],#[(-1222),(-442),(-1018),(-238),(-815),(-34),(-611)],#[(-1222),(-441),340,(-238),543,(-34),(-611),170,950,373,1920,577,0],#[150589,104389,66589,37189,16189,3589,(-611),170,4370,16970,4777,577,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Rent : Array (Array ℤ) := #[#[0,0,0,0,0,(-485),0,(-719),0,0,0,0,0,536,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-19),0,0,0,0,0,986,0,770,0,0,0,285,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,(-485),0,(-702),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-251),0,0,0,0,0,1003,0,770,0,0,0,285,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,284⟩
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,(-204),0,0,0,204,0,0,0,(-204),0,0,0,0,0,0,0,0,0,1157,343,0,343,749,0,0,0,1157,0,953,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,(-407),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1157,0,0,0,749,0,0,0,0,0,0,0,0],#[0,0,0,(-814),2222,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,547,0,0,0,0,0,(-64),0,0,0,0,0,0,0,0,1000,0,0,0,(-173),0,0,0,0,1398,0,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,1092⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3583,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,892,3208,688,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,7560,0,0,0,0,0,0,0,0,0,0,0,0,0,7560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840000,8248,0,8248,840000,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,13288⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1778,0,0,0,0,0,0,6812,0,0,0,0,0,0,1034,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1034,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1034,0,0,0,0,0,0,0]]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,17834⟩
def g16Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840000,0,0,(-485),0,(-485),840000,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,840000,0,0,(-485),0,(-485),0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,6235⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-4889),(-204),0,0,0,204,(-4697),0,0,(-204),0,0,(-3895),0,0,0,(-4302),0,0,1157,(-4697),0,(-4697),749,0,0,0,1157,(-3308),953,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,5191,(-204),0,0,0,204,0,0,0,(-204),0,0,6185,0,0,0,5778,0,0,1157,0,0,0,749,0,0,0,1157,6772,953,0,0,0,0,0,0,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,953⟩
def g18Rent : Array (Array ℤ) := #[#[0,0,0,0,0,1296,0,383,0,0,0,0,0,2149,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1242,0,(-674),0,0,0,621,0],#[0,0,0,0,0,1296,0,(-621),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1528),0,0,0,0,0,238,0,(-674),0,0,0,621,0]]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,621⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,(-204),0,0,0,204,0,0,0,(-204),0,0,0,0,0,0,0,0,0,1157,0,0,0,749,0,0,0,1157,0,953,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,7356,0,7153,840000,0,0,7560,0,0,0,7153,0,0,0,0,0,0,0,0,0,8513,0,0,0,8105,0,0,840000,8513,0,8309,840000,0,0,0,0,0,0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,8309⟩
def g20Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,1843,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33476,0,0,0,0,0,29450,0,35494,0,0,0,36170,0],#[0,0,0,0,0,676,0,6720,0,0,0,0,0,2694,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34327,0,0,0,0,0,0,0,36170,0,0,0,0,0]]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,36170⟩
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,5040⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,0,0,383,0,0,0,0,0,0,0,0,0,(-220),0,0,0,0,0,0,0,0,0,0,0,0,0,(-194),0,0,0,0,0,2210,0,0,0,0,0,0,0,0,0,1122,0,1505,0,0],#[0,0,0,0,0,383,0,(-705),0,0,0,0,0,1699,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1726,0,1122,0,0,0,1505,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,5705⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,(-204),0,0,0,204,0,0,0,(-204),0,0,1145,0,0,0,738,0,0,1157,0,0,0,749,0,0,0,1157,1732,953,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,983,0,0,0,575,0,0,0,0,0,0,0,0,1494,0,0,0,0,0,2032,0,0,0,0,0,0,0,0,2139,0,0,0,1732,0,0,0,0,0,0,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,10972⟩
def g24Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,some a6v0,some a6v1,some a7v0,some a7v1,none,none,some a9v0,some a9v1,none,none,some a11v0,some a11v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,none,none,some g8,none,some g10,none,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[3091127,3111287,3118199,3146808,3124715,2380291,3136009,2379764,2344172,2396587,3131435,882116,3121710,2429594,2463777,2477432,3113310,893177,3121710,904008,803450,2430164,3138510,1520136,3124715,2339060,2344172,2538260,3091127,1488744,3091127,2477432,2381868,3163710,2405974,1110582,3091127,3179467,2365401,1035814,3091127,1550376,3091127,861390,936971,2366923,3091127,1700424,3136009] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-3695),(-1871768),(-1923955),(-1871587),(-4124),0,(-3670),(-1972820),(-2943210),(-2982119),(-2943414),(-1973227),(-2487),(-1870994),(-2943006),(-3049967),(-3070547),(-3049967),(-2943413),(-1868840),(-1923169),(-2981125),(-3070547),(-3091127),(-3070547),(-2981532),(-1922629),(-1870586),(-2942053),(-3049967),(-3070547),(-3049967),(-2942460),(-1868793),(-1405),(-1971663),(-2942053),(-2980538),(-2942257),(-1972070),(-471),0,0,(-1868683),(-1921743),(-1868504),(-430),0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end SixTrueLocalCornerOffers42Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
def nextRoom : ℤ := 1706
def certifiedAccount (d : ℕ) := actualPaidCredit 420 proj allowed book joint credit d
def gate (i : Cell) := (allowed i).all fun s => decide (s∈SixTrueLocalCornerOffers42Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem cashRemaining : (∑j,postedRow j)+(∑s,postedChair s)-mixedTotalFloor book joint-(420:ℤ)*(57192+1)=nextRoom := by decide +kernel
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount1 : certifiedAccount 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount2 : certifiedAccount 2=true := by
  change (compressedEntry 420 proj 2 false (book 2 false) && compressedEntry 420 proj 2 true (book 2 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 2 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 2 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount3 : certifiedAccount 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount4 : certifiedAccount 4=true := by
  change (compressedEntry 420 proj 4 false (book 4 false) && compressedEntry 420 proj 4 true (book 4 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 4 proj false (-145) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 4 proj true 145 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount5 : certifiedAccount 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount6 : certifiedAccount 6=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount7 : certifiedAccount 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount8 : certifiedAccount 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount9 : certifiedAccount 9=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount10 : certifiedAccount 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount11 : certifiedAccount 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount12 : certifiedAccount 12=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount13 : certifiedAccount 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount14 : certifiedAccount 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount15 : certifiedAccount 15=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount16 : certifiedAccount 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount17 : certifiedAccount 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount18 : certifiedAccount 18=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount19 : certifiedAccount 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount20 : certifiedAccount 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount21 : certifiedAccount 21=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount22 : certifiedAccount 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount23 : certifiedAccount 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount24 : certifiedAccount 24=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts0 : everyActualRow (fun j => matched j && gate j) 0=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts1 : everyActualRow (fun j => matched j && gate j) 1=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts2 : everyActualRow (fun j => matched j && gate j) 2=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts3 : everyActualRow (fun j => matched j && gate j) 3=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts4 : everyActualRow (fun j => matched j && gate j) 4=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts5 : everyActualRow (fun j => matched j && gate j) 5=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem rowAccounts6 : everyActualRow (fun j => matched j && gate j) 6=true := by decide +kernel
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Middle2
theorem actualAccountOnRow (i : Cell) : matched i=true ∧ gate i=true := by
  apply Bool.and_eq_true_iff.mp
  apply coveredBySevenActualRows (fun j => matched j && gate j) _ i
  intro j
  fin_cases j
  · exact rowAccounts0
  · exact rowAccounts1
  · exact rowAccounts2
  · exact rowAccounts3
  · exact rowAccounts4
  · exact rowAccounts5
  · exact rowAccounts6

theorem coversEveryPhysicalBoard (q : Equiv.Perm Cell) (fit : ∀j,q j∈allowed j) (high : 57192 < trueScore q) (i : Cell) : q i∈SixTrueLocalCornerOffers42Terminal.allowed i := by
  apply highBoardFitsNextActualMenu 420 proj allowed SixTrueLocalCornerOffers42Terminal.allowed book joint credit postedRow postedChair donor 57192 nextRoom projects _ _ cashRemaining _ (by norm_num) q fit high i
  · intro d hd
    obtain ⟨l,u⟩:=Finset.mem_Icc.mp hd
    interval_cases d
    · exact actualAccount1
    · exact actualAccount2
    · exact actualAccount3
    · exact actualAccount4
    · exact actualAccount5
    · exact actualAccount6
    · exact actualAccount7
    · exact actualAccount8
    · exact actualAccount9
    · exact actualAccount10
    · exact actualAccount11
    · exact actualAccount12
    · exact actualAccount13
    · exact actualAccount14
    · exact actualAccount15
    · exact actualAccount16
    · exact actualAccount17
    · exact actualAccount18
    · exact actualAccount19
    · exact actualAccount20
    · exact actualAccount21
    · exact actualAccount22
    · exact actualAccount23
    · exact actualAccount24
  · intro j s hs
    have e := (actualAccountOnRow j).1
    exact of_decide_eq_true (List.all_eq_true.mp e s hs)
  · intro j s hs miss
    have e := (actualAccountOnRow j).2
    have hh := List.all_eq_true.mp e s hs
    simp only [decide_eq_false miss,Bool.false_or] at hh
    exact of_decide_eq_true hh
end SixTrueLocalCornerOffers42Middle2
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor1 : paid 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor2 : paid 2=true := by
  change (compressedEntry 420 proj 2 false (book 2 false) && compressedEntry 420 proj 2 true (book 2 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 2 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 2 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor3 : paid 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true (-192) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end SixTrueLocalCornerOffers42Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by
  change (compressedEntry 420 proj 4 false (book 4 false) && compressedEntry 420 proj 4 true (book 4 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 4 proj false (-102) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 4 proj true 102 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end SixTrueLocalCornerOffers42Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end SixTrueLocalCornerOffers42Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end SixTrueLocalCornerOffers42Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end SixTrueLocalCornerOffers42Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end SixTrueLocalCornerOffers42Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end SixTrueLocalCornerOffers42Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end SixTrueLocalCornerOffers42Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem allEdges : ∀ i,matched i=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem income : (∑ i,postedRow i)+(∑ s,postedChair s)-mixedTotalFloor book joint < (420:ℤ)*(57192+1) := by decide +kernel
end SixTrueLocalCornerOffers42Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42Terminal
theorem capOnEveryMatchingGrid (q : Equiv.Perm Cell) (fit : ∀ i,q i∈allowed i): trueScore q ≤ 57192 := by
  apply mixedBoardUpper 420 allowed book joint postedRow postedChair 57192 _ _ income (by norm_num) q fit
  · intro d hd
    apply compactMixedSound 420 proj allowed book joint d projects
    have bounds:=Finset.mem_Icc.mp hd
    obtain ⟨lo,hi⟩:=bounds
    interval_cases d
    · exact actualDivisor1
    · exact actualDivisor2
    · exact actualDivisor3
    · exact actualDivisor4
    · exact actualDivisor5
    · exact actualDivisor6
    · exact actualDivisor7
    · exact actualDivisor8
    · exact actualDivisor9
    · exact actualDivisor10
    · exact actualDivisor11
    · exact actualDivisor12
    · exact actualDivisor13
    · exact actualDivisor14
    · exact actualDivisor15
    · exact actualDivisor16
    · exact actualDivisor17
    · exact actualDivisor18
    · exact actualDivisor19
    · exact actualDivisor20
    · exact actualDivisor21
    · exact actualDivisor22
    · exact actualDivisor23
    · exact actualDivisor24
  · intro i s hs
    exact of_decide_eq_true (List.all_eq_true.mp (allEdges i) s hs)
end SixTrueLocalCornerOffers42Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace SixTrueLocalCornerOffers42First
def initialFourCorners : List SeatRule := [⟨47,0,true⟩,⟨23,48,true⟩,⟨29,42,true⟩,⟨41,6,true⟩]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem initialAdmission : (List.finRange 49).all (fun i => (List.finRange 49).all (fun s => !initialFourCorners.all (fun v => permits v i s) || decide (s∈allowed i)))=true := by decide +kernel
theorem normalizedBound (q : Equiv.Perm Cell) (p48:q 47=0) (p24:q 23=48) (p30:q 29=42) (last:q 41=6) : trueScore q ≤ 57192 := by
  by_contra ng
  have high : 57192 < trueScore q := lt_of_not_ge ng
  have h0 := admittedByRealRules initialFourCorners allowed initialAdmission q (by simp [initialFourCorners,livesIn,p48,p24,p30,last])
  have h1 := SixTrueLocalCornerOffers42First.coversEveryPhysicalBoard q h0 high
  have h2 := SixTrueLocalCornerOffers42Middle1.coversEveryPhysicalBoard q h1 high
  have h3 := SixTrueLocalCornerOffers42Middle2.coversEveryPhysicalBoard q h2 high
  exact (not_le_of_gt high) (SixTrueLocalCornerOffers42Terminal.capOnEveryMatchingGrid q h3)
end SixTrueLocalCornerOffers42First
end GridPrices

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 :=
  SevenMixedTwoOriginalMarkets.entireFromTheTwoPhysicalMarkets
    GridPrices.SixTrueLocalCornerOffers36First.normalizedBound
    GridPrices.SixTrueLocalCornerOffers42First.normalizedBound
