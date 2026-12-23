import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
open scoped BigOperators
open Finset
/- For the seven-by-seven Delacorte grid, prove the entire normalized branch in
which the tiles 12 and 18 do not occupy the distinguished pair of seats. The
centered divisor formulation is due to thehalvo and this normalized split is
due to sbkoth. Each of four exhaustive cases uses its own integer prices to
pay for every tile-seat choice and the actual quadratic centroid of every
divisor class. The four direct upper bounds are 57192, 57190, 57191 and
57191. We need no subsidiary claim or inferred high-score subregion. The
numerical record is not claimed as new. -/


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
theorem idxSep : ∀ a b:C, idx a=idx b → a=b := by
  rintro ⟨a,b⟩ ⟨c,d⟩ same
  have num : 7*a.val+b.val=7*c.val+d.val := congrArg Fin.val same
  have hb:=b.isLt
  have hd:=d.isLt
  have h1:a.val=c.val := by omega
  have h2:b.val=d.val := by omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)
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
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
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
namespace SevenNewNonpreferred
def seats12 (p:ℕ) : List Cell := if p=1 then [28,35,43,44] else [28,44]
def seats18 (p:ℕ) : List Cell := if p=1 then [28,44] else [35,43]
def inRegion (p:ℕ) (i s:Cell) : Bool := decide (
  (i=47 ↔ s=0) ∧ (i=23 ↔ s=48) ∧ (i=35 ↔ s=6) ∧ (i=41 ↔ s=42) ∧
  (i=29 → r s.val=13) ∧ (i=39 → r s.val=13) ∧ (i=19 → r s.val=13) ∧ (i=44 → r s.val=13) ∧
  (i=20 → s∈([5,13,4,20]:List Cell)) ∧ (i=39 → s≠41 ∧ s≠47) ∧
  (i=11 → s∈seats12 p) ∧ (i=17 → s∈seats18 p))
theorem registeredSecondChildFromTheTwoPhysicalCases
 (one:∀q:Equiv.Perm Cell,(∀i,inRegion 1 i (q i)=true) → trueScore q≤57192)
 (two:∀q:Equiv.Perm Cell,(∀i,inRegion 2 i (q i)=true) → trueScore q≤57192) :
 OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro g inj a48 a24 a36 a42 r30 r40 r20 r45 p12 p18 mis p21 h40
  let idx:=SevenOneOriginalBoard.idx
  let q:Equiv.Perm Cell:=Equiv.ofBijective (fun i => idx (g i))
    ⟨fun _ _ h=>inj (SevenOneOriginalBoard.idxSep _ _ h),
     (Finite.injective_iff_surjective_of_equiv (Equiv.refl Cell)).mp (fun _ _ h=>inj (SevenOneOriginalBoard.idxSep _ _ h))⟩
  have equ (i:Cell):q i=idx (g i):=rfl
  have pins (i j s:Cell) (h:q j=s) : i=j ↔ q i=s := ⟨fun e=>e ▸ h,fun e=>q.injective (e.trans h.symm)⟩
  have p48:q 47=0 := by rw [equ,a48];rfl
  have p24:q 23=48 := by rw [equ,a24];rfl
  have p36:q 35=6 := by rw [equ,a36];rfl
  have p42:q 41=42 := by rw [equ,a42];rfl
  have rad : ∀s:Fin 7×Fin 7, (2*(s.1.val:ℤ)-6)^2+(2*(s.2.val:ℤ)-6)^2=52 → r (idx s).val=13 := by decide +kernel
  have four : ∀s:Fin 7×Fin 7,s=(5,0) ∨ s=(6,1) ∨ s=(4,0) ∨ s=(6,2) →
    idx s∈([28,35,43,44]:List Cell) := by decide +kernel
  have four21 : ∀s:Fin 7×Fin 7,s=(0,5) ∨ s=(1,6) ∨ s=(0,4) ∨ s=(2,6) →
    idx s∈([5,13,4,20]:List Cell) := by decide +kernel
  have near : ∀a b:Fin 7×Fin 7,
    ¬ ((a=(5,0) ∧ b=(6,1)) ∨ (a=(6,1) ∧ b=(5,0))) →
    ¬ ((idx a=35 ∧ idx b=43) ∨ (idx a=43 ∧ idx b=35)) := by
    intro v w apart bad
    apply apart
    rcases bad with ⟨av,bw⟩ | ⟨av,bw⟩
    · exact Or.inl ⟨SevenOneOriginalBoard.idxSep v (5,0) av,SevenOneOriginalBoard.idxSep w (6,1) bw⟩
    · exact Or.inr ⟨SevenOneOriginalBoard.idxSep v (6,1) av,SevenOneOriginalBoard.idxSep w (5,0) bw⟩
  have away : ∀s:Fin 7×Fin 7,(s≠(5,6) ∧ s≠(6,5)) → idx s≠41 ∧ idx s≠47 := by decide +kernel
  have cases : ∀a b:Cell,a∈([28,35,43,44]:List Cell) → b∈([28,35,43,44]:List Cell) → a≠b →
    ¬ ((a=35 ∧ b=43) ∨ (a=43 ∧ b=35)) →
    (a∈seats12 1 ∧ b∈seats18 1) ∨ (a∈seats12 2 ∧ b∈seats18 2) := by
    intro a b ha hb distinct notboth
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha hb
    rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
      first | exact False.elim (distinct rfl) | exact False.elim (notboth (by decide)) | decide
  have diff:q 11≠q 17 := fun h=>(by decide : (11:Cell)≠17) (q.injective h)
  have region (p:ℕ) (a:q 11∈seats12 p) (b:q 17∈seats18 p) : ∀i,inRegion p i (q i)=true := by
    intro i
    apply decide_eq_true
    refine ⟨pins i _ _ p48,pins i _ _ p24,pins i _ _ p36,pins i _ _ p42,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rintro rfl; exact rad _ r30
    · rintro rfl; exact rad _ r40
    · rintro rfl; exact rad _ r20
    · rintro rfl; exact rad _ r45
    · rintro rfl; exact four21 _ p21
    · rintro rfl; exact away _ h40
    · rintro rfl;exact a
    · rintro rfl;exact b
  have high: trueScore q≤57192 := by
    rcases cases (q 11) (q 17) (four _ p12) (four _ p18) diff (near _ _ mis) with z|z
    · exact one q (region 1 z.1 z.2)
    · exact two q (region 2 z.1 z.2)
  change SevenMixedOriginalObjective.registered g ≤ 4*(57192:ℤ)
  have eq:SevenMixedOriginalObjective.registered g=4*trueScore q := SevenOneOriginalBoard.scale g
  omega
end SevenNewNonpreferred

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
def permittedChairs : Array (List Cell) := #[[1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47],[28,35,43,44],[28,44],[1,5,7,13,35,41,43,47],[4,5,13,20],[48],[6],[1,5,7,13,35,43],[42],[0]]
def seatRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,3,4,0,0,5,0,0,0,0,0,3,0,0,0,0,0,6,0,0,0,7,0,8,0,0,3,0,0,9,0]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[0,1,2,3,4,5,6],[4,5,6],[4,6],[0,1,5,6],[0,1,2],[6],[0],[0,2]]
def viewRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,3,4,0,0,5,0,0,0,0,0,3,0,0,0,0,0,6,0,0,0,3,0,5,0,0,3,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,7,0,3,1,0,0,5,0,0,0,0,0,3,0,0,0,0,0,5,0,0,0,3,0,6,0,0,3,0,0,6,0]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,88,176,2900,442,590,15695],#[0,88,176,264,2449,439,527],#[0,0,0,0,0,88,176],#[0,88,176,264,351,439,527],#[0,88,0,0,0,439,527],#[0,0,0,0,0,0,0],#[0,88,176,264,351,439,527],#[0,88,176,264,351,439,527],#[0,0,0,0,0,0,0],#[0,88,0,0,0,439,527],#[0,88,176,264,351,439,527],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[2282],#[2282,2195,2107,2019,1931,1843,1756],#[2282,2195,2107,2019,1931,1843,1756,1668,1580,1492,1404,1317,1229],#[2634,2546,2458,2370,2282,2195,2107,2019,1931,1843,1756,1668,1580,1492,1404,1317,1229,1141,1053],#[2635,2547,2459,2371,2283,2195,2107,2019,1931,1844,1756,1668,1580,1492,1405,1317,1229,1141,1053,966,878,790,702,615,527],#[32348,23108,15548,9668,5468,2948,2108,2020,1932,1844,1756,1668,1580,1492,1405,1317,1229,1141,1053,966,878,790,702,615,527,439,351,264,176,88,0],#[123068,103748,86108,70148,55868,43268,32348,23108,15548,9668,5468,2948,2108,2020,1932,1844,1756,1668,1580,1492,1405,1317,1229,1141,1053,966,878,790,702,615,527,439,351,264,176,88,0],#[273741,244341,216621,190581,166221,143541,122541,103221,85581,69621,55341,42741,31821,22581,15021,9141,4941,2421,1581,1493,1405,1317,1229,1141,1054,966,878,790,702,615,527,439,351,264,176,88,0,840,3360,7560,13440,21000,30240],#[484894,445414,407614,371494,337054,304294,273214,243814,216094,190054,165694,143014,122014,102694,85054,69094,54814,42214,31294,22054,14494,8614,4414,1894,1054,966,878,790,703,615,527,439,351,264,176,88,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[484894,445414,407614,371494,337054,304294,273214,243814,216094,190054,165694,143014,122014,102694,85054,69094,54814,42214,31294,22054,14494,8614,4414,1894,1054,966,878,790,703,615,527,439,351,264,176,88,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[756527,706967,659087,612887,568367,525527,484367,444887,407087,370967,336527,303767,272687,243287,215567,189527,165167,142487,121487,102167,84527,68567,54287,41687,30767,21527,13967,8087,3887,1367,527,439,351,264,176,88,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,229,337,506,674,843,14964],#[0,169,337,506,674,2831,1632],#[0,169,337,0,0,0,0],#[0,169,337,506,674,843,1012],#[0,169,0,0,0,843,1012],#[0,0,0,0,0,0,0],#[0,169,337,506,674,843,1012],#[0,169,337,506,674,843,1012],#[0,0,0,0,0,0,0],#[0,169,0,0,0,843,1012],#[0,169,337,506,674,843,1012],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[4044],#[4045,3876,3707,3539,3370,3202,3033],#[4045,3876,3708,3539,3371,3202,3033,2865,2696,2528,2359,2191,2022],#[4045,3877,3708,3539,3371,3202,3034,2865,2696,2528,2359,2191,2022,1854,1685,1517,1348,1180,1011],#[4046,3877,3708,3540,3371,3203,3034,2865,2697,2528,2360,2191,2022,1854,1685,1517,1348,1180,1011,843,674,506,337,169,0],#[4048,3879,3710,3541,3372,3203,3034,2865,2697,2528,2360,2191,2022,1854,1685,1517,1348,1180,1011,843,674,506,337,169,0,840,3360,7560,13440,21000,30240],#[34288,25048,17488,11608,7408,4888,4048,3879,3710,3541,3372,3203,3034,2865,2697,2528,2360,2191,2022,1854,1685,1517,1348,1180,1011,843,674,506,337,169,0,840,3360,7560,13440,21000,30240],#[123996,104676,87036,71076,56796,44196,33276,24036,16476,10596,6396,3876,3036,2867,2698,2529,2360,2191,2023,1854,1686,1517,1348,1180,1011,843,674,506,337,169,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[274184,244784,217064,191024,166664,143984,122984,103664,86024,70064,55784,43184,32264,23024,15464,9584,5384,2864,2024,1855,1686,1517,1349,1180,1012,843,674,506,337,169,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[485864,446384,408584,372464,338024,305264,274184,244784,217064,191024,166664,143984,122984,103664,86024,70064,55784,43184,32264,23024,15464,9584,5384,2864,2024,1855,1686,1517,1349,1180,1012,843,674,506,337,169,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[757012,707452,659572,613372,568852,526012,484852,445372,407572,371452,337012,304252,273172,243772,216052,190012,165652,142972,121972,102652,85012,69052,54772,42172,31252,22012,14452,8572,4372,1852,1012,843,674,506,337,169,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,126,1149,377,1149,628,38398],#[0,126,251,377,502,628,753],#[0,126,251,377,502,628,753],#[0,126,0,0,0,628,753],#[0,126,1149,377,1149,628,38398],#[0,126,0,0,0,628,753],#[0,126,251,502,502,628,753],#[0,126,0,0,0,628,753],#[0,126,0,0,0,628,753]]
def a5v0Reserve : Array (Array ℤ) := #[#[3389],#[3389,3263,3138,3012,2887,2761,2636],#[3389,3263,3138,3012,2887,2761,2636,2510,2385,2259,2134,2008,1883],#[3389,3263,3138,3012,2887,2761,2636,2510,2385,2259,2134,2008,1883,1757,1632,1506,1381,1255,1130],#[3389,3264,3138,3012,2887,2761,2636,2510,2385,2259,2134,2008,1883,1757,1632,1506,1381,1255,1130,1004,879,753,628,502,377],#[18132,9732,4692,3012,2887,2761,2636,2510,2385,2259,2134,2008,1883,1757,1632,1506,1381,1255,1130,1004,879,753,628,502,377,251,126,0,1680,6720,15120],#[138339,109779,84579,62739,44259,29139,17379,8979,3939,2259,2134,2008,1883,1757,1632,1506,1381,1255,1130,1004,879,753,628,502,377,251,126,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[379506,330786,285426,243426,204786,169506,137586,109026,83826,61986,43506,28386,16626,8226,3186,1506,1381,1256,2936,2559,879,753,628,2308,1932,252,126,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[741633,672753,607233,545073,486273,430833,378753,330033,284673,242673,204033,168753,136833,108273,83073,61233,42753,27633,15873,7473,2433,753,628,2308,6846,1806,126,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,1602,4189,1853,4189,3088,41537],#[0,618,1235,1853,2471,4957,9803],#[0,618,1235,1853,2471,3088,3706],#[0,618,0,0,0,3088,3706],#[0,1602,4189,1853,4189,3088,41537],#[0,618,0,0,0,3088,3706],#[0,618,1235,1853,2471,3088,3706],#[0,618,0,0,0,3088,3706],#[0,618,0,0,0,3088,3706]]
def a5v1Reserve : Array (Array ℤ) := #[#[16675],#[16675,16057,15440,14822,14205,13587,12969],#[16675,16058,15440,14822,14205,13587,12970,12352,11734,11117,10499,9882,9264],#[16675,16058,15440,14823,14205,13587,12970,12352,11735,11117,10499,9882,9264,8647,8029,7411,6794,6176,5559],#[16676,16058,15440,14823,14205,13587,12970,12352,11735,11117,10499,9882,9264,8647,8029,7411,6794,6176,5559,4941,4323,3706,3088,2471,1853],#[29944,21544,16504,14824,14206,13588,12970,12352,11735,11117,10499,9882,9264,8647,8029,7411,6794,6176,5559,4941,4323,3706,3088,2471,1853,1235,618,0,1680,6720,15120],#[147198,118638,93438,71598,53118,37998,26238,17838,12798,11118,10500,9882,9264,8647,8029,7411,6794,6176,5559,4941,4323,3706,3088,2471,1853,1235,618,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[385412,336692,291332,249332,210692,175412,143492,114932,89732,67892,49412,34292,22532,14132,9092,7412,6794,6176,7856,6004,4324,3706,3088,4768,2916,1236,618,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[744586,675706,610186,548026,489226,433786,381706,332986,287626,245626,206986,171706,139786,111226,86026,64186,45706,30586,18826,10426,5386,3706,3088,4768,7338,2298,618,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,3687,3383,5229,45128,0,38809,5590,28034,40818,28371,5948,45415,2662,28014,74418,104658,74418,28628,7540,2692,40818,104658,134898,104658,42304,5153,4746,28280,74418,104658,74418,28894,7806,40051,5856,28567,41320,28874,6214,45827,0,40330,6232,3490,6846,44766,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-730),0,0,0,0,0,0,0,(-707),20467,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1748,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,10037,0,(-8267),0,0,0,0,0,10060,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-6321),0,0,0,0,0,4081,0,(-26116),0,0,0,(-4319),0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,15300⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,133,266,399,532,665,25835],#[0,133,266,399,532,665,799],#[0,133,266,0,0,0,0],#[0,133,266,399,532,665,799],#[0,901,266,399,532,665,799],#[0,0,0,0,0,0,0],#[0,133,266,399,532,665,25835]]
def a7v0Reserve : Array (Array ℤ) := #[#[1995],#[1995,1862,1729,1596,1463,1330,1197],#[1995,1862,1729,1596,1463,1330,1197,1064,931,798,665,532,399],#[1995,1862,1729,1596,1463,1330,1197,1064,931,798,665,532,399,266,133,0,2520,10080,22680],#[41784,24144,11544,3984,1464,1330,1197,1064,931,798,665,532,399,266,133,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[229955,187115,149315,116555,88835,63665,40985,23345,10745,3185,665,532,399,266,133,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[592835,519755,451715,388715,330755,277835,229955,187115,149315,116555,88835,63665,40985,23345,10745,3185,665,532,399,266,133,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,154,307,461,614,768,27560],#[0,154,307,461,614,768,921],#[0,0,0,0,0,154,307],#[0,154,307,461,614,768,921],#[0,6841,307,461,614,4728,921],#[0,0,0,0,0,0,0],#[0,154,307,461,614,768,27560]]
def a7v1Reserve : Array (Array ℤ) := #[#[2610],#[2610,2456,2303,2149,1996,1842,1689],#[2610,2456,2303,2149,1996,1842,1689,1535,1382,1228,1075,921,768],#[42930,25290,12690,5130,2610,2456,2303,2149,1996,1842,1689,1535,1382,1228,1075,921,768,614,461],#[232601,189761,151961,119201,91481,64689,42009,24369,11769,4209,1689,1535,1382,1228,1075,921,768,614,461,307,154,0,2520,10080,22680],#[594560,521480,453440,390440,332480,279560,231680,188840,151040,118280,90560,63768,41088,23448,10848,3288,768,614,461,307,154,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[594560,521480,453440,390440,332480,279560,231680,188840,151040,118280,90560,63768,41088,23448,10848,3288,768,614,461,307,154,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,(-124),24,(-34),(-165),(-210),(-420)],#[0,(-124),(-255),(-34),(-165),(-289),(-420)],#[0,0,0,0,0,0,0],#[0,(-124),(-255),(-34),(-165),(-289),(-420)],#[0,(-131),0,0,0,(-295),(-354)],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[(-840)],#[(-840),(-716),(-864),(-806),(-675),(-551),(-420)],#[(-774),(-715),(-584),(-460),(-609),(-551),(-420),(-296),(-165),(-386),(-255),(-131),0],#[59706,41226,26106,14346,5946,906,(-774),(-715),(-584),(-460),(-609),(-551),(-420),(-296),(-165),(-386),(-255),(-131),0],#[241566,202926,167646,135726,107166,81966,60126,41646,26526,14766,6366,1326,(-354),(-295),1385,6425,1549,(-131),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,2996,888,415,2093,692,830],#[0,138,277,415,553,692,830],#[0,0,0,0,0,0,0],#[0,138,277,415,553,692,830],#[0,138,0,0,0,692,830],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[1659],#[1660,1521,1383,1244,1106,968,829],#[1660,1522,1383,1245,1107,968,830,691,553,415,276,138,0],#[62140,43660,28540,16780,8380,3340,1660,1522,1383,1245,1107,968,830,691,553,415,276,138,0],#[242750,204110,168830,136910,108350,83150,61310,42830,27710,15950,7550,2510,830,692,2372,6858,1818,138,0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v0Fees : Array (Array ℤ) := #[#[0,(-466),6357,1588,8441,(-200),107],#[0,0,0,0,0,0,(-1788)],#[0,(-466),6357,1588,8441,(-200),107],#[0,0,0,0,0,0,0],#[0,307,0,0,0,573,107]]
def a9v0Reserve : Array (Array ℤ) := #[#[(-93)],#[(-93),373,(-2147),(-1681),(-1988),107,(-200)],#[22894,10294,2734,214,(-93),373,1695,2161,(-359),107,(-200),1895,1588],#[204227,161387,123587,90827,63107,40427,22787,10187,2627,107,573,3093,10387,2827,307,0,2520,10080,22680],#[204227,161387,123587,90827,63107,40427,22787,10187,2627,107,573,3093,10387,2827,307,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v0 : Market := ⟨9,false,fun i u => ((a9v0Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v1Fees : Array (Array ℤ) := #[#[0,1351,7382,2878,8924,1709,3060],#[0,0,1526,0,0,0,0],#[0,1351,7382,2878,8924,1709,3060],#[0,0,0,0,0,0,0],#[0,1351,0,0,0,1709,3060]]
def a9v1Reserve : Array (Array ℤ) := #[#[5937],#[5937,4586,3235,3060,1709,4228,2877],#[5938,4587,4411,3060,1709,4229,2878,2702,1351,0,2520,10080,22680],#[25740,13140,5580,3060,1709,4229,11431,3871,1351,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[207180,164340,126540,93780,66060,43380,25740,13140,5580,3060,1709,4229,11431,3871,1351,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v1 : Market := ⟨9,true,fun i u => ((a9v1Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a10v0Fees : Array (Array ℤ) := #[#[0,10836,3360,4944,5193,10600,8553],#[0,1680,0,0,0,6873,8553],#[0,1680,0,0,0,6873,8553],#[0,1680,0,0,0,6873,8553]]
def a10v0Reserve : Array (Array ℤ) := #[#[17106],#[17106,15426,13746,13593,11913,10233,8553],#[17106,15426,13746,15426,11913,10233,8553,6873,8553,5040,3360,1680,0],#[69033,50553,35433,23673,15273,10233,8553,6873,8553,8400,3360,1680,0,1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a10v0 : Market := ⟨10,false,fun i u => ((a10v0Fees[(i.val+1)/10-1]?.getD #[])[u]?).getD 0,fun j u => ((a10v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a10v1Fees : Array (Array ℤ) := #[#[0,(-1680),(-3360),(-5040),(-3982),(-5662),(-7342)],#[0,(-1680),0,0,0,(-5662),(-7342)],#[0,(-1680),0,0,0,(-5662),(-7342)],#[0,(-1680),0,0,0,(-5662),(-7342)]]
def a10v1Reserve : Array (Array ℤ) := #[#[(-14684)],#[(-14684),(-13004),(-11324),(-9644),(-10702),(-9022),(-7342)],#[(-14684),(-13004),(-11324),(-9644),(-7342),(-9022),(-7342),(-5662),(-3982),(-1680),(-3360),(-1680),0],#[53138,34658,19538,7778,(-622),(-5662),(-7342),(-5662),(-3982),1058,0,(-1680),0,1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a10v1 : Market := ⟨10,true,fun i u => ((a10v1Fees[(i.val+1)/10-1]?.getD #[])[u]?).getD 0,fun j u => ((a10v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,(-670),(-395),(-158),(-129),(-167),29202],#[0,275,511,541,502,777,107],#[0,511,236,266,2320,777,107],#[0,275,511,541,502,777,107]]
def a11v0Reserve : Array (Array ℤ) := #[#[214],#[214,884,609,373,343,382,107],#[214,884,609,373,343,382,107,777,502,266,236,275,0],#[151307,105107,67307,37907,16907,4307,107,777,502,541,511,275,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,445,1613,957,1950,1932,31981],#[0,530,975,1505,1486,2480,2462],#[0,2654,1261,957,2803,3011,2462],#[0,(-18),975,957,1486,1932,2462]]
def a11v1Reserve : Array (Array ℤ) := #[#[4374],#[4375,3929,3400,3418,2425,2443,1914],#[4924,4394,3948,3419,2889,2443,1914,1932,939,957,975,(-18),0],#[153662,107462,69662,40262,19262,6662,2462,1932,1486,957,975,(-18),0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,0,0,0,0,0,0,0,5040,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,6720⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,885,2542,1370,2542,1387,39157],#[0,(-1171),6132,1370,6398,(-905),266],#[0,1171,3307,1656,5391,1438,266]]
def a13v0Reserve : Array (Array ℤ) := #[#[1636],#[1636,751,(-905),266,(-905),485,1370],#[45626,20426,5306,266,1438,5391,1656,3307,1171,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,1417,3606,1902,3606,2904,41353],#[0,400,7406,1902,8061,758,2462],#[0,1704,4332,2189,5874,2061,2462]]
def a13v1Reserve : Array (Array ℤ) := #[#[4363],#[4364,2947,2862,2461,758,2589,1902],#[47822,22622,7502,2462,2061,5874,2189,4332,1704,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,7560,12142,8795,33420,0,27736,19564,56974,74644,57004,19307,33420,6576,56974,118345,153471,118038,56974,10533,11512,74685,153492,188618,153185,75558,13053,8394,56974,118079,153205,117772,56974,10533,28446,19298,56974,74614,56974,19041,33301,0,28438,9307,11451,9614,32260,0],#[0,0,8586,23079,9484,3700,0,(-1229),40830,108312,135894,108005,39899,3444,7763,108393,199835,244873,199191,107719,10709,22692,136096,244974,290012,244330,136294,23221,9405,108217,199393,244431,198749,107543,10533,(-871),40213,107961,135512,107624,39282,2973,0,(-1135),9805,21861,9775,2013,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,23133⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,8034,15512,8341,22422,0,19066,27230,74256,94822,73358,25117,21966,7993,74728,145714,183736,144479,72871,9166,16298,95806,184229,222251,182993,94822,15053,9826,74743,145463,183485,144228,72886,9181,19806,26994,74286,94822,73358,24881,21876,0,19342,9826,14866,9205,21307,0],#[0,0,0,0,0,(-435),0,7171,0,0,0,0,0,(-914),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,772,0,0,0,0,0,(-218),0,20104,0,0,0,4253,0],#[0,0,0,0,0,9296,0,7342,0,0,0,0,0,7181,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7816,0,0,0,0,0,6825,0,6466,0,0,0,8074,0]]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,22351⟩
def g16Rent : Array (Array ℤ) := #[#[0,0,58428,67897,59356,68708,0,63960,80835,133212,155768,132935,79965,68724,58096,133541,209878,249891,209264,132927,61133,67897,156116,249889,289902,249275,156375,68517,59914,133541,209612,249625,208998,132927,61133,65015,80914,133557,156084,133250,80044,68950,0,65031,60866,67897,60866,68239,0],#[0,0,58428,67897,59356,68708,0,63960,80835,133212,155768,132935,79965,68724,58096,133541,209878,249891,209264,132927,61133,67897,156116,249889,289902,249275,156375,68517,59914,133541,209612,249625,208998,132927,61133,65015,80914,133557,156084,133250,80044,68950,0,65031,60866,67897,60866,68239,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,128719⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,63873,46769,65416,155714,0,149395,32176,4220,204,4558,32534,156001,62848,4200,204,13644,204,4814,67726,46078,204,13644,27084,13644,1691,48539,64932,4466,204,13644,204,5080,67992,150637,32443,4753,706,5060,32800,156413,0,150916,66418,46876,67032,155352,0],#[0,0,22693,15668,24235,84294,0,77974,11156,13440,19504,13777,11514,84580,21668,13420,39664,63184,39664,14034,26546,14977,19504,63184,86704,63184,20990,17439,23752,13686,39664,63184,39664,14300,26812,79217,11422,13972,20006,14279,11780,84993,0,79496,25238,15776,25852,83932,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,18499⟩
def g18Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,10080⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,51273,35849,52816,138074,0,131755,22936,20,(-2316),358,23294,138361,50248,0,1044,16164,1044,614,55126,35158,(-2316),16164,31284,16164,(-829),37619,52332,266,1044,16164,1044,880,55392,132997,23203,553,(-1814),860,23560,138773,0,133276,53818,35956,54432,137712,0],#[0,0,15973,10628,17515,72534,0,66214,7796,15120,22864,15457,8154,72820,14948,15100,46384,71584,46384,15714,19826,9937,22864,71584,96784,71584,24350,12399,17032,15366,46384,71584,46384,15980,20092,67457,8062,15652,23366,15959,8420,73233,0,67736,18518,10736,19132,72172,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,15979⟩
def g20Rent : Array (Array ℤ) := #[#[0,0,0,0,0,54667,0,44724,0,0,0,0,0,53954,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,39920,0,0,0,0,0,48320,0,39199,0,0,0,44471,0],#[0,0,0,0,0,5272,0,(-3849),0,0,0,0,0,4552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-8488),0,0,0,0,0,0,0,(-9289),0,0,0,0,0]]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,44471⟩
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,15120,0,0,0,0,0,0,0,15120,0,0,0,0,0,0,9872,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,(-3420),786,(-2389),21396,0,17282,8734,45852,63146,45678,7141,21426,(-3981),46041,107120,141870,106608,44705,(-1565),1059,63855,142370,177120,141859,63391,1059,(-1888),46316,107129,141879,106617,44980,(-1289),18022,8498,45883,63146,45678,6905,21337,0,18441,(-982),786,(-880),20927,0],#[0,0,9699,24364,10393,4317,0,410,42641,109283,137037,108772,40374,3543,9299,110101,200703,245912,199854,108090,10704,24331,137907,245945,291155,245097,136769,23319,11216,110200,200536,245746,199687,108190,10803,799,42054,108962,136685,108421,39787,3102,0,1509,11609,23837,11375,3320,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,3320⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,34473,22409,36016,111194,0,104875,12856,20,1044,358,13214,111481,33448,0,11124,29604,11124,614,38326,21718,1044,29604,48084,29604,2531,24179,35532,266,11124,29604,11124,880,38592,106117,13123,553,1546,860,13480,111893,0,106396,37018,22516,37632,110832,0],#[0,0,10933,8948,12475,57414,0,51094,9476,26880,37984,27217,9834,57700,9908,26860,68224,96784,68224,27474,14786,8257,37984,96784,125344,96784,39470,10719,11992,27126,68224,96784,68224,27740,15052,52337,9742,27412,38486,27719,10100,58113,0,52616,13478,9056,14092,57052,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,19340⟩
def g24Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,some a8v0,some a8v1,some a9v0,some a9v1,some a10v0,some a10v1,some a11v0,some a11v1,none,none,some a13v0,some a13v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,none,none,none,none,some g12,none,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[571588,591748,598468,628478,607167,706487,615893,704025,668182,724236,612196,889234,607976,761068,796070,862642,598673,878140,602873,954536,818592,750756,619673,1519560,607167,659806,668182,863231,571588,1083348,571588,862642,704061,658293,729542,1534680,571588,668373,690332,1036873,571588,1549800,571588,865012,948453,696933,571588,1701000,615893] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-5688),(-194600),(-245724),(-193057),(-698),0,(-7018),(-294336),(-424352),(-462388),(-424015),(-293978),(-412),(-195625),(-424373),(-530428),(-551008),(-530428),(-423759),(-190746),(-246415),(-462388),(-551008),(-571588),(-551008),(-460902),(-243953),(-193540),(-424107),(-530428),(-551008),(-530428),(-423493),(-190481),(-5776),(-294070),(-423820),(-461886),(-423513),(-293713),0,0,(-5496),(-192054),(-245616),(-191441),(-1061),0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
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
  · exact straightPriceReceipt 420 3 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open Finset SevenNearOriginalMessages
open scoped BigOperators
namespace GridPrices
def directRent (book : Book) (joint : JointBook) (d:ℕ) (i s:Cell) : ℤ :=
  match joint d with
  | none => cellFee book d false i s+cellFee book d true i s
  | some g => if d∣i.val+1 then g.rent i s else 0
theorem directRentExact (book : Book) (joint : JointBook) (d:ℕ) (i s:Cell) :
    mixedRent book joint d i s = directRent book joint d i s := by
  cases h:joint d <;> simp [mixedRent,directRent,h,st]
def directTag (book:Book) (d:ℕ) (a:Bool) : Bool :=
  match book d a with | none => true | some g => decide (g.d=d)
theorem noPhysicalInvoice (book:Book) (joint:JointBook) (d:ℕ) (i s:Cell)
    (miss:¬d∣i.val+1) (tag:∀a,directTag book d a=true) :
    directRent book joint d i s=0 := by
  have axes (a:Bool) : cellFee book d a i s=0 := by
    cases v:book d a with
    | none => simp [cellFee,v]
    | some g =>
      have t:g.d=d := by simpa [directTag,v] using tag a
      simp [cellFee,v,quotedRent,t,miss]
  cases v:joint d <;> simp [directRent,v,axes,miss]
def physicalDivisorRows : Array (List ℕ) := #[[1],[1,2],[1,3],[1,2,4],[1,5],[1,2,3,6],[1,7],[1,2,4,8],[1,3,9],[1,2,5,10],[1,11],[1,2,3,4,6,12],[1,13],[1,2,7,14],[1,3,5,15],[1,2,4,8,16],[1,17],[1,2,3,6,9,18],[1,19],[1,2,4,5,10,20],[1,3,7,21],[1,2,11,22],[1,23],[1,2,3,4,6,8,12,24],[1,5],[1,2,13],[1,3,9],[1,2,4,7,14],[1],[1,2,3,5,6,10,15],[1],[1,2,4,8,16],[1,3,11],[1,2,17],[1,5,7],[1,2,3,4,6,9,12,18],[1],[1,2,19],[1,3,13],[1,2,4,5,8,10,20],[1],[1,2,3,6,7,14,21],[1],[1,2,4,11,22],[1,3,5,9,15],[1,2,23],[1],[1,2,3,4,6,8,12,16,24],[1,7]]
def physicalDivisors (i:Cell) : Finset ℕ := ((physicalDivisorRows[i.val]?).getD []).toFinset
theorem physicalDivisorsExact : ∀i:Cell,physicalDivisors i=(Icc 1 24).filter (fun d=>d∣i.val+1) := by decide +kernel
def actualTileInvoice (book : Book) (joint : JointBook) (i s:Cell) : ℤ :=
  ∑d∈physicalDivisors i,directRent book joint d i s
theorem actualTileInvoiceExact (book:Book) (joint:JointBook)
    (tags:∀d∈Icc 1 24,∀a,directTag book d a=true) (i s:Cell) :
    mixedTotalRent book joint i s=actualTileInvoice book joint i s := by
  unfold mixedTotalRent actualTileInvoice
  rw [physicalDivisorsExact,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  rw [directRentExact]
  by_cases h:d∣i.val+1
  · simp [h]
  · simpa only [if_neg h] using noPhysicalInvoice book joint d i s h (tags d hd)
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
theorem allEdges : ∀ i,matched i=true := by
  have pages (j:Fin 7) : everyActualRow fastMatch j=true := by
    fin_cases j
    · exact realSeatPage0
    · exact realSeatPage1
    · exact realSeatPage2
    · exact realSeatPage3
    · exact realSeatPage4
    · exact realSeatPage5
    · exact realSeatPage6
  intro i
  apply List.all_eq_true.mpr
  intro s hs
  have hh:=List.all_eq_true.mp (coveredBySevenActualRows fastMatch pages i) s hs
  have fact:=of_decide_eq_true hh
  apply decide_eq_true
  simpa only [actualTileInvoiceExact book joint honestBookTags i s] using fact
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem income : (∑ i,postedRow i)+(∑ s,postedChair s)-mixedTotalFloor book joint < (420:ℤ)*(57192+1) := by decide +kernel
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice1Terminal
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
end FourDirectNonpreferredPrice1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
def permittedChairs : Array (List Cell) := #[[1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47],[44],[35,43],[1,5,7,13,35,41,43,47],[4,5,13,20],[48],[6],[1,5,7,13,35,43],[42],[0]]
def seatRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,3,4,0,0,5,0,0,0,0,0,3,0,0,0,0,0,6,0,0,0,7,0,8,0,0,3,0,0,9,0]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[0,1,2,3,4,5,6],[6],[5,6],[0,1,5,6],[0,1,2],[0],[2],[0,1],[4,5,6]]
def viewRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,3,4,0,0,1,0,0,0,0,0,3,0,0,0,0,0,5,0,0,0,3,0,1,0,0,3,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,7,0,3,8,0,0,1,0,0,0,0,0,3,0,0,0,0,0,1,0,0,0,3,0,5,0,0,3,0,0,5,0]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 19*((u:ℤ)-3),fun k u => 0+(-19)*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,(-149),(-297),2260,(-223),(-75),13985],#[0,(-149),(-297),(-446),(-594),(-743),(-891)],#[0,0,0,0,0,0,0],#[0,(-149),(-297),(-446),(-594),(-743),(-891)],#[0,(-149),0,0,0,(-743),(-891)],#[0,0,0,0,0,0,0],#[0,(-149),(-297),(-446),(-594),(-743),(-891)],#[0,(-149),(-297),(-446),(-594),(-743),(-891)],#[0,0,0,0,0,0,0],#[0,(-149),0,0,0,(-743),(-891)],#[0,(-149),(-297),(-446),(-594),(-743),(-891)],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[(-3568)],#[(-3567),(-3419),(-3270),(-3122),(-2973),(-2825),(-2676)],#[(-3567),(-3418),(-3270),(-3121),(-2973),(-2824),(-2676),(-2527),(-2379),(-2230),(-2082),(-1933),(-1785)],#[(-4458),(-4309),(-4161),(-4012),(-3864),(-3715),(-3567),(-3418),(-3270),(-3121),(-2973),(-2824),(-2676),(-2527),(-2379),(-2230),(-2082),(-1933),(-1785)],#[(-4455),(-4307),(-4159),(-4011),(-3863),(-3715),(-3566),(-3418),(-3269),(-3121),(-2972),(-2824),(-2675),(-2527),(-2378),(-2230),(-2081),(-1933),(-1784),(-1636),(-1487),(-1339),(-1190),(-1042),(-893)],#[26676,17436,9876,3996,(-204),(-2724),(-3564),(-3416),(-3268),(-3120),(-2972),(-2823),(-2675),(-2526),(-2378),(-2229),(-2081),(-1932),(-1784),(-1635),(-1487),(-1338),(-1190),(-1041),(-893),(-744),(-596),(-447),(-298),(-149),0],#[117396,98076,80436,64476,50196,37596,26676,17436,9876,3996,(-204),(-2724),(-3564),(-3416),(-3268),(-3120),(-2972),(-2823),(-2675),(-2526),(-2378),(-2229),(-2081),(-1932),(-1784),(-1635),(-1487),(-1338),(-1190),(-1041),(-893),(-744),(-596),(-447),(-298),(-149),0],#[269487,240087,212367,186327,161967,139287,118287,98967,81327,65367,51087,38487,27567,18327,10767,4887,687,(-1833),(-2673),(-2525),(-2377),(-2229),(-2080),(-1932),(-1783),(-1635),(-1486),(-1338),(-1189),(-1041),(-892),(-744),(-595),(-447),(-298),(-149),0,840,3360,7560,13440,21000,30240],#[482058,442578,404778,368658,334218,301458,270378,240978,213258,187218,162858,140178,119178,99858,82218,66258,51978,39378,28458,19218,11658,5778,1578,(-942),(-1782),(-1634),(-1486),(-1337),(-1189),(-1040),(-892),(-743),(-595),(-446),(-298),(-149),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[482058,442578,404778,368658,334218,301458,270378,240978,213258,187218,162858,140178,119178,99858,82218,66258,51978,39378,28458,19218,11658,5778,1578,(-942),(-1782),(-1634),(-1486),(-1337),(-1189),(-1040),(-892),(-743),(-595),(-446),(-298),(-149),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[755109,705549,657669,611469,566949,524109,482949,443469,405669,369549,335109,302349,271269,241869,214149,188109,163749,141069,120069,100749,83109,67149,52869,40269,29349,20109,12549,6669,2469,(-51),(-891),(-743),(-594),(-446),(-297),(-149),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,(-93),(-187),2278,(-150),53,13871],#[0,931,(-187),(-280),(-373),(-467),(-560)],#[0,0,0,0,0,0,0],#[0,(-93),(-187),(-280),(-373),(-467),(-560)],#[0,(-93),0,0,0,(-467),(-560)],#[0,0,0,0,0,0,0],#[0,(-93),(-187),(-280),(-373),(-467),(-560)],#[0,(-93),(-187),(-280),(-373),(-467),(-560)],#[0,0,0,0,0,0,0],#[0,(-93),0,0,0,(-467),(-560)],#[0,(-93),(-187),(-280),(-373),(-467),(-560)],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-2056)],#[(-2055),(-1962),(-1869),(-1775),(-1682),(-1588),(-1495)],#[(-2055),(-1962),(-1868),(-1775),(-1682),(-1588),(-1495),(-1401),(-1308),(-1215),(-1121),(-1028),(-934)],#[(-2242),(-2148),(-2055),(-1962),(-1868),(-1775),(-1682),(-1588),(-1495),(-1401),(-1308),(-1215),(-1121),(-1028),(-934),(-841),(-748),(-654),(-561)],#[(-2241),(-2148),(-2055),(-1961),(-1868),(-1775),(-1681),(-1588),(-1495),(-1401),(-1308),(-1214),(-1121),(-1028),(-934),(-841),(-747),(-654),(-561),(-467),(-374),(-280),(-187),(-93),0],#[(-2240),(-2147),(-2054),(-1961),(-1868),(-1774),(-1681),(-1588),(-1494),(-1401),(-1308),(-1214),(-1121),(-1028),(-934),(-841),(-747),(-654),(-561),(-467),(-374),(-280),(-187),(-93),0,840,3360,7560,13440,21000,30240],#[28000,18760,11200,5320,1120,(-1400),(-2240),(-2147),(-2054),(-1961),(-1868),(-1774),(-1681),(-1588),(-1494),(-1401),(-1308),(-1214),(-1121),(-1028),(-934),(-841),(-747),(-654),(-561),(-467),(-374),(-280),(-187),(-93),0,840,3360,7560,13440,21000,30240],#[119280,99960,82320,66360,52080,39480,28560,19320,11760,5880,1680,(-840),(-1680),(-1587),(-1494),(-1401),(-1307),(-1214),(-1121),(-1027),(-934),(-841),(-747),(-654),(-560),(-467),(-374),(-280),(-187),(-93),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[271040,241640,213920,187880,163520,140840,119840,100520,82880,66920,52640,40040,29120,19880,12320,6440,2240,(-280),(-1120),(-1027),(-934),(-840),(-747),(-654),(-560),(-467),(-373),(-280),(-187),(-93),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[482720,443240,405440,369320,334880,302120,271040,241640,213920,187880,163520,140840,119840,100520,82880,66920,52640,40040,29120,19880,12320,6440,2240,(-280),(-1120),(-1027),(-934),(-840),(-747),(-654),(-560),(-467),(-373),(-280),(-187),(-93),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[755440,705880,658000,611800,567280,524440,483280,443800,406000,369880,335440,302680,271600,242200,214480,188440,164080,141400,120400,101080,83440,67480,53200,40600,29680,20440,12880,7000,2800,280,(-560),(-467),(-373),(-280),(-187),(-93),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,37,952,111,952,185,39371],#[0,37,74,2384,148,185,222],#[0,37,74,111,148,185,222],#[0,37,0,0,0,185,222],#[0,37,915,111,915,185,39371],#[0,37,0,0,0,185,222],#[0,37,74,111,148,185,222],#[0,37,0,0,0,185,222],#[0,37,0,0,0,185,222]]
def a5v0Reserve : Array (Array ℤ) := #[#[999],#[999,962,925,888,851,814,777],#[999,962,925,888,851,814,777,740,703,666,629,592,555],#[999,962,925,888,851,814,777,740,703,666,629,592,555,518,481,444,407,370,333],#[999,962,925,888,851,814,777,740,703,666,629,592,555,518,481,444,407,370,333,296,259,222,185,148,111],#[16008,7608,2568,888,851,814,777,740,703,666,629,592,555,518,481,444,407,370,333,296,259,222,185,148,111,74,37,0,1680,6720,15120],#[136746,108186,82986,61146,42666,27546,15786,7386,2346,666,629,592,555,518,481,444,407,370,333,296,259,222,185,148,111,74,37,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[378444,329724,284364,242364,203724,168444,136524,107964,82764,60924,42444,27324,15564,7164,2124,444,407,370,2050,1939,259,222,185,1865,1754,74,37,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[741102,672222,606702,544542,485742,430302,378222,329502,284142,242142,203502,168222,136302,107742,82542,60702,42222,27102,15342,6942,1902,222,185,1865,6757,1717,37,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,2123,4662,2160,4662,3600,41288],#[0,4493,5488,2160,2880,5487,4320],#[0,720,1440,2160,2880,3600,4320],#[0,720,0,0,0,3600,4320],#[0,2123,4662,2160,4698,3600,41288],#[0,720,0,0,0,3600,4320],#[0,720,1440,2160,2880,3600,4320],#[0,720,0,0,0,3600,4320],#[0,720,0,0,0,3600,4320]]
def a5v1Reserve : Array (Array ℤ) := #[#[19440],#[19440,18720,18000,17280,16560,15840,15120],#[19440,18720,18000,17280,16560,15840,15120,14400,13680,12960,12240,11520,10800],#[19440,18720,18000,17280,16560,15840,15120,14400,13680,12960,12240,11520,10800,10080,9360,8640,7920,7200,6480],#[19440,18720,18000,17280,16560,15840,15120,14400,13680,12960,12240,11520,10800,10080,9360,8640,7920,7200,6480,5760,5040,4320,3600,2880,2160],#[32400,24000,18960,17280,16560,15840,15120,14400,13680,12960,12240,11520,10800,10080,9360,8640,7920,7200,6480,5760,5040,4320,3600,2880,2160,1440,720,0,1680,6720,15120],#[149040,120480,95280,73440,54960,39840,28080,19680,14640,12960,12240,11520,10800,10080,9360,8640,7920,7200,6480,5760,5040,4320,3600,2880,2160,1440,720,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[386640,337920,292560,250560,211920,176640,144720,116160,90960,69120,50640,35520,23760,15360,10320,8640,7920,7200,8880,6720,5040,4320,3600,5280,3120,1440,720,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[745200,676320,610800,548640,489840,434400,382320,333600,288240,246240,207600,172320,140400,111840,86640,64800,46320,31200,19440,11040,6000,4320,3600,5280,7440,2400,720,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,3563,4199,5039,46006,0,39534,5409,28089,40633,28126,5879,46062,2234,28015,74271,104511,74271,28162,6700,3729,40633,104492,134732,104492,42110,4198,2308,28052,74233,104473,74233,28198,6736,39105,5408,28088,40706,28124,5878,43439,0,40413,840000,4273,9402,44436,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,839,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,8381,0,(-8400),0,0,0,0,0,9220,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-8496),0,0,0,0,0,(-4220),0,(-32780),0,0,0,(-1962),0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,14259⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,37,74,111,148,185,26771],#[0,37,74,111,148,185,222],#[0,37,8555,0,0,0,0],#[0,37,74,111,148,185,222],#[0,259,110,148,148,185,2383],#[0,0,0,0,0,0,0],#[0,37,74,111,148,185,26771]]
def a7v0Reserve : Array (Array ℤ) := #[#[555],#[555,518,481,444,407,370,333],#[555,518,481,444,407,370,333,296,259,222,185,148,111],#[555,518,481,444,407,370,333,296,259,222,185,148,111,74,37,0,2520,10080,22680],#[42888,25248,12648,5088,2568,370,333,296,259,222,185,148,111,74,37,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[230891,188051,150251,117491,89771,63185,40505,22865,10265,2705,185,148,111,74,37,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[593771,520691,452651,389651,331691,278771,230891,188051,150251,117491,89771,63185,40505,22865,10265,2705,185,148,111,74,37,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,18,36,55,73,165,26583],#[0,18,36,55,73,91,109],#[0,0,0,0,0,18,36],#[0,18,36,55,73,91,109],#[0,7365,36,55,73,4955,109],#[0,0,0,0,0,0,0],#[0,18,36,55,73,165,26583]]
def a7v1Reserve : Array (Array ℤ) := #[#[308],#[308,290,272,253,235,217,199],#[309,290,272,254,236,217,199,181,163,144,126,108,90],#[40703,23063,10463,2903,383,291,273,254,236,218,200,181,163,145,127,108,90,72,54],#[230812,187972,150172,117412,89692,63274,40594,22954,10354,2794,274,182,164,145,127,109,91,72,54,36,18,0,2520,10080,22680],#[593583,520503,452463,389463,331503,278583,230703,187863,150063,117303,89583,63165,40485,22845,10245,2685,165,73,55,36,18,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[593583,520503,452463,389463,331503,278583,230703,187863,150063,117303,89583,63165,40485,22845,10245,2685,165,73,55,36,18,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,1719,371,2033,780,2387,1078],#[0,1662,353,2033,724,2387,1078],#[0,0,0,0,0,0,0],#[0,1662,353,2033,724,2387,1078],#[0,(-1309),0,0,0,(-585),1078],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[2154],#[2155,492,1784,121,1430,(-232),1077],#[2156,493,1802,139,1431,(-232),1077,(-585),724,(-956),353,(-1309),0],#[62636,44156,29036,17276,8876,3836,2156,493,1802,139,1431,(-232),1077,(-585),724,(-956),353,(-1309),0],#[242998,204358,169078,137158,108598,83398,61558,43078,27958,16198,7798,2758,1078,(-585),1095,5411,371,(-1309),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,730,1553,2282,3216,2597,1030],#[0,730,1553,975,(-523),300,1030],#[0,0,0,0,0,0,0],#[0,730,1553,975,(-523),300,1030],#[0,823,0,0,0,1607,1123],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[2059],#[2059,1330,507,(-223),(-1046),452,1030],#[2153,1423,600,1084,2582,1853,1030,300,(-523),975,1553,730,0],#[62633,44153,29033,17273,8873,3833,2153,1423,600,1084,2582,1853,1030,300,(-523),975,1553,730,0],#[243043,204403,169123,137203,108643,83443,61603,43123,28003,16243,7843,2803,1123,1607,3287,7543,2503,823,0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v0Fees : Array (Array ℤ) := #[#[0,(-1),5224,2519,5298,(-2),74],#[0,0,0,0,0,0,(-1)],#[0,(-1),5224,2519,5298,(-2),74],#[0,0,0,0,0,0,0],#[0,(-2520),0,0,0,(-2),(-2522)]]
def a9v0Reserve : Array (Array ℤ) := #[#[(-5)],#[(-4),(-4),(-2524),(-2523),(-2522),(-2),(-2)],#[20232,7632,72,(-2448),(-2524),(-4),(-3),(-3),(-2523),(-2522),(-2),(-1),(-1)],#[201598,158758,120958,88198,60478,37798,20158,7558,(-2),(-2522),(-2),2518,7560,0,(-2520),0,2520,10080,22680],#[201598,158758,120958,88198,60478,37798,20158,7558,(-2),(-2522),(-2),2518,7560,0,(-2520),0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v0 : Market := ⟨9,false,fun i u => ((a9v0Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v1Fees : Array (Array ℤ) := #[#[0,0,6553,2990,8030,470,470],#[0,470,0,0,0,0,0],#[0,0,6553,2990,8030,470,470],#[0,0,0,0,0,0,0],#[0,2520,0,0,0,470,2990]]
def a9v1Reserve : Array (Array ℤ) := #[#[3460],#[3460,3460,940,470,470,2990,2990],#[3460,3460,2990,470,470,2990,2990,2520,0,0,2520,10080,22680],#[25670,13070,5510,2990,470,2990,10550,5040,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[207110,164270,126470,93710,65990,43310,25670,13070,5510,2990,470,2990,10550,5040,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v1 : Market := ⟨9,true,fun i u => ((a9v1Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a10v0Fees : Array (Array ℤ) := #[#[0,5683,3360,1680,3398,5609,7289],#[0,2212,0,0,0,5609,7821],#[0,2212,0,0,0,5609,7821],#[0,1680,0,0,0,6548,7289]]
def a10v0Reserve : Array (Array ℤ) := #[#[14578],#[14578,12898,11218,12898,11181,8969,7289],#[14578,12898,12157,13837,11181,8969,7289,5609,7289,5572,3360,1680,0],#[67769,49289,34169,22409,14009,8969,7289,6548,8228,8400,3360,1680,0,1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a10v0 : Market := ⟨10,false,fun i u => ((a10v0Fees[(i.val+1)/10-1]?.getD #[])[u]?).getD 0,fun j u => ((a10v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a10v1Fees : Array (Array ℤ) := #[#[0,(-262),(-762),(-2442),286,(-786),(-1286)],#[0,(-500),0,0,0,(-1024),(-1524)],#[0,2584,0,0,0,(-1024),(-1286)],#[0,(-262),0,0,0,(-1024),(-453)]]
def a10v1Reserve : Array (Array ℤ) := #[#[(-2810)],#[(-2810),(-2548),(-2048),(-368),(-2048),(-1786),(-1524)],#[(-1739),(-2310),(-2048),(-368),132,(-1548),(-1286),(-1024),656,4002,1418,(-262),0],#[60027,41547,26427,14667,6267,1227,(-453),(-1024),656,5696,1418,(-262),0,1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a10v1 : Market := ⟨10,true,fun i u => ((a10v1Fees[(i.val+1)/10-1]?.getD #[])[u]?).getD 0,fun j u => ((a10v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,(-46),0,120,74,28,30887],#[0,120,167,120,74,120,148],#[0,738,0,(-46),74,737,74],#[0,(-46),0,28,74,28,(-19)]]
def a11v0Reserve : Array (Array ℤ) := #[#[55],#[55,101,55,(-65),(-19),28,(-19)],#[55,102,55,(-65),(-19),28,(-19),(-46),(-92),(-46),0,(-46),0],#[151181,104981,67181,37781,16781,4181,(-19),28,74,28,0,(-46),0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,(-84),941,45,977,986,30681],#[0,1025,1034,1966,1070,2095,2011],#[0,2437,1330,1966,2806,2907,2011],#[0,1025,1034,1966,1975,2907,2011]]
def a11v1Reserve : Array (Array ℤ) := #[#[4022],#[4022,4106,3081,3977,3045,3036,2011],#[4022,4918,3986,3977,3045,3036,2011,2907,1975,1966,1034,1025,0],#[153211,107011,69211,39811,18811,6211,2011,2907,1975,1966,1034,1025,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,6720⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,(-19),2114,1339,2114,129,39314],#[0,(-775),4865,1339,4976,(-701),187],#[0,850,2318,2133,2392,849,74]]
def a13v0Reserve : Array (Array ℤ) := #[#[1413],#[1413,1432,(-701),74,(-701),1358,1339],#[45434,20234,5114,74,849,2392,2133,2318,850,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,433,3036,1753,3036,1909,39597],#[0,(-1283),6157,1753,6313,(-814),470],#[0,1283,3647,2604,5124,1753,470]]
def a13v1Reserve : Array (Array ℤ) := #[#[2222],#[2223,1790,(-813),469,(-814),1321,1753],#[45830,20630,5510,470,1753,5124,2604,3647,1283,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,7560,13218,9000,34829,0,28429,19486,57268,74834,57268,19883,34848,6230,57194,118552,153813,118515,57268,10588,12747,74834,153795,189056,153758,76237,13108,6268,57194,118478,153739,118441,57268,10588,27927,19412,57194,74834,57194,19809,32152,0,29199,840000,13183,13253,33149,0],#[0,0,7560,23391,9187,4869,0,(-1849),39701,107816,135556,108003,40471,5129,6341,107798,199489,244924,199639,108245,11258,23086,135666,244960,290395,245110,137443,24007,6675,108095,199712,245147,199862,108542,11555,(-1757),40221,108337,136150,108523,40992,3028,0,(-243),840000,24247,14331,4080,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,23188⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,3360,11676,3396,18444,0,15533,22689,69849,90073,68446,20279,17742,3396,70458,141194,179114,139754,67725,3543,13254,91439,179778,217698,178338,90036,9404,3396,70421,141082,179002,139643,67687,3506,14957,22540,69700,89998,68296,20130,14971,0,15508,840000,11528,7537,16651,0],#[0,0,0,0,0,(-3084),0,7551,0,0,0,0,0,(-6574),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3673,0,0,0,0,0,697,0,23712,0,0,0,(-2355),0],#[0,0,0,0,0,9772,0,9851,0,0,0,0,0,9070,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6756,0,0,0,0,0,3781,0,7308,0,0,0,10501,0]]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,17533⟩
def g16Rent : Array (Array ℤ) := #[#[0,0,53810,65197,57548,67546,0,59411,75051,127241,150536,129540,76323,65470,53827,129373,205139,246130,207401,130323,57824,63890,150558,243927,284918,246190,152838,63890,53865,129373,205065,246056,207327,130323,57824,58927,74994,127185,150553,129483,76267,62791,0,61076,840000,65197,61837,65901,0],#[0,0,53810,65197,57548,67546,0,59411,75051,127241,150536,129540,76323,65470,53827,129373,205139,246130,207401,130323,57824,63890,150558,243927,284918,246190,152838,63890,53865,129373,205065,246056,207327,130323,57824,58927,74994,127185,150553,129483,76267,62791,0,61076,840000,65197,61837,65901,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,126381⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,64088,47925,65565,156932,0,150478,32353,4633,377,4670,32823,157006,62796,4578,434,13874,434,4725,67263,47510,415,13874,27314,13874,1891,47980,62908,4652,434,13874,434,4799,67337,150124,32427,4707,525,4744,32897,154458,0,151451,840000,48111,70040,155474,0],#[0,0,22495,16411,23971,85098,0,78644,10920,13440,19264,13476,11390,85172,21203,13385,39481,63001,39481,13532,25670,15997,19302,63001,86521,63001,20778,16467,21315,13459,39481,63001,39481,13606,25744,78291,10994,13514,19412,13550,11464,82625,0,79618,840000,16598,28446,83640,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,18183⟩
def g18Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,51488,37005,52965,139292,0,132838,23113,433,(-2143),470,23583,139366,50196,378,1274,16394,1274,525,54663,36590,(-2105),16394,31514,16394,(-629),37060,50308,452,1274,16394,1274,599,54737,132484,23187,507,(-1995),544,23657,136818,0,133811,840000,37191,57440,137834,0],#[0,0,15775,11371,17251,73338,0,66884,7560,15120,22624,15156,8030,73412,14483,15065,46201,71401,46201,15212,18950,10957,22662,71401,96601,71401,24138,11427,14595,15139,46201,71401,46201,15286,19024,66531,7634,15194,22772,15230,8104,70865,0,67858,840000,11558,21726,71880,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,15663⟩
def g20Rent : Array (Array ℤ) := #[#[0,0,0,0,0,53760,0,47314,0,0,0,0,0,51607,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,44010,0,0,0,0,0,46108,0,43110,0,0,0,45150,0],#[0,0,0,0,0,2040,0,(-958),0,0,0,0,0,1140,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-6457),0,0,0,0,0,0,0,(-8610),0,0,0,0,0]]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,45150⟩
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,15120,0,0,0,0,0,0,0,15120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,(-3126),1618,(-1686),23136,0,18656,8707,46498,63150,46498,8107,23173,(-3551),46406,107773,142120,107736,45482,(-1096),3049,64129,143099,177447,143063,64535,1508,(-3347),46572,107865,142213,107829,45649,(-929),18303,8781,46572,63298,46572,8181,20626,0,18578,840000,1657,2641,21530,0],#[0,0,11899,26816,12621,7389,0,3570,44114,112238,139064,111521,43075,8647,11751,112201,203901,248422,203147,110839,14766,28506,140079,249382,293903,248628,140047,27524,12085,112498,204124,248645,203370,111136,15063,3737,44708,112833,139732,112115,43669,6619,0,4327,840000,27913,18006,6841,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,6841⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,34688,23565,36165,112412,0,105958,13033,433,1217,470,13503,112486,33396,378,11354,29834,11354,525,37863,23150,1255,29834,48314,29834,2731,23620,33508,452,11354,29834,11354,599,37937,105604,13107,507,1365,544,13577,109938,0,106931,840000,23751,40640,110954,0],#[0,0,10735,9691,12211,58218,0,51764,9240,26880,37744,26916,9710,58292,9443,26825,68041,96601,68041,26972,13910,9277,37782,96601,125161,96601,39258,9747,9555,26899,68041,96601,68041,27046,13984,51411,9314,26954,37892,26990,9784,55745,0,52738,840000,9878,16686,56760,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,19024⟩
def g24Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,some a8v0,some a8v1,some a9v0,some a9v1,some a10v0,some a10v1,some a11v0,some a11v1,none,none,some a13v0,some a13v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,none,none,none,none,some g12,none,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[1220247,1240407,1247146,1276194,1256101,1354981,1264076,1352840,1315971,1373000,1260623,676257,1255638,1409470,1440218,1507450,1247562,1545195,1251762,1605139,1466071,1399782,1268562,1519617,1256101,1307231,1315971,1510084,1220247,1731807,1220247,1507450,1352747,1306769,1378150,1534623,1220247,1316849,1338265,1686066,1220247,1549857,1220247,1515420,1595816,1345409,1220247,1700943,1264076] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-652938),(-843274),(-893457),(-841797),(-648370),0,(-654824),(-943049),(-1072828),(-1111104),(-1072792),(-942579),(-648296),(-844566),(-1072884),(-1179087),(-1199667),(-1179087),(-1072737),(-840099),(-893872),(-1111066),(-1199667),(-1220247),(-1199667),(-1109590),(-893402),(-844454),(-1072810),(-1179087),(-1199667),(-1179087),(-1072663),(-840025),(-655177),(-942975),(-1072754),(-1110956),(-1072718),(-942505),(-650844),0,(-653850),0,(-893270),(-837322),(-649828),0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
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
  · exact straightPriceReceipt 420 3 proj false (-19) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
theorem allEdges : ∀ i,matched i=true := by
  have pages (j:Fin 7) : everyActualRow fastMatch j=true := by
    fin_cases j
    · exact realSeatPage0
    · exact realSeatPage1
    · exact realSeatPage2
    · exact realSeatPage3
    · exact realSeatPage4
    · exact realSeatPage5
    · exact realSeatPage6
  intro i
  apply List.all_eq_true.mpr
  intro s hs
  have hh:=List.all_eq_true.mp (coveredBySevenActualRows fastMatch pages i) s hs
  have fact:=of_decide_eq_true hh
  apply decide_eq_true
  simpa only [actualTileInvoiceExact book joint honestBookTags i s] using fact
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem income : (∑ i,postedRow i)+(∑ s,postedChair s)-mixedTotalFloor book joint < (420:ℤ)*(57192+1) := by decide +kernel
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice2Terminal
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
end FourDirectNonpreferredPrice2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
def permittedChairs : Array (List Cell) := #[[1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47],[28],[35],[1,5,7,13,35,41,43,47],[4,5,13,20],[48],[6],[1,5,7,13,35,43],[42],[0]]
def seatRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,3,4,0,0,5,0,0,0,0,0,3,0,0,0,0,0,6,0,0,0,7,0,8,0,0,3,0,0,9,0]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[0,1,2,3,4,5,6],[4],[5],[0,1,5,6],[0,1,2],[6],[0],[4,5,6]]
def viewRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,3,4,0,0,5,0,0,0,0,0,3,0,0,0,0,0,6,0,0,0,3,0,5,0,0,3,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,6,0,3,7,0,0,5,0,0,0,0,0,3,0,0,0,0,0,5,0,0,0,3,0,6,0,0,3,0,0,6,0]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,409,819,3748,1637,2047,18523],#[0,409,819,1228,4437,2456,2456],#[0,0,0,0,0,0,0],#[0,409,819,1228,1637,2047,2456],#[0,409,0,0,0,2047,2456],#[0,0,0,0,0,0,0],#[0,409,819,1228,1637,2047,2456],#[0,409,819,1228,1637,2047,2456],#[0,0,0,0,0,0,0],#[0,409,0,0,0,840000,2456],#[0,409,819,1228,1637,2047,2456],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[10641],#[10641,10232,9822,9413,9004,8594,8185],#[10642,10232,9823,9413,9004,8595,8185,7776,7366,6957,6548,6138,5729],#[12279,11870,11460,11051,10642,10232,9823,9413,9004,8595,8185,7776,7366,6957,6548,6138,5729,5320,4910],#[12280,11871,11461,11052,10642,10233,9823,9414,9005,8595,8186,7776,7367,6958,6548,6139,5729,5320,4911,4501,4092,3683,3273,2864,2455],#[40064,30824,23264,17384,13184,10664,9824,9415,9005,8596,8186,7777,7367,6958,6549,6139,5730,5320,4911,4502,4092,3683,3274,2864,2455,2046,1636,1227,818,409,0],#[130784,111464,93824,77864,63584,50984,40064,30824,23264,17384,13184,10664,9824,9415,9005,8596,8186,7777,7367,6958,6549,6139,5730,5320,4911,4502,4092,3683,3274,2864,2455,2046,1636,1227,818,409,0],#[279528,250128,222408,196368,172008,149328,128328,109008,91368,75408,61128,48528,37608,28368,20808,14928,10728,8208,7368,6959,6549,6140,5730,5321,4912,4502,4093,3683,3274,2865,2455,2046,1637,1227,818,409,0,840,3360,7560,13440,21000,30240],#[488752,449272,411472,375352,340912,308152,277072,247672,219952,193912,169552,146872,125872,106552,88912,72952,58672,46072,35152,25912,18352,12472,8272,5752,4912,4503,4093,3684,3275,2865,2456,2046,1637,1228,818,409,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[488752,449272,411472,375352,340912,308152,277072,247672,219952,193912,169552,146872,125872,106552,88912,72952,58672,46072,35152,25912,18352,12472,8272,5752,4912,4503,4093,3684,3275,2865,2456,2046,1637,1228,818,409,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[758456,708896,661016,614816,570296,527456,486296,446816,409016,372896,338456,305696,274616,245216,217496,191456,167096,144416,123416,104096,86456,70496,56216,43616,32696,23456,15896,10016,5816,3296,2456,2047,1637,1228,819,409,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,409,819,1228,1637,2047,17706],#[0,409,819,1228,1637,2047,2456],#[0,0,0,0,0,0,0],#[0,409,819,1228,1637,2047,2456],#[0,409,0,0,0,2047,2456],#[0,0,0,0,0,0,0],#[0,409,819,1228,1637,2047,2456],#[0,409,819,1228,1637,2047,2456],#[0,0,0,0,0,0,0],#[0,409,0,0,0,2047,2456],#[0,409,819,1228,1637,2047,2456],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[9822],#[9822,9413,9003,8594,8185,7775,7366],#[9823,9413,9004,8595,8185,7776,7366,6957,6548,6138,5729,5320,4910],#[9823,9413,9004,8595,8185,7776,7366,6957,6548,6138,5729,5320,4910,4501,4092,3682,3273,2864,2454],#[9823,9414,9005,8595,8186,7776,7367,6958,6548,6139,5729,5320,4911,4501,4092,3683,3273,2864,2455,2045,1636,1227,818,409,0],#[9824,9415,9005,8596,8186,7777,7367,6958,6549,6139,5730,5320,4911,4502,4092,3683,3274,2864,2455,2046,1636,1227,818,409,0,840,3360,7560,13440,21000,30240],#[40064,30824,23264,17384,13184,10664,9824,9415,9005,8596,8186,7777,7367,6958,6549,6139,5730,5320,4911,4502,4092,3683,3274,2864,2455,2046,1636,1227,818,409,0,840,3360,7560,13440,21000,30240],#[128328,109008,91368,75408,61128,48528,37608,28368,20808,14928,10728,8208,7368,6959,6549,6140,5730,5321,4912,4502,4093,3683,3274,2865,2455,2046,1637,1227,818,409,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[277072,247672,219952,193912,169552,146872,125872,106552,88912,72952,58672,46072,35152,25912,18352,12472,8272,5752,4912,4503,4093,3684,3275,2865,2456,2046,1637,1228,818,409,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[488752,449272,411472,375352,340912,308152,277072,247672,219952,193912,169552,146872,125872,106552,88912,72952,58672,46072,35152,25912,18352,12472,8272,5752,4912,4503,4093,3684,3275,2865,2456,2046,1637,1228,818,409,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[758456,708896,661016,614816,570296,527456,486296,446816,409016,372896,338456,305696,274616,245216,217496,191456,167096,144416,123416,104096,86456,70496,56216,43616,32696,23456,15896,10016,5816,3296,2456,2047,1637,1228,819,409,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,409,3339,1228,3339,2047,41203],#[0,8833,819,1228,7108,3836,2456],#[0,409,819,1228,1637,2047,2456],#[0,409,0,0,0,2047,2456],#[0,409,3339,1228,3360,2047,41203],#[0,409,0,0,0,2047,2456],#[0,409,819,1228,1637,2047,2456],#[0,409,0,0,0,840000,2456],#[0,409,0,0,0,2047,2456]]
def a5v0Reserve : Array (Array ℤ) := #[#[11050],#[11051,10641,10232,9822,9413,9004,8594],#[11051,10642,10232,9823,9413,9004,8595,8185,7776,7366,6957,6548,6138],#[11052,10642,10233,9823,9414,9005,8595,8186,7776,7367,6958,6548,6139,5729,5320,4911,4501,4092,3682],#[11052,10643,10233,9824,9414,9005,8596,8186,7777,7367,6958,6549,6139,5730,5320,4911,4502,4092,3683,3273,2864,2455,2045,1636,1227],#[24944,16544,11504,9824,9415,9005,8596,8187,7777,7368,6958,6549,6140,5730,5321,4911,4502,4093,3683,3274,2864,2455,2046,1636,1227,818,409,0,1680,6720,15120],#[143448,114888,89688,67848,49368,34248,22488,14088,9048,7368,6959,6549,6140,5731,5321,4912,4502,4093,3684,3274,2865,2455,2046,1637,1227,818,409,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[382912,334192,288832,246832,208192,172912,140992,112432,87232,65392,46912,31792,20032,11632,6592,4912,4503,6183,9585,4545,2865,2456,2047,3727,2498,818,409,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[743336,674456,608936,546776,487976,432536,380456,331736,286376,244376,205736,170456,138536,109976,84776,62936,44456,29336,17576,9176,4136,2456,2047,3727,7129,2089,409,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,409,1659,1228,1659,2047,42906],#[0,409,819,1659,1637,2047,2456],#[0,409,819,1228,1637,2047,2456],#[0,409,0,0,0,2047,2456],#[0,409,1637,1228,1637,2047,42906],#[0,409,0,0,0,2047,2456],#[0,409,819,1228,1637,2047,2456],#[0,409,0,0,0,2047,2456],#[0,409,0,0,0,2047,2456]]
def a5v1Reserve : Array (Array ℤ) := #[#[11050],#[11050,10641,10231,9822,9413,9003,8594],#[11051,10641,10232,9823,9413,9004,8594,8185,7776,7366,6957,6547,6138],#[11051,10642,10233,9823,9414,9004,8595,8186,7776,7367,6957,6548,6139,5729,5320,4910,4501,4092,3682],#[11052,10642,10233,9824,9414,9005,8595,8186,7777,7367,6958,6548,6139,5730,5320,4911,4501,4092,3683,3273,2864,2455,2045,1636,1227],#[24944,16544,11504,9824,9415,9005,8596,8187,7777,7368,6958,6549,6140,5730,5321,4911,4502,4093,3683,3274,2864,2455,2046,1636,1227,818,409,0,1680,6720,15120],#[143448,114888,89688,67848,49368,34248,22488,14088,9048,7368,6959,6549,6140,5731,5321,4912,4502,4093,3684,3274,2865,2455,2046,1637,1227,818,409,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[382912,334192,288832,246832,208192,172912,140992,112432,87232,65392,46912,31792,20032,11632,6592,4912,4503,4094,5774,4545,2865,2456,2047,3727,2498,818,409,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[743336,674456,608936,546776,487976,432536,380456,331736,286376,244376,205736,170456,138536,109976,84776,62936,44456,29336,17576,9176,4136,2456,2047,3727,7129,2089,409,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,15981,17555,17640,57495,0,49688,18310,40990,53999,41809,19947,58314,15981,40990,87599,117839,87599,42627,21712,17555,53999,117839,148079,117839,55637,20896,840000,41809,87599,117839,87599,43446,22531,840000,19947,42627,55637,43446,21585,61150,0,53752,21712,19192,22531,61559,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,20160,0,10274,0,0,0,0,0,20269,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840000,0,0,0,0,0,17536,0,(-21731),0,0,0,10426,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,41896⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,409,819,1228,1637,2047,28603],#[0,409,819,1228,1637,2047,2456],#[0,409,819,0,0,0,0],#[0,409,819,1228,1637,2047,2456],#[0,2047,819,2932,1637,2047,2456],#[0,0,0,0,0,0,0],#[0,409,819,1228,1637,2047,28603]]
def a7v0Reserve : Array (Array ℤ) := #[#[6138],#[6139,5729,5320,4911,4501,4092,3683],#[6139,5730,5320,4911,4502,4092,3683,3274,2864,2455,2046,1637,1227],#[6140,5730,5321,4911,4502,4093,3683,3274,2865,2455,2046,1637,1228,818,409,0,2520,10080,22680],#[44823,27183,14583,7023,4503,4093,3684,3274,2865,2456,2046,1637,1228,819,409,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[232723,189883,152083,119323,91603,65047,42367,24727,12127,4567,2047,1637,1228,819,409,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[595603,522523,454483,391483,333523,280603,232723,189883,152083,119323,91603,65047,42367,24727,12127,4567,2047,1637,1228,819,409,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,409,819,1228,1637,2047,30306],#[0,409,819,1228,1637,2047,2456],#[0,0,0,0,0,409,819],#[0,409,819,1228,1637,2047,2456],#[0,6141,819,1228,1637,6141,2456],#[0,0,0,0,0,0,0],#[0,409,819,1228,1637,2047,30306]]
def a7v1Reserve : Array (Array ℤ) := #[#[6957],#[6957,6548,6139,5729,5320,4911,4501],#[6958,6549,6139,5730,5320,4911,4502,4092,3683,3274,2864,2455,2046],#[47279,29639,17039,9479,6959,6549,6140,5730,5321,4911,4502,4093,3683,3274,2865,2455,2046,1637,1228],#[236882,194042,156242,123482,95223,67503,44823,27183,14583,7023,4503,4093,3684,3274,2865,2456,2046,1637,1228,819,409,0,2520,10080,22680],#[597306,524226,456186,393186,335226,282306,234426,191586,153786,121026,92767,65047,42367,24727,12127,4567,2047,1637,1228,819,409,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[597306,524226,456186,393186,335226,282306,234426,191586,153786,121026,92767,65047,42367,24727,12127,4567,2047,1637,1228,819,409,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,1164,0,1164,(-409),755,(-819)],#[0,1164,(-409),1164,(-409),755,(-819)],#[0,0,0,0,0,0,0],#[0,1164,(-409),1164,(-409),755,(-819)],#[0,(-1574),0,0,0,840000,(-819)],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[(-1638)],#[(-1638),(-2802),(-1637),(-2802),(-1229),(-2393),(-819)],#[(-1638),(-64),(-1228),345,(-1228),(-2393),(-819),(-1983),(-410),(-1983),(-410),(-1574),0],#[58842,40362,25242,13482,5082,42,(-1638),(-64),(-1228),345,(-1228),(-2393),(-819),(-1983),(-410),(-1983),(-410),(-1574),0],#[241101,202461,167181,135261,106701,81501,59661,41181,26061,14301,5901,861,(-819),861,5901,5146,106,(-1574),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,1164,0,1164,840,1164,885],#[0,1164,0,1164,0,1164,0],#[0,0,0,0,0,0,0],#[0,1164,0,1164,0,1164,0],#[0,(-1164),0,0,0,(-1164),0],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[0],#[0,(-1164),0,(-1164),0,(-1164),0],#[0,(-1164),0,(-1164),0,(-1164),0,(-1164),0,(-1164),0,(-1164),0],#[60480,42000,26880,15120,6720,1680,0,(-1164),0,(-1164),0,(-1164),0,(-1164),0,(-1164),0,(-1164),0],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,(-1164),516,5556,516,(-1164),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v0Fees : Array (Array ℤ) := #[#[0,(-106),6784,4157,10059,1531,1637],#[0,0,0,0,0,0,0],#[0,(-106),6784,4157,10059,1531,1637],#[0,0,0,0,0,0,0],#[0,(-2520),0,0,0,1531,(-989)]]
def a9v0Reserve : Array (Array ℤ) := #[#[3062],#[3062,3168,1425,(-1095),(-989),1531,1637],#[23328,10728,3168,648,542,3062,3168,1425,(-1095),(-989),1531,1637,(-106)],#[203131,160291,122491,89731,62011,39331,21691,9091,1531,(-989),1531,4051,7560,0,(-2520),0,2520,10080,22680],#[203131,160291,122491,89731,62011,39331,21691,9091,1531,(-989),1531,4051,7560,0,(-2520),0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v0 : Market := ⟨9,false,fun i u => ((a9v0Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v1Fees : Array (Array ℤ) := #[#[0,819,6784,4157,8443,2456,3275],#[0,0,0,0,0,0,0],#[0,819,6784,4157,8443,2456,3275],#[0,0,0,0,0,0,0],#[0,819,0,0,0,2456,3275]]
def a9v1Reserve : Array (Array ℤ) := #[#[7432],#[7432,6613,4094,3275,2456,4976,4157],#[7432,6613,4094,3275,2456,4976,4157,1638,819,0,2520,10080,22680],#[25955,13355,5795,3275,2456,4976,10899,3339,819,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[207395,164555,126755,93995,66275,43595,25955,13355,5795,3275,2456,4976,10899,3339,819,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v1 : Market := ⟨9,true,fun i u => ((a9v1Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a10v0Fees : Array (Array ℤ) := #[#[0,1055,2111,4955,6635,7690,8746],#[0,2844,0,0,0,7690,8746],#[0,1055,0,0,0,7690,8746],#[0,1055,0,0,0,840000,8746]]
def a10v0Reserve : Array (Array ℤ) := #[#[17490],#[17491,16435,15380,12536,10856,9800,8745],#[17492,16436,18116,16521,11481,9801,8745,7690,8830,3790,2110,1055,0],#[69226,50746,35626,23866,15466,10426,8746,10426,15466,7775,2735,1055,0,1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a10v0 : Market := ⟨10,false,fun i u => ((a10v0Fees[(i.val+1)/10-1]?.getD #[])[u]?).getD 0,fun j u => ((a10v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a10v1Fees : Array (Array ℤ) := #[#[0,(-1680),(-3360),(-5040),(-3360),(-1680),(-6720)],#[0,(-1680),0,0,0,(-5040),(-6720)],#[0,(-1680),0,0,0,(-5040),(-6720)],#[0,(-1680),0,0,0,(-5040),0]]
def a10v1Reserve : Array (Array ℤ) := #[#[(-13440)],#[(-13440),(-11760),(-10080),(-8400),(-10080),(-8400),(-6720)],#[(-10080),(-11760),(-10080),(-8400),(-6720),(-8400),(-6720),(-5040),(-3360),(-1680),(-3360),(-1680),0],#[60480,42000,26880,15120,6720,1680,(-3360),(-5040),(-3360),1680,0,(-1680),0,1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a10v1 : Market := ⟨10,true,fun i u => ((a10v1Fees[(i.val+1)/10-1]?.getD #[])[u]?).getD 0,fun j u => ((a10v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,(-455),(-45),(-476),774,1183,31939],#[0,1619,2028,3278,2847,3256,2802],#[0,1619,2028,3278,4912,3256,2802],#[0,1619,2028,3278,2847,3256,2802]]
def a11v0Reserve : Array (Array ℤ) := #[#[5603],#[5604,6058,5649,6080,4830,4421,2802],#[5604,6058,5649,6080,4830,4421,2802,3256,2847,3278,2028,1619,0],#[154002,107802,70002,40602,19602,7002,2802,3256,2847,3278,2028,1619,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,1249,1659,1228,2477,2887,35346],#[0,409,1659,2068,1637,2887,3666],#[0,2738,2028,2438,3687,4375,3666],#[0,409,1659,2438,2847,4096,3666]]
def a11v1Reserve : Array (Array ℤ) := #[#[6961],#[6962,5712,5303,5733,4484,4074,3296],#[7332,7762,6513,6104,5325,4075,3666,4096,2847,2437,1659,409,0],#[154866,108666,70866,41466,20466,7866,3666,4096,2847,2438,1659,409,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,6720⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,1676,4224,3412,4224,3313,42469],#[0,(-812),6748,3412,7567,826,2501],#[0,812,2655,2548,5863,2449,1637]]
def a13v0Reserve : Array (Array ℤ) := #[#[5049],#[5049,3374,825,1637,826,1736,1843],#[46997,21797,6677,1637,2449,5863,2548,2655,812,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,1765,4313,3502,4313,3403,44262],#[0,812,7751,3421,9190,2449,4214],#[0,812,2655,2548,4313,2449,3341]]
def a13v1Reserve : Array (Array ℤ) := #[#[6762],#[6762,4997,4153,3261,2449,3360,2548],#[48701,23501,8381,3341,2449,4313,2548,2655,812,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,7560,13764,8400,32725,0,26556,19969,57359,74999,57359,19969,32725,7560,57359,118679,153550,117861,57359,10835,13764,74999,153550,188421,152731,74999,14649,840000,57359,117861,152731,117042,57359,10835,840000,19969,57359,74999,57359,19969,33924,0,28164,10835,12946,10835,34334,0],#[0,0,10835,26710,10856,4532,0,0,43404,110625,137935,109806,41766,3714,10835,110625,201775,246317,200138,108987,11654,26710,137935,246317,290858,244679,136298,25139,840000,109806,200138,244679,198501,108169,10835,840000,41766,108987,136298,108169,40129,3275,0,(-848),11654,23435,10835,3684,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,23435⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,3360,12924,4200,18445,0,12276,22489,69959,90959,69959,22489,18445,3360,69959,141359,179590,140541,69959,6635,12924,90959,179590,217821,178771,90959,13809,840000,69959,140541,178771,139722,69959,6635,840000,22489,69959,90959,69959,22489,19644,0,13884,6635,12106,6635,20054,0],#[0,0,0,0,0,(-1257),0,(-3636),0,0,0,0,0,(-742),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840000,0,0,0,0,0,(-3445),0,23967,0,0,0,1340,0],#[0,0,0,0,0,5210,0,4017,0,0,0,0,0,6911,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840000,0,0,0,0,0,4059,0,3275,0,0,0,7807,0]]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,16630⟩
def g16Rent : Array (Array ℤ) := #[#[0,0,57290,67370,58130,66171,0,60002,77450,131125,152641,131125,77450,66171,57699,131534,209139,247885,208320,131534,60974,67370,152641,247476,286222,246657,152641,68255,840000,131534,208320,247066,207501,131534,60974,840000,77859,131534,153050,131534,77859,67779,0,62428,61384,67370,61384,68598,0],#[0,0,57290,67370,58130,66171,0,60002,77450,131125,152641,131125,77450,66171,57699,131534,209139,247885,208320,131534,60974,67370,152641,247476,286222,246657,152641,68255,840000,131534,208320,247066,207501,131534,60974,840000,77859,131534,153050,131534,77859,67779,0,62428,61384,67370,61384,68598,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,129078⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,64010,48784,65669,155924,0,148116,32739,5019,1228,5837,34376,156742,64010,5019,1228,14668,1228,6656,69741,48784,1228,14668,28108,14668,2866,52125,840000,5837,1228,14668,1228,7475,70560,840000,34376,6656,2866,7475,36014,159579,0,152181,69741,50421,70560,159988,0],#[0,0,22031,16885,23690,83705,0,75898,10920,13440,19729,14259,12557,84524,22031,13440,39889,63409,39889,15077,27763,16885,19729,63409,86929,63409,21367,20226,840000,14259,39889,63409,39889,15896,28581,840000,12557,15077,21367,15896,14195,87360,0,79962,27763,18523,28581,87769,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,20914⟩
def g18Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,51410,37864,53069,138284,0,130476,23499,819,(-1292),1637,25136,139102,51410,819,2068,17188,2068,2456,57141,37864,(-1292),17188,32308,17188,346,41205,840000,1637,2068,17188,2068,3275,57960,840000,25136,2456,346,3275,26774,141939,0,134541,57141,39501,57960,142348,0],#[0,0,15311,11845,16970,71945,0,64138,7560,15120,23089,15939,9197,72764,15311,15120,46609,71809,46609,16757,21043,11845,23089,71809,97009,71809,24727,15186,840000,15939,46609,71809,46609,17576,21861,840000,9197,16757,24727,17576,10835,75600,0,68202,21043,13483,21861,76009,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,18394⟩
def g20Rent : Array (Array ℤ) := #[#[0,0,0,0,0,54579,0,42162,0,0,0,0,0,52596,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840000,0,0,0,0,0,47311,0,37093,0,0,0,44985,0],#[0,0,0,0,0,7892,0,(-2326),0,0,0,0,0,1388,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840000,0,0,0,0,0,0,0,(-8775),0,0,0,0,0]]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,44985⟩
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,15120,0,0,0,0,0,0,0,15120,0,0,0,0,0,0,10869,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,(-3397),2807,(-1717),21768,0,15229,8642,45193,62833,46033,7802,20189,(-3767),46033,106513,141383,106534,45193,(-1701),1598,62833,140543,175414,140564,61993,1273,840000,46033,105694,140564,105715,45193,(-1701),840000,8642,45193,62833,46033,7802,21388,0,17701,(-468),1643,372,23031,0],#[0,0,13278,28783,12930,5766,0,2073,45477,111858,138799,110670,41790,4577,12908,112698,203009,247181,201002,109011,12518,27943,139169,246710,290882,244703,135482,25163,840000,111879,201371,245543,199364,108193,11699,840000,43839,110221,137162,109033,40153,4139,0,2089,13751,25163,12563,4572,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,4572⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,34610,24424,36269,111404,0,103596,13419,819,2068,1637,15056,112222,34610,819,12148,30628,12148,2456,40341,24424,2068,30628,49108,30628,3706,27765,840000,1637,12148,30628,12148,3275,41160,840000,15056,2456,3706,3275,16694,115059,0,107661,40341,26061,41160,115468,0],#[0,0,10271,10165,11930,56825,0,49018,9240,26880,38209,27699,10877,57644,10271,26880,68449,97009,68449,28517,16003,10165,38209,97009,125569,97009,39847,13506,840000,27699,68449,97009,68449,29336,16821,840000,10877,28517,39847,29336,12515,60480,0,53082,16003,11803,16821,60889,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,21754⟩
def g24Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,some a8v0,some a8v1,some a9v0,some a9v1,some a10v0,some a10v1,some a11v0,some a11v1,none,none,some a13v0,some a13v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,none,none,none,none,some g12,none,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[4764292,4784452,4791173,4822211,4799531,4912373,4809611,4897210,4861175,4916121,4805387,676200,4803071,4955170,4984570,5055300,4792402,889980,4796602,5148750,5012367,4945054,4813402,1519560,4799531,4853743,4861175,5060064,4764292,5285748,4764292,5055300,4898420,4851223,4923229,1534680,4764292,4861303,4882246,5231940,4764292,1549800,4764292,5063347,5137591,4889863,4764292,1701000,4809611] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-4202026),(-4388191),(-4437438),(-4386532),(-4194217),0,(-4202025),(-4487502),(-4617283),(-4655093),(-4616464),(-4485865),(-4193399),(-4388191),(-4617283),(-4723132),(-4743712),(-4723132),(-4615645),(-4382460),(-4437438),(-4655093),(-4743712),(-4764292),(-4743712),(-4653456),(-4434096),0,(-4616464),(-4723132),(-4743712),(-4723132),(-4614826),(-4381641),0,(-4485865),(-4615645),(-4653456),(-4614827),(-4484227),(-4190563),0,(-4197961),(-4382460),(-4435800),(-4381642),(-4190153),0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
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
  · exact straightPriceReceipt 420 3 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
theorem allEdges : ∀ i,matched i=true := by
  have pages (j:Fin 7) : everyActualRow fastMatch j=true := by
    fin_cases j
    · exact realSeatPage0
    · exact realSeatPage1
    · exact realSeatPage2
    · exact realSeatPage3
    · exact realSeatPage4
    · exact realSeatPage5
    · exact realSeatPage6
  intro i
  apply List.all_eq_true.mpr
  intro s hs
  have hh:=List.all_eq_true.mp (coveredBySevenActualRows fastMatch pages i) s hs
  have fact:=of_decide_eq_true hh
  apply decide_eq_true
  simpa only [actualTileInvoiceExact book joint honestBookTags i s] using fact
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem income : (∑ i,postedRow i)+(∑ s,postedChair s)-mixedTotalFloor book joint < (420:ℤ)*(57192+1) := by decide +kernel
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice3Terminal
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
end FourDirectNonpreferredPrice3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
def permittedChairs : Array (List Cell) := #[[1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47],[28],[43],[1,5,7,13,35,41,43,47],[4,5,13,20],[48],[6],[1,5,7,13,35,43],[42],[0]]
def seatRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,3,4,0,0,5,0,0,0,0,0,3,0,0,0,0,0,6,0,0,0,7,0,8,0,0,3,0,0,9,0]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[0,1,2,3,4,5,6],[4],[6],[0,1,5,6],[0,1,2],[0],[1],[4,5,6]]
def viewRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,3,4,0,0,2,0,0,0,0,0,3,0,0,0,0,0,5,0,0,0,3,0,2,0,0,3,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,6,0,3,7,0,0,2,0,0,0,0,0,3,0,0,0,0,0,2,0,0,0,3,0,5,0,0,3,0,0,5,0]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 226*((u:ℤ)-3),fun k u => 0+(-226)*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,578,1156,4254,2311,2889,20505],#[0,578,1163,1734,5361,2889,3467],#[0,0,0,0,0,0,0],#[0,578,1156,1734,2311,2889,3467],#[0,578,0,0,0,2889,3467],#[0,0,0,0,0,0,0],#[0,578,1156,1734,2311,2889,3467],#[0,578,1156,1734,2311,2889,3467],#[0,0,0,0,0,0,0],#[0,578,0,0,0,2889,840000],#[0,578,1156,1734,2311,2889,3467],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[15022],#[15022,14445,13867,13289,12711,12133,11556],#[15022,14445,13867,13289,12711,12133,11556,10978,10400,9822,9244,8667,8089],#[17334,16756,16178,15600,15022,14445,13867,13289,12711,12133,11556,10978,10400,9822,9244,8667,8089,7511,6933],#[17597,16757,16179,15601,15023,14445,13867,13289,12711,12134,11556,10978,10400,9822,9245,8667,8089,7511,6933,6356,5778,5200,4622,4045,3467],#[54450,43530,34290,26730,20850,16650,14130,13290,12712,12134,11556,10978,10400,9822,9245,8667,8089,7511,6933,6356,5778,5200,4622,4045,3467,2889,2311,1734,1156,578,0],#[155250,134250,114930,97290,81330,67050,54450,43530,34290,26730,20850,16650,14130,13290,12712,12134,11556,10978,10400,9822,9245,8667,8089,7511,6933,6356,5778,5200,4622,4045,3467,2889,2311,1734,1156,578,0],#[313063,281983,252583,224863,198823,174463,151783,130783,111463,93823,77863,63583,50983,40063,30823,23263,17383,13183,10663,9823,9245,8667,8089,7511,6934,6356,5778,5200,4622,4045,3467,2889,2311,1734,1156,578,0,840,3360,7560,13440,21000,30240],#[531356,490196,450716,412916,376796,342356,309596,278516,249116,221396,195356,170996,148316,127316,107996,90356,74396,60116,47516,36596,27356,19796,13916,9716,7196,6356,5778,5200,4623,4045,3467,2889,2311,1734,1156,578,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[531356,490196,450716,412916,376796,342356,309596,278516,249116,221396,195356,170996,148316,127316,107996,90356,74396,60116,47516,36596,27356,19796,13916,9716,7196,6356,5778,5200,4623,4045,3467,2889,2311,1734,1156,578,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[759467,709907,662027,615827,571307,528467,487307,447827,410027,373907,339467,306707,275627,246227,218507,192467,168107,145427,124427,105107,87467,71507,57227,44627,33707,24467,16907,11027,6827,4307,3467,2889,2311,1734,1156,578,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,124,248,372,496,620,15488],#[0,124,248,372,496,1012,744],#[0,0,0,0,0,0,0],#[0,124,248,372,496,620,744],#[0,80482,0,0,0,620,744],#[0,0,0,0,0,0,0],#[0,124,248,372,496,620,744],#[0,124,248,372,496,620,744],#[0,0,0,0,0,0,0],#[0,124,0,0,0,620,744],#[0,124,248,372,496,620,744],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[2976],#[2976,2852,2728,2604,2480,2356,2232],#[2976,2852,2728,2604,2480,2356,2232,2108,1984,1860,1736,1612,1488],#[2976,2852,2728,2604,2480,2356,2232,2108,1984,1860,1736,1612,1488,1364,1240,1116,992,868,744],#[2976,2852,2728,2604,2480,2356,2232,2108,1984,1860,1736,1612,1488,1364,1240,1116,992,868,744,620,496,372,248,124,0],#[2976,2852,2728,2604,2480,2356,2232,2108,1984,1860,1736,1612,1488,1364,1240,1116,992,868,744,620,496,372,248,124,0,840,3360,7560,13440,21000,30240],#[33216,23976,16416,10536,6336,3816,2976,2852,2728,2604,2480,2356,2232,2108,1984,1860,1736,1612,1488,1364,1240,1116,992,868,744,620,496,372,248,124,0,840,3360,7560,13440,21000,30240],#[123192,103872,86232,70272,55992,43392,32472,23232,15672,9792,5592,3072,2232,2108,1984,1860,1736,1612,1488,1364,1240,1116,992,868,744,620,496,372,248,124,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[273648,244248,216528,190488,166128,143448,122448,103128,85488,69528,55248,42648,31728,22488,14928,9048,4848,2328,1488,1364,1240,1116,992,868,744,620,496,372,248,124,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[485328,445848,408048,371928,337488,304728,273648,244248,216528,190488,166128,143448,122448,103128,85488,69528,55248,42648,31728,22488,14928,9048,4848,2328,1488,1364,1240,1116,992,868,744,620,496,372,248,124,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[756744,707184,659304,613104,568584,525744,484584,445104,407304,371184,336744,303984,272904,243504,215784,189744,165384,142704,121704,102384,84744,68784,54504,41904,30984,21744,14184,8304,4104,1584,744,620,496,372,248,124,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,464,2877,1391,2877,2318,42614],#[0,7475,927,1391,3980,2741,2782],#[0,464,927,1391,1855,2318,2782],#[0,464,0,0,0,2318,2782],#[0,464,2877,1391,4032,2318,42614],#[0,464,0,0,0,2318,2782],#[0,464,927,1391,1855,2318,2782],#[0,464,0,0,0,2318,840000],#[0,464,0,0,0,2318,2782]]
def a5v0Reserve : Array (Array ℤ) := #[#[12517],#[12517,12053,11590,11126,10663,10199,9735],#[12517,12054,11590,11126,10663,10199,9736,9272,8808,8345,7881,7418,6954],#[12517,12054,11590,11127,10663,10199,9736,9272,8809,8345,7881,7418,6954,6491,6027,5563,5100,4636,4173],#[12518,12054,11590,11127,10663,10199,9736,9272,8809,8345,7881,7418,6954,6491,6027,5563,5100,4636,4173,3709,3245,2782,2318,1855,1391],#[37544,25784,17384,12344,10664,10200,9736,9272,8809,8345,7881,7418,6954,6491,6027,5563,5100,4636,4173,3709,3245,2782,2318,1855,1391,927,464,0,1680,6720,15120],#[175882,143962,115402,90202,68362,49882,34762,23002,14602,9562,7882,7418,6954,6491,6027,5563,5100,4636,4173,3709,3245,2782,2318,1855,1391,927,464,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[435180,383100,334380,289020,247020,208380,173100,141180,112620,87420,65580,47100,31980,20220,11820,6780,5100,4636,6316,4926,3246,2782,2318,3998,2608,928,464,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[743662,674782,609262,547102,488302,432862,380782,332062,286702,244702,206062,170782,138862,110302,85102,63262,44782,29662,17902,9502,4462,2782,2318,3998,7184,2144,464,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,238,2338,715,2338,1191,40802],#[0,271,476,1006,953,1191,1429],#[0,238,476,715,953,1191,1429],#[0,238,0,0,0,1191,1429],#[0,238,1182,715,1182,1191,40802],#[0,238,0,0,0,1191,1429],#[0,238,476,715,953,1191,1429],#[0,238,0,0,0,1191,1429],#[0,238,0,0,0,1191,1429]]
def a5v1Reserve : Array (Array ℤ) := #[#[6429],#[6430,6191,5953,5715,5477,5239,5000],#[6430,6192,5954,5715,5477,5239,5001,4763,4524,4286,4048,3810,3572],#[6430,6192,5954,5716,5478,5239,5001,4763,4525,4287,4048,3810,3572,3334,3096,2857,2619,2381,2143],#[6431,6193,5954,5716,5478,5240,5001,4763,4525,4287,4049,3810,3572,3334,3096,2858,2619,2381,2143,1905,1667,1428,1190,952,714],#[20836,12436,7396,5716,5478,5240,5002,4763,4525,4287,4049,3811,3572,3334,3096,2858,2620,2381,2143,1905,1667,1429,1190,952,714,476,238,0,1680,6720,15120],#[140367,111807,86607,64767,46287,31167,19407,11007,5967,4287,4049,3811,3573,3334,3096,2858,2620,2382,2143,1905,1667,1429,1191,952,714,476,238,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[380858,332138,286778,244778,206138,170858,138938,110378,85178,63338,44858,29738,17978,9578,4538,2858,2620,2382,4062,3347,1667,1429,1191,2871,2156,476,238,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[742309,673429,607909,545749,486949,431509,379429,330709,285349,243349,204709,169429,137509,108949,83749,61909,43429,28309,16549,8149,3109,1429,1191,2871,6958,1918,238,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,12124,12500,12600,51334,0,47845,13784,36010,49191,36258,14280,52036,12783,36238,83242,113482,83242,36734,16322,13658,49191,113256,143496,113256,50143,14155,840000,36943,82791,113031,82791,37439,17027,50978,14739,37419,50143,37668,15236,55757,0,840000,17444,14614,17496,56228,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,13440,0,6379,0,0,0,0,0,14155,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-341),0,0,0,0,0,7435,0,840000,0,0,0,6752,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,28435⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,578,1156,1734,2311,2889,30585],#[0,578,1156,1734,2311,2889,3467],#[0,578,1156,0,0,0,0],#[0,578,1156,1734,2311,2889,3467],#[0,2886,1156,2636,2750,2889,3467],#[0,0,0,0,0,0,0],#[0,578,1156,1734,2311,2889,30585]]
def a7v0Reserve : Array (Array ℤ) := #[#[8667],#[8667,8089,7511,6933,6356,5778,5200],#[8667,8089,7511,6934,6356,5778,5200,4622,4045,3467,2889,2311,1734],#[8667,8089,7511,6934,6356,5778,5200,4622,4045,3467,2889,2311,1734,1156,578,0,2520,10080,22680],#[46676,29036,16436,8876,6356,5778,5200,4623,4045,3467,2889,2311,1734,1156,578,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[234705,191865,154065,121305,93585,65889,43209,25569,12969,5409,2889,2311,1734,1156,578,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[597585,524505,456465,393465,335505,282585,234705,191865,154065,121305,93585,65889,43209,25569,12969,5409,2889,2311,1734,1156,578,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,124,248,372,496,620,28088],#[0,124,248,372,496,620,744],#[0,0,0,0,0,124,248],#[0,124,248,372,496,620,744],#[0,4310,496,372,496,3853,744],#[0,0,0,0,0,0,0],#[0,124,248,372,496,620,28088]]
def a7v1Reserve : Array (Array ℤ) := #[#[2108],#[2108,1984,1860,1736,1612,1488,1364],#[2108,1984,1860,1736,1612,1488,1364,1240,1116,992,868,744,620],#[42428,24788,12188,4628,2108,1984,1860,1736,1612,1488,1364,1240,1116,992,868,744,620,496,372],#[232952,190112,152312,119552,91832,64364,41684,24044,11444,3884,1364,1240,1116,992,868,744,620,496,372,248,124,0,2520,10080,22680],#[595088,522008,453968,390968,333008,280088,232208,189368,151568,118808,91088,63620,40940,23300,10700,3140,620,496,372,248,124,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[595088,522008,453968,390968,333008,280088,232208,189368,151568,118808,91088,63620,40940,23300,10700,3140,620,496,372,248,124,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,984,0,530,0,530,0],#[0,530,0,530,0,530,0],#[0,0,0,0,0,0,0],#[0,530,0,530,0,530,0],#[0,(-530),0,0,0,(-530),840000],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[0],#[0,(-530),0,(-530),0,(-530),0],#[1150,(-530),0,(-530),0,(-530),0,(-530),0,(-530),0,(-530),0],#[81790,59950,41470,26350,14590,6190,1150,(-530),0,(-530),0,(-530),0,(-530),0,(-530),0,(-530),0],#[283390,241390,202750,167470,135550,106990,81790,59950,41470,26350,14590,6190,1150,(-530),1150,6190,1150,(-530),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,252,(-196),56,32,(-140),(-248)],#[0,(-87),(-196),56,(-392),(-140),(-588)],#[0,0,0,0,0,0,0],#[0,(-87),(-196),56,(-392),(-140),(-588)],#[0,(-448),0,0,0,(-500),(-588)],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[(-1176)],#[(-1176),(-1428),(-980),(-1232),(-1123),(-1036),(-927)],#[(-1176),(-1088),(-980),(-892),(-784),(-1036),(-588),(-840),(-392),(-644),(-535),(-448),0],#[59304,40824,25704,13944,5544,504,(-1176),(-1088),(-980),(-892),(-784),(-1036),(-588),(-840),(-392),(-644),(-535),(-448),0],#[241332,202692,167412,135492,106932,81732,59892,41412,26292,14532,6132,1092,(-588),(-500),1180,6220,1232,(-448),0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v0Fees : Array (Array ℤ) := #[#[0,579,8954,3679,10751,1535,2114],#[0,0,0,0,0,0,0],#[0,579,8954,3679,10751,1535,2114],#[0,0,0,0,0,0,0],#[0,376,0,0,0,1535,1911]]
def a9v0Reserve : Array (Array ℤ) := #[#[5589],#[5590,5010,2490,1911,1535,4055,3475],#[26705,14105,6545,4025,3446,3070,5590,5010,2490,1911,1535,4055,3475],#[206031,163191,125391,92631,64911,42231,24591,11991,4431,1911,1535,4055,10456,2896,376,0,2520,10080,22680],#[206031,163191,125391,92631,64911,42231,24591,11991,4431,1911,1535,4055,10456,2896,376,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v0 : Market := ⟨9,false,fun i u => ((a9v0Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a9v1Fees : Array (Array ℤ) := #[#[0,975,8294,4471,8771,1471,2447],#[0,0,0,0,0,0,0],#[0,975,8294,4471,8771,1471,2447],#[0,0,0,0,0,0,0],#[0,6769,0,0,0,1471,3991]]
def a9v1Reserve : Array (Array ℤ) := #[#[5941],#[5942,4966,2446,1471,3991,4471,3495],#[5462,5942,4966,2446,1471,3991,4471,3495,975,0,2520,10080,22680],#[26671,14071,6511,3991,1471,3991,11551,9289,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[208111,165271,127471,94711,66991,44311,26671,14071,6511,3991,1471,3991,11551,9289,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000]]
def a9v1 : Market := ⟨9,true,fun i u => ((a9v1Fees[(i.val+1)/9-1]?.getD #[])[u]?).getD 0,fun j u => ((a9v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a10v0Fees : Array (Array ℤ) := #[#[0,1003,2007,4324,6004,7595,8599],#[0,1003,0,0,0,7595,8599],#[0,1003,0,0,0,7595,8599],#[0,1591,0,0,0,7595,840000]]
def a10v0Reserve : Array (Array ℤ) := #[#[17196],#[17197,16193,15190,12873,11193,9601,8598],#[17874,16194,15190,16870,11870,10190,8598,7595,9275,4274,2594,1003,0],#[89915,68075,49595,34475,22715,14315,9275,7595,9275,8311,3271,1591,0,1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a10v0 : Market := ⟨10,false,fun i u => ((a10v0Fees[(i.val+1)/10-1]?.getD #[])[u]?).getD 0,fun j u => ((a10v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a10v1Fees : Array (Array ℤ) := #[#[0,(-1680),(-3360),(-5040),(-3784),(-2104),(-3784)],#[0,1680,0,0,0,(-2104),(-3784)],#[0,13775,0,0,0,(-2104),(-3784)],#[0,(-1680),0,0,0,(-2104),(-3784)]]
def a10v1Reserve : Array (Array ℤ) := #[#[(-7568)],#[(-7568),(-5888),(-4208),(-2528),(-3784),(-5464),(-3784)],#[(-7568),(-5888),(-4208),(-2528),(-3784),(-5464),(-3784),(-2104),(-424),4616,0,(-1680),0],#[56696,38216,23096,11336,2936,(-2104),(-3784),(-2104),(-424),4616,0,(-1680),0,1680,6720,15120,26880,42000,60480],#[241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]]
def a10v1 : Market := ⟨10,true,fun i u => ((a10v1Fees[(i.val+1)/10-1]?.getD #[])[u]?).getD 0,fun j u => ((a10v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,(-166),851,685,2007,1688,33584],#[0,734,568,1586,1419,2437,2271],#[0,1481,851,1727,4599,2437,2271],#[0,1018,851,1869,1703,2437,2413]]
def a11v0Reserve : Array (Array ℤ) := #[#[4541],#[4541,4707,3690,3856,2839,3005,2270],#[4684,4708,3974,4140,3122,3288,2271,2437,1702,1727,851,1018,0],#[153613,107413,69613,40213,19213,6613,2413,2437,1703,1869,851,1018,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,(-316),344,85,592,276,31848],#[0,220,(-96),412,304,812,496],#[0,371,192,412,668,867,496],#[0,507,400,908,592,812,992]]
def a11v1Reserve : Array (Array ℤ) := #[#[991],#[992,1307,800,907,400,716,496],#[1488,1308,1088,1404,896,1003,496,812,592,412,192,371,0],#[152192,105992,68192,38792,17792,5192,992,812,592,908,400,507,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,6720⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,1586,5329,4332,5329,3440,43736],#[0,(-741),6819,4332,7975,1117,3467],#[0,1899,4551,3747,8299,2855,2114]]
def a13v0Reserve : Array (Array ℤ) := #[#[6446],#[6446,4864,1373,2114,1117,3006,3747],#[47474,22274,7154,2114,2855,7895,3747,4551,1899,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,202,2790,2497,2790,1154,40765],#[0,(-293),6813,2497,7062,203,496],#[0,293,3892,2588,4368,789,496]]
def a13v1Reserve : Array (Array ℤ) := #[#[2993],#[2993,2791,203,496,203,2295,2497],#[45856,20656,5536,496,789,4368,2588,3892,293,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,7560,12852,7788,31279,0,28057,19072,56294,74391,56294,19072,31504,7763,56294,118293,153449,118045,56294,10558,13326,73934,152996,188152,152748,74391,13078,840000,56294,117138,152294,116890,56294,10558,29781,18618,56294,73934,56294,18618,33816,0,840000,10766,12852,10570,34058,0],#[0,0,10368,25616,10348,3474,0,295,41586,108924,136976,108676,41090,2998,9663,108470,200585,245697,200089,107974,11713,24728,135612,244790,289901,244293,135573,23736,840000,107314,198274,243386,197778,106818,10558,(-293),38820,106612,134208,106364,38324,2998,0,840000,10107,22149,9663,2786,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,23158⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,10080,18618,10080,23376,0,20614,28315,75503,96845,75274,27858,23376,10289,75506,147471,185873,146994,75049,12398,19100,96394,185422,223823,184945,96394,18167,840000,75283,146092,184494,145616,74826,12176,21892,27416,75057,95943,74829,26959,25242,0,840000,12618,17950,12194,25488,0],#[0,0,0,0,0,5953,0,7144,0,0,0,0,0,5915,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8551,0,0,0,0,0,7910,0,840000,0,0,0,6153,0],#[0,0,0,0,0,8812,0,7144,0,0,0,0,0,5915,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7264,0,0,0,0,0,6623,0,840000,0,0,0,9012,0]]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,31973⟩
def g16Rent : Array (Array ℤ) := #[#[0,0,58486,68566,58910,67028,0,63137,79439,131890,154774,132086,79491,67172,58493,132311,209539,249483,209487,132363,61875,68566,154461,248751,288695,248699,154970,68905,840000,132311,208383,248327,208331,132363,61875,64860,78985,131890,154318,132086,79038,69483,0,840000,61692,68566,61692,69807,0],#[0,0,58486,68566,58910,67028,0,63137,79439,131890,154774,132086,79491,67172,58493,132311,209539,249483,209487,132363,61875,68566,154461,248751,288695,248699,154970,68905,840000,132311,208383,248327,208331,132363,61875,64860,78985,131890,154318,132086,79038,69483,0,840000,61692,68566,61692,69807,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,130287⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,64336,47912,64812,153947,0,150683,32622,4448,829,4696,33118,154874,65447,4902,1505,14945,1505,5398,68986,49747,1280,14945,28385,14945,2232,50244,840000,6058,1505,14945,1505,6554,70141,154718,34479,6759,2683,7008,34976,159497,0,840000,71010,51380,71062,160193,0],#[0,0,22928,16584,23404,82299,0,79035,11374,13440,19901,13688,11870,83226,24039,13894,40737,64257,40737,14390,27578,18419,20352,64257,87777,64257,21304,18916,840000,15050,40737,64257,40737,15546,28733,83070,13231,15751,21755,15999,13728,87849,0,840000,29602,20051,29654,88545,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,20447⟩
def g18Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,51736,36992,52212,136307,0,133043,23382,248,(-1691),496,23878,137234,52847,702,2345,17465,2345,1198,56386,38827,(-1240),17465,32585,17465,(-288),39324,840000,1858,2345,17465,2345,2354,57541,137078,25239,2559,163,2808,25736,141857,0,840000,58410,40460,58462,142553,0],#[0,0,16208,11544,16684,70539,0,67275,8014,15120,23261,15368,8510,71466,17319,15574,47457,72657,47457,16070,20858,13379,23712,72657,97857,72657,24664,13876,840000,16730,47457,72657,47457,17226,22013,71310,9871,17431,25115,17679,10368,76089,0,840000,22882,15011,22934,76785,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,17927⟩
def g20Rent : Array (Array ℤ) := #[#[0,0,0,0,0,87160,0,81558,0,0,0,0,0,87360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,74835,0,0,0,0,0,81225,0,840000,0,0,0,78558,0],#[0,0,0,0,0,3494,0,(-2667),0,0,0,0,0,3724,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-8802),0,0,0,0,0,0,0,840000,0,0,0,0,0]]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,78558⟩
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,15120,0,0,0,0,0,0,0,15120,0,0,0,0,0,0,11588,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,(-4200),709,(-4124),18983,0,15797,6716,44378,62091,44225,6620,19492,(-3753),44682,107121,141894,106721,44586,(-710),1370,61882,141384,176156,140983,62243,1370,840000,44987,106270,141042,105870,44891,(-406),18129,6871,44987,62243,44834,6775,22412,0,840000,203,1906,(-145),22959,0],#[0,0,10621,25486,10658,3688,0,261,41168,108738,136407,108546,40864,2716,10373,108797,201143,245872,200704,108492,12176,24998,135499,244908,289637,244468,135652,23758,840000,107946,199136,243865,198697,107641,11324,565,39295,107318,134531,107127,38991,3608,0,840000,11415,23073,11027,4055,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,4055⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,34936,23552,35412,109427,0,106163,13302,248,1669,496,13798,110354,36047,702,12425,30905,12425,1198,39586,25387,2120,30905,49385,30905,3072,25884,840000,1858,12425,30905,12425,2354,40741,110198,15159,2559,3523,2808,15656,114977,0,840000,41610,27020,41662,115673,0],#[0,0,11168,9864,11644,55419,0,52155,9694,26880,38381,27128,10190,56346,12279,27334,69297,97857,69297,27830,15818,11699,38832,97857,126417,97857,39784,12196,840000,28490,69297,97857,69297,28986,16973,56190,11551,29191,40235,29439,12048,60969,0,840000,17842,13331,17894,61665,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,21287⟩
def g24Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,some a8v0,some a8v1,some a9v0,some a9v1,some a10v0,some a10v1,some a11v0,some a11v1,none,none,some a13v0,some a13v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,none,none,none,none,some g12,none,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[4763354,4783514,4790460,4821718,4798810,4906852,4809118,4895456,4861022,4914027,4804270,676426,4801714,4953612,4989285,5054742,4791740,890658,4795940,5183300,5012720,4941509,4812740,1520238,4798810,4852165,4861022,5057468,4763354,5288957,4763354,5054742,4894920,4851132,4921576,1534002,4763354,4861212,4881820,5230174,4763354,1550478,4763354,5057874,5139991,4889772,4763354,1700322,4809118] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-4200000),(-4387204),(-4437648),(-4386727),(-4195533),0,(-4198797),(-4486958),(-4617192),(-4654831),(-4616944),(-4486462),(-4194606),(-4386093),(-4616738),(-4722194),(-4742774),(-4722194),(-4616242),(-4382554),(-4435812),(-4654380),(-4742774),(-4763354),(-4742774),(-4653427),(-4435316),0,(-4615582),(-4722194),(-4742774),(-4722194),(-4615086),(-4381398),(-4194762),(-4485100),(-4614881),(-4652977),(-4614632),(-4484604),(-4189982),0,0,(-4380530),(-4434179),(-4380477),(-4189286),0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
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
  · exact straightPriceReceipt 420 3 proj false (-226) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
theorem allEdges : ∀ i,matched i=true := by
  have pages (j:Fin 7) : everyActualRow fastMatch j=true := by
    fin_cases j
    · exact realSeatPage0
    · exact realSeatPage1
    · exact realSeatPage2
    · exact realSeatPage3
    · exact realSeatPage4
    · exact realSeatPage5
    · exact realSeatPage6
  intro i
  apply List.all_eq_true.mpr
  intro s hs
  have hh:=List.all_eq_true.mp (coveredBySevenActualRows fastMatch pages i) s hs
  have fact:=of_decide_eq_true hh
  apply decide_eq_true
  simpa only [actualTileInvoiceExact book joint honestBookTags i s] using fact
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem income : (∑ i,postedRow i)+(∑ s,postedChair s)-mixedTotalFloor book joint < (420:ℤ)*(57192+1) := by decide +kernel
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace FourDirectNonpreferredPrice4Terminal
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
end FourDirectNonpreferredPrice4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages GridPrices
namespace SevenNewNonpreferred
def fourAdmission (p:ℕ) (i s:SevenNearOriginalMessages.Cell) : Bool :=
  if p=1 then inRegion 1 i s else inRegion 2 i s && decide (
    (i=11 → s=if p=2 then (44:SevenNearOriginalMessages.Cell) else 28) ∧
    (i=17 → if p=2 then s∈([35,43]:List SevenNearOriginalMessages.Cell) else if p=3 then s=35 else s=43))
theorem admit1 : ∀ i:SevenNearOriginalMessages.Cell,(List.finRange 49).all (fun s =>
    !(fourAdmission 1 i s) || decide (s∈FourDirectNonpreferredPrice1Terminal.allowed i))=true := by
  apply coveredBySevenActualRows (fun i => (List.finRange 49).all (fun s =>
    !(fourAdmission 1 i s) || decide (s∈FourDirectNonpreferredPrice1Terminal.allowed i)))
  intro p
  fin_cases p <;> decide +kernel
theorem direct1 (q:Equiv.Perm SevenNearOriginalMessages.Cell) (held:∀i,fourAdmission 1 i (q i)=true) : trueScore q≤57192 := by
  apply FourDirectNonpreferredPrice1Terminal.capOnEveryMatchingGrid q
  intro i
  have v:=List.all_eq_true.mp (admit1 i) (q i) (List.mem_finRange _)
  simpa only [held i,Bool.not_true,Bool.false_or,decide_eq_true_eq] using v
theorem admit2 : ∀ i:SevenNearOriginalMessages.Cell,(List.finRange 49).all (fun s =>
    !(fourAdmission 2 i s) || decide (s∈FourDirectNonpreferredPrice2Terminal.allowed i))=true := by
  apply coveredBySevenActualRows (fun i => (List.finRange 49).all (fun s =>
    !(fourAdmission 2 i s) || decide (s∈FourDirectNonpreferredPrice2Terminal.allowed i)))
  intro p
  fin_cases p <;> decide +kernel
theorem direct2 (q:Equiv.Perm SevenNearOriginalMessages.Cell) (held:∀i,fourAdmission 2 i (q i)=true) : trueScore q≤57192 := by
  apply FourDirectNonpreferredPrice2Terminal.capOnEveryMatchingGrid q
  intro i
  have v:=List.all_eq_true.mp (admit2 i) (q i) (List.mem_finRange _)
  simpa only [held i,Bool.not_true,Bool.false_or,decide_eq_true_eq] using v
theorem admit3 : ∀ i:SevenNearOriginalMessages.Cell,(List.finRange 49).all (fun s =>
    !(fourAdmission 3 i s) || decide (s∈FourDirectNonpreferredPrice3Terminal.allowed i))=true := by
  apply coveredBySevenActualRows (fun i => (List.finRange 49).all (fun s =>
    !(fourAdmission 3 i s) || decide (s∈FourDirectNonpreferredPrice3Terminal.allowed i)))
  intro p
  fin_cases p <;> decide +kernel
theorem direct3 (q:Equiv.Perm SevenNearOriginalMessages.Cell) (held:∀i,fourAdmission 3 i (q i)=true) : trueScore q≤57192 := by
  apply FourDirectNonpreferredPrice3Terminal.capOnEveryMatchingGrid q
  intro i
  have v:=List.all_eq_true.mp (admit3 i) (q i) (List.mem_finRange _)
  simpa only [held i,Bool.not_true,Bool.false_or,decide_eq_true_eq] using v
theorem admit4 : ∀ i:SevenNearOriginalMessages.Cell,(List.finRange 49).all (fun s =>
    !(fourAdmission 4 i s) || decide (s∈FourDirectNonpreferredPrice4Terminal.allowed i))=true := by
  apply coveredBySevenActualRows (fun i => (List.finRange 49).all (fun s =>
    !(fourAdmission 4 i s) || decide (s∈FourDirectNonpreferredPrice4Terminal.allowed i)))
  intro p
  fin_cases p <;> decide +kernel
theorem direct4 (q:Equiv.Perm SevenNearOriginalMessages.Cell) (held:∀i,fourAdmission 4 i (q i)=true) : trueScore q≤57192 := by
  apply FourDirectNonpreferredPrice4Terminal.capOnEveryMatchingGrid q
  intro i
  have v:=List.all_eq_true.mp (admit4 i) (q i) (List.mem_finRange _)
  simpa only [held i,Bool.not_true,Bool.false_or,decide_eq_true_eq] using v
theorem finalFourDirect : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  apply registeredSecondChildFromTheTwoPhysicalCases
  · intro q h
    exact direct1 q (fun i=>by simpa [fourAdmission] using h i)
  · intro q h
    have a:=h (11:SevenNearOriginalMessages.Cell)
    have b:=h (17:SevenNearOriginalMessages.Cell)
    have fa : q 11∈([28,44]:List SevenNearOriginalMessages.Cell) := by
      exact (of_decide_eq_true a).2.2.2.2.2.2.2.2.2.2.1 rfl
    have fb : q 17∈([35,43]:List SevenNearOriginalMessages.Cell) := by
      exact (of_decide_eq_true b).2.2.2.2.2.2.2.2.2.2.2 rfl
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at fa
    rcases fa with h28|h44
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at fb
      rcases fb with h35|h43
      · apply direct3 q
        intro i
        simp only [fourAdmission,show (3:ℕ)≠1 by decide,show (3:ℕ)≠2 by decide,if_false,if_pos rfl,h i,Bool.true_and,decide_eq_true_eq]
        exact ⟨fun e => e.symm ▸ h28,fun e => e.symm ▸ h35⟩
      · apply direct4 q
        intro i
        simp only [fourAdmission,show (4:ℕ)≠1 by decide,show (4:ℕ)≠2 by decide,show (4:ℕ)≠3 by decide,if_false,h i,Bool.true_and,decide_eq_true_eq]
        exact ⟨fun e => e.symm ▸ h28,fun e => e.symm ▸ h43⟩
    · apply direct2 q
      intro i
      simp only [fourAdmission,show (2:ℕ)≠1 by decide,if_false,if_pos rfl,h i,Bool.true_and,decide_eq_true_eq]
      exact ⟨fun e => e.symm ▸ h44,fun e => e.symm ▸ fb⟩
end SevenNewNonpreferred

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := SevenNewNonpreferred.finalFourDirect
