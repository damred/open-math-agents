import OMAReductions.R_Erdos128_erdos_128_R4
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse halves from ranks in an independent reservoir

In the low-minimum-degree case, split by the maximum size of an induced bipartite set.
In the larger-set residual, every admissible reservoir satisfies a common quantile test
and a sharp lower bound for the gain from degree dispersion.
-/

-- Credit: @damred. Extends @faddat’s merged R4 (#244605).
-- Derives a common quantile and sharp Gini pressure for independent reservoirs.

namespace SparseHalfDispersion

open Finset
variable {V : Type} [DecidableEq V]

private lemma exists_cheapest (B : Finset V) (d : V → ℤ) (k : ℕ)
    (hk : k ≤ B.card) (hpos : 0 < k) :
    ∃ (S : Finset V) (q : ℤ), S ⊆ B ∧ S.card = k ∧
        (∀ x ∈ S, d x ≤ q) ∧ (∀ y ∈ B, y ∉ S → q ≤ d y) := by
  obtain ⟨U, hUB, hUk⟩ := Finset.exists_subset_card_eq hk
  have hn : (B.powersetCard k).Nonempty := ⟨U, mem_powersetCard.mpr ⟨hUB,hUk⟩⟩
  obtain ⟨S,hS,hmin⟩ := (B.powersetCard k).exists_min_image (fun F => ∑ x ∈ F, d x) hn
  obtain ⟨hSB,hSk⟩ := mem_powersetCard.mp hS
  have hspos : S.Nonempty := card_pos.mp (by simpa [hSk] using hpos)
  obtain ⟨z,hz,hmax⟩ := S.exists_max_image d hspos
  refine ⟨S,d z,hSB,hSk,hmax,?_⟩
  intro y hy hyn
  have hye : y ∉ S.erase z := fun h => hyn (mem_of_mem_erase h)
  have hc : (insert y (S.erase z)).card = k := by
    rw [card_insert_of_notMem hye,card_erase_of_mem hz,hSk]
    omega
  have hu : insert y (S.erase z) ⊆ B := insert_subset hy ((erase_subset _ _).trans hSB)
  have hm := hmin (insert y (S.erase z)) (mem_powersetCard.mpr ⟨hu,hc⟩)
  rw [sum_insert hye] at hm
  have hsum := Finset.sum_erase_add S d hz
  linarith only [hm,hsum]

private lemma variation_bound (B : Finset V) (d : V → ℤ) (q : ℤ) :
    (∑ x ∈ B, ∑ y ∈ B, max (d x-d y) 0) ≤ ((B.card:ℤ)-1) *
      ((∑ x ∈ B, max (d x-q) 0) + (∑ x ∈ B, max (q-d x) 0)) := by
  let p := fun x => max (d x-q) 0
  let l := fun x => max (q-d x) 0
  have one (x : V) (hx : x ∈ B) :
      (∑ y ∈ B, max (d x-d y) 0) + (p x+l x) ≤ (B.card:ℤ)*p x + ∑ y ∈ B,l y := by
    have hh (y : V) : max (d x-d y) 0 + (if y=x then p x+l x else 0) ≤ p x+l y := by
      by_cases he : y=x
      · subst y; simp
      · rw [if_neg he,add_zero]
        exact max_le (by dsimp only [p,l]; linarith [le_max_left (d x-q) 0,le_max_left (q-d y) 0])
          (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have sm := Finset.sum_le_sum (s:=B) (fun y _ => hh y)
    simpa [sum_add_distrib,hx] using sm
  have total := Finset.sum_le_sum (s:=B) one
  simp only [sum_add_distrib,←Finset.mul_sum,sum_const,nsmul_eq_mul] at total
  change _ ≤ ((B.card:ℤ)-1)*((∑ x ∈ B,p x)+(∑ x ∈ B,l x))
  linarith only [total]

/-- Sharp rank-dispersion estimate and a common exact threshold for every competing selection. -/
theorem rank_certificate (B : Finset V) (d : V → ℤ) (k : ℕ)
    (hpos : 0 < k) (hlt : k < B.card) :
    ∃ (S : Finset V) (q : ℤ), S ⊆ B ∧ S.card = k ∧
      (∀ T ⊆ B, (∑ x ∈ S,d x) + (T.card:ℤ)*q ≤ (∑ x ∈ T,d x) + (k:ℤ)*q) ∧
      ((min k (B.card-k):ℕ):ℤ) * (∑ x ∈ B,∑ y ∈ B,max (d x-d y) 0) ≤
        ((B.card:ℤ)-1) * ((k:ℤ)*(∑ x ∈ B,d x)-(B.card:ℤ)*(∑ x ∈ S,d x)) := by
  obtain ⟨S,q,hSB,hSk,hs,hu⟩ := exists_cheapest B d k hlt.le hpos
  let p := fun x => max (d x-q) 0
  let l := fun x => max (q-d x) 0
  have dl (x : V) : d x=q+p x-l x := by dsimp [p,l]; omega
  have form (T : Finset V) : (∑ x ∈ T,d x) = (T.card:ℤ)*q+(∑ x ∈ T,p x)-(∑ x ∈ T,l x) := by
    calc
      _ = ∑ x ∈ T,(q+p x-l x) := sum_congr rfl fun x _ => dl x
      _ = _ := by simp [sum_sub_distrib,sum_add_distrib]
  have sp0 : (∑ x ∈ S,p x)=0 := sum_eq_zero fun x hx => max_eq_right (sub_nonpos.mpr (hs x hx))
  have sl : (∑ x ∈ S,l x)=∑ x ∈ B,l x := by
    apply sum_subset hSB
    intro x hB hnot
    exact max_eq_right (sub_nonpos.mpr (hu x hB hnot))
  have fs := form S
  rw [sp0,add_zero,sl,hSk] at fs
  refine ⟨S,q,hSB,hSk,?_,?_⟩
  · intro T hTB
    have pt : 0 ≤ ∑ x ∈ T,p x := sum_nonneg fun x _ => le_max_right _ _
    have lt : (∑ x ∈ T,l x) ≤ ∑ x ∈ B,l x :=
      sum_le_sum_of_subset_of_nonneg hTB (fun x _ _ => le_max_right _ _)
    linarith only [fs,form T,pt,lt]
  · let m : ℤ := ((min k (B.card-k):ℕ):ℤ)
    have hm : 0 ≤ m := by dsimp [m]; positivity
    have hmk : m ≤ (k:ℤ) := by dsimp only [m]; exact_mod_cast min_le_left k (B.card-k)
    have hmc : m ≤ (B.card:ℤ)-k := by
      have h := min_le_right k (B.card-k)
      have hc : ((min k (B.card-k):ℕ):ℤ) ≤ ((B.card-k:ℕ):ℤ) := by exact_mod_cast h
      rw [Nat.cast_sub hlt.le] at hc
      exact hc
    have sc0 : 0 ≤ (B.card:ℤ)-1 := by
      have hb : (1:ℤ) ≤ B.card := by exact_mod_cast (show 1 ≤ B.card from by omega)
      exact sub_nonneg.mpr hb
    have up : 0 ≤ ∑ x ∈ B,p x := sum_nonneg fun _ _ => le_max_right _ _
    have low : 0 ≤ ∑ x ∈ B,l x := sum_nonneg fun _ _ => le_max_right _ _
    have comb : m*((∑ x ∈ B,p x)+(∑ x ∈ B,l x)) ≤
        (k:ℤ)*(∑ x ∈ B,p x)+((B.card:ℤ)-k)*(∑ x ∈ B,l x) := by
      rw [mul_add];exact add_le_add (mul_le_mul_of_nonneg_right hmk up) (mul_le_mul_of_nonneg_right hmc low)
    have vb := mul_le_mul_of_nonneg_left (variation_bound B d q) hm
    change m*_ ≤ _
    calc
      _ ≤ m*(((B.card:ℤ)-1)*((∑ x ∈ B,p x)+(∑ x ∈ B,l x))) := vb
      _ = ((B.card:ℤ)-1)*(m*((∑ x ∈ B,p x)+(∑ x ∈ B,l x))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left comb sc0
      _ = _ := by rw [form B,fs]; ring

end SparseHalfDispersion
namespace OMA.R_Erdos128_erdos_128_R4_H2_R1
open Finset SimpleGraph
open scoped Classical
private lemma fail_rank {V : Type} [Fintype V] (G : SimpleGraph V)
    (bad : ∀ S : Set V, 2*S.ncard+1 ≥ Fintype.card V →
      50*(G.induce S).edgeSet.ncard > Fintype.card V ^ 2) :
    ∀ (A B : Finset V), Disjoint A B → G.IsIndepSet (A : Set V) →
    G.IsIndepSet (B : Set V) → ∀ k : ℕ, 0 < k → k < B.card →
    Fintype.card V ≤ 2*(A.card+k)+1 →
    let d : V → ℤ := fun v => ((A.filter (G.Adj v)).card:ℤ)
    let b : ℤ := B.card
    let n : ℤ := Fintype.card V
    (∃ q : ℤ, ∀ T ⊆ B, n^2 + 50*(T.card:ℤ)*q <
      50*((∑ v ∈ T,d v)+(k:ℤ)*q)) ∧
    n^2*b*(b-1) + 50*((min k (B.card-k):ℕ):ℤ)*(∑ x ∈ B,∑ y ∈ B,max (d x-d y) 0) <
      50*(k:ℤ)*(b-1)*(∑ v ∈ B,d v) := by
  classical
  intro A B hdis hA hB k hk hkb hsize
  let d : V → ℤ := fun v => ((A.filter (G.Adj v)).card:ℤ)
  obtain ⟨S,q,hSB,hSk,hq,hvar⟩ := SparseHalfDispersion.rank_certificate B d k hk hkb
  have hAS := hdis.mono_right hSB
  have hi {T : Finset V} (h : G.IsIndepSet (T : Set V)) : ∀ x ∈ T,∀ y ∈ T, ¬ G.Adj x y := by
    intro x hx y hy
    by_cases he : x=y
    · subst y;exact G.loopless.irrefl x
    · exact h hx hy he
  have hIS : ∀ x ∈ S,∀ y ∈ S,¬ G.Adj x y := fun x hx y hy => hi hB x (hSB hx) y (hSB hy)
  have nointernal : (∑ z ∈ S,#(S.filter (G.Adj z)))=0 := by
    apply Finset.sum_eq_zero
    intro z hz
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    exact hIS z hz
  have count := OMA.R_Erdos128_erdos_128_R4.two_mul_induce_edgeSet_ncard G (A∪S)
  rw [OMA.R_Erdos128_erdos_128_R4.sum_adj_union_indep G hAS (hi hA),nointernal,add_zero] at count
  have ecount : (G.induce ((A∪S:Finset V):Set V)).edgeSet.ncard =
      ∑ z ∈ S,#(A.filter (G.Adj z)) := by omega
  have span : 2*(((A∪S:Finset V):Set V)).ncard+1 ≥ Fintype.card V := by
    rwa [Set.ncard_coe_finset,Finset.card_union_of_disjoint hAS,hSk]
  have expensive := bad ((A∪S:Finset V):Set V) span
  rw [ecount] at expensive
  have ie : (Fintype.card V:ℤ)^2 < 50*(∑ z ∈ S,d z) := by
    dsimp only [d];exact_mod_cast expensive
  change (∃ p : ℤ,∀ T ⊆ B, (Fintype.card V:ℤ)^2 + 50*(T.card:ℤ)*p <
      50*((∑ v ∈ T,d v)+(k:ℤ)*p)) ∧ _
  constructor
  · refine ⟨q,?_⟩
    intro T hTB
    linarith only [ie,hq T hTB]
  · have bp : 0 < (B.card:ℤ) := by exact_mod_cast (show 0<B.card from by omega)
    have bp1 : 0 < (B.card:ℤ)-1 := by omega
    have big := mul_lt_mul_of_pos_right ie (mul_pos bp bp1)
    change (Fintype.card V:ℤ)^2*(B.card:ℤ)*((B.card:ℤ)-1) +
        50*((min k (B.card-k):ℕ):ℤ)*(∑ x ∈ B,∑ y ∈ B,max (d x-d y) 0) <
        50*(k:ℤ)*((B.card:ℤ)-1)*(∑ v ∈ B,d v)
    nlinarith only [big,hvar]

/-- Residual with no induced bipartite set larger than half the vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let I := fun A : Finset V => G.IsIndepSet (A : Set V)
    G.CliqueFree 3 → Even n →
    (∀ R : Finset V, R.card < n → ∃ S : Finset V, S ⊆ R ∧ 2*S.card+1 ≥ R.card ∧
      50*(G.induce (S : Set V)).edgeSet.ncard ≤ R.card^2) →
    (∀ u v : V, u ≠ v → ¬G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
    (∀ A : Set V, G.IsIndepSet A → 5*A.ncard < 2*n) →
    (∀ A : Finset V, A.Nonempty → I A →
      23*A.card+2*n < 25*({x : V | ∃ y ∈ A, G.Adj y x} : Set V).ncard) →
    (∃ v : V, 3*(G.neighborSet v).ncard ≤ n) →
    ¬(∃ A B : Finset V, Disjoint A B ∧ I A ∧ I B ∧ n < 2*(A.card+B.card)) →
    ∃ S : Set V, 2*S.ncard+1 ≥ n ∧ 50*(G.induce S).edgeSet.ncard ≤ n^2

/-- Residual with a larger bipartite set but every independent reservoir resistant to rank selection. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let I := fun A : Finset V => G.IsIndepSet (A : Set V)
    G.CliqueFree 3 → Even n →
    (∀ R : Finset V, R.card < n → ∃ S : Finset V, S ⊆ R ∧ 2*S.card+1 ≥ R.card ∧
      50*(G.induce (S : Set V)).edgeSet.ncard ≤ R.card^2) →
    (∀ u v : V, u ≠ v → ¬G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
    (∀ A : Set V, G.IsIndepSet A → 5*A.ncard < 2*n) →
    (∀ A : Finset V, A.Nonempty → I A →
      23*A.card+2*n < 25*({x : V | ∃ y ∈ A, G.Adj y x} : Set V).ncard) →
    (∃ v : V, 3*(G.neighborSet v).ncard ≤ n) →
    (∃ A B : Finset V, Disjoint A B ∧ I A ∧ I B ∧ n < 2*(A.card+B.card)) →
    (∀ A B : Finset V, Disjoint A B → I A → I B → ∀ k : ℕ, 0 < k → k < B.card →
    n ≤ 2*(A.card+k)+1 →
    let d : V → ℤ := fun v => ((A.filter (G.Adj v)).card:ℤ)
    let b : ℤ := B.card
    let n : ℤ := n
    (∃ q : ℤ, ∀ T ⊆ B, n^2 + 50*(T.card:ℤ)*q <
      50*((∑ v ∈ T,d v)+(k:ℤ)*q)) ∧
    n^2*b*(b-1) + 50*((min k (B.card-k):ℕ):ℤ)*(∑ x ∈ B,∑ y ∈ B,max (d x-d y) 0) <
      50*(k:ℤ)*(b-1)*(∑ v ∈ B,d v)) →
    ∃ S : Set V, 2*S.ncard+1 ≥ n ∧ 50*(G.induce S).edgeSet.ncard ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R4.H2 := by
  classical
  intro small large V _ G ht he hmin hmax hcap hexp hlo bad
  by_cases h : ∃ A B : Finset V, Disjoint A B ∧ G.IsIndepSet (A : Set V) ∧
      G.IsIndepSet (B : Set V) ∧ Fintype.card V < 2*(A.card+B.card)
  · obtain ⟨S,hs,hb⟩ := large V G ht he hmin hmax hcap hexp hlo h (fail_rank G bad)
    exact (not_lt_of_ge hb) (bad S hs)
  · obtain ⟨S,hs,hb⟩ := small V G ht he hmin hmax hcap hexp hlo h
    exact (not_lt_of_ge hb) (bad S hs)
end OMA.R_Erdos128_erdos_128_R4_H2_R1
