import OMAStatements.S_mo_322075

/-!
# A 3-connected graph that is not locally nonplanar

Source: https://mathoverflow.net/questions/322075
Statement: https://github.com/lefttosolve2/open-math-agents/pull/165046

Take the complete bipartite graph with parts of size 3 and 64.
In any plane rotation system of a 2-connected spanning subgraph,
every missing edge joining two cofacial vertices needs a face longer
than four. Euler's formula bounds the number of darts on those faces,
but there are too many missing edges on the larger side.
-/

open OMA.S_mo_322075 SimpleGraph Finset
open scoped Classical
noncomputable section
namespace FaceCount

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}

def cross (L : Finset V) : SimpleGraph V where
  Adj u v := u ∈ L ∧ v ∉ L ∨ u ∉ L ∧ v ∈ L
  symm := ⟨by intro u v; tauto⟩
  loopless := ⟨by intro u; tauto⟩

lemma conn (L : Finset V) (hl : L.card = 3) (hr : Lᶜ.card = 64) :
    IsKConnected 3 (cross L) := by
  constructor
  · rw [card_compl] at hr; omega
  intro X hx
  obtain ⟨l, hL, hlx⟩ := exists_mem_notMem_of_card_lt_card (show X.card < L.card by omega)
  obtain ⟨r, hR, hrx⟩ := exists_mem_notMem_of_card_lt_card (show X.card < Lᶜ.card by omega)
  rw [mem_compl] at hR
  let S := (X : Set V)ᶜ
  let a : S := ⟨l, hlx⟩
  let b : S := ⟨r, hrx⟩
  let G := (cross L).induce S
  have ab : G.Adj a b := Or.inl ⟨hL,hR⟩
  have reach (x : S) : G.Reachable a x := by
    by_cases h : x.val ∈ L
    · exact ab.reachable.trans (show G.Adj b x from Or.inr ⟨hR,h⟩).reachable
    · exact (show G.Adj a x from Or.inl ⟨hL,h⟩).reachable
  let : Nonempty S := ⟨a⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

variable [DecidableRel H.Adj]

lemma deg (hc : IsKConnected 2 H) (v : V) : 2 ≤ H.degree v := by
  by_contra! h
  let X := H.neighborFinset v
  have hx : X.card < 2 := by simpa [X] using h
  have ht := hc.1
  have hnon : 1 < Xᶜ.card := by rw [card_compl]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hnon
  let S := (X : Set V)ᶜ
  let : Nontrivial S :=
    ⟨⟨⟨a, mem_compl.mp ha⟩, ⟨b, mem_compl.mp hb⟩, fun h => hab (congrArg Subtype.val h)⟩⟩
  have hv : v ∈ S := by change v ∉ H.neighborFinset v; simp
  obtain ⟨w, hw⟩ := (hc.2 X hx).preconnected.exists_adj_of_nontrivial (⟨v,hv⟩ : S)
  exact w.property ((H.mem_neighborFinset _ _).mpr (induce_adj.mp hw))

variable (ρ : RotationSystem H)

lemma turns (hc : IsKConnected 2 H) (d : H.Dart) :
    (ρ.facePerm d).fst = d.snd ∧ (ρ.facePerm d).snd ≠ d.fst := by
  have fst : (ρ.facePerm d).fst = d.snd := ρ.fst_rot d.symm
  refine ⟨fst, fun eq => ?_⟩
  have hfix : ρ.rot d.symm = d.symm := Dart.ext _ _ (Prod.ext fst eq)
  have hc' := deg hc d.snd
  rw [← H.card_neighborFinset_eq_degree] at hc'
  obtain ⟨a, ha, b, hb, hne⟩ := one_lt_card.mp hc'
  have aux (w : V) (hw : w ∈ H.neighborFinset d.snd) : d.fst = w := by
    let e : H.Dart := ⟨(d.snd,w), (H.mem_neighborFinset _ _).mp hw⟩
    exact congrArg (fun t : H.Dart => t.snd) ((ρ.sameCycle d.symm e rfl).eq_of_left hfix)
  exact hne ((aux a ha).symm.trans (aux b hb))

abbrev Face := Quotient (Equiv.Perm.SameCycle.setoid ρ.facePerm)

def face (d : H.Dart) : Face ρ :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid ρ.facePerm) d

def border (f : Face ρ) : Finset H.Dart :=
  univ.filter (fun d => face ρ d = f)

omit [DecidableEq V] in
lemma on_border (d e : H.Dart) (h : ρ.facePerm.SameCycle d e) :
    e ∈ border ρ (face ρ d) :=
  mem_filter.mpr ⟨mem_univ _, (Quotient.sound h).symm⟩

/-- The previous dart and the next two darts, together with a given dart,
have distinct tails. Two turns return to the same part, not to the same vertex. -/
lemma four (L : Finset V) (hs : H ≤ cross L) (hc : IsKConnected 2 H) (d : H.Dart) :
    4 ≤ (border ρ (face ρ d)).card ∧
    ∀ e : H.Dart, ρ.facePerm.SameCycle d e → (cross L).Adj d.fst e.fst →
      ¬ H.Adj d.fst e.fst → 5 ≤ (border ρ (face ρ d)).card := by
  let a := ρ.facePerm.symm d
  let b := ρ.facePerm d
  let c := ρ.facePerm b
  have ha : ρ.facePerm a = d := ρ.facePerm.apply_symm_apply d
  have ta := turns ρ hc a
  rw [ha] at ta
  have tb : b.fst = d.snd ∧ b.snd ≠ d.fst := turns ρ hc d
  have tc : c.fst = b.snd ∧ c.snd ≠ b.fst := turns ρ hc b
  have ad : H.Adj a.fst d.fst := ta.1.symm ▸ (show H.Adj a.fst a.snd from a.adj)
  have db : H.Adj d.fst b.fst := by rw [tb.1]; exact d.adj
  have bc : H.Adj b.fst c.fst := by rw [tc.1]; exact b.adj
  have side : d.fst ∈ L ↔ c.fst ∈ L := by
    have h := hs db
    have h' := hs bc
    change d.fst ∈ L ∧ b.fst ∉ L ∨ d.fst ∉ L ∧ b.fst ∈ L at h
    change b.fst ∈ L ∧ c.fst ∉ L ∨ b.fst ∉ L ∧ c.fst ∈ L at h'
    tauto
  have ab : a.fst ≠ b.fst := by rw [tb.1]; exact ta.2.symm
  have ac : a.fst ≠ c.fst := by
    have hh := hs ad
    change a.fst ∈ L ∧ d.fst ∉ L ∨ a.fst ∉ L ∧ d.fst ∈ L at hh
    intro he
    rw [he] at hh
    tauto
  have dc : d.fst ≠ c.fst := by rw [tc.1]; exact tb.2.symm
  have ne (s t : H.Dart) (h : s.fst ≠ t.fst) : s ≠ t := fun e => h (e ▸ rfl)
  let A : Finset H.Dart := {a,d,b,c}
  have hcard : A.card = 4 := by
    have h1 := ne a d ad.ne
    have h2 := ne a b ab
    have h3 := ne a c ac
    have h4 := ne d b db.ne
    have h5 := ne d c dc
    have h6 := ne b c bc.ne
    simp [A,h1,h2,h3,h4,h5,h6]
  have sub : A ⊆ border ρ (face ρ d) := by
    have refl := Equiv.Perm.SameCycle.refl ρ.facePerm d
    have h1 := on_border ρ d a (Equiv.Perm.sameCycle_symm_apply_right.mpr refl)
    have h2 := on_border ρ d d refl
    have h3 := on_border ρ d b (Equiv.Perm.sameCycle_apply_right.mpr refl)
    have h4 := on_border ρ d c
      (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr refl))
    exact insert_subset h1 (insert_subset h2 (insert_subset h3 (singleton_subset_iff.mpr h4)))
  refine ⟨hcard ▸ card_le_card sub, ?_⟩
  intro e he hx hy
  have hn : e ∉ A := by
    simp only [A, mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact hy ad.symm
    · exact hx.ne rfl
    · exact hy db
    · change d.fst ∈ L ∧ c.fst ∉ L ∨ d.fst ∉ L ∧ c.fst ∈ L at hx
      tauto
  have hb := card_le_card (insert_subset (on_border ρ d e he) sub)
  rwa [card_insert_of_notMem hn, hcard] at hb

/-- Tails of darts on faces of length at least five. -/
def exceptional : Finset V :=
  ((univ.filter (fun f : Face ρ => 5 ≤ (border ρ f).card)).biUnion
    (border ρ)).image fun d => d.fst

/-- Each face of length m ≥ 5 uses at least m/5 of the total excess
over quadrangular faces. Count darts, without assuming simple face boundaries. -/
lemma excess (L : Finset V) (hs : H ≤ cross L) (hc : IsKConnected 2 H) :
    (exceptional ρ).card + 20 * ρ.numFaces ≤ 10 * H.edgeFinset.card := by
  let m (f : Face ρ) := (border ρ f).card
  have total : ∑ f, m f = 2 * H.edgeFinset.card := by
    rw [← H.dart_card_eq_twice_card_edges, ← card_univ]
    exact (card_eq_sum_card_fiberwise (f := face ρ) (s := univ) (t := univ)
      (by intro a _; exact mem_univ _)).symm
  have lo (f : Face ρ) : 4 ≤ m f := by
    obtain ⟨d,rfl⟩ := Quotient.exists_rep f
    exact (four ρ L hs hc d).1
  have bnd : (exceptional ρ).card ≤ ∑ f, if 5 ≤ m f then m f else 0 := by
    rw [← sum_filter]
    exact card_image_le.trans card_biUnion_le
  have localBound : ∑ f, ((if 5 ≤ m f then m f else 0) + 20) ≤ ∑ f, 5 * m f := by
    refine sum_le_sum ?_
    intro f _
    have := lo f
    split <;> omega
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum, total] at localBound
  have num : ρ.numFaces = Fintype.card (Face ρ) := Nat.card_eq_fintype_card
  omega

lemma impossible (L : Finset V) (hl : L.card = 3) (hr : Lᶜ.card = 64)
    (hs : H ≤ cross L) (hc : IsKConnected 2 H) (hp : ρ.IsPlanar)
    (hco : ∀ u v, (cross L).Adj u v → ¬ H.Adj u v → ρ.Cofacial u v) : False := by
  have bip : H.IsBipartiteWith (Lᶜ : Finset V) L := by
    constructor
    · exact Set.disjoint_left.mpr fun _ h h' => mem_compl.mp h h'
    intro x y h
    simp only [mem_coe, mem_compl]
    exact Or.symm (hs h)
  have hand := H.isBipartiteWith_sum_degrees_eq_card_edges bip
  have lower : (∑ _v ∈ Lᶜ, 2 : ℕ) ≤ ∑ v ∈ Lᶜ, H.degree v :=
    sum_le_sum fun v _ => deg hc v
  rw [hand, sum_const, hr, smul_eq_mul] at lower
  have full (v : V) (hv : v ∈ Lᶜ) (hex : v ∉ exceptional ρ) : 3 ≤ H.degree v := by
    rw [← hl, ← H.card_neighborFinset_eq_degree]
    apply card_le_card
    intro w hw
    rw [mem_neighborFinset]
    by_contra hn
    have hg : (cross L).Adj v w := Or.inr ⟨mem_compl.mp hv, hw⟩
    obtain ⟨d,e, rfl,rfl, he⟩ := hco v w hg hn
    have big := (four ρ L hs hc d).2 e he hg hn
    exact hex (mem_image.mpr ⟨d,mem_biUnion.mpr ⟨face ρ d,
      mem_filter.mpr ⟨mem_univ _, big⟩,
      on_border ρ d d (Equiv.Perm.SameCycle.refl _ _)⟩, rfl⟩)
  have cover : (∑ _v ∈ Lᶜ, 3 : ℕ) ≤ ∑ v ∈ Lᶜ,
      (H.degree v + if v ∈ exceptional ρ then 1 else 0) := by
    refine sum_le_sum ?_
    intro v hv
    split
    · have := deg hc v
      omega
    · exact full v hv (by assumption)
  rw [sum_const, hr, smul_eq_mul, sum_add_distrib, hand, sum_boole, Nat.cast_id] at cover
  have sub : (Lᶜ.filter (· ∈ exceptional ρ)).card ≤ (exceptional ρ).card :=
    card_le_card fun _ h => (mem_filter.mp h).2
  have bnd := excess ρ L hs hc
  have en : Nat.card H.edgeSet = H.edgeFinset.card := by
    rw [edgeFinset_card, Nat.card_eq_fintype_card]
  rw [card_compl] at hr
  unfold RotationSystem.IsPlanar at hp
  omega

end FaceCount
end

open FaceCount

theorem OMA.solution : type_of% @OMA.S_mo_322075.main := by
  let L : Finset (Fin 67) := {0, 1, 2}
  have hl : L.card = 3 := by decide
  have hr : Lᶜ.card = 64 := by rw [card_compl, hl, Fintype.card_fin]
  refine ⟨Fin 67, inferInstance, cross L, conn L hl hr, ?_⟩
  rintro ⟨H,hs,hc,ρ,hp,hco⟩
  exact impossible ρ L hl hr hs hc hp hco
