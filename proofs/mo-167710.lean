import OMAStatements.S_mo_167710
import Mathlib
open OMA.S_mo_167710 TensorProduct
namespace OMA.S_mo_167710.Family

variable {R : Type} [CommRing R] {P : Family R} {X Y Z F : P.Obj}

private lemma hom_comp {f : P.V X →ₗ[R] P.V Y} {g : P.V Y →ₗ[R] P.V Z}
    (hg : P.Hom Y Z g) (hf : P.Hom X Y f) : P.Hom X Z (g.comp f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.comp_apply, hf.1, hg.1]
  · intro a b
    rw [LinearMap.comp_apply, hf.2.1, hg.2.1]; rfl
  · intro n p x
    rw [LinearMap.comp_apply, hf.2.2, hg.2.2]; rfl

private lemma map_pure {U W : P.Obj} (f : P.V X →ₗ[R] P.V U) (g : P.V Y →ₗ[R] P.V W)
    (a : P.V X) (b : P.V Y) :
    P.mapTensor f g (P.pure X Y a b) = P.pure U W (f a) (g b) := by
  simp [mapTensor, pure]

private lemma fold_pure (a b : P.V X) :
    P.fold X (P.pure X X a b) = P.mul X a b := by
  simp [fold, pure]

private lemma ext_pure {f g : P.V (P.tensor X Y) →ₗ[R] P.V Z}
    (h : ∀ a b, f (P.pure X Y a b) = g (P.pure X Y a b)) : f = g := by
  have he : f.comp (P.iso X Y).toLinearMap = g.comp (P.iso X Y).toLinearMap :=
    TensorProduct.ext' h
  ext t
  obtain ⟨x, rfl⟩ := (P.iso X Y).surjective t
  exact DFunLike.congr_fun he x

/-- Finitely many values can be prescribed simultaneously on distinct generators. -/
private lemma lift_tuple (hF : P.Free F) {I : Type} [Fintype I] (x : I → P.V X) :
    ∃ (f : P.V F →ₗ[R] P.V X) (y : I → P.V F), P.Hom F X f ∧ ∀ i, f (y i) = x i := by
  obtain ⟨gen, hgen⟩ := hF
  obtain ⟨e, he⟩ := Countable.exists_injective_nat I
  obtain ⟨f, ⟨hf, hx⟩, -⟩ := hgen X (Function.extend e x (fun _ => 0))
  exact ⟨f, fun i => gen (e i), hf, fun i => (hx (e i)).trans (he.extend_apply _ _ i)⟩

/-- Finitary operations can be checked after lifting each tuple to a test algebra. -/
private lemma local_hom (h : P.V X →ₗ[R] P.V Z)
    (test : ∀ (I : Type) [Fintype I] (x : I → P.V X),
      ∃ (f : P.V Y →ₗ[R] P.V X) (y : I → P.V Y),
        P.Hom Y X f ∧ P.Hom Y Z (h.comp f) ∧ ∀ i, f (y i) = x i) :
    P.Hom X Z h := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f, _, hf, hh, _⟩ := test Unit (fun _ => 0)
    rw [← hf.1]
    exact hh.1
  · intro a b
    obtain ⟨f, y, hf, hh, hy⟩ := test Bool (fun i => if i then b else a)
    have ha : f (y false) = a := hy false
    have hb : f (y true) = b := hy true
    rw [← ha, ← hb, ← hf.2.1]
    exact hh.2.1 _ _
  · intro n p x
    obtain ⟨f, y, hf, hh, hy⟩ := test (Fin n) x
    have hxy : (fun i => f (y i)) = x := funext hy
    rw [← hxy, ← hf.2.2]
    exact hh.2.2 _ _ _

/-- Lift an entire finite family of tensors using the *same* map on both factors. -/
private lemma lift_tensor_tuple (hF : P.Free F) {I : Type} [Fintype I]
    (x : I → P.V (P.tensor X X)) :
    ∃ (f : P.V F →ₗ[R] P.V X) (y : I → P.V (P.tensor F F)),
      P.Hom F X f ∧ ∀ i, P.mapTensor f f (y i) = x i := by
  classical
  choose s hs using fun i => TensorProduct.exists_finset ((P.iso X X).symm (x i))
  let J := (i : I) × ↥(s i)
  obtain ⟨f, a, hf, ha⟩ := lift_tuple hF (X := X) (fun j : Bool × J =>
    if j.1 then j.2.2.val.1 else j.2.2.val.2)
  refine ⟨f, fun i => ∑ z : ↥(s i),
    P.pure F F (a (true, ⟨i,z⟩)) (a (false, ⟨i,z⟩)), hf, ?_⟩
  intro i
  rw [map_sum, ← (P.iso X X).apply_symm_apply (x i), hs, map_sum,
    ← (s i).sum_attach (fun p => P.iso X X (p.1 ⊗ₜ[R] p.2))]
  change ∑ z ∈ (s i).attach, _ = _
  apply Finset.sum_congr rfl
  intro z _
  rw [map_pure, ha, ha]
  rfl

private lemma left_hom (hP : P.Compatible) (hF : P.Free F) (ht : P.Test F)
    (X Y : P.Obj) : P.Hom X (P.tensor X Y) (P.left X Y) := by
  apply local_hom (Y := F)
  intro I _ x
  obtain ⟨f, y, hf, hy⟩ := lift_tuple hF x
  obtain ⟨g, _, hg, _⟩ := lift_tuple hF (X := Y) (fun _ : Unit => 0)
  refine ⟨f, y, hf, ?_, hy⟩
  have he : (P.left X Y).comp f = (P.mapTensor f g).comp (P.left F F) := by
    ext a
    change P.pure X Y (f a) (P.unit Y) = P.mapTensor f g (P.pure F F a (P.unit F))
    rw [map_pure, hg.1]
  rw [he]
  exact hom_comp (hP.1 _ _ _ _ f g hf hg) ht.1

private lemma right_hom (hP : P.Compatible) (hF : P.Free F) (ht : P.Test F)
    (X Y : P.Obj) : P.Hom Y (P.tensor X Y) (P.right X Y) := by
  apply local_hom (Y := F)
  intro I _ x
  obtain ⟨g, y, hg, hy⟩ := lift_tuple hF x
  obtain ⟨f, _, hf, _⟩ := lift_tuple hF (X := X) (fun _ : Unit => 0)
  refine ⟨g, y, hg, ?_, hy⟩
  have he : (P.right X Y).comp g = (P.mapTensor f g).comp (P.right F F) := by
    ext b
    change P.pure X Y (P.unit X) (g b) = P.mapTensor f g (P.pure F F (P.unit F) b)
    rw [map_pure, hf.1]
  rw [he]
  exact hom_comp (hP.1 _ _ _ _ f g hf hg) ht.2.1

private lemma fold_hom (hP : P.Compatible) (hF : P.Free F) (ht : P.Test F)
    (X : P.Obj) : P.Hom (P.tensor X X) X (P.fold X) := by
  apply local_hom (Y := P.tensor F F)
  intro I _ x
  obtain ⟨f, y, hf, hy⟩ := lift_tensor_tuple hF x
  refine ⟨P.mapTensor f f, y, hP.1 _ _ _ _ _ _ hf hf, ?_, hy⟩
  have he : (P.fold X).comp (P.mapTensor f f) = f.comp (P.fold F) := by
    apply ext_pure
    intro a b
    rw [LinearMap.comp_apply, map_pure, fold_pure, LinearMap.comp_apply, fold_pure, hf.2.1]
  rw [he]
  exact hom_comp hf ht.2.2

/-- Any extension is forced on pure tensors by the factorization identity. -/
private lemma forced (hP : P.Compatible) {f : P.V X →ₗ[R] P.V Z} {g : P.V Y →ₗ[R] P.V Z}
    {h : P.V (P.tensor X Y) →ₗ[R] P.V Z}
    (hh : P.Hom (P.tensor X Y) Z h) (hl : h.comp (P.left X Y) = f)
    (hr : h.comp (P.right X Y) = g) (a : P.V X) (b : P.V Y) :
    h (P.pure X Y a b) = P.mul Z (f a) (g b) := by
  rw [← hP.2 X Y a b, hh.2.1, ← hl, ← hr]
  rfl

private lemma all_coproducts (hP : P.Compatible) (hF : P.Free F) (ht : P.Test F)
    (X Y : P.Obj) : P.Coproduct X Y := by
  refine ⟨left_hom hP hF ht X Y, right_hom hP hF ht X Y, ?_⟩
  intro Z f g hf hg
  let h := (P.fold Z).comp (P.mapTensor f g)
  have he (a : P.V X) (b : P.V Y) : h (P.pure X Y a b) = P.mul Z (f a) (g b) := by
    unfold h
    rw [LinearMap.comp_apply, map_pure, fold_pure]
  refine ⟨h, ⟨hom_comp (fold_hom hP hF ht Z) (hP.1 _ _ _ _ _ _ hf hg), ?_, ?_⟩, ?_⟩
  · ext a
    change h (P.pure X Y a (P.unit Y)) = f a
    rw [he, hg.1, P.mul_unit]
  · ext b
    change h (P.pure X Y (P.unit X) b) = g b
    rw [he, hf.1, P.unit_mul]
  · rintro k ⟨hk, hl, hr⟩
    exact ext_pure (fun a b => (forced hP hk hl hr a b).trans (he a b).symm)

private lemma test_of_coproduct (hP : P.Compatible) (hc : P.Coproduct F F) : P.Test F := by
  have hid : P.Hom F F LinearMap.id := ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨h, ⟨hh, hl, hr⟩, _⟩ := hc.2.2 F _ _ hid hid
  have he : h = P.fold F := by
    apply ext_pure
    intro a b
    rw [forced hP hh hl hr, fold_pure]
    rfl
  exact ⟨hc.1, hc.2.1, he ▸ hh⟩

end OMA.S_mo_167710.Family

theorem OMA.solution : type_of% @OMA.S_mo_167710.main := by
  intro R inst P F hP hF
  exact ⟨Family.all_coproducts hP hF, fun h => Family.test_of_coproduct hP (h F F)⟩
