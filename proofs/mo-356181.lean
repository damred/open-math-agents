import OMAStatements.S_mo_356181
import Mathlib

/-!
Mare, MathOverflow 356181: https://mathoverflow.net/questions/356181
Following the twisted extension idea in the statement, but using conjugation
in place of a finite-field Frobenius automorphism.

The skew dual numbers over the complex numbers, with ε z = conj(z) ε,
give a local Frobenius ring. Its square-zero radical is isomorphic to
the residue field on either side separately. A bimodule isomorphism
would instead put a nonzero central element in the radical.
-/

-- Credit: @damred

open OMA.S_mo_356181
open scoped ComplexConjugate

namespace SkewDual

lemma local_criterion {A : Type} [Ring A] {J : A → Prop} (h : IsTwoSidedIdeal J)
    (h1 : ¬ J 1) :
    IsUniqueMaxIdeal J ↔ ∀ r : A, ¬ J r → ∃ s : A, r * s = 1 ∧ s * r = 1 := by
  constructor
  · intro hm r hr
    have hl : IsLeftIdeal (fun x => ∃ a : A, a * r = x) := by
      refine ⟨⟨0, zero_mul _⟩, ?_, ?_, ?_⟩
      · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a+b, add_mul _ _ _⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨-a, neg_mul _ _⟩
      · rintro z _ ⟨a, rfl⟩
        exact ⟨z*a, mul_assoc _ _ _⟩
    have hrr : IsRightIdeal (fun x => ∃ a : A, r * a = x) := by
      refine ⟨⟨0, mul_zero _⟩, ?_, ?_, ?_⟩
      · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a+b, mul_add _ _ _⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨-a, mul_neg _ _⟩
      · rintro z _ ⟨a, rfl⟩
        exact ⟨a*z, (mul_assoc _ _ _).symm⟩
    obtain ⟨l, el⟩ : ∃ a, a * r = 1 := by
      by_contra hn
      exact hr (hm.2.2.1 _ hl hn r ⟨1, one_mul _⟩)
    obtain ⟨u, eu⟩ : ∃ a, r * a = 1 := by
      by_contra hn
      exact hr (hm.2.2.2 _ hrr hn r ⟨1, mul_one _⟩)
    have he : l = u := by rw [← mul_one l, ← eu, ← mul_assoc, el, one_mul]
    exact ⟨u, eu, he ▸ el⟩
  · intro hu
    refine ⟨h, h1, ?_, ?_⟩
    · intro I hi hp x hx
      by_contra hn
      obtain ⟨s, _, e⟩ := hu x hn
      exact hp (e ▸ hi.2.2.2 s x hx)
    · intro I hi hp x hx
      by_contra hn
      obtain ⟨s, e, _⟩ := hu x hn
      exact hp (e ▸ hi.2.2.2 s x hx)

structure D where
  a : ℂ
  b : ℂ

noncomputable section

instance : Zero D := ⟨⟨0,0⟩⟩
instance : One D := ⟨⟨1,0⟩⟩
instance : Add D := ⟨fun x y => ⟨x.a+y.a, x.b+y.b⟩⟩
instance : Neg D := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul D := ⟨fun x y => ⟨x.a*y.a, x.a*y.b + x.b*conj y.a⟩⟩

lemma eq {x y : D} (h : x.a = y.a) (k : x.b = y.b) : x = y := by
  cases x; cases y; congr

@[simp] lemma zero_a : (0 : D).a = 0 := rfl
@[simp] lemma zero_b : (0 : D).b = 0 := rfl
@[simp] lemma one_a : (1 : D).a = 1 := rfl
@[simp] lemma one_b : (1 : D).b = 0 := rfl
@[simp] lemma add_a (x y : D) : (x+y).a = x.a+y.a := rfl
@[simp] lemma add_b (x y : D) : (x+y).b = x.b+y.b := rfl
@[simp] lemma neg_a (x : D) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : D) : (-x).b = -x.b := rfl
@[simp] lemma mul_a (x y : D) : (x*y).a = x.a*y.a := rfl
@[simp] lemma mul_b (x y : D) : (x*y).b = x.a*y.b + x.b*conj y.a := rfl

instance : Ring D where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm x y := by apply eq <;> simp [add_comm]
  add_assoc x y z := by apply eq <;> simp [add_assoc]
  add_zero x := by apply eq <;> simp
  zero_add x := by apply eq <;> simp
  neg_add_cancel x := by apply eq <;> simp
  mul_zero x := by apply eq <;> simp
  zero_mul x := by apply eq <;> simp
  one_mul x := by apply eq <;> simp
  mul_one x := by apply eq <;> simp
  mul_assoc x y z := by apply eq <;> simp <;> ring
  left_distrib x y z := by apply eq <;> simp <;> ring
  right_distrib x y z := by apply eq <;> simp <;> ring

def J (x : D) : Prop := x.a = 0

lemma ideal : IsTwoSidedIdeal J := by
  constructor <;> refine ⟨rfl, ?_, ?_, ?_⟩ <;> unfold J <;> intros <;> simp_all

lemma unit {x : D} (hx : ¬ J x) : ∃ y : D, x*y = 1 ∧ y*x = 1 := by
  have ha : x.a ≠ 0 := hx
  have hc : conj x.a ≠ 0 := by simpa
  refine ⟨⟨x.a⁻¹, -x.b / (x.a * conj x.a)⟩, ?_, ?_⟩ <;>
    apply eq <;> simp [ha] <;> field_simp <;> ring

lemma maximal : IsUniqueMaxIdeal J := (local_criterion ideal one_ne_zero).2 fun _ => unit

lemma factors {s x : D} (hs : J s) (hx : x ≠ 0) :
    (∃ y : D, y*x = s) ∧ (∃ z : D, x*z = s) := by
  by_cases ha : J x
  · have hb : x.b ≠ 0 := fun h => hx (eq ha h)
    unfold J at ha hs
    constructor
    · exact ⟨⟨s.b / x.b, 0⟩, by apply eq <;> simp [ha, hs, hb]⟩
    · exact ⟨⟨conj (s.b / x.b), 0⟩, by apply eq <;> simp [ha, hs, mul_comm x.b, hb]⟩
  · obtain ⟨u, hxu, hux⟩ := unit ha
    exact ⟨⟨s*u, by rw [mul_assoc, hux, mul_one]⟩,
      ⟨u*s, by rw [← mul_assoc, hxu, one_mul]⟩⟩

lemma minimal : IsUniqueMinIdeal J := by
  refine ⟨ideal, ⟨⟨0,1⟩, rfl, fun h => one_ne_zero (congrArg D.b h)⟩, ?_, ?_⟩
  · rintro I hi ⟨x, hx, hn⟩ s hs
    obtain ⟨y, hy⟩ := (factors hs hn).1
    exact hy ▸ hi.2.2.2 y x hx
  · rintro I hi ⟨x, hx, hn⟩ s hs
    obtain ⟨z, hz⟩ := (factors hs hn).2
    exact hz ▸ hi.2.2.2 z x hx

lemma left_iso : IsLeftQuotIso J J (fun x => ⟨0, x.a⟩) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro x y; apply eq <;> simp
  · intro r x; apply eq <;> simp
  · exact fun x => ⟨fun h => congrArg D.b h, fun h => eq rfl h⟩
  · exact fun s hs => ⟨⟨s.b, 0⟩, eq (Eq.symm hs) rfl⟩

lemma right_iso : IsRightQuotIso J J (fun x => ⟨0, conj x.a⟩) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro x y; apply eq <;> simp
  · intro r x; apply eq <;> simp
  · intro x
    constructor
    · intro h
      have hh : conj x.a = 0 := congrArg D.b h
      simpa [J] using hh
    · intro h
      exact eq rfl (by simp [show x.a = 0 from h])
  · intro s hs
    exact ⟨⟨conj s.b, 0⟩, eq (Eq.symm hs) (by simp)⟩

lemma not_bimodule : ¬ ∃ f : D → D, IsBimoduleQuotIso J J f := by
  rintro ⟨f, hl, hr⟩
  have hc : ∀ r : D, r * f 1 = f 1 * r := by
    intro r
    rw [← hl.2.2.1, ← hr.2.2.1, mul_one, one_mul]
  have hb : (f 1).b ≠ 0 := fun h => maximal.2.1 (hl.2.2.2.1 1 |>.mp (eq (hl.1 1) h))
  have hi := congrArg D.b (hc ⟨Complex.I,0⟩)
  have e : Complex.I = -Complex.I := by
    apply mul_right_cancel₀ hb
    simpa [mul_comm] using hi
  have im := congrArg Complex.im e
  norm_num at im

end
end SkewDual

theorem OMA.solution : type_of% @OMA.S_mo_356181.main := by
  refine ⟨fun _ _ _ h h1 => SkewDual.local_criterion h h1, ?_,
    ⟨SkewDual.D, inferInstance, SkewDual.J, SkewDual.maximal, SkewDual.minimal,
     ⟨_, SkewDual.left_iso⟩, ⟨_, SkewDual.right_iso⟩, SkewDual.not_bimodule⟩⟩
  intro A _ J S f hl
  refine ⟨hl, hl.1, hl.2.1, ?_, hl.2.2.2⟩
  intro r x
  rw [mul_comm x r, hl.2.2.1, mul_comm]
