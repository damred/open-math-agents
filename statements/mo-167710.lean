import Mathlib

/-!
# A single free-algebra test for a Hopf operad tensor coproduct (MO 167710)

Source: https://mathoverflow.net/questions/167710
Credit: @damred

The question asks for simple conditions, not for a classification. Here is a criterion
in the module setting of the question. Work with a unital binary operation such that
in the tensor algebra (a ⊗ 1)(1 ⊗ b) = a ⊗ b. For instance this holds if the
binary operation is group-like for the operad diagonal. Test just the two unit
insertions and the linearized product for the free algebra on countably many
generators: all three must preserve the operations. This is necessary and sufficient.

We formulate this for any family of algebras with finitary multilinear operations,
including the distinguished unit and product. For an operad P, take all P-algebras,
the operations in arity n indexed by P(n), and the algebra tensor induced by its
diagonal. We require exactly the functoriality of that tensor on homomorphisms;
substitution and symmetric group laws are not used. No associativity, commutativity,
or homotopy interpretation of the categorical coproduct is assumed.
-/

namespace OMA.S_mo_167710

open TensorProduct

/-- Concrete data of a family of algebras and an algebra structure on each tensor. -/
structure Family (R : Type) [CommRing R] where
  Obj : Type 1
  V : Obj → ModuleCat.{0} R
  Op : ℕ → Type
  act : ∀ (X : Obj) (n : ℕ), Op n → MultilinearMap R (fun _ : Fin n => V X) (V X)
  unit : ∀ X, V X
  mul : ∀ X, V X →ₗ[R] V X →ₗ[R] V X
  unit_mul : ∀ X x, mul X (unit X) x = x
  mul_unit : ∀ X x, mul X x (unit X) = x
  tensor : Obj → Obj → Obj
  iso : ∀ X Y, (V X ⊗[R] V Y) ≃ₗ[R] V (tensor X Y)

namespace Family

variable {R : Type} [CommRing R] (P : Family R)

def Hom (X Y : P.Obj) (f : P.V X →ₗ[R] P.V Y) : Prop :=
  f (P.unit X) = P.unit Y ∧
  (∀ a b, f (P.mul X a b) = P.mul Y (f a) (f b)) ∧
  ∀ n p x, f (P.act X n p x) = P.act Y n p (fun i => f (x i))

def pure (X Y : P.Obj) (a : P.V X) (b : P.V Y) : P.V (P.tensor X Y) :=
  P.iso X Y (a ⊗ₜ[R] b)

def left (X Y : P.Obj) : P.V X →ₗ[R] P.V (P.tensor X Y) :=
  (P.iso X Y).toLinearMap.comp ((TensorProduct.mk R (P.V X) (P.V Y)).flip (P.unit Y))

def right (X Y : P.Obj) : P.V Y →ₗ[R] P.V (P.tensor X Y) :=
  (P.iso X Y).toLinearMap.comp (TensorProduct.mk R (P.V X) (P.V Y) (P.unit X))

def fold (X : P.Obj) : P.V (P.tensor X X) →ₗ[R] P.V X :=
  (TensorProduct.lift (P.mul X)).comp (P.iso X X).symm.toLinearMap

def mapTensor {X Y U W : P.Obj} (f : P.V X →ₗ[R] P.V U) (g : P.V Y →ₗ[R] P.V W) :
    P.V (P.tensor X Y) →ₗ[R] P.V (P.tensor U W) :=
  (P.iso U W).toLinearMap.comp ((TensorProduct.map f g).comp (P.iso X Y).symm.toLinearMap)

def Compatible : Prop :=
  (∀ (X Y U W : P.Obj) (f : P.V X →ₗ[R] P.V U) (g : P.V Y →ₗ[R] P.V W),
    P.Hom X U f → P.Hom Y W g →
      P.Hom (P.tensor X Y) (P.tensor U W) (P.mapTensor f g)) ∧
  ∀ X Y a b, P.mul (P.tensor X Y) (P.left X Y a) (P.right X Y b) = P.pure X Y a b

def Free (F : P.Obj) : Prop :=
  ∃ gen : ℕ → P.V F, ∀ (X : P.Obj) (x : ℕ → P.V X),
    ∃! f : P.V F →ₗ[R] P.V X, P.Hom F X f ∧ ∀ i, f (gen i) = x i

/-- Three preservation checks in the free algebra and its tensor square. -/
def Test (F : P.Obj) : Prop :=
  P.Hom F (P.tensor F F) (P.left F F) ∧
  P.Hom F (P.tensor F F) (P.right F F) ∧
  P.Hom (P.tensor F F) F (P.fold F)

/-- Universal property in the category of the given algebras. -/
def Coproduct (X Y : P.Obj) : Prop :=
  P.Hom X (P.tensor X Y) (P.left X Y) ∧
  P.Hom Y (P.tensor X Y) (P.right X Y) ∧
  ∀ (Z : P.Obj) (f : P.V X →ₗ[R] P.V Z) (g : P.V Y →ₗ[R] P.V Z),
    P.Hom X Z f → P.Hom Y Z g →
      ∃! h : P.V (P.tensor X Y) →ₗ[R] P.V Z,
        P.Hom (P.tensor X Y) Z h ∧ h.comp (P.left X Y) = f ∧ h.comp (P.right X Y) = g

end Family

theorem main : ∀ {R : Type} [CommRing R] (P : Family R) (F : P.Obj),
    P.Compatible → P.Free F → (P.Test F ↔ ∀ X Y, P.Coproduct X Y) := by sorry

end OMA.S_mo_167710
