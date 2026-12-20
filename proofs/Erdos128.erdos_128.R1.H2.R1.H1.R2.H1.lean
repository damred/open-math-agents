import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R2
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

-- Credit: @damred. The finite rational half-rounding lemma is reused from
-- the merged Left to Solve reduction, as credited in the proof text.

/- ### Harmonic -/
namespace SparseHalfHarmonic

open Finset

/-- Core selector. Two pure colors and a fractional third can always be assigned
equal costs regardless of the relative sizes of the color classes. -/
theorem equal_cost_selector {V : Type} [Fintype V]
    (p q : V → ℚ) (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v) :
    ∃ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧
      (∀ v, p v * f v = p v * q v / (p v + q v)) ∧
      (∀ v, q v * (1 - f v) = p v * q v / (p v + q v)) := by
  refine ⟨fun v => q v / (p v + q v), ?_, ?_, ?_⟩
  · intro v
    by_cases h : p v + q v = 0
    · simp [h]
    · have hpos : 0 < p v + q v := lt_of_le_of_ne (add_nonneg (hp v) (hq v)) (Ne.symm h)
      exact ⟨div_nonneg (hq v) hpos.le, (div_le_one hpos).mpr (by linarith [hp v])⟩
  · intro v
    ring
  · intro v
    by_cases h : p v + q v = 0
    · have hqv : q v = 0 := by linarith [hp v, hq v]
      simp [hqv]
    · field_simp [h]
      ring

/-- If every sufficiently large one-color-plus-fill selection has cost above c,
the harmonic overlap across the middle color exceeds c. -/
theorem harmonic_floor {V : Type} [Fintype V] (w p q : V → ℚ)
    (a b c : ℚ) (hmass : a + b + ∑ v, w v = 1)
    (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v)
    (hA : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      1 ≤ 2 * (a + ∑ v, w v * f v) → c < ∑ v, w v * (p v * f v))
    (hB : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      1 ≤ 2 * (b + ∑ v, w v * f v) → c < ∑ v, w v * (q v * f v)) :
    c < ∑ v, w v * (p v * q v / (p v + q v)) := by
  obtain ⟨f, hf, heA, heB⟩ := equal_cost_selector p q hp hq
  by_cases ha : 1 ≤ 2 * (a + ∑ v, w v * f v)
  · simpa only [heA] using hA f hf ha
  · have hs : (∑ v, w v * (1 - f v)) = (∑ v, w v) - ∑ v, w v * f v := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    have hb : 1 ≤ 2 * (b + ∑ v, w v * (1 - f v)) := by
      rw [hs]
      linarith
    have hc := hB (fun v => 1 - f v)
      (fun v => ⟨by linarith [(hf v).2], by linarith [(hf v).1]⟩) hb
    simpa only [heB] using hc

/-- Pointwise form which avoids division even when the vertex is isolated. -/
theorem harmonic_variance (p q : ℚ) :
    4 * (p * q / (p + q)) = p + q - (p - q)^2 / (p + q) := by
  by_cases h : p + q = 0
  · simp [h]
  · field_simp [h]
    ring

/-- Cubic Taylor lower bound on 1/d times a squared imbalance, valid at d = 0
provided that the imbalance vanishes there. -/
theorem cubic_minorant (d z t : ℚ) (hd : 0 ≤ d)
    (hz : d = 0 → z = 0) :
    z^2 * (2*t - d) ≤ t^2 * (z^2 / d) := by
  by_cases h : d = 0
  · simp [h, hz h]
  · have hd' : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hd').2
    nlinarith only [mul_nonneg (sq_nonneg z) (sq_nonneg (d-t))]

/-- Quintic Taylor lower bound with nonnegative remainder. -/
theorem quintic_minorant (d z t : ℚ) (hd : 0 ≤ d)
    (hz : d = 0 → z = 0) :
    z^2 * (4*t^3 - 6*t^2*d + 4*t*d^2 - d^3) ≤ t^4 * (z^2 / d) := by
  by_cases h : d = 0
  · simp [h, hz h]
  · have hd' : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hd').2
    nlinarith only [mul_nonneg (sq_nonneg z) (pow_nonneg (sq_nonneg (d-t)) 2)]

end SparseHalfHarmonic

/- ### Profile -/
namespace SparseHalfProfile

variable {V : Type} (mass : (V → ℚ) →ₗ[ℚ] ℚ)
  (B : (V → ℚ) →ₗ[ℚ] ((V → ℚ) →ₗ[ℚ] ℚ))

/-- A homogeneous form of the no-sparse-half hypothesis, for selectors with
pointwise cap k and mass k/2. Here B is adjacency centered by the target. -/
theorem scaled_selector (hhalf : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
    mass f = 1/2 → 0 < B f f) (f : V → ℚ) (k : ℚ) (hk : 0 < k)
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ k) (hm : mass f = k/2) : 0 < B f f := by
  let g : V → ℚ := k⁻¹ • f
  have gbound : ∀ v, 0 ≤ g v ∧ g v ≤ 1 := by
    intro v
    change 0 ≤ k⁻¹ * f v ∧ k⁻¹ * f v ≤ 1
    rw [← div_eq_inv_mul]
    exact ⟨div_nonneg (hf v).1 hk.le, (div_le_one hk).2 (hf v).2⟩
  have gm : mass g = 1/2 := by
    simp [g, hm, smul_eq_mul, field]
  have h := hhalf g gbound gm
  simp only [g, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hk)).mp
    ((mul_pos_iff_of_pos_left (inv_pos.mpr hk)).mp h)

/-- An arbitrary rooted fractional selector s yields a polynomial test without
conditioning on its mass. B is any symmetric rational bilinear form positive
on all [0,1] half selectors. The upper bound H bounds its value on (1,1). -/
theorem profile (hmass : mass 1 = 1) (hsymm : ∀ f g : V → ℚ, B f g = B g f)
    (hhalf : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      mass f = 1/2 → 0 < B f f)
    (s : V → ℚ) (hs : ∀ v, -1 ≤ s v ∧ s v ≤ 1)
    (H R : ℚ) (hR : 0 < R) (hH : 0 ≤ H) (hH' : B 1 1 ≤ H) :
    0 ≤ B (1+s) (1+s) + H/R * (mass s-R)^2 := by
  let m := mass s
  change 0 ≤ B (1+s) (1+s) + H/R * (m-R)^2
  by_cases hm : 0 ≤ m
  · have hh := scaled_selector mass B hhalf (1+s) (2*(1+m))
      (by linarith) (fun v => by
        change 0 ≤ 1 + s v ∧ 1 + s v ≤ 2*(1+m)
        constructor <;> linarith [(hs v).1, (hs v).2]) (by
        rw [map_add, hmass]; dsimp [m]; ring)
    exact add_nonneg hh.le (mul_nonneg (div_nonneg hH hR.le) (sq_nonneg _))
  · have hm' : m < 0 := lt_of_not_ge hm
    have hneg := scaled_selector mass B hhalf (1-s) (2*(1-m))
      (by linarith) (fun v => by
        change 0 ≤ 1 - s v ∧ 1 - s v ≤ 2*(1-m)
        constructor <;> linarith [(hs v).1, (hs v).2]) (by
        rw [map_sub, hmass]; dsimp [m]; ring)
    have hother := scaled_selector mass B hhalf ((1-2*m) • (1 : V → ℚ)+s) (2*(1-m))
      (by linarith) (fun v => by
        change 0 ≤ (1-2*m)*1+s v ∧ (1-2*m)*1+s v ≤ 2*(1-m)
        constructor <;> linarith [(hs v).1, (hs v).2]) (by
        rw [map_add, map_smul, hmass]; change (1-2*m)*1 + m = _; ring)
    have hsy := hsymm s 1
    simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hsy] at hneg hother ⊢
    have hmain : 4*m*H ≤ B 1 1 + B 1 s + (B 1 s + B s s) := by
      have hcut : m*(H-B 1 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm'.le (by linarith)
      by_cases hz : 0 ≤ B 1 s - m*B 1 1
      · nlinarith
      · have : 0 ≤ m*(B 1 s - m*B 1 1) := mul_nonneg_of_nonpos_of_nonpos hm'.le (le_of_not_ge hz)
        nlinarith
    have hsq : 0 ≤ H * (m+R)^2 := mul_nonneg hH (sq_nonneg _)
    have hfinish : 0 ≤ 4*m*H + H/R*(m-R)^2 := by
      suffices hh : 4*m*H + H/R*(m-R)^2 = H*(m+R)^2/R by
        rw [hh]; exact div_nonneg hsq hR.le
      field_simp [ne_of_gt hR]
      ring
    linarith

end SparseHalfProfile

/- ### GraphBasics -/
namespace SparseHalfGraph

variable {V : Type} [Fintype V]

/-- Linear functional for the original probability measure. -/
noncomputable def L (w : V → ℚ) : (V → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ x, w x * f x
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

/-- Rational bilinear pairing with a centered (or ordinary) edge kernel. -/
noncomputable def Q (K : V → V → ℚ) : (V → ℚ) →ₗ[ℚ] ((V → ℚ) →ₗ[ℚ] ℚ) where
  toFun f :=
    { toFun := fun g => ∑ x, ∑ y, K x y * f x * g y
      map_add' := fun g h => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        simp [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        ring }
  map_add' f g := by
    ext h
    simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    ext g
    simp [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring

theorem Q_symm (K : V → V → ℚ) (hK : ∀ x y, K x y = K y x) (f g : V → ℚ) :
    Q K f g = Q K g f := by
  change (∑ x, ∑ y, K x y * f x * g y) = ∑ x, ∑ y, K x y * g x * f y
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [hK y x]; ring

/-- Subtracting a constant c from the edge indicator subtracts c times
the product of the selected masses, for arbitrary unnormalized selectors. -/
theorem Q_center (w : V → ℚ) (A : V → V → ℚ) (c : ℚ) (f g : V → ℚ) :
    Q (fun x y => w x * w y * (A x y - c)) f g =
      Q (fun x y => w x * w y * A x y) f g - c * L w f * L w g := by
  change (∑ x, ∑ y, w x * w y * (A x y-c) * f x * g y) =
    (∑ x, ∑ y, w x*w y*A x y*f x*g y) - c*(∑ x, w x*f x)*(∑ y, w y*g y)
  have hprod : c*(∑ x, w x*f x)*(∑ y, w y*g y) =
      ∑ x, ∑ y, (c*(w x*f x))*(w y*g y) := by
    calc
      _ = (∑ x, c*(w x*f x))*(∑ y, w y*g y) := by rw [← Finset.mul_sum]
      _ = _ := by rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [hprod]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro y _
  ring

/-- Three independent color classes of sizes x≥y≥z. If each whole class
with fractional fill from either other class costs more than 1/50, and the
total unordered density is at most 1/8, then every color mass is in
(.29,.355) and the unordered density is strictly above .12. -/
theorem three_color_sizes (x y z p q r : ℚ) (hm : x+y+z=1)
    (hy : y≤x) (hz : z≤y) (hx : x<1/2)
    (hp : y/50 < p*(1/2-x)) (hq : z/50 < q*(1/2-x))
    (hr : z/50 < r*(1/2-y)) (he : p+q+r≤1/8) :
    29/100 < z ∧ x < 71/200 ∧ 3/25 < p+q+r := by
  have ha : 0 < 1/2-x := by linarith
  have hb : 0 < 1/2-y := by linarith
  have hxlo : 1/3 ≤ x := by linarith
  have h1 := mul_lt_mul_of_pos_right (add_lt_add hp hq) hb
  have h2 := mul_lt_mul_of_pos_right hr ha
  have h3 : ((y+z)*(1/2-y)+z*(1/2-x))/50 <
      (p+q+r)*(1/2-x)*(1/2-y) := by linarith only [h1,h2]
  have h4 : 0 ≤ x*z - (1-x)*(1/2-y) := by
    have := mul_nonneg (show 0≤1-2*x by linarith) (show 0≤y-(1-x)/2 by linarith)
    nlinarith only [this, congrArg (fun t : ℚ => x*t) hm]
  have h5 : 0 ≤ (1-2*x)*(x*z-(1-x)*(1/2-y)) :=
    mul_nonneg (by linarith) h4
  have h6 : (1-x)*(1/2-y) ≤ 2*x*((y+z)*(1/2-y)+z*(1/2-x)) := by
    rw [show y+z=1-x by linarith]
    nlinarith only [h5]
  have h7 := mul_lt_mul_of_pos_left h3 (show 0<2*x by linarith)
  have h8 : ((1-x)/50)*(1/2-y) < (2*x*(p+q+r)*(1/2-x))*(1/2-y) := by
    nlinarith only [h6,h7]
  have h9 := (mul_lt_mul_iff_left₀ hb).mp h8
  have h10 := mul_le_mul_of_nonneg_right he (show 0≤2*x*(1/2-x) by positivity)
  have hxhi : x < 71/200 := by
    by_contra! h
    have h11 := mul_nonneg (show 0≤x-71/200 by linarith) (show 0≤x+71/200-29/50 by linarith)
    nlinarith only [h9,h10,h11]
  refine ⟨by linarith, hxhi, ?_⟩
  by_contra! h
  have uh := mul_le_mul_of_nonneg_right h (show 0≤2*x*(1/2-x) by positivity)
  have h12 := mul_nonneg (show 0≤x-1/3 by linarith) (show 0≤x-1/4 by linarith)
  nlinarith only [h9,uh,h12]

end SparseHalfGraph

/- ### H2Core -/
namespace Erdos128.H2Cert

/-- Raw required-edge moment, with increasing-pair triangular bit numbering. -/
structure Pattern where
  colors : List (Fin 3)
  mask : ℕ
  deriving DecidableEq, BEq, Repr, Inhabited

def bitIndex (i j : Nat) := (max i j) * ((max i j) - 1) / 2 + min i j
def edgeBit (i j : Nat) := 2 ^ bitIndex i j
def allIndices (n : Nat) : List Nat := List.range (n*(n-1)/2)
def edgePairs (n : Nat) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range i).map fun j => (i,j)
def colorMask (cl : List (Fin 3)) : Nat :=
  ((edgePairs cl.length).map fun (i,j) => if cl[i]! != cl[j]! then edgeBit i j else 0).sum
def reqAdj (p : Pattern) (i j : Fin p.colors.length) : Prop :=
  i ≠ j ∧ p.mask.testBit (bitIndex i.val j.val) = true
def forbBits (p : Pattern) (mask : Nat) : List Nat :=
  (allIndices p.colors.length).filter fun z => mask.testBit z && !(p.mask.testBit z)

/-- Inclusion–exclusion on intentionally absent adjacency bits. Each new edge is ORed
into the required pattern. No vertex-disjointness restriction on the sampled graph. -/
def ieFold (X : Pattern → ℚ) (cl : List (Fin 3)) (req : Nat) : List Nat → ℚ
  | [] => X ⟨cl,req⟩
  | z :: zs => ieFold X cl req zs - ieFold X cl (req ||| 2^z) zs
def I (X : Pattern → ℚ) (p : Pattern) (mask : Nat) : ℚ := ieFold X p.colors p.mask (forbBits p mask)
def host (X : Pattern → ℚ) (p : Pattern) : ℚ := I X p (colorMask p.colors)

structure Probe where
  col : Fin 3
  bits : Nat
  val : ℚ
  deriving DecidableEq, BEq, Repr, Inhabited

inductive Row where
  | addMarg (r : Pattern)
  | host (r : Pattern)
  | mass (r : Pattern) (k : Fin 3) (upper : Bool)
  | density (r : Pattern) (upper : Bool)
  | union2 (r : Pattern) (i j : Nat)
  | harmonic (r : Pattern) (B : Fin 3) (k : Nat) (T : ℚ)
  | profile (r : Pattern) (table : List Probe) (radius : ℚ)
  | square (r : Pattern) (flags : List (Pattern × ℚ)) (factor : Option (Nat × Nat))
  deriving Repr, Inhabited

/-- A factor in the linear expansion. Positive and negative coefficients are allowed. -/
structure Term where
  coeff : ℚ
  required : Pattern
  absent : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

def termsEval (X : Pattern → ℚ) (t : List Term) : ℚ :=
  (t.map fun e => e.coeff * I X e.required e.absent).sum

@[simp] theorem eval_nil (X : Pattern → ℚ) : termsEval X [] = 0 := rfl
@[simp] theorem eval_cons (X : Pattern → ℚ) (e : Term) (es : List Term) :
  termsEval X (e :: es) = e.coeff * I X e.required e.absent + termsEval X es := rfl
@[simp] theorem eval_append (X : Pattern → ℚ) (a b : List Term) :
  termsEval X (a++b) = termsEval X a + termsEval X b := by simp [termsEval]

end Erdos128.H2Cert

/- ### Sampling -/
namespace SparseHalfSample

variable {V : Type} [Fintype V] {I K : Type} [Fintype I] [Fintype K]

/-- Expectation over independent, identically weighted samples. Slots may coincide. -/
noncomputable def E (w : V → ℚ) (F : (I → V) → ℚ) : ℚ := by
  classical
  exact ∑ x : I → V, (∏ i : I, w (x i)) * F x

theorem E_nonneg (w : V → ℚ) (hw : ∀ x, 0 ≤ w x) (F : (I → V) → ℚ)
    (hF : ∀ x, 0 ≤ F x) : 0 ≤ E w F := by
  classical
  exact Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun i _ => hw (x i)) (hF x)

theorem E_mono (w : V → ℚ) (hw : ∀ x, 0 ≤ w x) (F G : (I → V) → ℚ)
    (h : ∀ x, F x ≤ G x) : E w F ≤ E w G := by
  classical
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
    (Finset.prod_nonneg fun i _ => hw (x i))

theorem E_add (w : V → ℚ) (F G : (I → V) → ℚ) :
    E w (fun x => F x + G x) = E w F + E w G := by
  classical
  simp [E, mul_add, Finset.sum_add_distrib]

theorem E_mul_const (w : V → ℚ) (F : (I → V) → ℚ) (a : ℚ) :
    E w (fun x => F x * a) = E w F * a := by
  classical
  simp only [E, Finset.sum_mul, mul_assoc]

theorem E_relabel (w : V → ℚ) (e : I ≃ K) (F : (I → V) → ℚ) :
    E w F = E w (fun x : K → V => F (x ∘ e)) := by
  classical
  unfold E
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl V))
  intro x
  have he : (e.arrowCongr (Equiv.refl V)) x = x ∘ e.symm := rfl
  rw [he]
  have hinv : (x ∘ e.symm) ∘ e = x := by ext i; simp
  dsimp only
  rw [hinv]
  congr 1
  exact (e.symm.prod_comp (fun i => w (x i))).symm

/-- Fubini with common rooted slots kept separate from independent fresh slots. -/
theorem E_split (w : V → ℚ) (F : (I → V) → (K → V) → ℚ) :
    E w (fun x : I ⊕ K → V => F (x ∘ Sum.inl) (x ∘ Sum.inr)) =
      E w (fun a : I → V => E w (F a)) := by
  classical
  unfold E
  let : DecidableEq (I ⊕ K) := Classical.decEq _
  let e := Equiv.sumArrowEquivProdArrow I K V
  calc
    _ = ∑ p : (I → V) × (K → V),
        ((∏ i, w (p.1 i)) * (∏ k, w (p.2 k))) * F p.1 p.2 := by
      apply Fintype.sum_equiv e
      intro x
      rw [Fintype.prod_sum_type]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      simp only [Finset.mul_sum, mul_assoc]

theorem E_indep (w : V → ℚ) (F : (I → V) → ℚ) (G : (K → V) → ℚ) :
    E w (fun x : I ⊕ K → V => F (x ∘ Sum.inl) * G (x ∘ Sum.inr)) = E w F * E w G := by
  rw [E_split w (fun a b => F a * G b)]
  simp_rw [mul_comm (F _) (G _), E_mul_const w G]
  simpa only [mul_comm (E w G) (F _)] using E_mul_const w F (E w G)

theorem E_prod (w : V → ℚ) (P : I → V → ℚ) :
    E w (fun x => ∏ i : I, P i (x i)) = ∏ i : I, ∑ v : V, w v * P i v := by
  classical
  unfold E
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i v => w v * P i v)).symm

theorem E_one (w : V → ℚ) (hw : ∑ v, w v = 1) :
    E w (fun _ : I → V => 1) = 1 := by
  simpa [hw] using E_prod w (fun (_ : I) (_ : V) => (1 : ℚ))

/-- The probability of an event on n ordered samples with prescribed colors,
times 3^n. The names of the colors are globally randomized, not independently
at each slot. All sums use the original vertex measure. -/
noncomputable def moment (w : V → ℚ) (color : V → Fin 3)
    (adj : V → V → Prop) (lab : I → Fin 3) (edge : I → I → Prop) : ℚ := by
  classical
  exact 3^(Fintype.card I) / 6 *
    ∑ σ : Equiv.Perm (Fin 3), E w (fun x =>
      if (∀ i, color (x i) = σ (lab i)) ∧ (∀ i j, edge i j → adj (x i) (x j))
      then 1 else 0)

theorem moment_nonneg (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (color : V → Fin 3)
    (adj : V → V → Prop) (lab : I → Fin 3) (edge : I → I → Prop) :
    0 ≤ moment w color adj lab edge := by
  classical
  unfold moment
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun σ _ => E_nonneg w hw _ fun _ => by split <;> norm_num

theorem moment_upper (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (color : V → Fin 3)
    (adj : V → V → Prop) (lab : I → Fin 3) (edge : I → I → Prop) (b : ℚ)
    (hmass : ∀ c, (∑ v, if color v = c then w v else 0) ≤ b) :
    moment w color adj lab edge ≤ (3*b)^(Fintype.card I) := by
  classical
  have hc : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by rw [Fintype.card_perm]; decide
  unfold moment
  calc
    _ ≤ 3^Fintype.card I / 6 * ∑ _σ : Equiv.Perm (Fin 3), b ^ Fintype.card I := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro σ _
      calc
        _ ≤ E w (fun x => ∏ i, if color (x i) = σ (lab i) then (1:ℚ) else 0) := by
          apply E_mono w hw
          intro x
          split
          · rename_i h; simp [h.1]
          · exact Finset.prod_nonneg fun i _ => by split <;> norm_num
        _ = ∏ i, ∑ v, if color v = σ (lab i) then w v else 0 := by
          rw [E_prod w (fun i v => if color v = σ (lab i) then (1:ℚ) else 0)]
          simp [mul_ite]
        _ ≤ ∏ _i : I, b := by
          apply Finset.prod_le_prod
          · intro i _; exact Finset.sum_nonneg fun v _ => (ite_nonneg (hw v) le_rfl)
          · intro i _; exact hmass _
        _ = _ := by simp
    _ = _ := by simp [hc, mul_pow]; ring

theorem moment_iso (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (l : I → Fin 3) (l' : K → Fin 3) (r : I → I → Prop) (r' : K → K → Prop)
    (e : I ≃ K) (π : Equiv.Perm (Fin 3)) (hl : ∀ i, l i = π (l' (e i)))
    (hr : ∀ i j, r i j ↔ r' (e i) (e j)) :
    moment w color adj l r = moment w color adj l' r' := by
  classical
  unfold moment
  rw [Fintype.card_congr e]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight π)
  intro σ
  rw [E_relabel w e]
  congr 1
  funext x
  have hcomp : (Equiv.mulRight π) σ = σ * π := rfl
  simp only [Function.comp_apply, hcomp, Equiv.Perm.mul_apply]
  congr 1
  apply propext
  constructor
  · intro ⟨hlx, hrx⟩
    constructor
    · intro k; obtain ⟨i, rfl⟩ := e.surjective k
      simpa only [hl i] using hlx i
    · intro m n; obtain ⟨i, rfl⟩ := e.surjective m; obtain ⟨j, rfl⟩ := e.surjective n
      exact fun h => hrx i j ((hr i j).mpr h)
  · intro ⟨hlx, hrx⟩
    exact ⟨fun i => (hl i) ▸ hlx (e i), fun i j h => hrx _ _ ((hr i j).mp h)⟩

theorem moment_zero (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (lab : I → Fin 3) (edge : I → I → Prop)
    (h : ∀ (σ : Equiv.Perm (Fin 3)) (x : I → V), (∀ i, color (x i) = σ (lab i)) →
      (∀ i j, edge i j → adj (x i) (x j)) → False) :
    moment w color adj lab edge = 0 := by
  classical
  unfold moment E
  have hn : ∀ (σ : Equiv.Perm (Fin 3)) (x : I → V),
      ¬((∀ i, color (x i) = σ (lab i)) ∧ ∀ i j, edge i j → adj (x i) (x j)) :=
    fun σ x hx => h σ x hx.1 hx.2
  simp [hn]

theorem moment_mono_forbidden (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hcol : ∀ u v, adj u v → color u ≠ color v)
    (lab : I → Fin 3) (edge : I → I → Prop) (i j : I)
    (hij : edge i j) (hlij : lab i = lab j) : moment w color adj lab edge = 0 := by
  apply moment_zero
  intro σ x hl he
  exact hcol _ _ (he i j hij) (by rw [hl i, hl j, hlij])

theorem moment_triangle_forbidden (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hfree : ∀ u v z, adj u v → adj u z → adj v z → False)
    (lab : I → Fin 3) (edge : I → I → Prop) (i j k : I)
    (hij : edge i j) (hik : edge i k) (hjk : edge j k) : moment w color adj lab edge = 0 := by
  apply moment_zero
  intro σ x _ he
  exact hfree _ _ _ (he i j hij) (he i k hik) (he j k hjk)

end SparseHalfSample

/- ### RootEvents -/
namespace SparseHalfSample

variable {V : Type} [Fintype V] {n k : ℕ}

/-- Integrate a named rooted function, including exactly the normalization of a
raw certificate moment. The graph and named color map are captured by F. -/
noncomputable def named (w : V → ℚ) (F : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) : ℚ := by
  classical
  exact 3^n / 6 * ∑ σ, E w (F σ)

theorem named_nonneg (w : V → ℚ) (hw : ∀ v, 0 ≤ w v)
    (F : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) (hF : ∀ σ x, 0 ≤ F σ x) :
    0 ≤ named w F := by
  classical
  unfold named
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => E_nonneg w hw _ (hF σ))

theorem named_add (w : V → ℚ) (F G : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) :
    named w (fun σ x => F σ x + G σ x) = named w F + named w G := by
  simp only [named, E_add, Finset.sum_add_distrib, mul_add]

theorem named_const (w : V → ℚ) (F : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) (r : ℚ) :
    named w (fun σ x => F σ x * r) = named w F * r := by
  simp only [named, E_mul_const, ← Finset.sum_mul, mul_assoc]

theorem named_sub (w : V → ℚ) (F G : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) :
    named w (fun σ x => F σ x - G σ x) = named w F - named w G := by
  simp [named, E, mul_sub, Finset.sum_sub_distrib]

/-- Pull in a fresh block after the root, using chronological array positions. -/
theorem E_append (w : V → ℚ) (F : (Fin (n+k) → V) → ℚ) :
    E w F = E w (fun a : Fin n → V => E w (fun b : Fin k → V => F (Fin.append a b))) := by
  rw [E_relabel w (finSumFinEquiv (m:=n) (n:=k)).symm]
  convert E_split w (fun a b => F (Fin.append a b)) using 1
  congr 1
  funext x
  congr 1
  ext i
  induction i using Fin.addCases with
  | left i => simp [Fin.append_left, Function.comp_apply]
  | right j => simp [Fin.append_right, Function.comp_apply]

theorem named_append (w : V → ℚ) (F : Equiv.Perm (Fin 3) → (Fin (n+k) → V) → ℚ) :
    named w F = named w (fun σ (a : Fin n → V) =>
      E w (fun b : Fin k → V => F σ (Fin.append a b)) * 3^k) := by
  classical
  unfold named
  simp_rw [E_append (n:=n) (k:=k) w (F _), E_mul_const]
  rw [← Finset.sum_mul, pow_add]
  ring

/-- Root-plus-extension gluing: conditional on the naming and the shared
root, independently sampled fresh flags multiply. -/
theorem E_glue (w : V → ℚ) (F : (Fin n → V) → ℚ) (G : (Fin k → V) → ℚ) :
    E w (fun x : Fin (n+k) → V => F (fun i => x (Fin.castAdd k i)) *
      G (fun j => x (Fin.natAdd n j))) = E w F * E w G := by
  rw [E_append]
  simp only [Fin.append_left, Fin.append_right]
  simp_rw [mul_comm (F _) (G _), E_mul_const w G]
  simpa only [mul_comm (E w G) (F _)] using E_mul_const w F (E w G)

/-- Derived-moment inclusion/exclusion, with zero adjacent positions permitted. -/
theorem named_split_event (w : V → ℚ) (P Q : Equiv.Perm (Fin 3) → (Fin n → V) → Prop) :
    (by classical exact named w (fun σ x => if P σ x ∧ ¬ Q σ x then 1 else 0)) =
    (by classical exact named w (fun σ x => if P σ x then 1 else 0)) -
      (by classical exact named w (fun σ x => if P σ x ∧ Q σ x then 1 else 0)) := by
  classical
  rw [← named_sub]
  congr 1
  funext σ x
  by_cases hp : P σ x <;> by_cases hq : Q σ x <;> simp [hp,hq]

end SparseHalfSample

/- ### GraphPatterns -/
namespace Erdos128.H2Cert

open SparseHalfSample

variable {V : Type} [Fintype V]

/-- Required graph edges evaluated on a concrete tuple, not a random graph limit. -/
def reqEvent (adj : V → V → Prop) (n mask : ℕ) (x : Fin n → V) : Prop :=
  ∀ i j : Fin n, i ≠ j → mask.testBit (bitIndex i.val j.val) = true → adj (x i) (x j)

/-- In an actual graph, a new single required bit tests exactly the pair(s)
of coordinates sharing that bit index. This form needs no inverse bit table. -/
def bitEvent (adj : V → V → Prop) (n z : ℕ) (x : Fin n → V) : Prop :=
  ∀ i j : Fin n, i ≠ j → z = bitIndex i.val j.val → adj (x i) (x j)

omit [Fintype V] in
theorem req_or_bit (adj : V → V → Prop) (n mask z : ℕ) (x : Fin n → V) :
    reqEvent adj n (mask ||| 2^z) x ↔ reqEvent adj n mask x ∧ bitEvent adj n z x := by
  simp only [reqEvent, bitEvent, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq]
  grind

def labEvent (color : V → Fin 3) (cl : List (Fin 3)) (σ : Equiv.Perm (Fin 3))
    (x : Fin cl.length → V) : Prop := ∀ i, color (x i) = σ (cl.get i)

noncomputable def X (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (p : Pattern) : ℚ := moment w color adj p.colors.get (reqAdj p)

/-- Exact rooted observation: all required edges and no explicit forbidden bit. -/
noncomputable def observation (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (cl : List (Fin 3)) (req : ℕ) (absent : List ℕ) : ℚ := by
  classical
  exact named w (fun σ x => if labEvent color cl σ x ∧ reqEvent adj cl.length req x ∧
    ∀ z ∈ absent, ¬bitEvent adj cl.length z x then 1 else 0)

theorem observation_nil (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (cl : List (Fin 3)) (mask : ℕ) :
    observation w color adj cl mask [] = X w color adj ⟨cl,mask⟩ := by
  classical
  simp only [observation, X, moment, named, Fintype.card_fin, reqAdj, List.not_mem_nil,
    false_implies, implies_true, and_true, labEvent, reqEvent, and_imp]

theorem observation_cons (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (cl : List (Fin 3)) (mask z : ℕ) (zs : List ℕ) :
    observation w color adj cl mask (z::zs) = observation w color adj cl mask zs -
      observation w color adj cl (mask ||| 2^z) zs := by
  classical
  unfold observation
  rw [← named_sub]
  congr 1
  funext σ x
  rw [req_or_bit]
  simp only [List.mem_cons, forall_eq_or_imp]
  by_cases hz : bitEvent adj cl.length z x <;> simp [hz]

theorem ieFold_sound (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (cl : List (Fin 3)) (mask : ℕ) (absent : List ℕ) :
    ieFold (X w color adj) cl mask absent = observation w color adj cl mask absent := by
  induction absent generalizing mask with
  | nil => exact (observation_nil w color adj cl mask).symm
  | cons z zs ih =>
    rw [ieFold, ih, ih, observation_cons]

theorem induced_nonneg (w : V → ℚ) (hw : ∀ v, 0 ≤ w v)
    (color : V → Fin 3) (adj : V → V → Prop) (p : Pattern) (mask : ℕ) :
    0 ≤ I (X w color adj) p mask := by
  unfold I
  rw [ieFold_sound]
  exact named_nonneg w hw _ fun _ _ => by split <;> norm_num

end Erdos128.H2Cert

/- ### EdgePrefix -/
namespace Erdos128.H2Cert

variable {V : Type} {n k : ℕ}

def nbits (n : ℕ) := n*(n-1)/2

theorem nbits_mono {a b : ℕ} (h : a ≤ b) : nbits a ≤ nbits b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem bitIndex_ge_left {n i j : ℕ} (h : n ≤ i) : nbits n ≤ bitIndex i j := by
  apply le_trans (nbits_mono (h.trans (Nat.le_max_left _ _)))
  exact Nat.le_add_right _ _

theorem bitIndex_ge_right {n i j : ℕ} (h : n ≤ j) : nbits n ≤ bitIndex i j := by
  apply le_trans (nbits_mono (h.trans (Nat.le_max_right _ _)))
  exact Nat.le_add_right _ _

/-- All edge requirements whose numbers lie in the initial block concern
only that block. This is valid for any predicate of the bit index. -/
theorem prefix_rule (adj : V → V → Prop) (t : ℕ → Prop)
    (ht : ∀ z, nbits n ≤ z → ¬t z) (a : Fin n → V) (b : Fin k → V) :
    (∀ i j : Fin (n+k), i ≠ j → t (bitIndex i.val j.val) →
        adj (Fin.append a b i) (Fin.append a b j)) ↔
      ∀ i j : Fin n, i≠j → t (bitIndex i.val j.val) → adj (a i) (a j) := by
  constructor
  · intro h i j hij hp
    have hh := h (Fin.castAdd k i) (Fin.castAdd k j)
      (fun hh => hij (Fin.ext (congrArg (fun v : Fin (n+k) => v.val) hh))) hp
    simpa only [Fin.append_left] using hh
  · intro h i j hij hp
    by_cases hi : i.val<n
    · by_cases hj : j.val<n
      · let ii : Fin n := ⟨i.val,hi⟩
        let jj : Fin n := ⟨j.val,hj⟩
        have ei : i = Fin.castAdd k ii := Fin.ext rfl
        have ej : j = Fin.castAdd k jj := Fin.ext rfl
        have hb : ii ≠ jj := fun eq => hij (ei.trans ((congrArg (Fin.castAdd k) eq).trans ej.symm))
        rw [ei,ej,Fin.append_left,Fin.append_left]
        exact h ii jj hb hp
      · exact False.elim (ht _ (bitIndex_ge_right (Nat.le_of_not_gt hj)) hp)
    · exact False.elim (ht _ (bitIndex_ge_left (Nat.le_of_not_gt hi)) hp)

theorem req_prefix (adj : V → V → Prop) (mask : ℕ) (hm : mask < 2^nbits n)
    (a : Fin n → V) (b : Fin k → V) :
    reqEvent adj (n+k) mask (Fin.append a b) ↔ reqEvent adj n mask a := by
  refine prefix_rule adj (fun z => mask.testBit z = true) ?_ a b
  intro z hz h
  have hh : mask < 2^z := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hz)
  simp [Nat.testBit_lt_two_pow hh] at h

theorem bit_prefix (adj : V → V → Prop) (z : ℕ) (hz : z < nbits n)
    (a : Fin n → V) (b : Fin k → V) :
    bitEvent adj (n+k) z (Fin.append a b) ↔ bitEvent adj n z a := by
  apply prefix_rule
  intros; omega

end Erdos128.H2Cert

/- ### Marginals -/
namespace Erdos128.H2Cert

open SparseHalfSample

variable {V : Type} [Fintype V] {n k : ℕ}

theorem filter_range_stable {m n : ℕ} (hmn : m ≤ n) (p : ℕ → Bool)
    (hp : ∀ i, m ≤ i → p i = false) :
    (List.range n).filter p = (List.range m).filter p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [List.range_add, List.filter_append]
  suffices hh : ((List.range d).map (m+·)).filter p = [] by simp [hh]
  rw [List.filter_eq_nil_iff]
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  simp [hp _ (Nat.le_add_right _ _)]

theorem forb_extend (cl cs : List (Fin 3)) (req mask : ℕ) (hm : mask < 2 ^ nbits cl.length) :
    forbBits ⟨cl++cs,req⟩ mask = forbBits ⟨cl,req⟩ mask := by
  unfold forbBits allIndices
  apply filter_range_stable
  · exact nbits_mono (by simp)
  · intro j hj
    have hh := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by decide : 0<2) hj))
    simp [hh]

theorem forb_small (cl : List (Fin 3)) (req mask z : ℕ)
    (hz : z ∈ forbBits ⟨cl,req⟩ mask) : z < nbits cl.length := by
  exact List.mem_range.mp (List.mem_filter.mp hz).1

def graft (cl cs : List (Fin 3)) (a : Fin cl.length → V) (b : Fin cs.length → V) :
    Fin (cl++cs).length → V :=
  Fin.append a b ∘ Fin.cast (List.length_append (as:=cl) (bs:=cs))

omit [Fintype V] in
theorem lab_graft (color : V → Fin 3) (cl cs : List (Fin 3)) (σ : Equiv.Perm (Fin 3))
    (a : Fin cl.length → V) (b : Fin cs.length → V) :
    labEvent color (cl++cs) σ (graft cl cs a b) ↔
      labEvent color cl σ a ∧ labEvent color cs σ b := by
  let h : (cl++cs).length = cl.length+cs.length := List.length_append
  have he (f : Fin (cl++cs).length → Prop) :
      (∀ j, f j) ↔ ∀ i : Fin (cl.length+cs.length), f (Fin.cast h.symm i) := by
    constructor
    · exact fun H i => H _
    · intro H j; simpa using H (Fin.cast h j)
  unfold labEvent
  rw [he]
  have hl (i : Fin cl.length) : (cl++cs).get (Fin.cast h.symm (Fin.castAdd cs.length i)) =
      cl.get i := List.getElem_append_left i.isLt
  have hr (j : Fin cs.length) : (cl++cs).get (Fin.cast h.symm (Fin.natAdd cl.length j)) =
      cs.get j := by
    change (cl++cs)[cl.length+j.val] = cs[j.val]
    simpa only [Nat.add_comm j.val cl.length] using (List.getElem_append_right' cl j.isLt).symm
  have gb (i : Fin (cl.length+cs.length)) :
      graft cl cs a b (Fin.cast h.symm i) = Fin.append a b i := by simp [graft]
  constructor
  · intro H
    exact ⟨fun i => by simpa only [gb,Fin.append_left,hl] using H (Fin.castAdd cs.length i),
      fun j => by simpa only [gb,Fin.append_right,hr] using H (Fin.natAdd cl.length j)⟩
  · rintro ⟨ha,hb⟩ i
    induction i using Fin.addCases with
    | left i => simpa only [gb,Fin.append_left,hl] using ha i
    | right j => simpa only [gb,Fin.append_right,hr] using hb j

omit [Fintype V] in
theorem req_cast {n m : ℕ} (h : n=m) (adj : V → V → Prop) (r : ℕ) (x : Fin m → V) :
    reqEvent adj n r (x ∘ Fin.cast h) ↔ reqEvent adj m r x := by subst m; rfl

omit [Fintype V] in
theorem bit_cast {n m : ℕ} (h : n=m) (adj : V → V → Prop) (z : ℕ) (x : Fin m → V) :
    bitEvent adj n z (x ∘ Fin.cast h) ↔ bitEvent adj m z x := by subst m; rfl

theorem named_graft (w : V → ℚ) (cl cs : List (Fin 3))
    (F : Equiv.Perm (Fin 3) → (Fin (cl++cs).length → V) → ℚ) :
    named w F = named w (fun σ (a : Fin cl.length → V) =>
      E w (fun b : Fin cs.length → V => F σ (graft cl cs a b)) * 3^cs.length) := by
  let h : (cl++cs).length = cl.length+cs.length := List.length_append
  have hcast {n m : ℕ} (h0 : n=m) (F : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) :
      named w F = named w (fun σ (x : Fin m → V) => F σ (x ∘ Fin.cast h0)) := by
    subst m; rfl
  rw [hcast h F]
  exact named_append w _

end Erdos128.H2Cert

/- ### FlagGlue -/
namespace Erdos128.H2Cert

open SparseHalfSample

variable {V : Type} [Fintype V]

noncomputable def χ (P : Prop) : ℚ := by classical exact if P then 1 else 0

theorem χ_nonneg (P : Prop) : 0 ≤ χ P := by classical unfold χ; split <;> norm_num

theorem χ_and (P Q : Prop) : χ (P ∧ Q) = χ P * χ Q := by
  classical
  by_cases hp : P <;> by_cases hq : Q <;> simp [χ,hp,hq]

def obsP (color : V → Fin 3) (adj : V → V → Prop) (p : Pattern) (mask : ℕ)
    (σ : Equiv.Perm (Fin 3)) (a : Fin p.colors.length → V) : Prop :=
  labEvent color p.colors σ a ∧ reqEvent adj p.colors.length p.mask a ∧
    ∀ z ∈ forbBits p mask, ¬bitEvent adj p.colors.length z a

theorem I_eq_named (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (p : Pattern) (mask : ℕ) :
    I (X w color adj) p mask = named w (fun σ x => χ (obsP color adj p mask σ x)) := by
  unfold I
  rw [ieFold_sound]
  unfold observation χ obsP
  congr 1
  funext σ x
  split_ifs <;> rfl

/-- The semantics of adding fresh slots with specified color and edge
requirements. The combinatorial premise is a pointwise checked equivalence
of two finite pattern predicates, not an independence assumption. -/
theorem conditional_glue (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (root : Pattern) (cs : List (Fin 3)) (mask : ℕ) (g absent : ℕ)
    (T : Equiv.Perm (Fin 3) → (Fin root.colors.length → V) → (Fin cs.length → V) → Prop)
    (hh : ∀ σ a b,
      obsP color adj ⟨root.colors++cs,g⟩ absent σ (graft root.colors cs a b) ↔
      obsP color adj root mask σ a ∧ T σ a b) :
    I (X w color adj) ⟨root.colors++cs,g⟩ absent = named w (fun σ a =>
      χ (obsP color adj root mask σ a) * (3^cs.length * E w (fun b => χ (T σ a b)))) := by
  classical
  rw [I_eq_named, named_graft w root.colors cs]
  congr 1
  funext σ a
  simp_rw [hh, χ_and]
  rw [show (fun b => χ (obsP color adj root mask σ a) * χ (T σ a b)) =
    fun b => χ (T σ a b) * χ (obsP color adj root mask σ a) by funext b; ring]
  rw [E_mul_const]
  ring

omit [Fintype V] in
theorem isolate_split (color : V → Fin 3) (adj : V → V → Prop)
    (root : Pattern) (cs : List (Fin 3)) (mask : ℕ)
    (hg : root.mask < 2 ^ nbits root.colors.length) (hm : mask < 2^nbits root.colors.length)
    (σ : Equiv.Perm (Fin 3)) (a : Fin root.colors.length → V) (b : Fin cs.length → V) :
    obsP color adj ⟨root.colors++cs,root.mask⟩ mask σ (graft root.colors cs a b) ↔
      obsP color adj root mask σ a ∧ labEvent color cs σ b := by
  unfold obsP
  dsimp only
  rw [lab_graft]
  have hreq :
      reqEvent adj (root.colors++cs).length root.mask (graft root.colors cs a b) ↔
        reqEvent adj root.colors.length root.mask a :=
    (req_cast _ _ _ _).trans (req_prefix adj _ hg a b)
  rw [hreq, forb_extend _ _ _ _ hm]
  have hbit (z) (hz : z ∈ forbBits root mask) :
      bitEvent adj (root.colors++cs).length z (graft root.colors cs a b) ↔
        bitEvent adj root.colors.length z a :=
    (bit_cast _ _ _ _).trans (bit_prefix adj _ (forb_small _ _ _ _ hz) a b)
  constructor
  · rintro ⟨⟨hc,hd⟩,hr,ht⟩
    exact ⟨⟨hc,hr,fun z hz h => ht z hz ((hbit z hz).mpr h)⟩,hd⟩
  · rintro ⟨⟨hc,hr,ht⟩,hd⟩
    exact ⟨⟨hc,hd⟩,hr,fun z hz h => ht z hz ((hbit z hz).mp h)⟩

noncomputable def colorMass (w : V → ℚ) (color : V → Fin 3) (c : Fin 3) : ℚ :=
  ∑ v, if color v = c then w v else 0

theorem label_probability (w : V → ℚ) (color : V → Fin 3) (cs : List (Fin 3))
    (σ : Equiv.Perm (Fin 3)) :
    E w (fun b => χ (labEvent color cs σ b)) = ∏ i : Fin cs.length, colorMass w color (σ (cs.get i)) := by
  classical
  have hp (x : Fin cs.length → V) :
      χ (labEvent color cs σ x) = ∏ i : Fin cs.length, χ (color (x i) = σ (cs.get i)) := by
    by_cases h : labEvent color cs σ x
    · simp [χ,h,show ∀ i, color (x i) = σ (cs.get i) from h]
    · have hnot : ¬∀ i, color (x i) = σ (cs.get i) := h
      push Not at hnot
      obtain ⟨i,hi⟩ := hnot
      have hzero : χ (color (x i) = σ (cs.get i)) = 0 := if_neg hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
      simp [χ,h]
  simp_rw [hp]
  rw [E_prod w (fun i v => χ (color v = σ (cs.get i)))]
  simp [χ, mul_ite, colorMass]

theorem isolate_moment (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (root : Pattern) (cs : List (Fin 3)) (mask : ℕ)
    (hg : root.mask < 2 ^ nbits root.colors.length) (hm : mask < 2^nbits root.colors.length) :
    I (X w color adj) ⟨root.colors++cs,root.mask⟩ mask = named w (fun σ a =>
      χ (obsP color adj root mask σ a) *
        (3^cs.length * ∏ i : Fin cs.length, colorMass w color (σ (cs.get i)))) := by
  rw [conditional_glue w color adj root cs mask root.mask mask
     (fun σ _ b => labEvent color cs σ b) (isolate_split color adj root cs mask hg hm)]
  simp_rw [label_probability]

end Erdos128.H2Cert

/- ### BitPairs -/
namespace Erdos128.H2Cert

theorem nbits_succ (n : ℕ) : nbits (n+1) = nbits n+n := by
  simp only [nbits, ← Nat.choose_two_right]
  rw [Nat.choose_succ_succ]
  simp [Nat.add_comm]

theorem bitIndex_order {i j : ℕ} (h : j ≤ i) : bitIndex i j = nbits i+j := by
  simp [bitIndex,nbits,max_eq_left h,min_eq_right h]

theorem bitIndex_symm (i j : ℕ) : bitIndex i j = bitIndex j i := by
  simp only [bitIndex,max_comm i j,min_comm i j]

theorem bitIndex_less {i j n : ℕ} (i0 : i < n) (j0 : j < n) (hij : i ≠ j) :
    bitIndex i j < nbits n := by
  have hh (i j : ℕ) (h : j < i) (hi : i < n) : bitIndex i j < nbits n := by
    rw [bitIndex_order h.le]
    have h1 := nbits_mono (Nat.succ_le_of_lt hi)
    rw [nbits_succ] at h1
    omega
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [bitIndex_symm]; exact hh _ _ h j0
  · exact hh _ _ h i0

theorem bitIndex_pair {i j u v : ℕ} (hij : i ≠ j) (huv : u ≠ v)
    (e : bitIndex i j = bitIndex u v) : (i=u ∧ j=v) ∨ (i=v ∧ j=u) := by
  have core (a b c d : ℕ) (hb : b<a) (hd : d<c) (he : bitIndex a b=bitIndex c d) :
      a=c ∧ b=d := by
    rw [bitIndex_order hb.le,bitIndex_order hd.le] at he
    have ac : a=c := by
      by_contra! h
      rcases Nat.lt_or_gt_of_ne h with h | h
      · have m := nbits_mono (Nat.succ_le_of_lt h)
        rw [nbits_succ] at m; omega
      · have m := nbits_mono (Nat.succ_le_of_lt h)
        rw [nbits_succ] at m; omega
    subst c; exact ⟨rfl, by omega⟩
  rcases Nat.lt_or_gt_of_ne hij with ij | ji <;> rcases Nat.lt_or_gt_of_ne huv with uv | vu
  · rw [bitIndex_symm i j,bitIndex_symm u v] at e
    obtain ⟨h1,h2⟩ := core _ _ _ _ ij uv e; exact Or.inl ⟨h2,h1⟩
  · rw [bitIndex_symm i j] at e
    obtain ⟨h1,h2⟩ := core _ _ _ _ ij vu e; exact Or.inr ⟨h2,h1⟩
  · rw [bitIndex_symm u v] at e
    exact Or.inr (core _ _ _ _ ji uv e)
  · exact Or.inl (core _ _ _ _ ji vu e)

theorem bitEvent_at {V : Type} (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    {n : ℕ} (x : Fin n → V) (i j : Fin n) (hij : i ≠ j) :
    bitEvent adj n (bitIndex i.val j.val) x ↔ adj (x i) (x j) := by
  constructor
  · exact fun h => h i j hij rfl
  · intro h p q hpq he
    rcases bitIndex_pair (fun e => hij (Fin.ext e)) (fun e => hpq (Fin.ext e)) he with
      ⟨a,b⟩ | ⟨a,b⟩
    · simpa only [← Fin.ext a, ← Fin.ext b] using h
    · simpa only [← Fin.ext a, ← Fin.ext b] using hs _ _ h

theorem forb_add_above (r : Pattern) (mask z : ℕ) (hz : nbits r.colors.length ≤ z) :
    forbBits {r with mask := r.mask ||| 2^z} mask = forbBits r mask := by
  unfold forbBits
  apply List.filter_congr
  intro i hi
  have hlt : i < nbits r.colors.length := List.mem_range.mp hi
  have hne : z ≠ i := by omega
  simp [Nat.testBit_or,hne]

end Erdos128.H2Cert

/- ### RowTerms -/
namespace Erdos128.H2Cert

def colors3 : List (Fin 3) := [0,1,2]
def append (r : Pattern) (p : List (Fin 3)) (g : Nat) : Pattern := ⟨r.colors ++ p, g⟩
def atom (k : ℚ) (p : Pattern) (mask : Nat) : Term := ⟨k,p,mask⟩
def scaleTerms (s : ℚ) : List Term → List Term := List.map fun t => {t with coeff := s*t.coeff}
def dropBit (mask pos : Nat) : Nat := if mask.testBit pos then mask-2^pos else mask

def uterms (r : Pattern) (mask i j : Nat) : List Term :=
  let n := r.colors.length
  [atom (3/2) r mask] ++ colors3.flatMap fun col =>
    [atom (-1) (append r [col] (r.mask ||| edgeBit n i)) mask,
     atom (-1) (append r [col] (r.mask ||| edgeBit n j)) mask,
     atom 1 (append r [col] (r.mask ||| edgeBit n i ||| edgeBit n j)) mask]

def words (alphabet : List (Fin 3)) : Nat → List (List (Fin 3))
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun x => (words alphabet n).map (x :: ·)

def harmonicTerms (r : Pattern) (B : Fin 3) (k : Nat) (T : ℚ) : List Term :=
  let a := colors3.filter (· != B)
  let t := r.colors.length
  let mask := colorMask r.colors
  [atom (-(2/25)) r mask] ++
    a.map (fun x => atom (1/9) (append r [B,x] (r.mask ||| edgeBit (t+1) t)) mask) ++
    (List.range k).flatMap fun n =>
      (words a (n+2)).map fun w =>
        let coef : ℚ := -( (-1 : ℚ)^n * (k.choose (n+1)) / (T^(n+1) * 3^(n+3)))
        let m := ((List.range w.length).map fun i => edgeBit (t+i+1) t).sum
        atom (if w[0]? == w[1]? then coef else -coef) (append r (B::w) (r.mask ||| m)) mask

def profileTerms (r : Pattern) (tab : List Probe) (R : ℚ) : List Term :=
  let t := r.colors.length
  tab.flatMap fun u => tab.flatMap fun v =>
    let k := r.mask ||| (u.bits * 2^(t*(t-1)/2)) ||| (v.bits * 2^((t+1)*t/2))
    let p := append r [u.col,v.col] k
    let mask := dropBit (colorMask p.colors) (bitIndex (t+1) t)
    let w : ℚ := -4*(4/25)*u.val*v.val + ((1/4)-(4/25))/R*(2*u.val-1-R)*(2*v.val-1-R)
    [atom w p mask] ++ (if u.col = v.col then [] else [atom (4*u.val*v.val) {p with mask := k ||| edgeBit (t+1) t} mask])

/-- In a square flag the stored colors are new slots only; the edge numbering
is relative to the concatenated list of roots followed by those new slots. -/
def sqTerms (r : Pattern) (flags : List (Pattern × ℚ)) (factor : Option (Nat × Nat)) : List Term :=
  let t := r.colors.length
  let mask := colorMask r.colors
  flags.flatMap fun (p,z) => flags.flatMap fun (q,w) =>
    let extras := p.colors.length
    let code := ((edgePairs (t+q.colors.length)).filter fun (i,j) => q.mask.testBit (bitIndex i j)).foldl
      (fun a (i,j) => a ||| edgeBit (i+extras) (if j<t then j else j+extras)) (r.mask ||| p.mask)
    let joint := append r (p.colors++q.colors) code
    match factor with
    | none => [atom (z*w) joint mask]
    | some (i,j) => scaleTerms (z*w) (uterms joint mask i j)

def terms : Row → List Term
  | .addMarg r =>
    [atom (-3) r 0] ++ colors3.map fun col => atom 1 (append r [col] r.mask) 0
  | .host r => [atom 1 r (colorMask r.colors)]
  | .mass r c upper =>
    let mask := colorMask r.colors
    [atom (if upper then -1 else 1) (append r [c] r.mask) mask,
     atom (if upper then 213/200 else -(87/100)) r mask]
  | .density r upper =>
    let t := r.colors.length
    let mask := colorMask r.colors
    [atom (if upper then 1/4 else -(6/25)) r mask] ++ colors3.flatMap fun i =>
      (colors3.filter (· != i)).map fun j =>
        atom (if upper then -(1/9) else 1/9) (append r [i,j] (r.mask ||| edgeBit (t+1) t)) mask
  | .union2 r i j => uterms r (colorMask r.colors) i j
  | .harmonic r B k T => harmonicTerms r B k T
  | .profile r p T => profileTerms r p T
  | .square r f u => sqTerms r f u

end Erdos128.H2Cert

/- ### FirstRows -/
namespace Erdos128.H2Cert

open SparseHalfSample

variable {V : Type} [Fintype V] {n : ℕ}

theorem named_mono (w : V → ℚ) (hw : ∀ v, 0 ≤ w v)
    (F G : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) (h : ∀ σ a, F σ a ≤ G σ a) :
    named w F ≤ named w G := by
  unfold named
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun σ _ => E_mono w hw _ _ (h σ)

theorem named_sum {J : Type} [Fintype J] (w : V → ℚ)
    (F : J → Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) :
    (∑ j, named w (F j)) = named w (fun σ x => ∑ j, F j σ x) := by
  classical
  unfold named E
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]

theorem total_colorMass (w : V → ℚ) (color : V → Fin 3) (σ : Equiv.Perm (Fin 3)) :
    ∑ c, colorMass w color (σ c) = ∑ v, w v := by
  classical
  rw [Equiv.sum_comp σ (colorMass w color)]
  unfold colorMass
  rw [Finset.sum_comm]
  simp

theorem isolate_one (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (root : Pattern) (c : Fin 3) (mask : ℕ)
    (hg : root.mask < 2 ^ nbits root.colors.length) (hm : mask < 2^nbits root.colors.length) :
    I (X w color adj) (append root [c] root.mask) mask =
      named w (fun σ a => χ (obsP color adj root mask σ a) * (3*colorMass w color (σ c))) := by
  have hh (σ : Equiv.Perm (Fin 3)) :
      (∏ i : Fin [c].length, colorMass w color (σ ([c].get i))) = colorMass w color (σ c) := by
    change (∏ i : Fin 1, colorMass w color (σ ([c].get i))) = _
    rw [Fin.prod_univ_one]; rfl
  unfold append
  rw [isolate_moment w color adj root [c] mask hg hm]
  congr 1
  funext σ a
  rw [hh]
  norm_num

theorem add_marginal (w : V → ℚ) (hnorm : ∑ v, w v = 1)
    (color : V → Fin 3) (adj : V → V → Prop) (r : Pattern)
    (hg : r.mask < 2 ^ nbits r.colors.length) :
    termsEval (X w color adj) (terms (.addMarg r)) = 0 := by
  classical
  have hm : 0 < 2^nbits r.colors.length := by positivity
  have hsum : (∑ c : Fin 3, I (X w color adj) (append r [c] r.mask) 0) =
      I (X w color adj) r 0 * 3 := by
    simp_rw [isolate_one w color adj r _ _ hg hm]
    rw [named_sum, I_eq_named, ← named_const]
    congr 1
    funext σ a
    simp only [← mul_assoc, ← Finset.mul_sum, total_colorMass, hnorm, mul_one]
  simpa [terms, colors3, atom, termsEval, Fin.sum_univ_three, add_assoc] using
    (show -3 * I (X w color adj) r 0 + ∑ c : Fin 3,
      I (X w color adj) (append r [c] r.mask) 0 = 0 by rw [hsum]; ring)

theorem host_pos (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (color : V → Fin 3)
    (adj : V → V → Prop) (r : Pattern) :
    0 ≤ termsEval (X w color adj) (terms (.host r)) := by
  simpa [terms, termsEval, atom] using induced_nonneg w hw color adj r (colorMask r.colors)

theorem mass_valid (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (color : V → Fin 3)
    (adj : V → V → Prop) (r : Pattern) (c : Fin 3) (upper : Bool)
    (hg : r.mask < 2^nbits r.colors.length) (hm : colorMask r.colors < 2^nbits r.colors.length)
    (hb : ∀ c, 29/100 ≤ colorMass w color c ∧ colorMass w color c ≤ 71/200) :
    0 ≤ termsEval (X w color adj) (terms (.mass r c upper)) := by
  have h1 := isolate_one w color adj r c _ hg hm
  let f := fun σ a => χ (obsP color adj r (colorMask r.colors) σ a)
  have hlo : named w f * (87/100) ≤ I (X w color adj) (append r [c] r.mask) (colorMask r.colors) := by
    rw [h1, ← named_const]
    apply named_mono w hw
    intro σ a
    exact mul_le_mul_of_nonneg_left (by linarith [(hb (σ c)).1]) (χ_nonneg _)
  have hhi : I (X w color adj) (append r [c] r.mask) (colorMask r.colors) ≤ named w f * (213/200) := by
    rw [h1, ← named_const]
    apply named_mono w hw
    intro σ a
    exact mul_le_mul_of_nonneg_left (by linarith [(hb (σ c)).2]) (χ_nonneg _)
  have eqn : named w f = I (X w color adj) r (colorMask r.colors) := (I_eq_named ..).symm
  rw [eqn] at hlo hhi
  cases upper <;> simp [terms,termsEval,atom] <;> linarith

end Erdos128.H2Cert

/- ### AddedEdges -/
namespace Erdos128.H2Cert

open SparseHalfSample

variable {V : Type} [Fintype V]

theorem forb_add_bit (p : Pattern) (mask z : ℕ) (hz : mask.testBit z = false) :
    forbBits {p with mask := p.mask ||| 2^z} mask = forbBits p mask := by
  unfold forbBits
  apply List.filter_congr
  intro i _
  by_cases hi : z=i
  · subst i; simp [hz]
  · simp [Nat.testBit_or, hi]

omit [Fintype V] in
theorem obsP_more_bit (color : V → Fin 3) (adj : V → V → Prop)
    (p : Pattern) (mask z : ℕ) (hz : mask.testBit z = false)
    (σ : Equiv.Perm (Fin 3)) (x : Fin p.colors.length → V) :
    obsP color adj {p with mask := p.mask ||| 2^z} mask σ x ↔
      obsP color adj p mask σ x ∧ bitEvent adj p.colors.length z x := by
  unfold obsP
  rw [forb_add_bit p mask z hz]
  simp only
  rw [req_or_bit]
  tauto

omit [Fintype V] in
theorem obsP_more_edge (color : V → Fin 3) (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    (p : Pattern) (mask : ℕ) (i j : Fin p.colors.length) (hij : i≠j)
    (hz : mask.testBit (bitIndex i.val j.val) = false)
    (σ : Equiv.Perm (Fin 3)) (x : Fin p.colors.length → V) :
    obsP color adj {p with mask := p.mask ||| edgeBit i.val j.val} mask σ x ↔
      obsP color adj p mask σ x ∧ adj (x i) (x j) := by
  rw [edgeBit, obsP_more_bit color adj p mask _ hz, bitEvent_at adj hs x i j hij]

def rootIndex (cl cs : List (Fin 3)) (i : Fin cl.length) : Fin (cl++cs).length :=
  Fin.cast (List.length_append (as:=cl) (bs:=cs)).symm (Fin.castAdd cs.length i)

def newIndex (cl cs : List (Fin 3)) (i : Fin cs.length) : Fin (cl++cs).length :=
  Fin.cast (List.length_append (as:=cl) (bs:=cs)).symm (Fin.natAdd cl.length i)

omit [Fintype V] in
theorem graft_root (cl cs : List (Fin 3)) (a : Fin cl.length → V) (b : Fin cs.length → V)
    (i : Fin cl.length) : graft cl cs a b (rootIndex cl cs i) = a i := by
  simp [graft, rootIndex]

omit [Fintype V] in
theorem graft_new (cl cs : List (Fin 3)) (a : Fin cl.length → V) (b : Fin cs.length → V)
    (i : Fin cs.length) : graft cl cs a b (newIndex cl cs i) = b i := by
  simp [graft, newIndex]

noncomputable def edgeMass (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (c d : Fin 3) : ℚ := E w (fun x : Fin 2 → V =>
      χ (color (x 0) = c ∧ color (x 1) = d ∧ adj (x 1) (x 0)))

omit [Fintype V] in
theorem pair_color (color : V → Fin 3) (c d : Fin 3)
    (σ : Equiv.Perm (Fin 3)) (b : Fin [c,d].length → V) :
    labEvent color [c,d] σ b ↔ color (b 0) = σ c ∧ color (b 1) = σ d := by
  constructor
  · exact fun h => ⟨h 0,h 1⟩
  · rintro ⟨h0,h1⟩ i
    change Fin 2 at i
    fin_cases i
    · exact h0
    · exact h1

theorem pair_edge (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (r : Pattern) (mask : ℕ)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : mask < 2^nbits r.colors.length)
    (c d : Fin 3) :
    I (X w color adj) (append r [c,d] (r.mask ||| edgeBit (r.colors.length+1) r.colors.length)) mask =
      named w (fun σ a => χ (obsP color adj r mask σ a) * (9*edgeMass w color adj (σ c) (σ d))) := by
  let i := newIndex r.colors [c,d] 1
  let j := newIndex r.colors [c,d] 0
  have hi : i.val = r.colors.length+1 := rfl
  have hj : j.val = r.colors.length := by simp [j,newIndex]
  have hij : i≠j := fun e => by have h := congrArg Fin.val e; rw [hi,hj] at h; omega
  have hz : mask.testBit (bitIndex i.val j.val) = false := by
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide)
      (bitIndex_ge_left (show r.colors.length ≤ i.val by omega))))
  unfold append
  have eb : edgeBit (r.colors.length+1) r.colors.length = edgeBit i.val j.val := by rw [hi,hj]
  rw [eb]
  rw [conditional_glue w color adj r [c,d] mask _ mask
    (fun σ _ (b : Fin [c,d].length → V) => color (b 0)=σ c ∧ color (b 1)=σ d ∧ adj (b 1) (b 0))]
  · have pow9 : (3:ℚ) ^ ([c,d] : List (Fin 3)).length = 9 := by norm_num
    rw [pow9]
    rfl
  · intro σ a b
    change obsP color adj {append r [c,d] r.mask with mask := r.mask ||| edgeBit i.val j.val}
      mask σ (graft r.colors [c,d] a b) ↔ _
    have hh := obsP_more_edge color adj hs (append r [c,d] r.mask) mask i j hij hz σ
      (graft r.colors [c,d] a b)
    have hroot := isolate_split color adj r [c,d] mask hg hm σ a b
    have hc := pair_color color c d σ b
    refine hh.trans ?_
    change (obsP color adj ⟨r.colors++[c,d],r.mask⟩ mask σ (graft r.colors [c,d] a b) ∧
      adj (graft r.colors [c,d] a b (newIndex r.colors [c,d] 1))
        (graft r.colors [c,d] a b (newIndex r.colors [c,d] 0))) ↔ _
    rw [hroot, hc, graft_new r.colors [c,d] a b 1, graft_new r.colors [c,d] a b 0]
    tauto

end Erdos128.H2Cert

/- ### Density -/
namespace Erdos128.H2Cert

open SparseHalfSample

variable {V : Type} [Fintype V] {n : ℕ}

theorem E_sum_rows {J : Type} [Fintype J] (w : V → ℚ) (F : J → (Fin n → V) → ℚ) :
    (∑ j, E w (F j)) = E w (fun x => ∑ j, F j x) := by
  classical
  unfold E
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

noncomputable def density (w : V → ℚ) (adj : V → V → Prop) : ℚ := E w (fun x : Fin 2 → V =>
  χ (adj (x 1) (x 0)))

theorem edgeMass_sum (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (σ : Equiv.Perm (Fin 3)) :
    (∑ i, ∑ j, edgeMass w color adj (σ i) (σ j)) = density w adj := by
  classical
  unfold edgeMass density
  simp_rw [E_sum_rows]
  congr 1; funext x
  by_cases h : adj (x 1) (x 0)
  · change (∑ i, ∑ j, χ (color (x 0) = σ i ∧ color (x 1) = σ j ∧ _)) = _
    have hi (i : Fin 3) : color (x 0) = σ i ↔ i = σ.symm (color (x 0)) := by
      constructor
      · intro hh; rw [hh]; simp
      · rintro rfl; simp
    have hj (j : Fin 3) : color (x 1) = σ j ↔ j = σ.symm (color (x 1)) := by
      constructor
      · intro hh; rw [hh]; simp
      · rintro rfl; simp
    simp [χ, h, hi, hj, ite_and]
  · simp [χ,h]

theorem edgeMass_diag (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hcol : ∀ a b, adj a b → color a ≠ color b) (c : Fin 3) :
    edgeMass w color adj c c = 0 := by
  classical
  have hn (x : Fin 2 → V) : ¬ (color (x 0)=c ∧ color (x 1)=c ∧ adj (x 1) (x 0)) := by
    rintro ⟨h0,h1,he⟩
    exact hcol _ _ he (h1.trans h0.symm)
  simp [edgeMass, E, χ, hn]

theorem density_valid (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (color : V → Fin 3)
    (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    (hcol : ∀ a b, adj a b → color a ≠ color b) (r : Pattern) (upper : Bool)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : colorMask r.colors < 2^nbits r.colors.length)
    (hd : 6/25 ≤ density w adj ∧ density w adj ≤ 1/4) :
    0 ≤ termsEval (X w color adj) (terms (.density r upper)) := by
  let X0 := X w color adj
  let h0 := I X0 r (colorMask r.colors)
  let t (i j : Fin 3) := I X0
    (append r [i,j] (r.mask ||| edgeBit (r.colors.length+1) r.colors.length)) (colorMask r.colors)
  have he (i j) : t i j = named w (fun σ a => χ (obsP color adj r (colorMask r.colors) σ a) *
      (9 * edgeMass w color adj (σ i) (σ j))) := pair_edge w color adj hs r _ hg hm i j
  have hdiag (i : Fin 3) : t i i = 0 := by
    rw [he]; simp [edgeMass_diag w color adj hcol, named,E]
  have hsum : (∑ i, ∑ j, t i j) = h0 * (9*density w adj) := by
    simp_rw [he,named_sum]
    rw [show h0 = named w (fun σ a => χ (obsP color adj r (colorMask r.colors) σ a))
      from I_eq_named w color adj r _, ← named_const]
    congr 1
    funext σ a
    simp only [← mul_assoc, ← Finset.mul_sum, edgeMass_sum]
  have hp : 0 ≤ h0 := induced_nonneg w hw color adj r _
  have bound := mul_le_mul_of_nonneg_left hd.1 hp
  have bound' := mul_le_mul_of_nonneg_left hd.2 hp
  simp only [Fin.sum_univ_three, hdiag, add_zero, zero_add] at hsum
  cases upper
  · change 0 ≤ -((6:ℚ)/25)*h0 + ((1:ℚ)/9*t 0 1 + ((1:ℚ)/9*t 0 2 +
      ((1:ℚ)/9*t 1 0 + ((1:ℚ)/9*t 1 2 + ((1:ℚ)/9*t 2 0 + ((1:ℚ)/9*t 2 1 + 0))))))
    nlinarith only [hsum,bound]
  · change 0 ≤ ((1:ℚ)/4)*h0 + (-((1:ℚ)/9)*t 0 1 + (-((1:ℚ)/9)*t 0 2 +
      (-((1:ℚ)/9)*t 1 0 + (-((1:ℚ)/9)*t 1 2 + (-((1:ℚ)/9)*t 2 0 + (-((1:ℚ)/9)*t 2 1 + 0))))))
    nlinarith only [hsum,bound']

end Erdos128.H2Cert

/- ### StarFlags -/
namespace Erdos128.H2Cert

open SparseHalfSample

variable {V : Type} [Fintype V] {n : ℕ}

noncomputable def E_vertex (w : V → ℚ) (F : V → ℚ) := ∑ x, w x * F x

theorem E_single (w : V → ℚ) (F : V → ℚ) :
    E w (fun x : Fin 1 → V => F (x 0)) = E_vertex w F := by
  classical
  unfold E E_vertex
  let : DecidableEq (Fin 1) := Classical.decEq _
  let e : (Fin 1 → V) ≃ V :=
    { toFun := fun x => x 0, invFun := fun v _ => v, right_inv := fun _ => rfl,
      left_inv := fun x => funext (fun i => congrArg x (Subsingleton.elim 0 i)) }
  apply Fintype.sum_equiv e
  intro x
  simp only [Fin.prod_univ_one]
  rfl

def markMask (m n : Nat) : List (Fin n) → Nat
 | [] => m
 | i::is => markMask m n is ||| edgeBit n i.val

omit [Fintype V] in
theorem single_color (color : V → Fin 3) (c : Fin 3) (σ : Equiv.Perm (Fin 3))
    (b : Fin [c].length → V) : labEvent color [c] σ b ↔ color (b 0)=σ c := by
  constructor
  · exact fun h => h 0
  · intro h i
    have hi : i=0 := @Subsingleton.elim (Fin 1) inferInstance i 0
    subst i; exact h

omit [Fintype V] in
theorem marked_split (color : V → Fin 3) (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    (r : Pattern) (mask : ℕ) (hg : r.mask < 2 ^ nbits r.colors.length)
    (hm : mask < 2^nbits r.colors.length) (c : Fin 3) (marks : List (Fin r.colors.length))
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) (b : Fin [c].length → V) :
    obsP color adj (append r [c] (markMask r.mask r.colors.length marks)) mask σ
      (graft r.colors [c] a b) ↔ obsP color adj r mask σ a ∧ color (b 0)=σ c ∧
        ∀ i ∈ marks, adj (b 0) (a i) := by
  induction marks with
  | nil =>
    simp only [markMask, List.not_mem_nil, false_implies, implies_true, and_true]
    exact (isolate_split color adj r [c] mask hg hm σ a b).trans (and_congr_right fun _ => single_color ..)
  | cons i is ih =>
    let p := append r [c] (markMask r.mask r.colors.length is)
    let j := newIndex r.colors [c] 0
    let l := rootIndex r.colors [c] i
    have hj : j.val = r.colors.length := by simp [j,newIndex]
    have hl : l.val = i.val := rfl
    have hjl : j ≠ l := fun e => by
      have hh := congrArg Fin.val e
      rw [hj,hl] at hh
      omega
    have hz : mask.testBit (bitIndex j.val l.val) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide)
        (bitIndex_ge_left (show r.colors.length ≤ j.val by omega))))
    have he := obsP_more_edge color adj hs p mask j l hjl hz σ (graft r.colors [c] a b)
    simp only [markMask, List.mem_cons, forall_eq_or_imp]
    refine he.trans ?_
    change (obsP color adj (append r [c] (markMask r.mask r.colors.length is)) mask σ
      (graft r.colors [c] a b) ∧ adj (graft r.colors [c] a b (newIndex r.colors [c] 0))
        (graft r.colors [c] a b (rootIndex r.colors [c] i))) ↔ _
    rw [ih, graft_new, graft_root]
    tauto

theorem marked_value (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (r : Pattern) (mask : ℕ)
    (hg : r.mask < 2^nbits r.colors.length) (hm : mask < 2^nbits r.colors.length)
    (c : Fin 3) (marks : List (Fin r.colors.length)) :
    I (X w color adj) (append r [c] (markMask r.mask r.colors.length marks)) mask =
      named w (fun σ a => χ (obsP color adj r mask σ a) *
        (3* E_vertex w (fun v => χ (color v = σ c ∧ ∀ i ∈ marks, adj v (a i))))) := by
  unfold append
  rw [conditional_glue w color adj r [c] mask _ mask
    (fun σ a (b : Fin [c].length → V) => color (b 0)=σ c ∧ ∀ i ∈ marks, adj (b 0) (a i))
    (marked_split color adj hs r mask hg hm c marks)]
  congr 1; funext σ a
  have hh := E_single w (fun v => χ (color v = σ c ∧ ∀ i ∈ marks, adj v (a i)))
  rw [show (3:ℚ) ^ ([c] : List (Fin 3)).length = 3 by norm_num]
  exact congrArg (fun z => χ (obsP color adj r mask σ a)*(3*z)) hh

end Erdos128.H2Cert

/- ### UnionRow -/
namespace Erdos128.H2Cert

open SparseHalfSample

variable {V : Type} [Fintype V]

theorem weighted_event_colorSum (w : V → ℚ) (color : V → Fin 3) (σ : Equiv.Perm (Fin 3))
    (P : V → Prop) : (∑ c, E_vertex w (fun v => χ (color v = σ c ∧ P v))) =
      E_vertex w (fun v => χ (P v)) := by
  classical
  unfold E_vertex
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.mul_sum]
  congr 1
  have hc (i : Fin 3) : color v = σ i ↔ i = σ.symm (color v) := by
    constructor
    · intro h; rw [h]; simp
    · rintro rfl; simp
  by_cases hp : P v <;> simp [χ,hc,hp]

theorem marked_sum (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (r : Pattern) (mask : ℕ)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : mask < 2^nbits r.colors.length)
    (marks : List (Fin r.colors.length)) :
    (∑ c : Fin 3, I (X w color adj) (append r [c] (markMask r.mask r.colors.length marks)) mask) =
      named w (fun σ a => χ (obsP color adj r mask σ a) *
        (3* E_vertex w (fun v => χ (∀ i ∈ marks, adj v (a i))))) := by
  simp_rw [marked_value w color adj hs r mask hg hm _ marks]
  rw [named_sum]
  congr 1; funext σ a
  simp only [← mul_assoc, ← Finset.mul_sum, weighted_event_colorSum]

theorem E_union (w : V → ℚ) (P Q : V → Prop) :
    E_vertex w (fun v => χ (P v ∨ Q v)) = E_vertex w (fun v => χ (P v)) +
      E_vertex w (fun v => χ (Q v)) - E_vertex w (fun v => χ (P v ∧ Q v)) := by
  classical
  unfold E_vertex
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro v _
  by_cases hp : P v <;> by_cases hq : Q v <;> simp [χ,hp,hq]

/-- Joint rooted union row. The equality, not just its sign, is needed when
the same factor is multiplied by a squared conditional flag expression. -/
theorem uterms_value (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (r : Pattern) (mask : ℕ)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : mask < 2^nbits r.colors.length)
    (i j : Fin r.colors.length) :
    termsEval (X w color adj) (uterms r mask i.val j.val) =
      named w (fun σ a => χ (obsP color adj r mask σ a) *
        (3*(1/2 - E_vertex w (fun v => χ (adj v (a j) ∨ adj v (a i)))))) := by
  let cx := X w color adj
  let A (m : List (Fin r.colors.length)) := ∑ c : Fin 3, I cx (append r [c]
    (markMask r.mask r.colors.length m)) mask
  have decomp : termsEval cx (uterms r mask i.val j.val) =
      I cx r mask*(3/2) - A [i] - A [j] + A [j,i] := by
    simp [uterms,termsEval,colors3,A,markMask,atom,Fin.sum_univ_three]
    ring
  change termsEval cx (uterms r mask i.val j.val) = _
  rw [decomp]
  change I (X w color adj) r mask*(3/2) - _ - _ + _ = _
  rw [I_eq_named, ← named_const]
  have ha (m : List (Fin r.colors.length)) : A m = named w
      (fun σ a => χ (obsP color adj r mask σ a) * (3*E_vertex w (fun v => χ (∀ k ∈ m, adj v (a k))))) :=
    marked_sum w color adj hs r mask hg hm m
  rw [ha,ha,ha,← named_sub,← named_sub,← named_add]
  congr 1
  funext σ a
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, forall_eq_or_imp]
  rw [E_union]
  ring

theorem union_valid (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (color : V → Fin 3)
    (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a) (r : Pattern)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : colorMask r.colors < 2^nbits r.colors.length)
    (i j : Fin r.colors.length) (hu : ∀ a b, E_vertex w (fun v => χ (adj v a ∨ adj v b)) ≤ 1/2) :
    0 ≤ termsEval (X w color adj) (terms (.union2 r i.val j.val)) := by
  change 0 ≤ termsEval _ (uterms ..)
  rw [uterms_value w color adj hs r _ hg hm i j]
  exact named_nonneg w hw _ fun σ a => mul_nonneg (χ_nonneg _) (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (hu (a j) (a i))))

end Erdos128.H2Cert

/- ### GraphWitnesses -/
namespace Erdos128.H2Cert

open SparseHalfGraph SparseHalfHarmonic

variable {V : Type} [Fintype V]

noncomputable def K (w : V → ℚ) (adj : V → V → Prop) (u v : V) := w u * w v * χ (adj u v)

noncomputable def onColor (color : V → Fin 3) (c : Fin 3) (f : V → ℚ) (v : V) : ℚ :=
  if color v=c then f v else 0

noncomputable def cdeg (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop) (c : Fin 3)
    (v : V) : ℚ := ∑ u, w u * (if color u=c then χ (adj u v) else 0)

noncomputable def wc (w : V → ℚ) (color : V → Fin 3) (c : Fin 3) (v : V) : ℚ :=
  if color v=c then w v else 0

theorem on_mass (w : V → ℚ) (color : V → Fin 3) (c : Fin 3) (f : V → ℚ) :
    L w (onColor color c f) = ∑ v, wc w color c v*f v := by
  change (∑ _, _) = _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : color v=c <;> simp [onColor,wc,h]

theorem on_mass_one (w : V → ℚ) (color : V → Fin 3) (c : Fin 3) :
    L w (onColor color c 1) = colorMass w color c := by simp [on_mass,wc,colorMass]

theorem kernel_symm (w : V → ℚ) (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    (f g : V → ℚ) : Q (K w adj) f g = Q (K w adj) g f := by
  apply Q_symm
  intro x y
  have he : adj x y ↔ adj y x := ⟨hs x y, hs y x⟩
  simp only [K, he.eq, mul_comm (w x) (w y)]

theorem same_class_zero (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hc : ∀ u v, adj u v → color u ≠ color v) (c : Fin 3) (f g : V → ℚ) :
    Q (K w adj) (onColor color c f) (onColor color c g) = 0 := by
  unfold Q; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_eq_zero
  intro u _
  apply Finset.sum_eq_zero
  intro v _
  by_cases hu : color u=c <;> by_cases hv : color v=c
  · have hn : ¬ adj u v := fun h => hc u v h (hu.trans hv.symm)
    simp [K,χ,hn]
  all_goals simp [onColor, hu, hv]

theorem one_cross (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (a b : Fin 3) (f : V → ℚ) :
    Q (K w adj) (onColor color a 1) (onColor color b f) =
      ∑ v, wc w color b v*(cdeg w color adj a v * f v) := by
  change (∑ u, ∑ v, K w adj u v * (onColor color a 1 u) * (onColor color b f v)) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  simp only [cdeg, Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _
  by_cases hu : color u=a <;> by_cases hv : color v=b <;> simp [K,onColor,wc,hu,hv]
  ring

theorem two_cost (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (hc : ∀ u v, adj u v → color u ≠ color v)
    (a b : Fin 3) (f : V → ℚ) :
    Q (K w adj) (onColor color a 1 + onColor color b f) (onColor color a 1 + onColor color b f) =
      2*(∑ v, wc w color b v * (cdeg w color adj a v * f v)) := by
  simp only [map_add,LinearMap.add_apply,same_class_zero w color adj hc, add_zero,zero_add]
  rw [kernel_symm w adj hs (onColor color b f) (onColor color a 1), one_cross]
  ring

theorem heavy_bound (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (hc : ∀ u v, adj u v → color u ≠ color v)
    (hn : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w adj) f f)
    (a b : Fin 3) (hab : a ≠ b) (f : V → ℚ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1)
    (hm : 1 ≤ 2*(colorMass w color a + ∑ v, wc w color b v*f v)) :
    1/50 < ∑ v, wc w color b v * (cdeg w color adj a v * f v) := by
  have hbox (v : V) : 0 ≤ (onColor color a 1 + onColor color b f) v ∧
      (onColor color a 1 + onColor color b f) v ≤ 1 := by
    by_cases ha : color v=a
    · have hnot : color v≠b := by rwa [ha]
      simp only [Pi.add_apply, onColor, if_pos ha, if_neg hnot, Pi.one_apply, add_zero]
      exact ⟨zero_le_one,le_rfl⟩
    · by_cases hb : color v=b
      · simpa only [Pi.add_apply,onColor,if_neg ha,if_pos hb,zero_add] using hf v
      · simp only [Pi.add_apply,onColor,if_neg ha,if_neg hb,add_zero,le_refl,zero_le_one,and_self]
  have hheavy : 1 ≤ 2 * L w (onColor color a 1 + onColor color b f) := by
    rwa [map_add,on_mass_one,on_mass]
  have h := hn _ hbox hheavy
  rw [two_cost w color adj hs hc a b f] at h
  linarith

theorem harmonic_J (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    (color : V → Fin 3) (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    (hc : ∀ u v, adj u v → color u ≠ color v)
    (hn : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w adj) f f)
    (a b c : Fin 3) (hab : a≠b) (hcb : c≠b) (hac : a≠c) :
    1/50 < ∑ v, wc w color b v * (cdeg w color adj a v * cdeg w color adj c v /
      (cdeg w color adj a v + cdeg w color adj c v)) := by
  apply harmonic_floor (wc w color b) (cdeg w color adj a) (cdeg w color adj c)
    (colorMass w color a) (colorMass w color c) (1/50)
  · change colorMass w color a + colorMass w color c + colorMass w color b = 1
    have hh := total_colorMass w color (Equiv.refl (Fin 3))
    simp only [Equiv.refl_apply, Fin.sum_univ_three,hw1] at hh
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> linarith
  · intro v; exact Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (ite_nonneg (χ_nonneg _) le_rfl)
  · intro v; exact Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (ite_nonneg (χ_nonneg _) le_rfl)
  · exact heavy_bound w color adj hs hc hn a b hab
  · exact heavy_bound w color adj hs hc hn c b hcb

end Erdos128.H2Cert

/- ### Rounding -/
-- Reused finite rational rounding argument from the merged Left to Solve reduction:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R1.H2.R2.H2.R2.lean
-- The rounding proof is existing project work, not new mathematics in this submission.

namespace Erdos128.H2Cert.Rounding
open Finset SimpleGraph

lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

private lemma induce_empty_edgeSet_ncard {V : Type} (G : SimpleGraph V) :
    (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
  have : (G.induce (∅ : Set V)).edgeSet = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    induction e using Sym2.ind with
    | _ u v => exact u.2.elim
  rw [this, Set.ncard_empty]

lemma ncard_neighborSet_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = #((Finset.univ : Finset V).filter (G.Adj v)) := by
  have : G.neighborSet v = (((Finset.univ : Finset V).filter (G.Adj v)) : Set V) := by
    ext u; simp [SimpleGraph.mem_neighborSet]
  rw [this, Set.ncard_coe_finset]

lemma two_mul_edgeSet_ncard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = ∑ v : V, (G.neighborSet v).ncard := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges]
  apply Finset.sum_congr rfl
  intro v _
  rw [ncard_neighborSet_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

/-- Exact finite-`n` zero-loss rational fractional sparse-half rounding theorem. -/
theorem fractional_sparse_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hsum : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ v : V, x v)
    (hedge : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤
      (Fintype.card V : ℚ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by simp; omega, ?_⟩
    rw [induce_empty_edgeSet_ncard]; simp
  · have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℚ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℚ := (k : ℚ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℚ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℚ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨(S : Set V), by rw [Set.ncard_coe_finset, hSk]; omega, ?_⟩
    have h2 := two_mul_induce_edgeSet_ncard G S
    have h25q : 25 * ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤ (n : ℚ) ^ 2 := by
      linarith [hSQ, hy_edge, hedge]
    have h25n : 25 * (∑ u ∈ S, #(S.filter (G.Adj u))) ≤ n ^ 2 := by exact_mod_cast h25q
    omega

/-- Convenience form of `fractional_sparse_half` with mass `∑ x v ≥ n / 2`. -/
theorem fractional_sparse_half_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hsum : (Fintype.card V : ℚ) / 2 ≤ ∑ v : V, x v)
    (hedge : 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤
      (Fintype.card V : ℚ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  apply fractional_sparse_half G x hbox _ hedge
  have h2k : 2 * (Fintype.card V / 2) ≤ Fintype.card V := Nat.mul_div_le _ 2
  have h2kq : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) := by
    exact_mod_cast h2k
  linarith

end Erdos128.H2Cert.Rounding

/- ### GraphInput -/
namespace Erdos128.H2Cert

open SparseHalfSample SparseHalfGraph Finset

variable {V : Type} [Fintype V]

noncomputable def uniformW (_v : V) : ℚ := (Fintype.card V : ℚ)⁻¹

def Sparse (G : SimpleGraph V) : Prop := ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
  50*(G.induce S).edgeSet.ncard ≤ Fintype.card V^2

theorem uniform_mass [Nonempty V] : ∑ v : V, uniformW v = 1 := by
  have hn : (Fintype.card V : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniformW,hn]

theorem uniform_L (f : V → ℚ) : L uniformW f = (∑ v, f v) / Fintype.card V := by
  change (∑ v, (Fintype.card V : ℚ)⁻¹ * f v) = _
  rw [← Finset.mul_sum,div_eq_inv_mul]

theorem uniform_Q (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ) :
    Q (K uniformW G.Adj) f f =
      (∑ u, ∑ v, if G.Adj u v then f u*f v else 0) / (Fintype.card V:ℚ)^2 := by
  classical
  change (∑ u, ∑ v, K uniformW G.Adj u v * f u * f v) = _
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  by_cases h : G.Adj u v <;> simp [K, uniformW, χ, h, div_eq_mul_inv]
  ring

theorem heavy_of_no_sparse [Nonempty V] (G : SimpleGraph V) (hn : ¬Sparse G)
    (f : V → ℚ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) (hm : 1 ≤ 2*L uniformW f) :
    1/25 < Q (K uniformW G.Adj) f f := by
  classical
  have hnpos : 0 < (Fintype.card V : ℚ) := by exact_mod_cast Fintype.card_pos
  rw [uniform_L] at hm
  rw [uniform_Q]
  by_contra! h
  have hc := (div_le_iff₀ (sq_pos_of_pos hnpos)).mp h
  have hm' : (Fintype.card V:ℚ)/2 ≤ ∑ v, f v := by
    have hh : (1:ℚ)/2 ≤ (∑ v, f v)/Fintype.card V := by linarith
    have := (le_div_iff₀ hnpos).mp hh
    linarith
  exact hn (Rounding.fractional_sparse_half_half G f hf hm' (by linarith))

theorem E_pair (w : V → ℚ) (F : V → V → ℚ) :
    E w (fun x : Fin 2 → V => F (x 0) (x 1)) = ∑ u, ∑ v, w u * w v * F u v := by
  classical
  rw [E_append (n:=1) (k:=1)]
  have he (a b : Fin 1 → V) : F (Fin.append a b 0) (Fin.append a b 1) = F (a 0) (b 0) := by
    change F (Fin.append a b (Fin.castAdd 1 0)) (Fin.append a b (Fin.natAdd 1 0)) = _
    rw [Fin.append_left, Fin.append_right]
  simp_rw [he, E_single w (F _)]
  rw [E_single w (fun u => E_vertex w (F u))]
  simp only [E_vertex, Finset.mul_sum, mul_assoc]

theorem ordered_density_eq (w : V → ℚ) (G : SimpleGraph V) :
    density w G.Adj = Q (K w G.Adj) 1 1 := by
  unfold density
  rw [E_pair w (fun u v => χ (G.Adj v u))]
  change (∑ u, ∑ v, w u*w v*χ (G.Adj v u)) = ∑ u, ∑ v, K w G.Adj u v * 1 * 1
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  simp only [K,mul_one,G.adj_comm v u]

theorem uniform_edge_density (G : SimpleGraph V) :
    density uniformW G.Adj = (2 * G.edgeSet.ncard : ℚ) / (Fintype.card V:ℚ)^2 := by
  classical
  rw [ordered_density_eq,uniform_Q]
  congr 1
  have eqn := Rounding.two_mul_edgeSet_ncard G
  have braces (u : V) :
      (∑ v : V, if G.Adj u v then (1:ℚ) else 0) = (G.neighborSet u).ncard := by
    rw [Rounding.ncard_neighborSet_eq_card_filter]
    simp
  simp only [Pi.one_apply,mul_one,braces]
  exact_mod_cast eqn.symm

theorem union_measure [Nonempty V] (G : SimpleGraph V) (a b : V) :
    E_vertex uniformW (fun v => χ (G.Adj v a ∨ G.Adj v b)) =
      ((G.neighborSet a ∪ G.neighborSet b).ncard : ℚ) / Fintype.card V := by
  classical
  unfold E_vertex
  calc
    _ = (Fintype.card V : ℚ)⁻¹ * (∑ v : V, χ (G.Adj v a ∨ G.Adj v b)) := by
      rw [Finset.mul_sum]; rfl
    _ = _ := by
      rw [div_eq_inv_mul]; congr 1
      have he : G.neighborSet a ∪ G.neighborSet b =
          (((Finset.univ : Finset V).filter fun v => G.Adj v a ∨ G.Adj v b) : Set V) := by
        ext v; simp [SimpleGraph.mem_neighborSet,G.adj_comm v a,G.adj_comm v b]
      rw [he,Set.ncard_coe_finset]
      calc
        _ = ∑ _v ∈ (Finset.univ.filter fun v => G.Adj v a ∨ G.Adj v b), (1:ℚ) := by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro v _; unfold χ; split_ifs <;> rfl
        _ = _ := by simp

theorem distinct_to_all [Nontrivial V] (G : SimpleGraph V) (h : ∀ x y : V, x ≠ y →
    2*(G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) :
    ∀ x y : V, E_vertex uniformW (fun v => χ (G.Adj v x ∨ G.Adj v y)) ≤ 1/2 := by
  intro x y
  have cap (u v : V) : 2*(G.neighborSet u ∪ G.neighborSet v).ncard ≤ Fintype.card V := by
    by_cases huv : u=v
    · subst v; obtain ⟨z,hz⟩ := exists_ne u
      rw [Set.union_self]
      have hle : (G.neighborSet u).ncard ≤ (G.neighborSet u ∪ G.neighborSet z).ncard :=
        Set.ncard_le_ncard Set.subset_union_left
      have := h u z hz.symm; omega
    · exact (h u v huv).le
  rw [union_measure]
  have hp : (0:ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hp).mpr
  have hq : (2:ℚ) * (G.neighborSet x ∪ G.neighborSet y).ncard ≤ Fintype.card V := by
    exact_mod_cast cap x y
  linarith

end Erdos128.H2Cert

/- ### ProfileGraph -/
namespace Erdos128.H2Cert

open SparseHalfSample SparseHalfGraph

variable {V : Type} [Fintype V]

theorem subKernel_symm (w : V → ℚ) (G : SimpleGraph V) (c : ℚ) (f g : V → ℚ) :
    Q (fun u v => w u*w v*(χ (G.Adj u v)-c)) f g = Q (fun u v => w u*w v*(χ (G.Adj u v)-c)) g f := by
  apply Q_symm
  intro u v
  rw [G.adj_comm u v,mul_comm (w u) (w v)]

theorem profile_graph_test (w : V → ℚ) (hnorm : ∑ v, w v=1) (G : SimpleGraph V)
    (hn : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w G.Adj) f f)
    (hρ : density w G.Adj ≤ 1/4) (q : V → ℚ) (hq : ∀ v, 0≤q v ∧ q v≤1) (R : ℚ) (hR : 0<R) :
    0 ≤ E w (fun x : Fin 2 → V =>
      4*q (x 0)*q (x 1) * (χ (G.Adj (x 0) (x 1)) - 4/25) +
      ((1/4:ℚ)-4/25)/R * (2*q (x 0)-1-R) * (2*q (x 1)-1-R)) := by
  let s : V → ℚ := fun v => 2*q v-1
  let B := Q (fun u v => w u*w v*(χ (G.Adj u v)-(4:ℚ)/25))
  have hL : L w 1 = 1 := by simpa [L] using hnorm
  have hh (f : V → ℚ) (hf : ∀ v, 0≤f v ∧ f v≤1) (hm : L w f=1/2) : 0 < B f f := by
    change 0 < Q _ _ _
    rw [Q_center,hm]
    have h := hn f hf (by rw [hm]; norm_num)
    change 1/25 < Q (fun u v => w u*w v*χ (G.Adj u v)) f f at h
    linarith
  have hB : B 1 1 ≤ 1/4-4/25 := by
    change Q _ _ _ ≤ _
    rw [Q_center, hL]
    rw [ordered_density_eq] at hρ
    change Q (K w G.Adj) 1 1 - 4/25*1*1 ≤ _
    linarith
  have h := SparseHalfProfile.profile _ B hL (subKernel_symm w G _) hh s
    (fun v => ⟨by dsimp [s]; linarith [(hq v).1], by dsimp [s]; linarith [(hq v).2]⟩)
    (1/4-4/25) R hR (by norm_num) hB
  let Z : V → ℚ := fun v => 2*q v-1-R
  have hLZ : L w Z = L w s-R := by
    change (∑ v, w v * (s v-R)) = (∑ v, w v*s v)-R
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hnorm,one_mul]
  have eZ : (∑ u, ∑ v, w u*w v*(((1/4:ℚ)-4/25)/R*Z u*Z v)) =
      ((1/4:ℚ)-4/25)/R * (L w Z)^2 := by
    change _ = _*(∑ v, w v*Z v)^2
    rw [pow_two]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    ring
  have eqn : E w (fun x : Fin 2 → V =>
      4*q (x 0)*q (x 1)*(χ (G.Adj (x 0) (x 1))-4/25) +
      ((1/4:ℚ)-4/25)/R*Z (x 0)*Z (x 1)) =
      B (1+s) (1+s)+ ((1/4:ℚ)-4/25)/R *(L w s-R)^2 := by
    rw [E_pair w (fun u v => 4*q u*q v*(χ (G.Adj u v)-4/25)+((1/4:ℚ)-4/25)/R*Z u*Z v)]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [eZ,hLZ]
    congr 1
    change _ = ∑ u, ∑ v, w u*w v*(χ (G.Adj u v)-4/25)*(1+s u)*(1+s v)
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    dsimp [s]; ring
  exact eqn.symm ▸ h

end Erdos128.H2Cert

/- ### UncoloredProfile -/
namespace Erdos128.H2Cert

open SparseHalfSample SparseHalfGraph

variable {V : Type} [Fintype V]

theorem profile_any_slab (w : V → ℚ) (hnorm : ∑ v, w v=1) (G : SimpleGraph V)
    (hn : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w G.Adj) f f)
    (H : ℚ) (hc : 4/25 ≤ H) (hρ : density w G.Adj ≤ H) (q : V → ℚ) (hq : ∀ v, 0≤q v ∧ q v≤1) (R : ℚ) (hR : 0<R) :
    0 ≤ E w (fun x : Fin 2 → V =>
      4*q (x 0)*q (x 1) * (χ (G.Adj (x 0) (x 1)) - 4/25) +
      (H-4/25)/R * (2*q (x 0)-1-R) * (2*q (x 1)-1-R)) := by
  let s : V → ℚ := fun v => 2*q v-1
  let B := Q (fun u v => w u*w v*(χ (G.Adj u v)-(4:ℚ)/25))
  have hL : L w 1 = 1 := by simpa [L] using hnorm
  have hh (f : V → ℚ) (hf : ∀ v, 0≤f v ∧ f v≤1) (hm : L w f=1/2) : 0 < B f f := by
    change 0 < Q _ _ _
    rw [Q_center,hm]
    have h := hn f hf (by rw [hm]; norm_num)
    change 1/25 < Q (fun u v => w u*w v*χ (G.Adj u v)) f f at h
    linarith
  have hB : B 1 1 ≤ H-4/25 := by
    change Q _ _ _ ≤ _
    rw [Q_center, hL]
    rw [ordered_density_eq] at hρ
    change Q (K w G.Adj) 1 1 - 4/25*1*1 ≤ _
    linarith
  have h := SparseHalfProfile.profile _ B hL (subKernel_symm w G _) hh s
    (fun v => ⟨by dsimp [s]; linarith [(hq v).1], by dsimp [s]; linarith [(hq v).2]⟩)
    (H-4/25) R hR (by linarith) hB
  let Z : V → ℚ := fun v => 2*q v-1-R
  have hLZ : L w Z = L w s-R := by
    change (∑ v, w v * (s v-R)) = (∑ v, w v*s v)-R
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hnorm,one_mul]
  have eZ : (∑ u, ∑ v, w u*w v*((H-4/25)/R*Z u*Z v)) =
      (H-4/25)/R * (L w Z)^2 := by
    change _ = _*(∑ v, w v*Z v)^2
    rw [pow_two]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    ring
  have eqn : E w (fun x : Fin 2 → V =>
      4*q (x 0)*q (x 1)*(χ (G.Adj (x 0) (x 1))-4/25) +
      (H-4/25)/R*Z (x 0)*Z (x 1)) =
      B (1+s) (1+s)+ (H-4/25)/R *(L w s-R)^2 := by
    rw [E_pair w (fun u v => 4*q u*q v*(χ (G.Adj u v)-4/25)+(H-4/25)/R*Z u*Z v)]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [eZ,hLZ]
    congr 1
    change _ = ∑ u, ∑ v, w u*w v*(χ (G.Adj u v)-4/25)*(1+s u)*(1+s v)
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    dsimp [s]; ring
  exact eqn.symm ▸ h

end Erdos128.H2Cert

/- ### FlagLaw -/
namespace Erdos128.Uncolored
open SparseHalfSample SparseHalfGraph Finset
open Erdos128.H2Cert

abbrev Rel (n : ℕ) := Fin n → Fin n → Bool

def pull {n m : ℕ} (a : Rel n) (u : Fin m → Fin n) : Rel m := fun i j => a (u i) (u j)

def observed {V : Type} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (x : Fin n → V) : Rel n :=
  fun i j => decide (G.Adj (x i) (x j))

def symmetric {n : ℕ} (F : Rel n → ℚ) (a : Rel n) : ℚ :=
  ∑ e : Equiv.Perm (Fin n), F (pull a e)

theorem symmetric_pull {n : ℕ} (F : Rel n → ℚ) (a : Rel n) (p : Equiv.Perm (Fin n)) :
    symmetric F (pull a p) = symmetric F a := by
  classical
  unfold symmetric
  refine Fintype.sum_equiv (Equiv.mulLeft p) _ _ ?_
  intro e; rfl

variable {V : Type} [Fintype V] {n t k : ℕ}

theorem E_left_factor (w : V → ℚ) (q : ℚ) (f : (Fin n → V) → ℚ) :
    E w (fun x => q * f x) = q * E w f := by
  simpa only [mul_comm q] using E_mul_const w f q

theorem E_sum_rows {ι : Type} [Fintype ι] (w : V → ℚ) (F : ι → (Fin n → V) → ℚ) :
    E w (fun x => ∑ i, F i x) = ∑ i, E w (F i) := by
  unfold E
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem E_symmetric (w : V → ℚ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Rel n → ℚ) :
    E w (fun x : Fin n → V => symmetric F (observed G x)) =
      Fintype.card (Equiv.Perm (Fin n)) * E w (fun x : Fin n → V => F (observed G x)) := by
  unfold symmetric
  rw [E_sum_rows]
  have h (e : Equiv.Perm (Fin n)) :
      E w (fun x : Fin n → V => F (pull (observed G x) e)) = E w (fun x : Fin n → V => F (observed G x)) :=
    (E_relabel w e (fun x : Fin n → V => F (observed G x))).symm
  simp_rw [h]
  simp

/-- Root-gated two-sample positive square, for any rational function of the additional ordered positions. -/
theorem square_test (w : V → ℚ) (hw : ∀ v, 0 ≤ w v)
    (gate : (Fin t → V) → Bool) (a : (Fin t → V) → (Fin k → V) → ℚ) :
    0 ≤ E w (fun x : Fin (t+(k+k)) → V =>
      let root := fun i => x (Fin.castAdd (k+k) i)
      let y := fun j => x (Fin.natAdd t j)
      if gate root then
        a root (fun i => y (Fin.castAdd k i)) * a root (fun i => y (Fin.natAdd k i)) else 0) := by
  rw [E_append (n:=t) (k:=k+k)]
  apply E_nonneg w hw
  intro root
  simp only [Fin.append_left, Fin.append_right]
  split
  · rw [E_glue]
    exact mul_self_nonneg _
  · simp [E]

end Erdos128.Uncolored

/- ### Orbit -/
namespace Erdos128.Uncolored

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n+n

def repr (n : ℕ) (g : ℕ) : Rel n := fun i j =>
  decide (i ≠ j) && g.testBit (tri (max i.val j.val) + min i.val j.val)

def extend {n : ℕ} (a : Rel n) (m : Fin n → Bool) : Rel (n+1) :=
  Fin.lastCases (Fin.lastCases false m) (fun i => Fin.lastCases (m i) (a i))

def pad {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (p i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (p.symm i).castSucc)
  left_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i
  right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i

@[simp] theorem pad_last {n : ℕ} (p : Equiv.Perm (Fin n)) : pad p (Fin.last n) = Fin.last n := by
  simp [pad]
@[simp] theorem pad_old {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : pad p i.castSucc = (p i).castSucc := by
  simp [pad]

def Good {n : ℕ} (a : Rel n) : Prop :=
  (∀ i, a i i = false) ∧ (∀ i j, a i j = a j i) ∧ (∀ i j k, a i j = true → a j k = true → a k i = false)

def Covers {n : ℕ} (reps : List ℕ) (a : Rel n) : Prop :=
  ∃ (p : Equiv.Perm (Fin n)) (idx : Fin reps.length), pull a p = repr n reps[idx]

def Admissible {n : ℕ} (a : Rel n) (m : Fin n → Bool) : Prop :=
  ∀ i j, m i = true → m j = true → a i j = false

def Step {n : ℕ} (src dst : List ℕ) : Prop :=
  ∀ (i : Fin src.length) (m : Fin n → Bool), Admissible (repr n src[i]) m →
    Covers dst (extend (repr n src[i]) m)

theorem good_pull {n m : ℕ} (a : Rel n) (f : Fin m → Fin n) (h : Good a) : Good (pull a f) :=
  ⟨fun i => h.1 (f i), fun i j => h.2.1 (f i) (f j), fun i j k => h.2.2 (f i) (f j) (f k)⟩

theorem covers_more {n : ℕ} (src dst : List ℕ) (step : Step (n:=n) src dst)
    (ih : ∀ a : Rel n, Good a → Covers src a) (a : Rel (n+1)) (h : Good a) : Covers dst a := by
  obtain ⟨p,i,hp⟩ := ih (pull a Fin.castSucc) (good_pull _ _ h)
  let m := fun k : Fin n => a (p k).castSucc (Fin.last n)
  have he : pull a (pad p) = extend (repr n src[i]) m := by
    funext j k
    induction j using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => simp [pull,extend,h.1]
      | cast k => simp [pull,extend,m,h.2.1 (Fin.last n)]
    | cast j =>
      induction k using Fin.lastCases with
      | last => simp [pull,extend,m]
      | cast k =>
        simpa [pull,extend] using congrFun (congrFun hp j) k
  have ha : Admissible (repr n src[i]) m := by
    intro j k hj hk
    have hij := congrFun (congrFun hp j) k
    change a (p j).castSucc (p k).castSucc = _ at hij
    rw [← hij]
    exact h.2.2 (p k).castSucc (Fin.last n) (p j).castSucc hk ((h.2.1 _ _).trans hj)
  obtain ⟨q,j,hq⟩ := step i m ha
  refine ⟨q.trans (pad p),j,?_⟩
  change pull (pull a (pad p)) q = _
  rw [he,hq]

theorem covers_zero (a : Rel 0) : Covers [0] a := by
  refine ⟨Equiv.refl _,0,?_⟩
  funext i; exact Fin.elim0 i

end Erdos128.Uncolored

/- ### OrbitCheck -/
namespace Erdos128.Uncolored

def bitbox {n : ℕ} (f : Fin n → Bool) : Fin (2^n) :=
  ⟨(BitVec.ofBoolListLE (List.ofFn f)).toNat, by
    simpa using (BitVec.ofBoolListLE (List.ofFn f)).isLt⟩

def unbox {n : ℕ} (b : Fin (2^n)) (i : Fin n) : Bool := b.val.testBit i.val

theorem unbox_bitbox {n : ℕ} (f : Fin n → Bool) : unbox (bitbox f) = f := by
  funext i
  change (BitVec.ofBoolListLE (List.ofFn f)).toNat.testBit i.val = _
  rw [BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    getElem?_pos _ _ (by simp)]
  simp

def field (n code : ℕ) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨((code >>> (3*i.val)) % 8) % (n+1),Nat.mod_lt _ (by omega)⟩

abbrev Entry := ℕ × ℕ × ℕ

def ChecksAt {n : ℕ} (dst : List ℕ) (src : ℕ) (table : Array Entry) : Prop :=
  ∀ b : Fin (2^n), Admissible (repr n src) (unbox b) →
    let e := table[b.val]!
    e.1 < dst.length ∧
    (∀ i : Fin (n+1), field n e.2.2 (field n e.2.1 i) = i) ∧
    (∀ i j : Fin (n+1), extend (repr n src) (unbox b) (field n e.2.1 i) (field n e.2.1 j) =
      repr (n+1) (dst[e.1]!) i j)

theorem checked_sound {n : ℕ} (dst : List ℕ) (src : ℕ) (table : Array Entry)
    (checked : ChecksAt (n:=n) dst src table) (m : Fin n → Bool)
    (hc : Admissible (repr n src) m) : Covers dst (extend (repr n src) m) := by
  classical
  let b := bitbox m
  have hb : unbox b = m := unbox_bitbox m
  have hid := checked b (hb.symm ▸ hc)
  let e := table[b.val]!
  change e.1 < dst.length ∧ _ at hid
  let f := field n e.2.1
  have hi : Function.LeftInverse (field n e.2.2) f := hid.2.1
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi.injective)
  refine ⟨p,⟨e.1,hid.1⟩,?_⟩
  ext i j
  change extend (repr n src) m (f i) (f j) = repr (n+1) (dst[e.1]'hid.1) i j
  have hval := hid.2.2 i j
  change extend (repr n src) (unbox b) (f i) (f j) = repr (n+1) dst[e.1]! i j at hval
  simpa only [hb,getElem!_pos dst e.1 hid.1] using hval

end Erdos128.Uncolored

/- ### Orb0 -/
namespace Erdos128.Uncolored
def reps0 : List ℕ := [0]
def reps1 : List ℕ := [0]
def t0_0 : Array Entry := #[(0,0,0)]
theorem c0_0 : ChecksAt (n:=0) reps1 0 t0_0 := by
  unfold ChecksAt Admissible
  decide +kernel
theorem step0 : Step (n:=0) reps0 reps1 := by
  intro i
  have h : i.val < 1 := i.isLt
  interval_cases hi : i.val
  · have eq : i = ⟨0,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c0_0
theorem covers0 (a : Rel 0) (_ : Good a) : Covers reps0 a := covers_zero a
theorem covers1 (a : Rel 1) (h : Good a) : Covers reps1 a := covers_more _ _ step0 covers0 a h
end Erdos128.Uncolored

/- ### Orb1 -/
namespace Erdos128.Uncolored
def reps2 : List ℕ := [0, 1]
def t1_0 : Array Entry := #[(0,8,8),(1,8,8)]
theorem c1_0 : ChecksAt (n:=1) reps2 0 t1_0 := by
  unfold ChecksAt Admissible
  decide +kernel
theorem step1 : Step (n:=1) reps1 reps2 := by
  intro i
  have h : i.val < 1 := i.isLt
  interval_cases hi : i.val
  · have eq : i = ⟨0,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c1_0
theorem covers2 (a : Rel 2) (h : Good a) : Covers reps2 a := covers_more _ _ step1 covers1 a h
end Erdos128.Uncolored

/- ### Orb2 -/
namespace Erdos128.Uncolored
def reps3 : List ℕ := [0, 4, 6]
def t2_0 : Array Entry := #[(0,136,136),(1,129,129),(1,136,136),(2,136,136)]
theorem c2_0 : ChecksAt (n:=2) reps3 0 t2_0 := by
  unfold ChecksAt Admissible
  decide +kernel
def t2_1 : Array Entry := #[(1,66,17),(2,17,66),(2,80,80),(0,0,0)]
theorem c2_1 : ChecksAt (n:=2) reps3 1 t2_1 := by
  unfold ChecksAt Admissible
  decide +kernel
theorem step2 : Step (n:=2) reps2 reps3 := by
  intro i
  have h : i.val < 2 := i.isLt
  interval_cases hi : i.val
  · have eq : i = ⟨0,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c2_0
  · have eq : i = ⟨1,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c2_1
theorem covers3 (a : Rel 3) (h : Good a) : Covers reps3 a := covers_more _ _ step2 covers2 a h
end Erdos128.Uncolored

/- ### Orb3 -/
namespace Erdos128.Uncolored
def reps4 : List ℕ := [0, 12, 30, 32, 44, 48, 56]
def t3_0 : Array Entry := #[(0,1672,1672),(3,1553,1602),(3,1616,1616),(5,1602,1553),(3,1672,1672),(5,1665,1665),(5,1672,1672),(6,1672,1672)]
theorem c3_0 : ChecksAt (n:=3) reps4 0 t3_0 := by
  unfold ChecksAt Admissible
  decide +kernel
def t3_1 : Array Entry := #[(3,1112,720),(1,1672,1672),(5,720,1112),(4,1616,1616),(5,1224,1224),(4,1672,1672),(0,0,0),(0,0,0)]
theorem c3_1 : ChecksAt (n:=3) reps4 4 t3_1 := by
  unfold ChecksAt Admissible
  decide +kernel
def t3_2 : Array Entry := #[(5,1091,209),(4,1049,706),(4,1112,720),(2,1672,1672),(6,1224,1224),(0,0,0),(0,0,0),(0,0,0)]
theorem c3_2 : ChecksAt (n:=3) reps4 6 t3_2 := by
  unfold ChecksAt Admissible
  decide +kernel
theorem step3 : Step (n:=3) reps3 reps4 := by
  intro i
  have h : i.val < 3 := i.isLt
  interval_cases hi : i.val
  · have eq : i = ⟨0,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c3_0
  · have eq : i = ⟨1,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c3_1
  · have eq : i = ⟨2,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c3_2
theorem covers4 (a : Rel 4) (h : Good a) : Covers reps4 a := covers_more _ _ step3 covers3 a h
end Erdos128.Uncolored

/- ### Orb4 -/
namespace Erdos128.Uncolored
def reps5 : List ℕ := [0, 160, 224, 236, 368, 432, 496, 504, 512, 672, 736, 768, 896, 960]
def t4_0 : Array Entry := #[(0,18056,18056),(8,16593,17475),(8,17104,17496),(11,16922,16922),(8,17608,17608),(11,17433,17090),(11,17496,17104),(12,17475,16593),(8,18056,18056),(11,17937,17986),(11,18000,18000),(12,17986,17937),(11,18056,18056),(12,18049,18049),(12,18056,18056),(13,18056,18056)]
theorem c4_0 : ChecksAt (n:=4) reps5 0 t4_0 := by
  unfold ChecksAt Admissible
  decide +kernel
def t4_1 : Array Entry := #[(1,13380,2257),(2,1123,4308),(2,5666,5666),(4,4378,8739),(2,9761,5890),(4,8473,8963),(0,0,0),(0,0,0),(2,13408,6352),(0,0,0),(4,13072,10328),(0,0,0),(4,13576,10440),(0,0,0),(0,0,0),(0,0,0)]
theorem c4_1 : ChecksAt (n:=4) reps5 12 t4_1 := by
  unfold ChecksAt Admissible
  decide +kernel
def t4_2 : Array Entry := #[(5,13380,2257),(6,724,1116),(6,4308,1123),(7,4378,8739),(6,9796,1809),(0,0,0),(0,0,0),(0,0,0),(6,13380,2257),(0,0,0),(0,0,0),(0,0,0),(7,13576,10440),(0,0,0),(0,0,0),(0,0,0)]
theorem c4_2 : ChecksAt (n:=4) reps5 30 t4_2 := by
  unfold ChecksAt Admissible
  decide +kernel
def t4_3 : Array Entry := #[(8,13576,10440),(1,18049,18049),(1,18056,18056),(2,18056,18056),(11,10440,13576),(9,17601,17601),(9,17608,17608),(10,17608,17608),(11,14472,14472),(9,18049,18049),(9,18056,18056),(10,18056,18056),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c4_3 : ChecksAt (n:=4) reps5 32 t4_3 := by
  unfold ChecksAt Admissible
  decide +kernel
def t4_4 : Array Entry := #[(9,13380,2257),(4,8417,5379),(4,12960,6296),(3,18056,18056),(10,9761,5890),(6,8473,8963),(0,0,0),(0,0,0),(10,13408,6352),(0,0,0),(6,13072,10328),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c4_4 : ChecksAt (n:=4) reps5 44 t4_4 := by
  unfold ChecksAt Admissible
  decide +kernel
def t4_5 : Array Entry := #[(11,13408,6352),(2,14353,14402),(9,13072,10328),(4,18000,18000),(9,13576,10440),(4,18056,18056),(5,18056,18056),(6,18056,18056),(12,14472,14472),(10,14353,14402),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c4_5 : ChecksAt (n:=4) reps5 48 t4_5 := by
  unfold ChecksAt Admissible
  decide +kernel
def t4_6 : Array Entry := #[(12,13380,2257),(10,12561,10307),(10,13072,10328),(6,14402,14353),(10,13576,10440),(6,14465,14465),(6,14472,14472),(7,18056,18056),(13,14472,14472),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c4_6 : ChecksAt (n:=4) reps5 56 t4_6 := by
  unfold ChecksAt Admissible
  decide +kernel
theorem step4 : Step (n:=4) reps4 reps5 := by
  intro i
  have h : i.val < 7 := i.isLt
  interval_cases hi : i.val
  · have eq : i = ⟨0,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c4_0
  · have eq : i = ⟨1,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c4_1
  · have eq : i = ⟨2,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c4_2
  · have eq : i = ⟨3,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c4_3
  · have eq : i = ⟨4,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c4_4
  · have eq : i = ⟨5,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c4_5
  · have eq : i = ⟨6,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c4_6
theorem covers5 (a : Rel 5) (h : Good a) : Covers reps5 a := covers_more _ _ step4 covers4 a h
end Erdos128.Uncolored

/- ### Orb5 -/
namespace Erdos128.Uncolored
def reps6 : List ℕ := [0, 1184, 3440, 3840, 4608, 5792, 6656, 6816, 7672, 7680, 7840, 7904, 11008, 12032, 13056, 13057, 14164, 14208, 14728, 15104, 15232, 15240, 16128, 16256, 16320, 16384, 17568, 20224, 20236, 20992, 22176, 23040, 24064, 24576, 25760, 28672, 30720, 31744]
def t5_0 : Array Entry := #[(0,181896,181896),(25,166097,177220),(25,170192,177248),(33,168218,172579),(25,174280,177416),(33,172313,172803),(33,172824,172824),(35,172579,168218),(25,178312,178312),(33,176401,174147),(33,176912,174168),(35,176674,170010),(33,177416,174280),(35,177185,170178),(35,177248,170192),(36,177220,166097),(25,181896,181896),(33,180433,181315),(33,180944,181336),(35,180762,180762),(33,181448,181448),(35,181273,180930),(35,181336,180944),(36,181315,180433),(33,181896,181896),(35,181777,181826),(35,181840,181840),(36,181826,181777),(35,181896,181896),(36,181889,181889),(36,181896,181896),(37,181896,181896)]
theorem c5_0 : ChecksAt (n:=5) reps6 0 t5_0 := by
  unfold ChecksAt Admissible
  decide +kernel
def t5_1 : Array Entry := #[(4,144488,55504),(1,181896,181896),(6,46432,71912),(26,169632,169632),(6,82776,82776),(26,174168,176912),(12,72472,107360),(34,172824,172824),(6,115536,84568),(26,178256,178256),(12,105232,109152),(34,176912,174168),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(6,144712,88264),(26,181896,181896),(0,0,0),(0,0,0),(12,142024,120072),(34,181448,181448),(0,0,0),(0,0,0),(12,146056,120968),(34,181896,181896),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c5_1 : ChecksAt (n:=5) reps6 160 t5_1 := by
  unfold ChecksAt Admissible
  decide +kernel
def t5_2 : Array Entry := #[(6,144453,22737),(26,132777,54916),(26,136872,54944),(15,180762,180762),(3,142024,120072),(5,141849,119554),(5,141912,119568),(18,181315,180433),(3,146056,120968),(5,145937,120898),(5,146000,120912),(18,181826,181777),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(9,144712,88264),(0,0,0),(0,0,0),(0,0,0),(13,142024,120072),(0,0,0),(0,0,0),(0,0,0),(13,146056,120968),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c5_2 : ChecksAt (n:=5) reps6 224 t5_2 := by
  unfold ChecksAt Admissible
  decide +kernel
def t5_3 : Array Entry := #[(7,144453,22737),(10,8989,8989),(10,45333,10347),(11,34476,34476),(10,82125,17739),(11,67691,45396),(0,0,0),(0,0,0),(10,115333,19097),(0,0,0),(11,104490,47650),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(10,144453,22737),(0,0,0),(0,0,0),(0,0,0),(11,140841,55042),(0,0,0),(0,0,0),(0,0,0),(11,144488,55504),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c5_3 : ChecksAt (n:=5) reps6 236 t5_3 := by
  unfold ChecksAt Admissible
  decide +kernel
def t5_4 : Array Entry := #[(12,144453,22737),(5,100521,47748),(5,136872,54944),(2,181896,181896),(34,83525,18257),(18,67425,71492),(18,72024,78688),(28,174280,177416),(13,115753,51906),(10,115025,84547),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(13,144488,55504),(0,0,0),(10,144208,88152),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(17,146056,120968),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c5_4 : ChecksAt (n:=5) reps6 368 t5_4 := by
  unfold ChecksAt Admissible
  decide +kernel
def t5_5 : Array Entry := #[(14,144488,55504),(15,144488,55504),(19,43240,46376),(18,43800,107304),(19,71912,46432),(18,72472,107360),(20,72472,107360),(21,72472,107360),(19,115816,51920),(18,117384,117384),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(19,144488,55504),(18,146056,120968),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(20,146056,120968),(21,146056,120968),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c5_5 : ChecksAt (n:=5) reps6 432 t5_5 := by
  unfold ChecksAt Admissible
  decide +kernel
def t5_6 : Array Entry := #[(19,144453,22737),(18,143501,22667),(30,136872,54944),(28,137936,119904),(30,140904,55056),(28,142024,120072),(21,72024,78688),(16,181336,180944),(17,144488,55504),(11,145937,120898),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(22,144488,55504),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(23,146056,120968),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c5_6 : ChecksAt (n:=5) reps6 496 t5_6 := by
  unfold ChecksAt Admissible
  decide +kernel
def t5_7 : Array Entry := #[(20,144453,22737),(21,143501,22667),(21,144005,22681),(16,143914,55322),(21,144453,22737),(16,144425,55490),(16,144488,55504),(8,181896,181896),(23,115781,19153),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(23,144453,22737),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(24,146056,120968),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c5_7 : ChecksAt (n:=5) reps6 504 t5_7 := by
  unfold ChecksAt Admissible
  decide +kernel
def t5_8 : Array Entry := #[(25,146056,120968),(4,181777,181826),(4,181840,181840),(6,181826,181777),(4,181896,181896),(6,181889,181889),(6,181896,181896),(9,181896,181896),(33,120968,146056),(29,178193,178242),(29,178256,178256),(31,178242,178193),(29,178312,178312),(31,178305,178305),(31,178312,178312),(32,178312,178312),(33,153224,153224),(29,181777,181826),(29,181840,181840),(31,181826,181777),(29,181896,181896),(31,181889,181889),(31,181896,181896),(32,181896,181896),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c5_8 : ChecksAt (n:=5) reps6 512 t5_8 := by
  unfold ChecksAt Admissible
  decide +kernel
def t5_9 : Array Entry := #[(29,144488,55504),(26,145937,120898),(12,104784,80480),(5,178256,178256),(12,141128,87816),(5,181896,181896),(7,181896,181896),(10,181896,181896),(31,115536,84568),(34,120898,145937),(19,105232,109152),(30,178256,178256),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(31,144712,88264),(34,153217,153217),(0,0,0),(0,0,0),(19,142024,120072),(30,181896,181896),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c5_9 : ChecksAt (n:=5) reps6 672 t5_9 := by
  unfold ChecksAt Admissible
  decide +kernel
def t5_10 : Array Entry := #[(31,144453,22737),(34,143697,88131),(34,144208,88152),(18,153154,153105),(13,141128,87816),(10,152769,152769),(10,152776,152776),(11,181896,181896),(27,146056,120968),(30,145937,120898),(30,146000,120912),(21,181826,181777),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(32,144712,88264),(0,0,0),(0,0,0),(0,0,0),(22,142024,120072),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c5_10 : ChecksAt (n:=5) reps6 736 t5_10 := by
  unfold ChecksAt Admissible
  decide +kernel
def t5_11 : Array Entry := #[(33,144712,88264),(6,151761,152643),(6,152272,152664),(3,181896,181896),(29,142024,120072),(12,181441,181441),(12,181448,181448),(13,181448,181448),(29,146056,120968),(12,181889,181889),(12,181896,181896),(13,181896,181896),(14,181896,181896),(19,181889,181889),(19,181896,181896),(22,181896,181896),(35,153224,153224),(31,151761,152643),(31,152272,152664),(27,181896,181896),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c5_11 : ChecksAt (n:=5) reps6 768 t5_11 := by
  unfold ChecksAt Admissible
  decide +kernel
def t5_12 : Array Entry := #[(35,144488,55504),(9,151761,152643),(31,137936,119904),(13,152090,152090),(31,142024,120072),(13,152601,152258),(19,152664,152272),(17,181336,180944),(31,146056,120968),(13,153105,153154),(19,153168,153168),(17,181840,181840),(19,153224,153224),(17,181896,181896),(20,181896,181896),(23,181896,181896),(36,153224,153224),(32,151761,152643),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c5_12 : ChecksAt (n:=5) reps6 896 t5_12 := by
  unfold ChecksAt Admissible
  decide +kernel
def t5_13 : Array Entry := #[(36,144453,22737),(32,133841,119876),(32,137936,119904),(22,152090,152090),(32,142024,120072),(22,152601,152258),(22,152664,152272),(23,152643,151761),(32,146056,120968),(22,153105,153154),(22,153168,153168),(23,153154,153105),(22,153224,153224),(23,153217,153217),(23,153224,153224),(24,181896,181896),(37,153224,153224),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem c5_13 : ChecksAt (n:=5) reps6 960 t5_13 := by
  unfold ChecksAt Admissible
  decide +kernel
theorem step5 : Step (n:=5) reps5 reps6 := by
  intro i
  have h : i.val < 14 := i.isLt
  interval_cases hi : i.val
  · have eq : i = ⟨0,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c5_0
  · have eq : i = ⟨1,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c5_1
  · have eq : i = ⟨2,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c5_2
  · have eq : i = ⟨3,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c5_3
  · have eq : i = ⟨4,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c5_4
  · have eq : i = ⟨5,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c5_5
  · have eq : i = ⟨6,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c5_6
  · have eq : i = ⟨7,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c5_7
  · have eq : i = ⟨8,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c5_8
  · have eq : i = ⟨9,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c5_9
  · have eq : i = ⟨10,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c5_10
  · have eq : i = ⟨11,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c5_11
  · have eq : i = ⟨12,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c5_12
  · have eq : i = ⟨13,by decide⟩ := Fin.ext hi
    subst i
    exact checked_sound _ _ _ c5_13
theorem covers6 (a : Rel 6) (h : Good a) : Covers reps6 a := covers_more _ _ step5 covers5 a h
end Erdos128.Uncolored

/- ### Cone -/
namespace Erdos128.Uncolored
open SparseHalfSample SparseHalfGraph Finset
open Erdos128.H2Cert

variable {V : Type} [Fintype V] {n t k : ℕ}

omit [Fintype V] in
theorem observed_good (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    {n : ℕ} (x : Fin n → V) : Good (observed G x) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i; simp [observed]
  · intro i j; simp only [observed,G.adj_comm (x i) (x j)]
  · intro i j k hij hjk
    simp only [observed,decide_eq_true_eq] at hij hjk
    simp only [observed,decide_eq_false_iff_not]
    intro hki
    exact hG {x i,x j,x k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hij,hki.symm,hjk⟩)

theorem E_const' {r : ℕ} (w : V → ℚ) (norm : ∑ v,w v = 1) (c : ℚ) :
    E w (fun _ : Fin r → V => c) = c := by
  simpa only [one_mul,E_one w norm] using E_mul_const w (fun _ : Fin r → V => 1) c

theorem E_pad {r s : ℕ} (w : V → ℚ) (norm : ∑ v, w v = 1) (B : (Fin r → V) → ℚ) :
    E w (fun x : Fin (r+s) → V => B (fun i => x (Fin.castAdd s i))) = E w B := by
  rw [E_append (n:=r) (k:=s)]
  simp only [Fin.append_left,E_const' w norm]

/-- Every sample, including repeated vertices, gives a triangle-free host.
    Thus a nonnegative expected expression cannot have symmetrization at most -ε
    on each canonical host. -/
theorem six_cone_impossible (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (w : V → ℚ) (hw : ∀ v,0≤w v) (norm : ∑ v, w v=1) (F : Rel 6 → ℚ)
    (c : ℚ) (hc : 0 < c)
    (positive : 0 ≤ E w (fun x : Fin 6 → V => F (observed G x)))
    (negative : ∀ i : Fin reps6.length, symmetric F (repr 6 reps6[i]) ≤ -c) : False := by
  have ha (x : Fin 6 → V) : symmetric F (observed G x) ≤ -c := by
    obtain ⟨p,i,h⟩ := covers6 _ (observed_good G hG x)
    rw [←symmetric_pull F _ p,h]
    exact negative i
  have contra := E_mono w hw _ _ ha
  rw [E_symmetric,E_const' w norm] at contra
  have hp : (0:ℚ) ≤ Fintype.card (Equiv.Perm (Fin 6)) := by positivity
  linarith [mul_nonneg hp positive]

end Erdos128.Uncolored

/- ### Rows -/
namespace Erdos128.Uncolored
open SparseHalfSample SparseHalfGraph Finset
open Erdos128.H2Cert

variable {V : Type} [Fintype V]

def maskAt {n t : ℕ} (a : Rel n) (root : Fin t → Fin n) (v : Fin n) : Fin t → Bool :=
  fun i => a (root i) v

def profExp (x y edge H R : ℚ) : ℚ :=
  (1+x)*(1+y)*(edge-4/25)+(H-4/25)/R*(x-R)*(y-R)

def rootedProfile {t : ℕ} (gate : Rel t → Bool) (q : (Fin t → Bool) → ℚ) (H R : ℚ) (a : Rel (t+2)) : ℚ :=
  let rt := Fin.castAdd 2
  let v := Fin.natAdd t (0 : Fin 2)
  let u := Fin.natAdd t (1 : Fin 2)
  if gate (pull a rt) then profExp (q (maskAt a rt v)) (q (maskAt a rt u)) (if a v u then 1 else 0) H R else 0

theorem rootedProfile_pos {t : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℚ) (hw : ∀ v,0≤w v) (norm : ∑ v,w v=1)
    (heavy : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w G.Adj) f f)
    (gate : Rel t → Bool) (q : (Fin t → Bool) → ℚ) (hq : ∀ b,-1≤q b ∧ q b≤1)
    (H R : ℚ) (lo : 4/25≤H) (hi : density w G.Adj ≤ H) (hr : 0<R) :
    0 ≤ E w (fun x : Fin (t+2) → V => rootedProfile gate q H R (observed G x)) := by
  rw [E_append (n:=t) (k:=2)]
  apply E_nonneg w hw
  intro r
  let s : V → ℚ := fun v => q (fun i => decide (G.Adj (r i) v))
  have hs (v : V) : -1 ≤ s v ∧ s v ≤ 1 := hq _
  have law (y : Fin 2 → V) :
      rootedProfile gate q H R (observed G (Fin.append r y)) =
      (if gate (observed G r) then profExp (s (y 0)) (s (y 1)) (χ (G.Adj (y 0) (y 1))) H R else 0) := by
    have hrp : pull (observed G (Fin.append r y)) (Fin.castAdd 2) = observed G r := by
      funext i j; simp [observed, pull]
    have hmask (v : Fin 2) : maskAt (observed G (Fin.append r y)) (Fin.castAdd 2) (Fin.natAdd t v) =
        (fun i => decide (G.Adj (r i) (y v))) := by
      funext i; simp [maskAt, observed]
    simp only [rootedProfile,hrp,hmask,s,χ,observed,Fin.append_right,decide_eq_true_eq]
    by_cases ha : G.Adj (y 0) (y 1) <;> simp [ha]
  simp_rw [law]
  split
  · have hb (v : V) : 0 ≤ (1+s v)/2 ∧ (1+s v)/2 ≤ 1 := by constructor <;> linarith [(hs v).1,(hs v).2]
    have hh := profile_any_slab w norm G heavy H lo hi (fun v => (1+s v)/2) hb R hr
    convert hh using 1
    congr 1; funext y
    unfold profExp
    ring
  · simp [E]

def rootedSquare {t k : ℕ} (gate : Rel t → Bool) (q : Rel (t+k) → ℚ) (a : Rel (t+(k+k))) : ℚ :=
  let rt := Fin.castAdd (k+k)
  let x : Fin (t+k) → Fin (t+(k+k)) := Fin.append rt (fun i => Fin.natAdd t (Fin.castAdd k i))
  let y : Fin (t+k) → Fin (t+(k+k)) := Fin.append rt (fun i => Fin.natAdd t (Fin.natAdd k i))
  if gate (pull a rt) then q (pull a x) * q (pull a y) else 0

theorem rootedSquare_pos {t k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℚ) (hw : ∀ v,0≤w v) (gate : Rel t → Bool) (q : Rel (t+k) → ℚ) :
    0 ≤ E w (fun x : Fin (t+(k+k)) → V => rootedSquare gate q (observed G x)) := by
  have hh := square_test (t:=t) (k:=k) w hw (fun r => gate (observed G r))
      (fun r y => q (observed G (Fin.append r y)))
  convert hh using 1
  congr 1; funext x
  let rt := fun i : Fin t => x (Fin.castAdd (k+k) i)
  let fresh := fun j : Fin (k+k) => x (Fin.natAdd t j)
  have he (f : Fin k → Fin (k+k)) :
      pull (observed G x) (Fin.append (Fin.castAdd (k+k)) (fun i => Fin.natAdd t (f i))) =
      observed G (Fin.append rt (fun i => fresh (f i))) := by
    funext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [pull,observed,rt,fresh]
  have hrt : pull (observed G x) (Fin.castAdd (k+k)) = observed G rt := rfl
  simp only [rootedSquare,he,hrt]
  rfl

end Erdos128.Uncolored

/- ### DegRows -/
namespace Erdos128.Uncolored
open SparseHalfSample SparseHalfGraph Finset
open Erdos128.H2Cert

variable {V : Type} [Fintype V]

def edgeValue {n : ℕ} (a : Rel n) (i j : Fin n) : ℚ := if a i j then 1 else 0

def densityRow {t : ℕ} (gate : Rel t → Bool) (x y : ℚ) (a : Rel (t+2)) : ℚ :=
  if gate (pull a (Fin.castAdd 2)) then x+y*edgeValue a (Fin.natAdd t 1) (Fin.natAdd t 0) else 0

theorem E_edge (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℚ) :
    E w (fun x : Fin 2 → V => edgeValue (observed G x) 1 0) = density w G.Adj := by
  unfold density
  congr 1; funext x
  by_cases h : G.Adj (x 1) (x 0) <;> simp [edgeValue,observed,χ,h]

theorem densityRow_pos {t : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℚ) (hw : ∀ v,0≤w v) (norm : ∑ v,w v=1)
    (gate : Rel t → Bool) (x y : ℚ) (h : 0 ≤ x+y*density w G.Adj) :
    0 ≤ E w (fun v : Fin (t+2) → V => densityRow gate x y (observed G v)) := by
  rw [E_append (n:=t) (k:=2)]
  apply E_nonneg w hw
  intro r
  have he (f : Fin 2 → V) : densityRow gate x y (observed G (Fin.append r f)) =
      (if gate (observed G r) then x+y*edgeValue (observed G f) 1 0 else 0) := by
    have hr : pull (observed G (Fin.append r f)) (Fin.castAdd 2) = observed G r := by
      funext i j; simp [observed, pull]
    simp only [densityRow,hr,edgeValue,observed,Fin.append_right]
    rfl
  simp_rw [he]
  split
  · rw [E_add w (fun _ => x) (fun v => y*edgeValue (observed G v) 1 0),E_const' w norm,
        E_left_factor,E_edge]
    exact h
  · simp [E]

def wedge (a : Rel 3) : ℚ := edgeValue a 0 1 * edgeValue a 0 2

noncomputable def degW (w : V → ℚ) (G : SimpleGraph V) (x : V) : ℚ :=
  ∑ v,w v*χ (G.Adj x v)

noncomputable def wedgeMass (w : V → ℚ) (G : SimpleGraph V) : ℚ :=
  ∑ u,w u*degW w G u^2

theorem E_wedge (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℚ) :
    E w (fun x : Fin 3 → V => wedge (observed G x)) = wedgeMass w G := by
  rw [E_append (n:=1) (k:=2)]
  have he (r : Fin 1 → V) (y : Fin 2 → V) :
      wedge (observed G (Fin.append r y)) = χ (G.Adj (r 0) (y 0))*χ (G.Adj (r 0) (y 1)) := by
    change edgeValue (observed G (Fin.append r y)) (Fin.castAdd 2 0) (Fin.natAdd 1 0) *
      edgeValue (observed G (Fin.append r y)) (Fin.castAdd 2 0) (Fin.natAdd 1 1) = _
    simp only [edgeValue,observed,Fin.append_left,Fin.append_right]
    by_cases h : G.Adj (r 0) (y 0) <;> by_cases k : G.Adj (r 0) (y 1) <;>
      simp [χ,h,k]
  simp_rw [he]
  have hi (v : V) : E w (fun y : Fin 2 → V => χ (G.Adj v (y 0))*χ (G.Adj v (y 1))) = degW w G v ^ 2 := by
    rw [E_pair w (fun x y => χ (G.Adj v x)*χ (G.Adj v y))]
    simp only [degW,pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro x _
    apply Finset.sum_congr rfl;intro y _
    ring
  simp_rw [hi]
  rw [E_single w (fun v => degW w G v ^ 2)]
  rfl

theorem uniform_wedge (G : SimpleGraph V) :
    wedgeMass uniformW G = (∑ v : V,((G.neighborSet v).ncard:ℚ)^2) / (Fintype.card V:ℚ)^3 := by
  classical
  have hd (v : V) : degW uniformW G v = (G.neighborSet v).ncard / (Fintype.card V:ℚ) := by
    unfold degW uniformW
    rw [←Finset.mul_sum,div_eq_inv_mul]
    congr 1
    rw [Rounding.ncard_neighborSet_eq_card_filter]
    simp [χ]
  simp only [wedgeMass,hd,uniformW,Finset.sum_div]
  apply Finset.sum_congr rfl; intro u _
  ring

end Erdos128.Uncolored

/- ### Frames -/
namespace Erdos128.Uncolored
def fwd6 : ℕ := 0x539484e508b9502e52839510e505a9486a50ca9582a52c29590a50999506650d19584654c195a0652989516252d09594254c895a22505474851d08c75031d28475111d06274889d10a76029d30276109d0a175085d11176045d50176205d2a075181d31076141d50876221d05c5487150cc5583152c45591150635488d510b5602d53035610d50e15588551195606557015630552e055981531856161570856321509c35070d0d435850d4c435a10d0a33508cd1133604cd5033620cd0e235888d11a36068d70236308d4e035a80d51836260d71036340d29c1517052d41595054cc15a3052a31518c53131614c550b1622c52e215988531a16168570a1632854e115a845519162645711163445053b084ec08bb102ec283b110ec05ab086ac0cab182ac2c2b190ac099b1066c0d1b1846c4c1b1a06c298b1162c2d0b1942c4c8b1a22c05570855c08d71035c28571115c06a708a9c14a72829c34272909c0a9710a5c15172845c54172a05c2a8711a1c35072941c54872a21c05d5087540cd5183542c551915406b508ad414b5282d43435290d40e9518a5415952865474152b0542e8519a1435852961474852b21409d31074c0d531854c4c531a14c0ab310acc1533284cc54332a0cc0ea318a8c15a32868c74232b08c4e831aa0c55832a60c75032b40c29d1117442d51195444cd11a3442ab111ac43531294c454b12a2c42ea119a8435a12968474a12b2844e911aa4455912a64475112b444054ac852b08cad032b284ad112b062ac88ab10aae02ab302ae10ab0a1ad086b111ae046b501ae206b2a0ad182b310ae142b508ae222b0558c856308d8d03632858d116306a8c8aa314a8e82a33428e90a30a98d0a631518e84635418ea0632a88d1a233508e94235488ea2230654c895310d4e03533054e115306c4c8b1314c4e83133444e91131294e0a531614e88539414ec0533284e1a133604e98139484ec2130a52d094b1152e054b5052e214b0ac2d0b0b1542e850b5442ea10b12a2e0a8b1622e888b9422ec08b5282e2a0b5602ea80b9502ec40b2a50d19433150e154350d0e23432ac0d1b033540e950354c0ea30332a0e1a833620e988394a0ec2835290e2a435610ea8439510ec44305ca8872a0cca9832a2c4a9912a063a888ea10baa02ea303aa10ea0e1a9886a119aa066a701aa306a2e0a9982a318aa162a708aa322a05d8887620cd8983622c589916206b888ae214b8a82e23438a90e20e9898a621598a86627418ab0622e8899a223588a96227488ab22206568895a10d6a035a3056a115a06c688b1a14c6a831a3446a911a1296a0a5a1616a885a9416ac05a3286a1a1a3606a981a9486ac21a0e529894a11d2a074a7052a314a0ec298b0a15c2a870a7442ab10a12b2a0aca1632a88ca9432ac0ca7282a3a0a7602ab80a9582ac60a2e509994231d0a174270d0a33422ec099b0235c0a970274c0ab30232b0a1ac23630a98c294b0ac2c27290a3a427610ab8429590ac64209ca507290d4a585294c4a5a1290a3a508e9113a604e9503a620e90e2a588a911aa606a9702a630a94e0a5a829518a62629710a6342909d8507610d58585614c585a1610ab850ae11538684e154386a0e10ea858aa115a8686a174286b0a14e885aa2155886a62175086b4210a56509591156605595056621590ac650b1915466851954466a11912a660a9916266889994266c099528662a1956066a81995066c4190e545895111d4607517054631510ec458b1115c46871174446b11112b460ad11634688d194346c0d1728463a1176046b81195846c6114e505a94151d0627417150635414ec05ab0155c06a70175406b50152b062ac156306a8c195306c4c172a063a8176206b88195a06c68129ca117282d4a195284cca1a3282a3a118e8313a214e850ba222e82e2a198a831aa216a870aa232a84e1a1a868519a22668711a2346829d8117602d58195604cd81a3602ab811ae03538294e054b82a2e02ea819aa035a8296a074a82b2a04e981aa6055982a66075182b4602a561195831562155850d6223582ac611b1835462951854c62a31832a621a9836262989894a62c298529622a5856162a85895162c4582e541995031d42175070d4233502ec419b1035c42971074c42b31032b421ad03634298d094b42c2d0729423a5076142b85095942c6504e521a94851d2227487152235484ec21ab0855c22a70875422b50852b222ac856322a8c895322c4c872a223a8876222b88895a22c688
def rev6 : ℕ := 0x539414ec05474155c054ac156305a9416ac062741a9c062ac1aa305c541754063541ad40654c1b1305ca81762063a81ae2065681b1a08b9422ec08c74235c08cac23630ca9432ac10a74529c10aac52a30cc54335410b5452d410d4c53130cca8336210ba852e210d68531a09994266c0a1742a5c0a1ac2a630d194346c11174545c111ac54630e1543a541195456541294c58530e1a83a62119a8566212968585a09c34274c0a3342acc0a52c2b0b0d434354c1133454cc1152c550b0e2343a8c11a34568c12a2c588b0e5283b0a11d28570a12b2858ca09ca427610a3a42ae10a5642b190d4a43561113a454e11156455190e2a43aa111aa456a112a6458990e5443b1111d44571112b4458d12139484ec21474855c214ac856321a9486ac222748a9c222ac8aa321c548754223548ad42254c8b1321ca88762223a88ae2225688b1a40b9502ec40c75035c40cad036360a9582ac80a76829c80aae82a360c55835480b5682d480d4e831360ca9836280baa82e280d6a831a41995066c421750a5c421ad0a6361195846c81176845c811ae8463621558a548195686548294e8853621a98a62819aa86628296a885a41c35074c423350acc4252d0b0b61435854c8133684cc8152e850b622358a8c81a36868c82a2e888b625298b0a81d2a870a82b2a88ca41ca50761423a50ae1425650b19614a58561813a684e1815668519622a58aa181aa686a182a668899625458b1181d46871182b4688d128394a0ec28474a15c284aca1632c294b0ac30274d09c302acd0a32c454b15430354d0d43054cd1132c4a8b162303a8d0e230568d11a4439510ec44475115c444ad11636429590ac84276909c842ae90a36445591548435690d48454e9113644a99162843aa90e28456a911a4c195306c50175505c501ad506368195a06c88176a05c881aea06370155d0548c156b0549414ec053701a9d0628c1aab0629416ac05a4c435314c5033550cc5052d510b68435a14c88336a0cc8852ea10b70235d08c8c236b08c9422ec08b70529d10a8c52ab10a9432ac0ca4c4a53161503a550e1505655119684a5a161883a6a0e188566a119702a5d0a18c2a6b0a194266c09970545d1118c546b11194346c0d129894a62c2a074aa1c2a0acaa232d094b42c31074d41c310acd4232e054ba1431854d6143284cd8132e0a8ba22318a8d62232868d81a45895162c460751a1c460ad1a2365095942c85076941c850ae9423660559a148585696148684e9813660a99a22858aa96228686a981a4c895322c50875521c508ad522368895a22c88876a21c888aea22370855d2148c856b2149484ec213708a9d2228c8aab2229486ac21a4e0353a0c51835560c5282d580b6a035aa0c89836a60c8a82ea80b71035d40c8d036b40c9502ec40b72829d80a8e82ab80a9582ac60a4e0a53a21518a556215286558196a0a5aa21898a6a6218a866a819710a5d4218d0a6b42195066c41972845d8118e846b81195846c61129c14a7442a314aac42a50cab032d414b54431314d4c43150cd5032e214ba8431a14d68432a0cd8832e508bb0231d08d70232b08d8c245c151744463151ac44650d1b036541595448531694c48550e9503662159a8485a16968486a0e9883665099b0285d0a970286b0a98c24cc15334450b1552c450d0d530368c15a34488b16a2c488d0ea30370a15d2848ca16b28494a0ec28370d09d3028cd0ab30294b0ac2c24e1153a445191556445290d58436a115aa4489916a6448a90ea84371115d4448d116b4449510ec44372909d8428e90ab8429590ac6424e5053b0151d05570152b0558c16a505ab0189d06a7018ab06a8c171505d5018d506b50195306c4c172a05d8818ea06b88195a06c68129ca0a7602a3a0aae02a560ab182d4a0b560313a0d4e031560d5182e2a0baa031aa0d6a032a60d8982e540bb1031d40d71032b40d8d045ca11760463a11ae0465611b18654a19560853a294e0855629518662a19aa085aa296a086a629898665419b1085d42971086b4298d04cca1336050ba152e050d61531868ca1a36088ba2a2e088d62a31870aa1d2a08caa2b2a094a62c29870d41d3108cd42b31094b42c2d04e1a13a60519a156605296158586a1a1aa60899a2a6608a962a858711a1d4608d1a2b46095162c45872941d8508e942b85095942c6504e5213b0851d21570852b2158c86a521ab0889d22a7088ab22a8c871521d5088d522b50895322c4c872a21d8888ea22b88895a22c688
def image6 (i : Fin 720) : Fin 6 → Fin 6 := field 5 (fwd6 >>> (18*i.val))
def inv6 (i : Fin 720) : Fin 6 → Fin 6 := field 5 (rev6 >>> (18*i.val))
def lex6 (f : Fin 6 → Fin 6) : ℕ := ∑ i : Fin 6, (5-i.val).factorial *
    ((Finset.univ : Finset (Fin 6)).filter (fun j => i<j ∧ f j<f i)).card
theorem tleft : ∀ i : Fin 720, ∀ j : Fin 6, inv6 i (image6 i j) = j := by decide +kernel
theorem tright : ∀ i : Fin 720, ∀ j : Fin 6, image6 i (inv6 i j) = j := by decide +kernel
theorem trank : ∀ i : Fin 720, lex6 (image6 i) = i.val := by decide +kernel
def perm6 (i : Fin 720) : Equiv.Perm (Fin 6) := ⟨image6 i,inv6 i,tleft i,tright i⟩
theorem perm6_inj : Function.Injective perm6 := by
  intro i j h
  have hh := congrArg (fun e : Equiv.Perm (Fin 6) => lex6 e) h
  exact Fin.ext ((trank i).symm.trans (hh.trans (trank j)))
theorem symmetric_cosets {n a b : ℕ} (g : Rel n)
    (aut : Fin a → Equiv.Perm (Fin n)) (rep : Fin b → Equiv.Perm (Fin n))
    (injA : Function.Injective aut) (fix : ∀ i, pull g (aut i) = g)
    (injB : Function.Injective (fun j => pull g (rep j)))
    (card : a*b = n.factorial) (F : Rel n → ℚ) :
    symmetric F g = (a:ℚ)*∑ j : Fin b, F (pull g (rep j)) := by
  let f : Fin a × Fin b → Equiv.Perm (Fin n) := fun x => aut x.1*rep x.2
  have act (i : Fin a) (j : Fin b) : pull g (f (i,j)) = pull g (rep j) := by
    change pull (pull g (aut i)) (rep j) = _
    rw [fix]
  have hi : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨r,s⟩ he
    have e1 := congrArg (fun p : Equiv.Perm (Fin n) => pull g p) he
    rw [act,act] at e1
    have hj := injB e1
    subst s
    have he2 : aut i*rep j = aut r*rep j := he
    have hi := injA (mul_right_cancel he2)
    subst r
    rfl
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_perm] using card⟩
  let e := Equiv.ofBijective f hb
  change (∑ p : Equiv.Perm (Fin n), F (pull g p)) = _
  rw [←e.sum_comp]
  change (∑ x : Fin a × Fin b, F (pull g (f x))) = _
  rw [Fintype.sum_prod_type]
  simp only [act,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

def triBits (a : Rel 6) : Fin 15 → Bool :=
  ![a 0 1,a 0 2,a 1 2,a 0 3,a 1 3,a 2 3,a 0 4,a 1 4,a 2 4,a 3 4,
    a 0 5,a 1 5,a 2 5,a 3 5,a 4 5]
def code6 (a : Rel 6) : ℕ := (bitbox (triBits a)).val
theorem triBits_ext (a b : Rel 6) (sa : ∀ i j,a i j=a j i) (sb : ∀ i j,b i j=b j i)
    (za : ∀ i,a i i=false) (zb : ∀ i,b i i=false) (he : code6 a = code6 b) : a=b := by
  have e : bitbox (triBits a) = bitbox (triBits b) := Fin.ext he
  have h := congrArg unbox e
  simp only [unbox_bitbox] at h
  have heq (j : Fin 15) := congrFun h j
  funext i j
  fin_cases i <;> fin_cases j
  · exact (za _).trans (zb _).symm
  · exact heq 0
  · exact heq 1
  · exact heq 3
  · exact heq 6
  · exact heq 10
  · exact (sa _ _).trans ((heq 0).trans (sb _ _))
  · exact (za _).trans (zb _).symm
  · exact heq 2
  · exact heq 4
  · exact heq 7
  · exact heq 11
  · exact (sa _ _).trans ((heq 1).trans (sb _ _))
  · exact (sa _ _).trans ((heq 2).trans (sb _ _))
  · exact (za _).trans (zb _).symm
  · exact heq 5
  · exact heq 8
  · exact heq 12
  · exact (sa _ _).trans ((heq 3).trans (sb _ _))
  · exact (sa _ _).trans ((heq 4).trans (sb _ _))
  · exact (sa _ _).trans ((heq 5).trans (sb _ _))
  · exact (za _).trans (zb _).symm
  · exact heq 9
  · exact heq 13
  · exact (sa _ _).trans ((heq 6).trans (sb _ _))
  · exact (sa _ _).trans ((heq 7).trans (sb _ _))
  · exact (sa _ _).trans ((heq 8).trans (sb _ _))
  · exact (sa _ _).trans ((heq 9).trans (sb _ _))
  · exact (za _).trans (zb _).symm
  · exact heq 14
  · exact (sa _ _).trans ((heq 10).trans (sb _ _))
  · exact (sa _ _).trans ((heq 11).trans (sb _ _))
  · exact (sa _ _).trans ((heq 12).trans (sb _ _))
  · exact (sa _ _).trans ((heq 13).trans (sb _ _))
  · exact (sa _ _).trans ((heq 14).trans (sb _ _))
  · exact (za _).trans (zb _).symm

def certCode (g : ℕ) (i : Fin 720) : ℕ := code6 (pull (repr 6 g) (image6 i))
theorem repr_symm {n : ℕ} (g : ℕ) (i j : Fin n) : repr n g i j = repr n g j i := by
  simp only [repr,ne_comm,min_comm i.val j.val,max_comm i.val j.val]
theorem repr_diag {n : ℕ} (g : ℕ) (j : Fin n) : repr n g j j = false := by simp [repr]
theorem check_base (g h : ℕ) (i : Fin 720) (ok : certCode g i = code6 (repr 6 h)) :
    pull (repr 6 g) (perm6 i) = repr 6 h :=
  triBits_ext _ _ (fun x y => repr_symm g (perm6 i x) (perm6 i y)) (repr_symm h)
    (fun x => repr_diag g (perm6 i x)) (repr_diag h) ok
theorem code6_repr (g : ℕ) (hg : g < 2^15) : code6 (repr 6 g) = g := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<15
  · let j : Fin 15 := ⟨i,h⟩
    have e := congrFun (unbox_bitbox (triBits (repr 6 g))) j
    change (code6 (repr 6 g)).testBit j.val = triBits (repr 6 g) j at e
    rw [show i=j.val by rfl,e]
    have hh (k : Fin 15) : triBits (repr 6 g) k = g.testBit k.val := by fin_cases k <;> rfl
    exact hh j
  · have H : 2^15 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    unfold code6
    rw [Nat.testBit_lt_two_pow ((bitbox (triBits (repr 6 g))).isLt.trans_le H),
      Nat.testBit_lt_two_pow (hg.trans_le H)]
def rankAt {n : ℕ} (word : ℕ) (i : Fin n) : Fin 720 :=
  ⟨((word >>> (10*i.val))%1024)%720, Nat.mod_lt _ (by decide)⟩
def hostAt {n : ℕ} (word : ℕ) (i : Fin n) : ℕ := (word >>> (15*i.val))%32768
def LocInc {n : ℕ} (f : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, if h : i.val+1<n then f i < f ⟨i.val+1,h⟩ else True
theorem locInc_inj {n : ℕ} {f : Fin n → ℕ} (h : LocInc f) : Function.Injective f := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply StrictMono.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hh := h i.castSucc
    change (if h : i.val+1<n+1 then _ else True) at hh
    rw [dif_pos (Nat.succ_lt_succ i.isLt)] at hh
    exact hh
def OrbitOK (g a b aw rw hw : ℕ) : Prop :=
  g<32768 ∧ a*b=720 ∧ LocInc (fun i : Fin a => (rankAt aw i).val) ∧
  (∀ i : Fin a, certCode g (rankAt aw i) = g) ∧ LocInc (fun j : Fin b => hostAt hw j) ∧
  (∀ j : Fin b, certCode g (rankAt rw j) = hostAt hw j)
theorem table_symmetric (g a b aw rw hw : ℕ) (ok : OrbitOK g a b aw rw hw)
    (F : Rel 6 → ℚ) : symmetric F (repr 6 g) = a*∑ j : Fin b,F (repr 6 (hostAt hw j)) := by
  obtain ⟨hg,hcard,hscan,hfix,hord,hcode⟩ := ok
  let A (i : Fin a) := perm6 (rankAt aw i)
  let B (j : Fin b) := perm6 (rankAt rw j)
  have fA (i : Fin a) : pull (repr 6 g) (A i) = repr 6 g := by
    apply check_base; rw [code6_repr g hg]; exact hfix i
  have fB (j : Fin b) : pull (repr 6 g) (B j) = repr 6 (hostAt hw j) := by
    apply check_base; rw [code6_repr (hostAt hw j) (Nat.mod_lt _ (by decide : 0<32768))];exact hcode j
  have iA : Function.Injective A := by
    intro i j e
    exact locInc_inj hscan (congrArg Fin.val (perm6_inj e))
  have iB : Function.Injective (fun j => pull (repr 6 g) (B j)) := by
    intro i j e
    have ee := congrArg code6 e
    change certCode g (rankAt rw i) = certCode g (rankAt rw j) at ee
    exact locInc_inj hord ((hcode i).symm.trans (ee.trans (hcode j)))
  rw [symmetric_cosets _ A B iA fA iB hcard F]
  simp only [fB]
end Erdos128.Uncolored

/- ### Tab0 -/
namespace Erdos128.Uncolored
def aW0 : ℕ := 0xb3eceb36ccb2ecab26c8b1ec6b16c4b0ec2b06c0afebeaf6bcaeebaae6b8adeb6ad6b4aceb2ac6b0abeaeab6acaaeaaaa6a8a9ea6a96a4a8ea2a86a0a7e9ea769ca6e9aa6698a5e96a5694a4e92a4690a3e8ea368ca2e8aa2688a1e86a1684a0e82a06809fe7e9f67c9ee7a9e6789de769d6749ce729c6709be6e9b66c9ae6a9a66899e669966498e629866097e5e9765c96e5a9665895e569565494e529465093e4e9364c92e4a9264891e469164490e42906408fe3e8f63c8ee3a8e6388de368d6348ce328c6308be2e8b62c8ae2a8a62889e268962488e228862087e1e8761c86e1a8661885e168561484e128461083e0e8360c82e0a8260881e068160480e02806007fdfe7f5fc7edfa7e5f87ddf67d5f47cdf27c5f07bdee7b5ec7adea7a5e879de6795e478de2785e077dde775dc76dda765d875dd6755d474dd2745d073dce735cc72dca725c871dc6715c470dc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455053d4e5354c52d4a5254851d465154450d42505404fd3e4f53c4ed3a4e5384dd364d5344cd324c5304bd2e4b52c4ad2a4a52849d264952448d224852047d1e4751c46d1a4651845d164551444d124451043d0e4350c42d0a4250841d064150440d02405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f03bcee3b4ec3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc32cca324c831cc6314c430cc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400
def rW0 : ℕ := 0x0
def hW0 : ℕ := 0x0
end Erdos128.Uncolored

/- ### PentRows -/
namespace Erdos128.Uncolored
open SparseHalfSample SparseHalfGraph Finset
open Erdos128.H2Cert
def upCode {n : ℕ} (a : Rel n) : ℕ := (List.finRange n).foldl (fun g j =>
    (List.finRange n).foldl (fun k i => if i.val<j.val ∧ a i j then k+2^(tri j.val+i.val) else k) g) 0
structure SqData where
  gate : ℕ
  weight : ℕ
  vals : Array ℤ
structure ProfData where
  gate : ℕ
  weight : ℕ
  radius : ℕ
  vals : Array ℤ
structure DenData where
  gate : ℕ
  weight : ℕ
  low : Bool
abbrev Feature := ℕ × ℕ × ℕ × ℕ
def valAt (z : Array ℤ) (i : ℕ) : ℤ := z[i]?.getD 0
def kids {t k : ℕ} (a : Rel (t+k)) : ℕ := upCode a >>> tri t
def sqKey {t k : ℕ} (a : Rel (t+(k+k))) : Feature :=
  let rt := Fin.castAdd (k+k)
  let x : Fin (t+k) → Fin (t+(k+k)) := Fin.append rt (fun i => Fin.natAdd t (Fin.castAdd k i))
  let y : Fin (t+k) → Fin (t+(k+k)) := Fin.append rt (fun i => Fin.natAdd t (Fin.natAdd k i))
  (upCode (pull a rt), kids (t:=t) (k:=k) (pull a x), kids (t:=t) (k:=k) (pull a y),0)
def pfKey {t : ℕ} (a : Rel (t+2)) : Feature :=
  let rt := Fin.castAdd 2
  let v := Fin.natAdd t (0: Fin 2)
  let u := Fin.natAdd t (1: Fin 2)
  (upCode (pull a rt),(bitbox (maskAt a rt v)).val,(bitbox (maskAt a rt u)).val,(a v u).toNat)
def deKey (a : Rel 6) : Feature :=
  (upCode (pull a (Fin.castAdd 2 : Fin 4 → Fin 6)),0,0,(a 5 4).toNat)
def valsFn (r : SqData) (v : Feature) : ℤ :=
  if v.1=r.gate then r.weight * (valAt r.vals v.2.1 * valAt r.vals v.2.2.1) else 0
def pval (H : ℕ) (r : ProfData) (v : Feature) : ℤ :=
  let x := valAt r.vals v.2.1
  let y := valAt r.vals v.2.2.1
  if v.1=r.gate then r.weight*((1000000000+x)*(1000000000+y)*(100000*(v.2.2.2:ℤ)-16000)*r.radius+
    ((H:ℤ)-16000)*1000000000*(x-r.radius)*(y-r.radius)) else 0
def dval (L H : ℕ) (r : DenData) (v : Feature) : ℤ :=
  if v.1=r.gate then r.weight*(if r.low then 100000*(v.2.2.2:ℤ)-(L:ℤ) else (H:ℤ)-100000*(v.2.2.2:ℤ)) else 0
def foldRows {α : Type} (f : α → Feature → ℤ) (xs : List α) (j : Feature) : ℤ :=
  (xs.map (fun x => f x j)).sum
def LargeHalf {V : Type} [Fintype V] (w : V → ℚ) (G : SimpleGraph V) : Prop :=
  ∀ f : V → ℚ, (∀ v, 0≤f v ∧ f v≤1) → 1≤2*L w f → 1/25 < Q (K w G.Adj) f f
variable {V : Type} [Fintype V]
theorem fold_nonneg {α : Type} {n : ℕ} (w : V → ℚ) (f : α → Feature → ℤ) (xs : List α)
    (key : (Fin n → V) → Feature) (each : ∀r∈xs,0 ≤ E w (fun x => (f r (key x):ℚ))) :
    0 ≤ E w (fun x => (foldRows f xs (key x):ℚ)) := by
  induction xs with
  | nil => simp [foldRows,E]
  | cons r rs ih =>
    simp only [foldRows,List.map_cons,List.sum_cons,Int.cast_add]
    rw [E_add]
    exact add_nonneg (each r List.mem_cons_self) (ih (fun u hu => each u (List.mem_cons_of_mem _ hu)))
theorem sq_nonneg {t k : ℕ} (w : V → ℚ) (hw : ∀v,0≤w v) (G : SimpleGraph V)
    [DecidableRel G.Adj] (xs : List SqData) :
    0≤E w (fun x : Fin (t+(k+k)) → V => (foldRows valsFn xs (sqKey (t:=t) (k:=k) (observed G x)):ℚ)) := by
  apply fold_nonneg
  intro r _
  have eq (a : Rel (t+(k+k))) : (valsFn r (sqKey a):ℚ) = r.weight * rootedSquare
      (fun z => upCode z == r.gate) (fun u => (valAt r.vals (kids (t:=t) (k:=k) u):ℚ)) a := by
    by_cases h : upCode (pull a (Fin.castAdd (k+k))) = r.gate <;>
      simp [valsFn,sqKey,rootedSquare,h]
  simp_rw [eq]
  rw [E_left_factor]
  exact mul_nonneg (Nat.cast_nonneg _) (rootedSquare_pos G w hw _ _)
def ProfOK (r : ProfData) : Prop :=
  0<r.radius ∧ (∀i : Fin r.vals.size, -1000000000≤r.vals[i] ∧ r.vals[i]≤1000000000)
instance (r : ProfData) : Decidable (ProfOK r) := by unfold ProfOK;infer_instance
theorem profile_checks {xs : List ProfData} (h : xs.all (fun r => decide (ProfOK r))=true) :
    ∀r∈xs, ProfOK r := fun r hr => of_decide_eq_true (List.all_eq_true.mp h r hr)
theorem valAt_bounds (r : ProfData) (h : ProfOK r) (j : ℕ) :
    -1000000000≤valAt r.vals j ∧ valAt r.vals j≤1000000000 := by
  by_cases hj : j<r.vals.size
  · simpa [valAt,hj] using h.2 ⟨j,hj⟩
  · simp [valAt,hj]
theorem pf_nonneg {t : ℕ} (w : V → ℚ) (hw : ∀v,0≤w v) (norm : ∑v,w v=1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hh : LargeHalf w G) (H : ℕ)
    (hH : 4/25 ≤ (H:ℚ)/100000) (upper : density w G.Adj ≤ (H:ℚ)/100000)
    (xs : List ProfData) (ok : ∀r∈xs,ProfOK r) :
    0≤E w (fun x : Fin (t+2) → V => (foldRows (pval H) xs (pfKey (observed G x)):ℚ)) := by
  apply fold_nonneg
  intro r hr
  have hp := ok r hr
  have hRat : (0:ℚ)<r.radius := by exact_mod_cast hp.1
  have eq (a : Rel (t+2)) : (pval H r (pfKey a):ℚ) =
      (r.weight*(100000 * (1000000000:ℚ)^2 * r.radius)) *
      rootedProfile (fun z => upCode z == r.gate) (fun m => (valAt r.vals (bitbox m).val : ℚ)/1000000000)
      ((H:ℚ)/100000) ((r.radius:ℚ)/1000000000) a := by
    by_cases h : upCode (pull a (Fin.castAdd 2)) = r.gate
    · cases he : a (Fin.natAdd t (0:Fin 2)) (Fin.natAdd t (1:Fin 2)) <;>
        simp [pval,pfKey,rootedProfile,h,he,profExp] <;> field_simp [hRat.ne'] <;> ring
    · simp [pval,pfKey,rootedProfile,h]
  simp_rw [eq];rw [E_left_factor]
  apply mul_nonneg (by positivity)
  apply rootedProfile_pos G w hw norm hh _ _ _ _ _ hH upper (div_pos hRat (by decide))
  intro m
  have hz := valAt_bounds r hp (bitbox m).val
  have h₁ : (-1000000000:ℚ) ≤ valAt r.vals (bitbox m).val := by exact_mod_cast hz.1
  have h₂ : (valAt r.vals (bitbox m).val:ℚ) ≤ 1000000000 := by exact_mod_cast hz.2
  constructor <;> linarith
theorem den_nonneg (w : V → ℚ) (hw : ∀v,0≤w v) (norm : ∑v,w v=1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (L H : ℕ)
    (lower : (L:ℚ)/100000 ≤ density w G.Adj) (upper : density w G.Adj ≤ (H:ℚ)/100000)
    (xs : List DenData) : 0 ≤ E w (fun x : Fin 6 → V => (foldRows (dval L H) xs (deKey (observed G x)):ℚ)) := by
  apply fold_nonneg
  intro r _
  let gate : Rel 4 → Bool := fun a => upCode a == r.gate
  let c : ℚ := if r.low then -(L:ℚ) else H
  let d : ℚ := if r.low then 100000 else -100000
  have hc : 0≤c+d*density w G.Adj := by cases h : r.low <;> simp [c,d,h] <;> linarith
  have hd (a : Rel 6) : (dval L H r (deKey a):ℚ) = r.weight * densityRow gate c d a := by
    by_cases hgate : upCode (pull a (Fin.castAdd 2 : Fin 4 → Fin 6)) = r.gate
    · cases h : r.low <;> cases f : a 5 4 <;>
        simp [dval,deKey,densityRow,gate,hgate,h,f,edgeValue,c,d] <;> ring_nf <;> simp
    · simp [dval,deKey,densityRow,gate,hgate]
  simp_rw [hd];rw [E_left_factor]
  exact mul_nonneg (Nat.cast_nonneg _) (densityRow_pos G w hw norm gate c d hc)
end Erdos128.Uncolored

/- ### PentSlab -/
namespace Erdos128.Uncolored
open SparseHalfSample SparseHalfGraph Finset
open Erdos128.H2Cert
structure Slab where
  L : ℕ
  H : ℕ
  den : List DenData
  sq0 : List SqData
  sq2 : List SqData
  sq4 : List SqData
  pf4 : List ProfData
  pent : ℕ
def prefix5 (a : Rel 6) : Rel 5 := pull a (Fin.castAdd 1)
def fiveCycle (a : Rel 5) : Bool := a 0 1 && a 1 2 && a 2 3 && a 3 4 && a 4 0
def cycleKey (a : Rel 6) : ℕ := (fiveCycle (prefix5 a)).toNat
def cycleRow (p k : ℕ) : ℤ := p*(1-10000*(k:ℤ))
def Slab.total (s : Slab) (a : Rel 6) : ℤ :=
  foldRows (dval s.L s.H) s.den (deKey a) + foldRows valsFn s.sq0 (sqKey (t:=0) (k:=3) a)
  + foldRows valsFn s.sq2 (sqKey (t:=2) (k:=2) a) + foldRows valsFn s.sq4 (sqKey (t:=4) (k:=1) a)
  + foldRows (pval s.H) s.pf4 (pfKey (t:=4) a) + cycleRow s.pent (cycleKey a)
noncomputable def pentMass {V : Type} [Fintype V] (w : V → ℚ) (G : SimpleGraph V) [DecidableRel G.Adj] :=
  E w (fun x : Fin 5 → V => ((fiveCycle (observed G x)).toNat:ℚ))
theorem cycle_nonneg {V : Type} [Fintype V] (w : V → ℚ) (norm : ∑v,w v=1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : pentMass w G ≤ 1/10000) (p : ℕ) :
    0 ≤ E w (fun x : Fin 6 → V => (cycleRow p (cycleKey (observed G x)):ℚ)) := by
  have hh : E w (fun x : Fin 6 → V => (cycleKey (observed G x):ℚ)) = pentMass w G :=
    E_pad (s:=1) w norm (fun x : Fin 5→V => ((fiveCycle (observed G x)).toNat:ℚ))
  simp only [cycleRow,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_one,Int.cast_ofNat]
  rw [E_left_factor]
  apply mul_nonneg (Nat.cast_nonneg _)
  have he (x : Fin 6 → V) : (1:ℚ)-10000*(cycleKey (observed G x):ℚ) =
      1+(-10000)*(cycleKey (observed G x):ℚ) := by ring
  simp_rw [he];rw [E_add,E_const' w norm,E_left_factor,hh];linarith
theorem total_nonneg {V : Type} [Fintype V] (w : V → ℚ) (hw : ∀v,0≤w v) (norm : ∑v,w v=1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hh : LargeHalf w G) (s : Slab)
    (lo : (s.L:ℚ)/100000 ≤ density w G.Adj) (hi : density w G.Adj ≤ (s.H:ℚ)/100000)
    (hH : 4/25 ≤ (s.H:ℚ)/100000) (ok : ∀r∈s.pf4,ProfOK r)
    (pent : pentMass w G ≤ 1/10000) :
    0 ≤ E w (fun x : Fin 6 → V => (s.total (observed G x):ℚ)) := by
  simp only [Slab.total,Int.cast_add]
  rw [E_add,E_add,E_add,E_add,E_add]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (den_nonneg w hw norm G s.L s.H lo hi s.den)
      (sq_nonneg (t:=0) (k:=3) w hw G s.sq0))
    (sq_nonneg (t:=2) (k:=2) w hw G s.sq2))
    (sq_nonneg (t:=4) (k:=1) w hw G s.sq4))
    (pf_nonneg (t:=4) w hw norm G hh s.H hH hi s.pf4 ok))
    (cycle_nonneg w norm G pent s.pent)
end Erdos128.Uncolored

/- ### PentData -/
namespace Erdos128.Uncolored
def pentSlab0 : Slab := ⟨16000,33000,[],[⟨0,37503617485662760704748371778821515204285824767197834749677660000000,#[39120190615575,-259702373462514,-259702373462514,487675676351187,-259702373462514,487675676351187,487675676351187,0]⟩],[⟨0,37503617485662760704748371778821515204285824767197834749677660000000,#[1,424703190027459,-424703190027459,-1,424703190027459,-11123533739228,0,-453054564147491,-424703190027459,0,11123533739228,453054564147490,-1,-453054564147491,453054564147490,0,-1,450456991459799,-450456991459801,0,450456991459799,0,0,0,-450456991459801,0,0,0,0,0,0,0]⟩,⟨1,37503617485662760704748371778821515204285824767197834749677660000000,#[-469865660992702,238074911023283,238074911023283,0,238074911023283,194470025782760,-2066384419664106,0,238074911023283,-2066384419664106,194470025782760,0,0,0,0,0,355810298207450,827492783150654,827492783150653,0,827492783150654,0,-550488977050762,0,827492783150653,-550488977050762,0,0,0,0,0,0]⟩,⟨0,37503617485662760704748371778821515204285824767197834749677660000000,#[1,438853962850081,-438853962850083,-5,438853962850081,2640081239277805,-3,-7171517798214598,-438853962850083,-3,-2640081239277797,7171517798214599,-5,-7171517798214598,7171517798214599,4,1,954910577683391,-954910577683393,2,954910577683391,0,-1,0,-954910577683393,-1,0,0,2,0,0,0]⟩,⟨1,37503617485662760704748371778821515204285824767197834749677660000000,#[84007023285856,-27425911603132,-27425911603136,0,-27425911603132,10200553025658,53230632916872,0,-27425911603136,53230632916872,10200553025660,0,0,0,0,0,-140897921528894,-3435584461859,-3435584461859,0,-3435584461859,0,2137042098922,0,-3435584461859,2137042098922,0,0,0,0,0,0]⟩,⟨0,37503617485662760704748371778821515204285824767197834749677660000000,#[10193617422995,181769418765011,181769418765011,306208697194495,181769418765011,556768098735135,-584058192232196,1546654298848700,181769418765011,-584058192232196,556768098735136,1546654298848697,306208697194495,1546654298848700,1546654298848697,-611541501911611,-700629698689898,-1089227012658306,-1089227012658302,340459083017625,-1089227012658306,0,2652930228823237,0,-1089227012658302,2652930228823237,0,0,340459083017625,0,0,0]⟩,⟨0,37503617485662760704748371778821515204285824767197834749677660000000,#[-42789486402926,-387670064522,-387670064544,-929129187264647,-387670064522,-2473869710123374,4963471185271317,994901461244709,-387670064544,4963471185271317,-2473869710123368,994901461244786,-929129187264647,994901461244709,994901461244786,655774852609099,1326942803789862,-1093987135781244,-1093987135781350,214515286776812,-1093987135781244,0,654273332680850,0,-1093987135781350,654273332680850,0,0,214515286776812,0,0,0]⟩,⟨1,37503617485662760704748371778821515204285824767197834749677660000000,#[0,-296830095532343,296830095532323,0,-296830095532343,799032845047859,-83,0,296830095532323,-83,-799032845047556,0,0,0,0,0,92,-901047721394718,901047721394662,0,-901047721394718,0,-201,0,901047721394662,-201,0,0,0,0,0,0]⟩,⟨0,37503617485662760704748371778821515204285824767197834749677660000000,#[0,1695341349709589,-1695341349709600,7,1695341349709589,-214066095441393,-11,-4572793696853297,-1695341349709600,-11,214066095441403,4572793696853262,7,-4572793696853297,4572793696853262,-32,-22,3585576198208691,-3585576198208656,25,3585576198208691,0,1,0,-3585576198208656,1,0,0,25,0,0,0]⟩,⟨1,37503617485662760704748371778821515204285824767197834749677660000000,#[-110679229021151,206926389928354,206926389928394,0,206926389928354,-176682795922774,-921341121012876,0,206926389928394,-921341121012876,-176682795922778,0,0,0,0,0,-121637347364844,-277416369120375,-277416369120387,0,-277416369120375,0,712883123262565,0,-277416369120387,712883123262565,0,0,0,0,0,0]⟩,⟨1,37503617485662760704748371778821515204285824767197834749677660000000,#[656803859871901,-622899402477252,-622899402477254,0,-622899402477252,198139353825126,347820206414820,0,-622899402477254,347820206414820,198139353825137,0,0,0,0,0,409716610938136,-193364358103446,-193364358103453,0,-193364358103446,0,930744222757078,0,-193364358103453,930744222757078,0,0,0,0,0,0]⟩,⟨0,37503617485662760704748371778821515204285824767197834749677660000000,#[-20690479366309,47608380179162,47608380179160,-40514449816541,47608380179162,28202647744182,52295700334509,147005687966232,47608380179160,52295700334509,28202647744183,147005687966233,-40514449816541,147005687966232,147005687966233,-9274875912540,188669584030740,-198753959323609,-198753959323609,-25570851300015,-198753959323609,0,49918288203691,0,-198753959323609,49918288203691,0,0,-25570851300015,0,0,0]⟩,⟨0,37503617485662760704748371778821515204285824767197834749677660000000,#[125330036710008,-58981291685356,-58981291685373,139495326115259,-58981291685356,1336329076783309,-2402141850059957,3130285098726556,-58981291685373,-2402141850059957,1336329076783311,3130285098726570,139495326115259,3130285098726556,3130285098726570,2900859552019568,1800794560240952,-880671575916500,-880671575916518,-4546828648932692,-880671575916500,0,1303630149430335,0,-880671575916518,1303630149430335,0,0,-4546828648932692,0,0,0]⟩,⟨0,37503617485662760704748371778821515204285824767197834749677660000000,#[30082219081195,-71830125396575,-71830125396567,338101256559666,-71830125396575,-299431169323792,891787208727709,462555605354039,-71830125396567,891787208727709,-299431169323798,462555605354031,338101256559666,462555605354039,462555605354031,-492415568462485,-403459837828085,-109589134092959,-109589134092949,-300999680893013,-109589134092959,0,445345882623660,0,-109589134092949,445345882623660,0,0,-300999680893013,0,0,0]⟩],[⟨30,37503617485662760704748371778821515204285824767197834749677660000000,#[0,3966577713513616,3966577713513616,7035027705364186,-3966577713513620,0,0,0,-3966577713513610,0,0,0,-7035027705364194,0,0,0]⟩,⟨32,37503617485662760704748371778821515204285824767197834749677660000000,#[-4,5056004491367078,-5056004491367094,2,1,7314179323644659,-7314179323644650,1,6,7314179323644656,-7314179323644649,1,0,0,0,0]⟩,⟨44,37503617485662760704748371778821515204285824767197834749677660000000,#[-1,2220791301237325,-2220791301237324,-2,1233903529784433,5212281835495355,0,0,-1233903529784434,0,-5212281835495352,0,0,0,0,0]⟩,⟨44,37503617485662760704748371778821515204285824767197834749677660000000,#[0,-12792962047309306,12792962047309314,0,2769273521778898,-6957851808127888,0,0,-2769273521778904,0,6957851808127893,0,0,0,0,0]⟩,⟨48,37503617485662760704748371778821515204285824767197834749677660000000,#[758246516671787,-2712924951196108,1531230871090222,-3347993121781288,1531230871090212,-3347993121781296,1529992796710198,-2151302741690272,571848897340250,-3897189919484410,0,0,0,0,0,0]⟩,⟨12,37503617485662760704748371778821515204285824767197834749677660000000,#[-1267297456903374,-564285422947152,-564285422947125,3724676673705484,-564285422947130,3724676673705477,0,0,-564285422947124,0,3724676673705512,0,3724676673705505,0,0,0]⟩,⟨48,37503617485662760704748371778821515204285824767197834749677660000000,#[-751163403985693,-2203992365939230,-1355209751294926,3586858252030212,-1355209751294926,3586858252030212,2650760605536728,-1099273875613168,809634359271850,2134995213716743,0,0,0,0,0,0]⟩,⟨44,37503617485662760704748371778821515204285824767197834749677660000000,#[901672465597919,7363619559985197,7363619559985115,-22754304767154260,-1812877412540014,-6842394015444159,0,0,-1812877412540019,0,-6842394015444247,0,0,0,0,0]⟩,⟨44,37503617485662760704748371778821515204285824767197834749677660000000,#[3550400720166502,-606247708831258,-606247708831390,-3276814904699478,-1338909672474256,-2208513507557674,0,0,-1338909672474296,0,-2208513507557781,0,0,0,0,0]⟩,⟨30,37503617485662760704748371778821515204285824767197834749677660000000,#[-395811989423103,-470313044466300,-470313044466290,912908457009416,-470313044466292,0,0,0,-470313044466294,0,0,0,912908457009418,0,0,0]⟩,⟨48,37503617485662760704748371778821515204285824767197834749677660000000,#[137786148913844,1757213077998136,324305408611083,-1052988830404186,324305408611087,-1052988830404184,-1197523847532897,312576220448132,-421402503719045,-271619378826726,0,0,0,0,0,0]⟩,⟨48,37503617485662760704748371778821515204285824767197834749677660000000,#[46584119444675,-2390647491890363,1092226532269157,-2603247487460714,1092226532269122,-2603247487460752,1401761160293850,-1546897673178059,1156636834078125,-2404920076302438,0,0,0,0,0,0]⟩,⟨48,37503617485662760704748371778821515204285824767197834749677660000000,#[1,39,5364320778259820,5530022522177304,-5364320778259842,-5530022522177247,-23,19,-18,25,0,0,0,0,0,0]⟩,⟨12,37503617485662760704748371778821515204285824767197834749677660000000,#[-2888183068954080,-1026318531730791,-1026318531730973,8084345749742659,-1026318531730931,8084345749742703,0,0,-1026318531730941,0,8084345749742507,0,8084345749742553,0,0,0]⟩,⟨44,37503617485662760704748371778821515204285824767197834749677660000000,#[0,-13083980685097608,13083980685097528,170,2101929400839982,-2070568169067691,0,0,-2101929400839975,0,2070568169067751,0,0,0,0,0]⟩],[⟨0,509202476051735818266202829836478409270490889707852187059886087640,180783565,#[1000000000,-402148763,-402513579,-1000000000,-400587953,-1000000000,-1000000000,-1000000000,-402577211,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000]⟩,⟨48,132644521717331969278128404461904974356741022176032099095341755815200,156038989,#[1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,1000000000,-53398058,0,0,0,0,0,0]⟩,⟨32,31295622839178793474345027012886507035127961552605073056506615788600,179279791,#[1000000000,-1000000000,-963223052,-1000000000,1000000000,1000000000,1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,0,0,0,0]⟩,⟨12,71469128220788338244917884077514220274862133169525517061456205761200,75470163,#[150397484,1000000000,-1000000000,39439124,1000000000,1000000000,0,0,-1000000000,0,-1000000000,0,39447875,0,0,0]⟩,⟨44,293087692070027775997796825136392373342833540703636056793664411980720,21695795,#[62094465,-1000000000,1000000000,114843664,-1000000000,-1000000000,0,0,1000000000,0,1000000000,0,0,0,0,0]⟩,⟨56,207236805823934434506038585204195541585942264901062238269273783845808,169551350,#[735909524,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,1000000000,0,0,0,0,0,0,0]⟩,⟨0,2823006294905565003952049280752062164887677913120640648656965458875,189799608,#[1000000000,-404363460,-404359550,-1000000000,-404347484,-1000000000,-1000000000,-1000000000,-404347657,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000]⟩,⟨56,19410639965750734145712035042412834059238368604798921486979411666200,211102603,#[791277787,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,1000000000,0,0,0,0,0,0,0]⟩],2064303025818894307200241405701600669135824812489145407467520305833717037942000000000000000000000⟩
theorem pentSlab0_ok : ∀ r ∈ pentSlab0.pf4, ProfOK r := by
  apply profile_checks
  decide +kernel
def pentSlab1 : Slab := ⟨32000,50000,[⟨0,6441691620304191712077266781309137929848065850189273000000000000000000000000,true⟩,⟨12,6358044562238301697482960855566747569706850344880177000000000000000000000000,true⟩,⟨18,6358044562238301697482960855566747569706850344880177000000000000000000000000,true⟩,⟨33,6358044562238301697482960855566747569706850344880177000000000000000000000000,true⟩,⟨1,1243732076960919307235231876813875411840352572641105000000000000000000000000,true⟩,⟨2,1243732076960919307235231876813875411840352572641105000000000000000000000000,true⟩,⟨4,1243732076960919307235231876813875411840352572641105000000000000000000000000,true⟩,⟨8,1243732076960919307235231876813875411840352572641105000000000000000000000000,true⟩,⟨16,1243732076960919307235231876813875411840352572641105000000000000000000000000,true⟩,⟨32,1243732076960919307235231876813875411840352572641105000000000000000000000000,true⟩,⟨13,4490970275110042816020694739784938038376693541680880000000000000000000000000,true⟩,⟨14,4490970275110042816020694739784938038376693541680880000000000000000000000000,true⟩,⟨19,4490970275110042816020694739784938038376693541680880000000000000000000000000,true⟩,⟨22,4490970275110042816020694739784938038376693541680880000000000000000000000000,true⟩,⟨26,4490970275110042816020694739784938038376693541680880000000000000000000000000,true⟩,⟨28,4490970275110042816020694739784938038376693541680880000000000000000000000000,true⟩,⟨35,4490970275110042816020694739784938038376693541680880000000000000000000000000,true⟩,⟨37,4490970275110042816020694739784938038376693541680880000000000000000000000000,true⟩,⟨41,4490970275110042816020694739784938038376693541680880000000000000000000000000,true⟩,⟨44,4490970275110042816020694739784938038376693541680880000000000000000000000000,true⟩,⟨49,4490970275110042816020694739784938038376693541680880000000000000000000000000,true⟩,⟨50,4490970275110042816020694739784938038376693541680880000000000000000000000000,true⟩,⟨11,647348883908767136237062135364788882041382483630770000000000000000000000000,true⟩,⟨21,647348883908767136237062135364788882041382483630770000000000000000000000000,true⟩,⟨38,647348883908767136237062135364788882041382483630770000000000000000000000000,true⟩,⟨56,647348883908767136237062135364788882041382483630770000000000000000000000000,true⟩],[],[⟨0,46256837458135084186215985764778215993300000000000,#[-5,2023729051226082,-2023729051226082,1,2023729051226082,-356279077806295,3,-393670757224345,-2023729051226082,3,356279077806297,393670757224349,1,-393670757224345,393670757224349,2,0,44636311510101,-44636311510098,2,44636311510101,0,0,0,-44636311510098,0,0,0,2,0,0,0]⟩,⟨0,46256837458135084186215985764778215993300000000000,#[152886154201229,-276152754500463,-276152754500465,-236820095638051,-276152754500463,422442370726076,-911827500131899,-107701781309351,-276152754500465,-911827500131899,422442370726075,-107701781309349,-236820095638051,-107701781309351,-107701781309349,246954192189036,235110021037976,320687515456365,320687515456363,-275639340319075,320687515456365,0,-246357999887032,0,320687515456363,-246357999887032,0,0,-275639340319075,0,0,0]⟩,⟨0,46256837458135084186215985764778215993300000000000,#[5,600113510567206,-600113510567208,0,600113510567206,144843695716421,5,-1965134092531712,-600113510567208,5,-144843695716428,1965134092531718,0,-1965134092531712,1965134092531718,6,-4,1447538899952097,-1447538899952103,-9,1447538899952097,0,4,0,-1447538899952103,4,0,0,-9,0,0,0]⟩,⟨1,46256837458135084186215985764778215993300000000000,#[48,4155495678227906,-4155495678227954,0,4155495678227906,-725813601112475,-51,0,-4155495678227954,-51,725813601112529,0,0,0,0,0,-3,2080548044889498,-2080548044889435,0,2080548044889498,0,-21,0,-2080548044889435,-21,0,0,0,0,0,0]⟩,⟨0,46256837458135084186215985764778215993300000000000,#[-638490011727659,350097225653267,350097225653271,1489236865336088,350097225653267,-217713865930445,-1849936972367240,-3293060673873196,350097225653271,-1849936972367240,-217713865930439,-3293060673873196,1489236865336088,-3293060673873196,-3293060673873196,-3681344691503791,-1974276892785064,1471607442139585,1471607442139582,2497247060940531,1471607442139585,0,-1649920169264903,0,1471607442139582,-1649920169264903,0,0,2497247060940531,0,0,0]⟩,⟨0,46256837458135084186215985764778215993300000000000,#[6,1338656333791418,-1338656333791405,-7,1338656333791418,625767453901089,-18,-3925352230822994,-1338656333791405,-18,-625767453901075,3925352230822989,-7,-3925352230822994,3925352230822989,12,-11,1170673366709926,-1170673366709938,-5,1170673366709926,0,-5,0,-1170673366709938,-5,0,0,-5,0,0,0]⟩,⟨0,46256837458135084186215985764778215993300000000000,#[410943014694650,792106273695058,792106273694904,-276432262930572,792106273695058,-4290936562001210,3372210860722794,1138400561070826,792106273694904,3372210860722794,-4290936562001075,1138400561070685,-276432262930572,1138400561070826,1138400561070685,1540506307947264,10577018349629,-766272065886442,-766272065886160,-1170500453946229,-766272065886442,0,4398499739507886,0,-766272065886160,4398499739507886,0,0,-1170500453946229,0,0,0]⟩,⟨1,46256837458135084186215985764778215993300000000000,#[3066869848737799,-613794473833064,-613794473833142,0,-613794473833064,886929071642530,-1524325739761845,0,-613794473833142,-1524325739761845,886929071642622,0,0,0,0,0,352036818363582,-1408540533607639,-1408540533607728,0,-1408540533607639,0,-38003121277552,0,-1408540533607728,-38003121277552,0,0,0,0,0,0]⟩,⟨0,46256837458135084186215985764778215993300000000000,#[-594734491576514,-581015865342126,-581015865342186,1511755258345506,-581015865342126,-2286777764345377,3815540633331440,-2116394421515395,-581015865342186,3815540633331440,-2286777764345378,-2116394421515318,1511755258345506,-2116394421515395,-2116394421515318,-5880877103493898,-3919171293140040,-21645243581358,-21645243581384,4471877759409568,-21645243581358,0,3677078883767552,0,-21645243581384,3677078883767552,0,0,4471877759409568,0,0,0]⟩,⟨0,46256837458135084186215985764778215993300000000000,#[-86945287761466,644062643026134,644062643026100,678929522996026,644062643026134,2398295220816601,-1896136225816118,-3155951899589978,644062643026100,-1896136225816118,2398295220816601,-3155951899589920,678929522996026,-3155951899589978,-3155951899589920,-1740779699894893,-1269596715072646,203579407251567,203579407251541,1245262925462042,203579407251567,0,-4421321853430128,0,203579407251541,-4421321853430128,0,0,1245262925462042,0,0,0]⟩],[⟨32,46256837458135084186215985764778215993300000000000,#[0,-10,-3,0,0,-7312371937008909,7312371937008905,0,0,-7312371937008906,7312371937008909,1,0,0,0,0]⟩,⟨48,46256837458135084186215985764778215993300000000000,#[0,14,-7083321521385730,-4128792943000907,7083321521385697,4128792943000983,-10,1,6,6,0,0,0,0,0,0]⟩,⟨12,46256837458135084186215985764778215993300000000000,#[0,228698469454721,-2751844812681474,-270104533120628,2751844812681474,319069186703480,0,0,-228698469454721,0,-319069186703480,0,270104533120628,0,0,0]⟩,⟨48,46256837458135084186215985764778215993300000000000,#[3748692084096300,2013295025424549,-7559095441122005,3992028285422956,-7559095441122008,3992028285422955,-1585849346953244,1713970432902138,-3507550208049242,4863486454612019,0,0,0,0,0,0]⟩,⟨12,46256837458135084186215985764778215993300000000000,#[436078178562512,-776274783373964,-776274783373965,3238755917586092,-776274783373964,3238755917586092,0,0,-776274783373966,0,3238755917586091,0,3238755917586092,0,0,0]⟩,⟨44,46256837458135084186215985764778215993300000000000,#[-5,4415445323215566,-4415445323215563,7,1657204696048202,7735926115510614,0,0,-1657204696048213,0,-7735926115510602,0,0,0,0,0]⟩,⟨32,46256837458135084186215985764778215993300000000000,#[4109376812640770,-733130563362056,-733130563362032,-2320569294364426,-172967322118719,-3287488204634604,-3287488204634598,-2712960950858678,-172967322118709,-3287488204634596,-3287488204634590,-2712960950858673,0,0,0,0]⟩,⟨32,46256837458135084186215985764778215993300000000000,#[1910402397014426,1199184032711135,1199184032711118,-194358853174275,-174962631537236,-742559938379063,-742559938379067,-1983592383781561,-174962631537236,-742559938379063,-742559938379067,-1983592383781560,0,0,0,0]⟩,⟨32,46256837458135084186215985764778215993300000000000,#[15,4405677675464132,-4405677675464198,6,-11,2729543873229208,-2729543873229218,17,-14,2729543873229205,-2729543873229220,16,0,0,0,0]⟩,⟨44,46256837458135084186215985764778215993300000000000,#[6692060406918251,1536725756311483,1536725756311478,-19090429065886904,988475606815506,-2340284530710294,0,0,988475606815518,0,-2340284530710308,0,0,0,0,0]⟩],[⟨12,4931424414269912985567997296278645592184405866270,1000000,#[-1000000000,1000000000,1000000000,714785811,-1000000000,211949195,0,0,-1000000000,0,211949195,0,-290887422,0,0,0]⟩,⟨0,5580320011016501898415456059594965641270179000000,210753437,#[1000000000,-75425254,-75425076,-1000000000,-75425087,-1000000000,-1000000000,-1000000000,-75425413,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000]⟩,⟨48,37399494413059746696851777742326507404468605000000,89123389,#[1000000000,-959086869,161225961,-1000000000,161225251,-1000000000,-1000000000,-1000000000,1000000000,523645457,0,0,0,0,0,0]⟩,⟨56,146133983827503816826817486129925768784610180000000,215657319,#[1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,-1000000000,1000000000,0,0,0,0,0,0,0]⟩,⟨0,10748682208812273788824641971550350715436794812500,184799184,#[1000000000,-260953077,-259987962,-878952803,-259931724,-879085279,-887552122,-1000000000,-258694935,-889769920,-898625991,-1000000000,-898761252,-1000000000,-1000000000,-1000000000]⟩,⟨44,368327599228147556595166804018135804982449931250000,118644212,#[-32788461,-1000000000,1000000000,1000000000,-969661784,-1000000000,0,0,1000000000,0,1000000000,0,0,0,0,0]⟩],2558222811025344974396864113104527881452589278319388820000000000000000000000000⟩
theorem pentSlab1_ok : ∀ r ∈ pentSlab1.pf4, ProfOK r := by
  apply profile_checks
  decide +kernel
end Erdos128.Uncolored

/- ### BatchScore -/
namespace Erdos128.Uncolored
def sumScore (s : Slab) (b hw : ℕ) : ℤ :=
  (List.ofFn (fun j : Fin b => s.total (repr 6 (hostAt hw j)))).sum
theorem score_congr (s : Slab) {g a b aw rw hw : ℕ} (ok : OrbitOK g a b aw rw hw) :
    symmetric (fun x => (s.total x:ℚ)) (repr 6 g) = (a:ℚ)*(sumScore s b hw:ℚ) := by
  rw [table_symmetric _ _ _ _ _ _ ok]
  simp [sumScore,List.sum_ofFn]
theorem score_bound (s : Slab) {g a b aw rw hw : ℕ} (ok : OrbitOK g a b aw rw hw)
    (hi : (a:ℤ)*sumScore s b hw ≤ -1) :
    symmetric (fun x => (s.total x:ℚ)) (repr 6 g) ≤ -1 := by
  rw [score_congr s ok]; exact_mod_cast hi
end Erdos128.Uncolored

/- ### Neg0 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab1 -/
namespace Erdos128.Uncolored
def aW1 : ℕ := 0xb3ec9ad6aba76939fe7995a508ee2d88e157bde9771d2709b464d855d56b5915a5293c46d0d3f4f3398e02e8ac288941fc79158500f0320901a01800
def rW1 : ℕ := 0x6405810184130346001403048040040c00800
def hW1 : ℕ := 0x10086009400c42028209022120121104140501090810c0181028804a0
end Erdos128.Uncolored

/- ### Neg1 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab2 -/
namespace Erdos128.Uncolored
def aW2 : ℕ := 0xb3eb69563c76dc2434f424c7a06400
def rW2 : ℕ := 0x170531681714415174521301115c0b16c16134100fc35140141580a0f83417c4f1644903c09178131044b0cc0d138121503c0c407160401543d014031204a0c83001001038080300600800
def hW2 : ℕ := 0xc2278437051e08ec0cb815a909d20da153426a838d05c9447283a494c91a90e521b2312c6168a63147225944ac6506c9158c4b15161a4c331581aa465314a5854a628e24e0a9a192d0a5924aa89390d849a8a34c26948cac18e82e225a84b4616542b3053c07890f0c1d4439906d40d70
end Erdos128.Uncolored

/- ### Neg2 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab3 -/
namespace Erdos128.Uncolored
def aW3 : ℕ := 0x67d9949d211f87801800
def rW3 : ℕ := 0x48608700419a120702a7a0200985004c618740519e130742b7a42109c5100468840190b1e607824138161922008c1b0b82900c6a14e157ac1f089e00601a1202d0942f0a0101ca2603474176237d4000080c1a44f1ac52124751704c16a5093643845e7851ea786227d24c909e47ca40
def hW3 : ℕ := 0x30036005c0074062808d0099051208a405443088491052103420584070462088c1098151028a045407080c9015186030816082a50148128424b0094112422206440a880d0c421504224843107020a1411881850291a4034106120b40161029204a08922121224184460888910921c04284849106120983c007100d20160229105108a0c12a0248448908a811442228429084c0e021a0831086120b1014842860492091811c02320454
end Erdos128.Uncolored

/- ### Neg3 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab4 -/
namespace Erdos128.Uncolored
def aW4 : ℕ := 0x23c8d220852087f1e87805c150400d0280700800
def rW4 : ℕ := 0x4070f40a90254001064f10b1045480007cf7088fa5701807921081244c8f03d9203e1224b02d4155308cfb57421495333e5234b5604d930
def hW4 : ℕ := 0x40208021002200240028002840104020404008800900092002100410080810082002280048008401040202040106000a00120021004100808081010102010220042008080a001100208030005000880084009000c
end Erdos128.Uncolored

/- ### Neg4 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab5 -/
namespace Erdos128.Uncolored
def aW5 : ℕ := 0x1fc00
def rW5 : ℕ := 0x5861045fb19a0404c64135e30aa2e03dfd12de5409501a2060b2304115205c60041fa19e05014720705b7b6280260b3d055559f31ba00088fa5723604865131e20ae2f010730745a7b2290cd0c0f51a91e411103a491328621e039fc129e440d510220a3d45455df20c90d0f11b91a40441284592e501461a6070b631415531be0108cfb576371143b495338661f4452945d2f5054705462035f81aa0802c6c00dfe1d20e064f107cf7178585615e7c22a7da3405063125e00ba320d442005090dd211d8404713406e161724a7ba2c9121c031f9121e141954018304392642d148303e4792c3cd3e1595a921447d2421ae090be3341d551c44744d2b80c3948d194d931084f986d43581498e6210286d0d04301c3143d271c0464492a13de60a23c0961014a547a23a84a52009ff001080d920429158083848918139e7401623f538141644ea4e7aa4c1d60f1dc41475358343f47d2d4dd300a63d4056309cff536255994f8fe27060f0078f606a173c93f080f886942092113f139098fe532244f14a8522217c595655f1764b15d5b925455854814e55145654ee4f59d4e4f54b95e517c62b7de357be2d9161d7d6438e2207a63b84e537ae4d8fa268562395a50
def hW5 : ℕ := 0xc22584470866109c20b840f05160a1c119822b0436083c0c9818702a6052c08d8117012e023c02d804f007600da42548469065209a40b480e85450a1a131424a8455089a0e1418682c5054a0a34132818d029a039406a809d00d944528865064a0a940d280e49449219231244a485490990e121a2432486290a52132419482c9053208e40d480e8c49188630a46128c0d181629845218a311452288c50c896112a225244a28925123221944318859109620e4416844b088e10b4213841d0836098c1298239046a089c10d816502b2054c0a38135023a039407180d9019602e40566504ca059223241640ac80d8c4318162a0c505888b10961a0c32186230c26124c231844b08360a4c14582630455604ac055222a42540ca80d4c4298252c0a5214a229415242a431485290351c0a309451288a50c4a18542628464e089c0534226824c0c98152d025904b0496052a825444a429451289250549c0931125224a1492492192322454460a8c0d1432283448c89150d0a192431486250b0a15442a28531089a10d41c8838906920cc41468239032a05636106c04d441a8234c06940d211a4134426848d051a0932a06520c8c190931c06320c54188a30d06184c2c18522e205c04b5016882d085a04b2816442c425850b08960c2b205620a8c151129c05340a5814a129305230a38145426224c24950928c25144a0c930925424a44914909920d233046248ac115121e043a086910cc21524268838905c1e203c207820f021d403a087300e441c4838887090e0c1b4036206b00d501a6034a06890d0c195032886380c6416242c305848b0315442a285320a6114a429185118a0e135026284b8096112b02530494891a11d02388439086c0e241c4438607050d441a8434606860cc8195031286160b5016842cc05920ae01550298851c09e0139025904ac
end Erdos128.Uncolored

/- ### Neg5 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab6 -/
namespace Erdos128.Uncolored
def aW6 : ℕ := 0x681800800
def rW6 : ℕ := 0xf1746c0325a9b602182630802a8b40f5756c4335adb702583634812acb50107c0488a25060362589c0a237a760c1686e0066018e1f8a82d8405e1b40047902c830508c244352b4623696d6165a9c9ba640b8290e09e000619881e0ae2c0071fc0a20815234465f9c225c431b0bb3917b991939f1c4268be399969f890258980c4a90d0ac18cdb2bc421b4ba39470731da726a073ea62c8bc3a1dc74aa85a5815b18496e7361d7a995929f5c8a85cea9e68a92b262994a01d0aaab46e58f2ddbb644b9294e19e5892c5c526cbf39d979fc992ccbd3a5dd74ea962d95a05d1aaeb5
def hW6 : ℕ := 0xc009800b000d010a011400641048089005108220844048409080a100c110821104060504088810501820284044806100a2012402280310052008c00a8013001a002c0036100c101800a9005080a00928024804808881110122014300850108821084208840906020a041108211040a06040a08109020a02140248031003200540066800c2018082c005200a0812802480484090412042404444088411012180428084810822102418082410442082408480c1012202240308048e001a0030805800a40144028205020a0112802480488090212022280444088210a0212042208421050208841088121018202838006800c40184030106010b00148028405040a021240244048409041180228044408601090210841408241030180828204880884109020c040c0814101818802a0048408c01120222043008480e001500288050809201180228038006400c20150029004c
end Erdos128.Uncolored

/- ### Neg6 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab7 -/
namespace Erdos128.Uncolored
def aW7 : ℕ := 0x1dc701745210c340941a01c00
def rW7 : ℕ := 0x448903cc521cc304088014d31f4cd038c4010d2254a3218c21f0cc250a20348500c7b358d0030c100493350a6210c01e491338a40080031c9d328a01e878318973209a24890270962789835cd1354a733ca532ca13249b27c99
def hW7 : ℕ := 0xc229842b0526089c0c5814690a520aa161420e834504594492826498490390b1211a31146118a51141624c44866508c9098c831486026c0355822a415340a321411a80e4e049a052b024d0484a9058d881aa032826308c14981a2e105980ac094c4286250707440e501b0435106190c2c06260c34151828e04ca09580d4819a02e2057007900ec
end Erdos128.Uncolored

/- ### Neg7 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab8 -/
namespace Erdos128.Uncolored
def aW8 : ℕ := 0xb3eceb36ccb2ecaadeb6ad6b4aceb295e569565494e528fe3e8f63c8ee3a77dde775dc76dda71dc6715c470dc24350c42d0a425083d4f43ccf23c4f02549424c92244901f47c1ec7a1e4780741c06c1a064180140400c0200400
def rW8 : ℕ := 0x24330f03d0c8081003001800
def hW8 : ℕ := 0x386f696dcb6769ceb56cf1e7716dd557731df8
end Erdos128.Uncolored

/- ### Neg8 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab9 -/
namespace Erdos128.Uncolored
def aW9 : ℕ := 0x429083c8f0248901e8780681800800
def rW9 : ℕ := 0x6c1740f16a0c8086c5750f56b0cc0901012182585a030019b45e0400040b050351896d9680001c0a055c21197e10c6c5ee640c43418c421b470769cc726a05a56c96d7a995c8a8668a92b2
def hW9 : ℕ := 0xe003a00b2025808a8213082180c282848906220a840e08071009a00ac00b7080d2016802221442488310e02118420c82a1042a070408678009601218240c4484889110c214442448321049168028a0502892212222284449088c10a821283c006300c061490284849409141184229044c
end Erdos128.Uncolored

/- ### Neg9 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab10 -/
namespace Erdos128.Uncolored
def aW10 : ℕ := 0x6800
def rW10 : ℕ := 0x6c9bc6c1b66f9b85d9a45d18c6998e0f8cc0f0b4338b65c59b0e4c3044890586123a5903c870ecc504c64372715cd9d22e5c366745c19a5a982681880e0c20c8aa320b05dda50fccd0408805c6023e5802481014451b8d33aa771f57d999ab37e820388602080278986cdbd0f4b50e8c404865376700ccab010441bcd23ae76254a372ea2756ac6c5b75d58d5c99c22a5d362755ad831f17c99daa37a83250a272aa3752ad6fdb969d8f33cb768589324b127c995b9985a19e601860d8c00c0c62a0ae0348510415189792365a6a0d000c7b02c471b0835fe64359ae3b0e29ea84030840189c1f8960dcc11001418db536e72700b8004930d4421c4d4298ad736a03b9d89e2ae5bd995e08c96db436a736e9901e4915b57a9a5ac29185722a5381d6a1ab06a4d1704b96ed9132ca168c9b62cb30087a000921e0900c4c7028461b4072743410c70328a070ce59f1c62f8bb76ea63a1de9faa85a59f2097e9947f25d6c5ee686889a708e49f5c46599373ab3399d0a02b635daf354a76b4a571cbf715972f595605872a4af2b1cca8584726a4628b22e9daa9d9273eb22f194771d2aaab43b4e33bdd9385d73a5df39dd1775d39ee859e6afa1eb19fea9a06b7aaeb5
def hW10 : ℕ := 0xe113c20f828f045e027c0374856903d0c5a11b411e80eca2994172526486c84b905b0c56189c2a9854708e611ac22d8457087610bc1c9838b05660a9c14d8297046e08bc0e581c70336063c0ab814ed055a09b0d16162c14d81aac295846a585498a86350729455283a4a9491690e521aa42d4856907520ba1e143a285c50b2a163428e849d08ba0f141b2834d065a0ab41367124e229a6134a26194c2c96132c0e5324a46945928a65134a25941b282e4b84958927124ca498c9239227242e43c486690b9216a42b484e8e231c1635146868c6518c631346238c2b184e2d445988a7114b2294c5258a2b143625c44a68939126a24b448e86270c36151c28e84cb095a0d4c19a82e3057207940ec7484e905ca439417190e309b4236816b20d605a6834c46588cb099463286650ac94992332436426c8358e831c86330c6498c8b1586298c525889b10d6126c235829b04d5e08bc096d02d825ac0b5115a22b415618ac19582aa61548aa90d511aa0e53c0a7214d429a25342a48d48728e85198a329451a88e50c6a1393c127814e249c19381a6a14d0a9a0d312a6164bc097412b825644ac2949528b24f049a89349252a49648ca9159189a30d45468a39132a256435286690b8a15c41e483b0f881f083d407a20f301e5036a06d04d8c1b1236226b80d611aa835446a84d149a1a32c26544ca4992932346388c6918ca31526268c34985a2f105e04b8c170c2e125b80b6216702cc85984b18961c2b425644ac495312a385390a6a14cc29625270a38945c26264c34951928e24ca49588d4919a22e2457087910ec1f103e087a80f441d503a307450e701ca839487190e2c1b4436486c50d641aa835306990d2c196432b06390c6c16262c345518a8e14ca29584d4899a12e2257047908ec0e261c34351868e0cca19582d4859a0ae2157027904ec
end Erdos128.Uncolored

/- ### Neg10 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab11 -/
namespace Erdos128.Uncolored
def aW11 : ℕ := 0x1fc7801c00
def rW11 : ℕ := 0x571528a1508aa344c9047b1027ba1c4b02c1502a15944494fb78d2308c4b044f90840f135e5490fa788f47a212488221281c1413a4cd057b52d0b4550400509cff16df33e02003804098fe575538a42b15d451301d1453b16a415462b8d5037be1d790f57a6137ca40484f7780f179a104801f12019139384d9300342f161077c0030a45e405f63d81e03001090fc1242e16560521558b01b14c5c4f644785067c5548b638880f37adf4856423c01800800068f213c2817c251485d5994e58e3a52e5279d007dcfd7a9f558a3b8fa2688e4c845394f2458524352a5388a4d95a50
def hW11 : ℕ := 0xe127c237845f055e0a7c137491e90ed217a19b431e84eca4b945b28ae4a6c94b925b0d4e19ac31785c70ae6155c23d83cb07660e6c15b81ced14da1ab41761e2c34d85aac635872b0ad4b8a9635272951d28ea517499692b5255a43d43e287950eca16741b67194e2c9c4d34e26994d2c96272c36585ca6694cb295a516c97892e32572499c85e8e2b1c4e386c6a68d471a3a319c5b88b53166a296c49e7682eb09d21b9c87292e329bc0b6c46d0ad741ac8b4d46626cc35963328e651ac959929b1d86334c64d8ae314d5f04bd117832de05b44b5915a2ab0e561aaa8d5472a6554c6a7a14d4a9a351d8a3393c1a7164e269a95351a6654cac97c12b8a56549e49358fc41f503e307b80f541e7036a26c68d899ae235526a8ccd4999a32e265a4c7918da2f125c70b8696e42ce25994ad895a92ae25570a7614dc1f143d507560e8e1ce439586d90d9a1ad835706790cec
end Erdos128.Uncolored

/- ### Neg11 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab12 -/
namespace Erdos128.Uncolored
def aW12 : ℕ := 0x6400
def rW12 : ℕ := 0x147d0488a00c95138d81ec9379a100508c140da7a2120107c04c8b0344828cde215e02761602882159ee3921c0089413cd903049288df305f831dfe0d03e2b22a2ea341e89279e11211e127217301f9319ff5b176611b2649bc0548d144db7a61302c8315def3961d0d43f2b62b2ee355b577615b364dbd004790588e01c7f0408812854789ec298e02821839a1e00091148dc0c40e0f0a9130c47ea28290e232a002f2361e0907aa145a4865d181309b0791fc27a1a32202651be05c8f14cdd7ae15024332056b105792ad83165b57c62d3a2202fa38659c0018300203225c5c3a8af168d28122e268ec2c8d481a301f9682016a259f488987331b67ca0a26224628ce6e20c0448903c3d21d7510178174eb7d6232d58d17dc37de3b3ba262e19071a3e2a1802a9822b9862d18c90a4c902462c1882d98e93a4812c55134c530db1161b416cd3335b7179c290e4d91653358d06e9c49425678ded7ee29795fd7c22c8162f7ce0b7da3a90647912528223283a3c92a5429ce12861939e1f294e332e012f63727e1b32603655bf3a6212fe3965dc126ced2ccd581e312662562ccf6e60d3be272e59171e3f2c5892dd8f93e4935cd16edc5946578263383e3d92e55
def hW12 : ℕ := 0xc22184230826102c14182230426081c0c181430216041c049808b00a6011c01580269085208a409480a8505090a10542068305048a08941068185028a029402a802d003944128225024a0192412442481490190a1212242248429061209240c4809900d200e31046108c05180629045088a09140624844888909120a21444228831104620344058449088a10a42118415082609841288229042a082c1038161029204c4089810d020e034406280b1014602340456500c90190232026300c50188831086120c21182430426024c0458063009600ac00d5802a405408a8054c029205208a30145028885090a10541128215018a02940328034e009a0130126014a80948128124c04920920523024504848908520a2412480c9015182230245088a051212241434086410b021484228842906820c8414882250312051404a808d00b2013401c8034d801a8034406840ca0191032026300c50188230846104c14182130306048c0518092e005900b1016082b005420a8094c029085204a30144428605084a0c141428225030988130825404a109301242242848288c811812290450486210c22160420c8341045206240a480e101a202640347400e401c2038206c00d401a0834086440c8218a031106180c28184830886090c0c16202c105500a8814a029045120a09134026084a209411260240c46408c210b02118419082c1052208c40d080e0e101c0834406810cc0194031106110b0416042b005440a50141426804c40930121821904310858109420e041606240c441860309060a0c0c15102a105180a28143028304c8098412a0252048c09141128223042c084c107020d035006840cc0192031406240b8016102b005500a8814c026204a408e011a0226043407800e801c8038806900cc016402b005480a301340238039007100d8019402e0056
end Erdos128.Uncolored

/- ### Neg12 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab13 -/
namespace Erdos128.Uncolored
def aW13 : ℕ := 0x1e000
def rW13 : ℕ := 0x4e2104ea125121c3f1e63f9e84b2340904e09850691bc3cc1b0141200c1d180f59601418a5a3c9e03e1227ba2a068480819a159b23f425010130342b199039780a1b2640080c0e1700f9764e44f070611242a19d51a203410aa0845e73d2597850297d50a256c5e9c84ee135161d3fde94b63509c51695bd0546396cf948def8ac2166c576cc0b1b6650e5710fd770d443a856d5edc93c0f6481e27b2280601e6604a151b0005000a01601c100b9061a06e98266000365b80e0f1740653c148640c42c1104c1a954a2aa23c6147aa5c5a5045f152729e498a8c4042905d3d14c65855eb97548881308e1a8700090cd6b08c3b3ed73105791197e4959d165b51c1cc7c62d9a2a4018305a0080c96a07c370883a5285c1c85a1d162a52ac3dd6f3e972889f49a95c751f29b29a0442f41c0f0f5750b4454157d1017811d7f52c5d1ce237d66b53a264d9ae71a3e4cdab17c7670dda7de6e8eeb2485994919c4c9aa93242ae240aeac412c556c4691bc4d1ad5554dcb161b41c5cd16c7558d5d7545e1ddc276e4d90eb959960761de94256916bc94eca78ded8a66199e8ba8de598e8d7c22c9a6a5a56ad7ce6da6df69be3aace41aeec5912bd94acba62b0a7ab6b22ce
def hW13 : ℕ := 0xe103c107808f009e00bc00f4816842d045a02b4036803ca0992132126414c80d90170c46150c231841b07060a8c10b81c3021e026c02b802ed045848b0516062c055809ac215242a185418a82950469415244a431481a87050a2a1234192824d038a02b402e7104d20986130a26124c22960329125144a0592a1248a488c854909520e2413480b8e031a0a31846038b111492284c494891510e2213441586230c26182c30385450a2a143428384c909521234245844d0856105c1a88331062a0c4c17082b105520a8c138822b042e07840e881c9038a05c40a6811701e203340557480e501c6038487084e105b4035806980d241a4234816580c84990632066380c461889310c6122c215824b0435e00b6016a02d205a08b4095a02a215418a8154e02922520ca2a1450a88c5094a10d3c026214c24980d2e025244a0c9251242a47048c29149189230c460c8a85146228544c28949121a22544468859109a20e441a87810e821c8435086610b821584238846908b210e41e083a105620a9414a8235039207140c6814cf801e803c807880f081e0836806b00d141a1832426448c8898a231426248c2518492f005b00b1816182a425430a84949429225190a30944c26304c4898612e025884b08951128624c8491890e121a242c48388d09192232245848a61149226244a488e111a2226443487210e2216442c4851909320d841a4832904d1f003d007180e281a4834886490c8c191431506290c4c16a02d105a08b11160a2aa05508a8c14a829145160a29144a28344d109a1132425504a889321262248c48988d21198232845908ac1152228c44d088e10b8216842b084e0f101e083c087090e061a2834186700cc2194831906310c46184c2c505890ac815842a6052c0a52149428684d409a4133024e049a092c1238239047108d8119422e0456
end Erdos128.Uncolored

/- ### Neg13 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab14 -/
namespace Erdos128.Uncolored
def aW14 : ℕ := 0x23c8e224881fc7e1e47805c160441001c0600400
def rW14 : ℕ := 0x306cf3008253f41a091393c8fc4e0000a100060264f0f03f93a07820528f63e144481224b029404274f4ff4ec2152cf9515234b54e52130
def hW14 : ℕ := 0x6120c12181229105084a085284248248418c11140a240b3006028c0295402824501299012112411330060c0c019540285050146600c18180c0c5018502a40512098812881b0030605a00a280d8018c00cc016801e
end Erdos128.Uncolored

/- ### Neg14 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab15 -/
namespace Erdos128.Uncolored
def aW15 : ℕ := 0x23c8e224881fc7e1e47805c160441001c0600400
def rW15 : ℕ := 0x306cf3008253f41a091393c8fc4e14e52130001000a0184f0263c13a3f94b5152d5281e081443d8f84f53b48d2c48920404ff3e42909c21
def hW15 : ℕ := 0x6121c1258132910d08ca0a5284a48648618c19144a250c033805b0079980b08a60a8aa09484a8644c8894452512183428a8318d01998830e05814aa814a82512494486c0e061a3033805850a6212d01c5035205b0
end Erdos128.Uncolored

/- ### Neg15 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab16 -/
namespace Erdos128.Uncolored
def aW16 : ℕ := 0x23c8e2248801c0600400
def rW16 : ℕ := 0x6cf3094fd0a10000d0b13d391493c030484513e45940175114a40d125154fc5c528024284e4e1105185345d2f068f2090fc4a12e0a54151d014f54b0404c169185094c00108438504e944464514c4183c126098fe4b14309d494ecff5381e3d920080f84894d53c21515483e5304b523
def hW16 : ℕ := 0x386e70dae1adc33b84f705ed2d9a5a74b2e94dd25ba1b72d965b1cb47964f299e4b3c36785b706f5a72b4e3698ed29da33b0e75ab2b54d6a5ad1b58b6a56d2ada4e7437a78e4f1a9e2d3c3a70f4d1e963d29ce4b6c71e8d5b16cddc53b897706ec2dd45b98b6ea8dd45ba2b7156caad5559c5b35561bcbb917712ec65d4cb9996732b8b55cca5b53aaa6e64b6677c0ef41dd83b7075e0e7c1b8b34e667e0baa96ad2bf03c787730df8
end Erdos128.Uncolored

/- ### Neg16 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab17 -/
namespace Erdos128.Uncolored
def aW17 : ℕ := 0x1fc7901800
def rW17 : ℕ := 0x180667e1fe1a2000482a782160b218031021213e411400141d00cf506cf30101c79a1008a1e008f4139383e94604c2b03503094fd068f2090fc4912e184671253f13d397e5ff7861779e111a6010b6194154108e1f3ed474952f0041907de884a1c000f13dc504e944058100b9060a100060f0484263f92c1904c1a9421493c7f1e480a1a7aa140bd071ad4380e1b084f948d3152621078f6480203e1221c85a1d14c1714a829f2832247d2220a50109cff4b5301d54d8362553e2791a409224e90a4c1453b514534f5481754b53a4993e517a613875eb856207d62389a4393650
def hW17 : ℕ := 0xe123c217824f043e02bc02f4916906d095a10f413680bca49941b24a6485c84d90570d46198c2e1856307860e8b4516862c255849b071602eb185618a9295246a1c5415a5454a1a9325246a1c9438a7184e289a49348a61c4c2696232c1652a4a4592a92546384c7038d151a0e2c54589862b0c2e153428b84cd09560dc418b82f1055607c40e67680eb01ce0384a7092e10dbc036c06b80d251a48b4856624cc3190b320e6238c4697c02f405b80b4916912d065542aa31512aa0d5158a2a5330a6524c46984d2392471462c8c39152a28d44c6894d0f821e843b08479056a0733f007d00f601e303c507860cd099923262644cc5918a32ac25530a94950d28d8519498e131a25c84b88963121e2362464c8b4914d216641b46690ccc1934323862e0c5616a82d445a28aac155228b44d909a312662368467085e0f141e243c186720ce218cc2b605650a5a137026b049e
end Erdos128.Uncolored

/- ### Neg17 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab18 -/
namespace Erdos128.Uncolored
def aW18 : ℕ := 0x6000
def rW18 : ℕ := 0x1504a78048789ec0f00e7e00c7ea285d08630084309b00cc097fd6b204c70d56d1097a60cab2740b6146c720832b664a8202328a00c8087f8028122e5a8803187a331b60f40f7e57521cc10d16c10d7b24cb563415189937388d968bba98d4830a6608aa270922d18c1544b7848530db1029841b5c91eccd6dc1418d9273cdb9c8e59f0ec38a48125e37b40d7ee29208ac996a100e058bc8c96cbaa9cda9cce49f67aa12c080ccb284d5834a73b4e39267ba16c10c0068000081a305a07e32078339b80c569101781197e224c4045fc23cd205e0a25460960a32e0beaa190659d0600a8278902d98e01c8831581161b41c1cc135e4374ea1f4129c0df340e89f865919ba651d21fc107f4a9131e57c22c9a2a40148a362779d682820e6a025dafa322f2aa804c927cd73be7983ce1a1ca592ec3618ae260962c1880048e34cdc3ac0422cd99d8d63ba7861c5e1d9c27685b7c8739018a711dc1e41682c7c04e7137a74a0e0e382862bc5a7cdf69ba3aaca6bae0b28f2b481ccf344e99fe0939e812649b956cd25061964a22446491e5cafca492ac225c729066aae49a952cc912bc94aca8c4b92fea92de332f6ab2c4b38f6b56e59165dd163dbb655d36258b715dd
def hW18 : ℕ := 0xe125c2338457054e0a5c133490e90cd213a193430e84cca43944b288e4a2c943924b0d0e192c30785870a66145c26384a7092e123c1a5833306360b2c135825b049e06cc0b9813b026e033c05b807ad10da12b40761c2c30d852ac435832b02d4a8a9435232950d28ca51349869295251a46348a6912d223a1b1434a86650aca139423a846d072a0b5415a829d033a05b407a7094e0c9c0d34626894d0c96252c325854a6294c3294a5194a1a942d284e4b44961929924b248e490e921b21c6434c86590c720ce416c81e8e291c4a38646a48d431a32316461c8c1d18362d845a18b2514ca28d45168a2712c6254c4a5894710ce216c41e846708b610f4133825b047a059c0ad813d01ce036c05e7602ea09d01b9887212e229b80b6446c0ad541a88b4546702cd05988b309660acc0d945328964a8c9458c5318362a8c51586c30d46194c31984d308e6116c17182b30555d04b9117032ce05944b1915c12b0a5612ab095512a8a550caa0d5322a625312a60d4b429645292a515494a90d5216a391463286c50cca1953a227144e229b1135226a24cc8995132326454b6096892c8a5834aa29515298a5154a26938926324b2494c928d1c1a345458c868d0c9a18b42ca85550a6a0e641ac8338ec41d503a307380e541c7037106c28d819a89350669c0d311a513486688cd099a0b339066a0ccc198a331265c0cb418f031b061e0c3918712ea05c50b8296a82d485a24b4296512c8a5894b0a960d2ba056c0ad415702ab05550aa894e829b052e0a5614a927124d44954928d251649c492a925323b043e086e10da1e303c507850f061dc03a907430e621c8c389870b0e0e1bc036c06cc0d681ab034e068e0d1a19e033a06720ce217142c685870b0b15c429c85330a6313d025e04b609690ea81c7038b07150dc81ab035306a50be016e02d905b1
end Erdos128.Uncolored

/- ### Neg18 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab19 -/
namespace Erdos128.Uncolored
def aW19 : ℕ := 0x1800
def rW19 : ℕ := 0x1204e781e6141e8030247e21009a12210fc301383f93a00c1b1ecf30147d0488a24d0b07495180d83d50d962700081a7fa160821c1e8f23193e3e14403425214fd0107c04c8b275150ac6628cde40e5e46e762490a271144892c1244f3053907094184d931d3f0a867288df5468855e8e785e77e6113d10c966717fe1740a5f46a775428955a8f145e909e133fd3b0861d3e54548d2d0001807a008621e1e0f03d8c85014600479040880588e0a1000b9061a26028118298e047a78241084809e4592e06491130c4190dc1493c0b06a5528a32942290e256a903c509791fc972747aa144115298a8c80a1a4727a562920a50114d3d7ae1508cfb49620521302590e498984412807c2225c5a1c8d23a85c5287458a94268d43b14c592963dcfa43df29aa0aa09f48895c9b29a44a0ca122457a9c0bd070b5051754b7d6234cd4e899364852449d32902b891abe90a4caeac44a934922c093ac61a46b555531d5635764393566582509868b98e8da566da6ebbb1698a7ac88061987cc9505472851929ce147e7927d174bccb50ca538d5ba460386d1d9ed59a4e2152531265114a49b354ed53565a5d13836858955fa754f89d374ad35926c193ec759d6194699a7ec9
def hW19 : ℕ := 0xe121c2138247042e029c02b4906904d091a1074126809ca41940b2486481c84590470d06190c2c185230986128c249848b06860c8c161826304a6091c0d181630256049b4416842c215841b061600eb105608a9095206a145405a5414a129305242a46148a29125222a189430a8525094a10d4216831504aa08d410e7084e089a09340a60c4c0696212c125284a419461286250a4a11928925064924914920d2416428c849908b210e38447028d111a0631446188c1518262c145818a45142a283450389231226242c48386290c2a152428984c509460d8418382d1051606c40c67600ea01cc0380a7012e00db8036406a80d051a08b4056700cd0198833086608cc0990a320a6228c42984a304a6038c06980b3015601cc02d7402e405980b0916112c065700ab015502a885508aa055122a095248a291444a8495058a0a54132825501aa02d3a026c04cc0994132126414c449845291249148c491452192431484c908d20aa41346288c29152228944c489450d8216841b080cd016a01e3b007500e601c3038507060dc01a3033806680cc81982330264c0c8198b03106610cc1c18323062608cc09980b2e8058a0ae015602a905510aa095282a0a5214a341445287050b0a149425282a503498a130a254849888d8118322d045148631033205a40787600e181b8034186680cc81988330864c0c8618b0311861c0c261838306860b0c0e16282a905448a511360260c4a288d8118c20cc416881e0e141a2433106510b0615a02a284d8098c10cc216841e07140e241c1835406a20d1418e031a062c0c54187030b05c80b8816302ac05520a98152828d051609c8138826604c609541298233045a08780f801e803b006e00d901b10346064c0c5817802d805a40b28155029a04cc096811e01f0039806e00da01ac033805980ad013c01cc036805e
end Erdos128.Uncolored

/- ### Neg19 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab20 -/
namespace Erdos128.Uncolored
def aW20 : ℕ := 0xdc360c43007c1e0641801c0600400
def rW20 : ℕ := 0x121e0031f8210c000c7b24c027f87a3180d2149d2489c124c131de17e5ff002001e0c804088280902784c310ca791fc808962605a348d47ca0a8324091a48804c92849f32e03264d583649
def hW20 : ℕ := 0xe129c12b4926849ca4592470d86168c1b168c2c21d628a90b4a9293150c69c31341a58a4a51928b1c2a344c5837700e02dba034156628cc2980f2ec0584caa91544a82d4cc499452199dc0387066c0cc198332ad05514a168cd8198c30781c58355063c0b98156827303f006cc0b680de
end Erdos128.Uncolored

/- ### Neg20 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab21 -/
namespace Erdos128.Uncolored
def aW21 : ℕ := 0x641800400
def rW21 : ℕ := 0x24c487809d12854789ec2807b031f831c0e0f1fa8a0ca00c84301ff21974309b0808090cc815acab60c02214c17f8080ca048b8d41e80d7e4c62016a331b68300f0f4875d4b563492125e1270aa608b46324812c5530db1335b778ded7ee298162f284cb80cd583649000060c0883120034a068c0781f968041fc3220a339b822411101782e190240a86004c7909e918b6638c5134586d0d06e9fd795f08b2088ca013249f35e0f92c962b986169f2262402c18834cd616c5e709c482e0e7cdf68ea3c81ccf346092665591e4a90654912528c4b92de332c63d6e59163dbb625c5
def hW21 : ℕ := 0xe1b1c35386570c6e139c25b82d704ee03da5a34b26949d28ba4b3492e869d09ba0b72d865a2cb23960f2996523c963924f219e1b2c36385b30b4e0dcc1b569c2d315a51b48768cad18d863b0a760ceb5456a4ad135a16b165629a94b5236a16d2aca54b49ca931d0d6a19d3c6278a4f0a9e0d387270d4d169a1d307a58e4b1694e3294e4b2c94d8e351c3a354c68d8b47164e18f42ad84e706ce0b6c0de7710ee09dc0bb0a7512e82dcc1b90b7116dd41ba237416e28d945b0ab5456a2ad1559c53354662acc2d84f305e5dc0bb117612ea45cc4b8996632ca658ccae255722aa65516a4b5436a7514dc4999932aa53349668e2d1aaa2e6436685b506f1de03ba07720ed81d683a707360e5c1c78370668cccf819b8331661ccba2962d2bd055e0aaa94ad27164d54956927323f043787630e1e1bb0347867c0ce617162c785730a7313f025b43aa871e0dcc1ab42fc05b3
end Erdos128.Uncolored

/- ### Neg21 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab22 -/
namespace Erdos128.Uncolored
def aW22 : ℕ := 0x1f87801800
def rW22 : ℕ := 0x781e6841e884a1c1204e4e0504e944030243f0263f92c00c1b3cc050481d180f596002068f2080f84880d094fd010130ac6640e5e1244f4e41c1842a19d51a21e179e113d25940a5f542897a613874514ed4509cff4b4213e523000183c01e3d92000410058284002e4186898019130641493c0b06a5528a3c5e4971ea8510454a62a3029404534f5eb856205213008cfb4941f0885a1c85c5287458a943dcfa7ca6a7d2225726ca682f41c2d4145d52df588d4e899364cd2149132902b890a4caeac41a46b555531d5635764393566582509868b98e8da566da6ebbb1698a7ac8
def hW22 : ℕ := 0xf091e10bc20f80af013e00fa487484e903d053a08f405da41b4136816c24d845b01b0f061d0c39184e309360b8c12b81e3025de20bc217822e185c28b8314b8296252c2a471489a8535095a0cd412e5a84b44968328e250ac926922b2156425c7888f051e0631c460b8a4d142e24ac48b87150e261c1c35486a30d1617242e2858d07c20f441d87e00fa01f203d807a80f3019e03318660cc87190d3116621cc255825abc05550aa155162a29524ca295446a84b4f8099c1321a6324c62949924aa46348a68c7118d22ac455289c9138a233445a88790dc217841f06f00d1c19a2332264c8c9198b13126612cbe016382ac85524a961525292a51a4a269316261c4a9893311b2234645b08b29133225a44788730fc01c70349866a0cca1938325862d0c4e162a2a945468a551362264c4aa88dc11ac22cc456889e0e161a2c33186530b1615a42a684da099c11cc236845e
end Erdos128.Uncolored

/- ### Neg22 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab23 -/
namespace Erdos128.Uncolored
def aW23 : ℕ := 0xd8300781801800
def rW23 : ℕ := 0x781f87fa00120c0318c818258030842709e04a70228d800c7b24c051f4950087a24898012761f0de034852741322ca3250a2124c131c61364df785f97fe599c677804c927c990007824096006781e4e0040880588e280a6244a4130c4190dc328e2791fc9727480a7a284cb80c9b25c9a16872348ea350ec7ca6a82a828328429ca53560d902b891abe922c0384e33b6499e67ba16c1
def hW23 : ℕ := 0xf095e127c21f80be929d247a42f415e12bc12f6926d22da0db09b493684bca4d92570f861e8c3b186e30bc60f8bc6178a2f0c5c38b471612eb1c5495a5c94b8a96352a6a4cd439a71c4d2696a92d465a2cb1594ab25563c547898f071c2e345c58b87170d5617341f87f00fd01f603dc07780e12dbe034956638cc6998b330e643cc4797e02d265558aaa5552aa8d545aa2b533926714cc6994d319a473463c8ab5139a1f83f8078e0cd919b13346664cc9998b32ad855a4ab2954d2a5a51b498f12e6236645b466e0cda19ac333864f0c5e16aa2ab44d988de0f1619cc2b684de
end Erdos128.Uncolored

/- ### Neg23 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab24 -/
namespace Erdos128.Uncolored
def aW24 : ℕ := 0x67d9e6659861d86605805bd6e5a56849d264852043d0e425083dcf63c4f02bcae2a4a825c96244901fc7e1e4780dc360c43007c1e0641801c0600400
def rW24 : ℕ := 0x1e01200c00c0203449784000404c7905a7ca40
def hW24 : ℕ := 0x1e12fa4aed26c3f178e29734b558f16ff0198f2aad4ce666ccab68cde
end Erdos128.Uncolored

/- ### Neg24 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab25 -/
namespace Erdos128.Uncolored
def aW25 : ℕ := 0x67d9e6659861d86605805bd6e5a56849d264852043d0e425083dcf63c4f02bcae2a4a825c96244901fc7e1e4780dc360c43007c1e0641801c0600400
def rW25 : ℕ := 0x80c121e000c0d125e10404c7905a7ca40
def hW25 : ℕ := 0x100010001000100010001000100010001000100010001000100010001
end Erdos128.Uncolored

/- ### Neg25 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab26 -/
namespace Erdos128.Uncolored
def aW26 : ℕ := 0x1fc7901800
def rW26 : ℕ := 0x484f707d243e822480f10652e0b1043d8f0004685194007818002008621e494fb08d2f0b5051a547506018661f05864041fc1ca0a131e416a467ca404892c0702a3d1023e004199443c93e080027f81a85a1c48cf9084131840d7e5311ae031d20c125e10bd4986c5c9210750e217d242048603f93a3f138031f809824842124b40519c037fd301aa021d60d3fc2713de70a45253e25939017a94d89e4c121e0139e6141e80742b5141b85c2e5221a176494ec258442814d4e8924f1453d8514b88a513d5033cd3f8750650a207d6433f53984d007ad4c89a4d7a53c8554a88e50
def hW26 : ℕ := 0xc203820b0226021c0258032900d088a0a14086809500c94052422430482190252032302451089411086209440c8443084a106412182250432050c09281190186029404c806500c60164029804b008e00e401a802d004e007400d6402c405844308260a0c11150129085202a20943028444c089441280a4a049049111180a282448886090c0a14442828485088a109420a840d06220c24144824904520864106819102a204c408c8114d011a0132106220c3018502c085804a8814a02910514098092882502494092092212422482490292032310454086810c821504260846108a211241c082c105420a441447020e021a2034206500c6016102c085410a60148428885090a0a140c280c4c40960129024a048c090c12142424470087010d0219043108610e201c1035006840c88189030a060c0c0c18142d005900aa014c028c05140a24144427004b00950129025104a1
end Erdos128.Uncolored

/- ### Neg26 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab27 -/
namespace Erdos128.Uncolored
def aW27 : ℕ := 0x67d9949d211f87801800
def rW27 : ℕ := 0x4040481907060078208701f0a8660602684800141e801413074610861d0ac6709e13145e90882c1a01a092100084e7982306c03058648802e0a46a14e157ac0c121e00b4250bc28034101ca261d05d88df51a44f1ac52124751704c16a5093643845e7851ea786227d24c909e47ca40
def hW27 : ℕ := 0x38607018e00da5034146805cb0190c3201da40b0456046b405424a8133c0260a4c0a86310c1a154428584e1090e0d1419182c9052606a40ca7410e409c40b6106a08d1057102c8458848e211a822e0444c8855105a132425882c504e206940b47480e481c4827044d10919122c23c044e088a910b214a4258831904e17022b105188a1c13a0249448b08b8114c222c429884d0e821b08314861a0b90148c2870493091a11e02330455
end Erdos128.Uncolored

/- ### Neg27 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab28 -/
namespace Erdos128.Uncolored
def aW28 : ℕ := 0x67d211f800
def rW28 : ℕ := 0x1c0102814010120c4190d062070600d81e0e21e0821c10c6d0fe191184115def1c05986df10dc1f1086c0a8660c0180fa1809a120d4630e61f11c40145e91d85f895f701800159ee141e802c150861d1c45809e131dc5e93e450141307461869f00ac67891f693a440e8440886e0b0680c83c06a16092100ec450cc3d8846589c7314deb175f502054009ec139e608c6f8800915417944298547590c5b06e17190037b4160b86a88a4c905f30384a031e2121e00b46989a500bc6b88e4d03c4b0444d096111c8288507490a40035e3041e5149ea171f413de7169f2125e1131e4
def hW28 : ℕ := 0xe1a5c33384d708ee0b9c15b4b0e94cd253a4374366865cb43964b298e513c965928f0d1e193c2cb8537099e12dc1ad833b059e09ec0db817ad30da52b447684ec395871ad435a32b12d60da95952a6954d28da4e3494e919d22da1b9436a856d09ea0e7417a7894f0c9c2d383a68e4d1a96352c3a5394a639467287a4b64969925b247a439c86d8e391c5a35646a58c5b187a2d945b18a67147a259c4ad7612ec0dd453a837314e625b88b7056ca8d915aaa35516712ce0d9a8b3456516c9558c5b15561b8c36986b30ce5d44ba197322e4659c8b3895c52b835616ab895632a665316a5b14b4a965529aa3993aa27454e2a9b9136326a64b6496c52d1a5934aaa9398ed41d983ae07560e781ce837146e24d859a8b34e469c4d319a5333d06760cbc18f82ea85d44b8a96ac2d525a94b4696552be05760adc14f81e383c6878b0f0e1dc83b887530e661be037a06dc0d78
end Erdos128.Uncolored

/- ### Neg28 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab29 -/
namespace Erdos128.Uncolored
def aW29 : ℕ := 0x1fc7801c00
def rW29 : ℕ := 0x4193c404070f40001f3dc0e0a9020601e4844a151503c0f6481e27b2280141d3d40f0ad0312c55545e37b6290080c088fa0b1040684808124159523c9e03e1227ba2a00c1b3cc11135e50b906161547c22c0904e098504c95c3f1e63f9e84b23403410094fd16df30a100179f658a3a4e2104ea125121c1244c13c5a4e6411485c4f24452a52785e479df2846407a9f48524288a4c08cfb0b5050852515d533e5237be2b0bd07165557c62d09c514cd5d3fde94b6350a50117df758e3b4ee135161d14c5d4f64552e537adf58564388e4d4d9604c23859a3e5222053a5689a50
def hW29 : ℕ := 0xc20182030206020c02180229005080a081408280250029401240242048109009200630045008901102220144018441084210441208209040a04840848103012202140416400c40180830086008c00950028805040a02140228014c00910121024104804900518022804480848104820484048808900a201140148024c80188030406040c0118012a005100a101408280850049801220230045008421042206040a080a100a200a400c6400c40182030206020c02150028404c009041180210441808241030202440308030c8018202a0050209801204214042208301044203040506200c20182030205400a20142028104c0094012102410448088810a0211041408240d00190030406040b0014802880504098012802280428082810301a0032006200c20160029004c0089010c020c034006200b001440230045006400c40160029004a008c00e001a002c004c007000d
end Erdos128.Uncolored

/- ### Neg29 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab30 -/
namespace Erdos128.Uncolored
def aW30 : ℕ := 0x1fc00
def rW30 : ℕ := 0x64f107cf70702a3d102088fa0b104005090dd2101066431500e9241a1520183043926022040ca2e4412881a3004c6103dfb0581112de31904d7f5e501c3143d2704860469561106e4c95c001080d920039fa0f22845a004ba36014670260505c10155ed1c85b82df3060f0078f6129e2151ec5021851a1e0742b0ce2f1944c0f6291cc5a91e413d503435517f1e446d57829f291a4008cfb0b5050ed251a5534452981e311146f4cd5d45e014be375061951e1f028140d0624492a1086c471345615e0080c429f80e122451fe0f92c8aa3402c1500c0d1aa081d20e1605e7c1f6068483c9e0080f84fa16159447ba1c0d46306c490ba32100761724a8b24442df93cde14195447a0c56a487d24244d2b0e5231ae09084f90be3341d5511c71466034d93150e1b581498e6210904e3f1e6098fe4e2101413a7a21210c6d118700944f0a23c14a548ea52455ff462023f5e7401625924e7aa4c475350fd2d1d60f1047747e0d4dd3009cff0a63d40563536255994f8fe274fe1750a1a4e611532244f14a852225655f1645f15d451764b56e49585481453b14e555964f59d4e4f54b95e518ae357c5f77be1d8b6457d6438e2207a6138ee537ae4d8fa268562395a50
def hW30 : ℕ := 0xe1a1c32386270c2e131c21b82c7046e039c06b80b700ed2c1a5234a26941d251a4174346845d059a0a7412e80dcb4196432c16581ca61940f2586483c86590c7211e413c34586470b26149c26584b306a60cac1638273034e05ab4c16942d215a41b4456846c315851b06560c6c11d813ad415a22b425681ac495826a525489a85950a6a12d40da5514a169385243a46548b286a50caa14b425a831d04e9e213c227824f029c29382a68a4d0a9839306a60b4c0e96312c1a5384a43946328724b24949924b245a429c84d8e311c1a35446858c53186a2d145918a47143a249c48d86390c6a18b430e85590aa6152c28d84e509c6131c253836506c60d1c19382d905a60b2c14d81b9036a06b40ce7610ec09d443a817414e825cc139817214e40dc44b8836e20dc11b2836416c28d845aa235416a28d415a28b4456710ce099a83344642ac82d88ab10b6138c25982d304e5d40ba117302e425c48b8896622cc25948b2196312c465710ae055702ac4544ca82d4962925514ca22d434a84d4ea09d0537026c24c4c985529925234962924d233245547148e251aa2351462a8c2d17222e2454c8a2d1332255436486c50b62169426684b506e20da41668279036a05e3b407640eb01d483a6074a0e681cc839607260e341c5837046e04d191a3133c06740c9c190b3170622cc3198532e885d04b1616292bc05720a9c1515294a5234a3c145527144e0c9aa1345262a4c2c95612a524e4498c919922d23e047a08dc118b22f0455486b10ce215a4278839905e1d883b0870e0e1a1ba0372068b0d0e1970329863c0c6617122e0c58e0b1615c82b185530a8b14e2294c5198a1e13e027604dc098b12ca2534496891e11f02398439886d0ea21d1438d070e0dc41b18354868d0ccc1954316861e0bd017602d185930af01554299851e09f0139825984ad
end Erdos128.Uncolored

/- ### Neg30 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab31 -/
namespace Erdos128.Uncolored
def aW31 : ℕ := 0x6000
def rW31 : ℕ := 0xc1680c96a0f1740198002182151b01f8a8200aa7b22800479244041f094001860384a631b61e0ae219e22d22e01c7f25c12228a224096309fa332040c4a92bc60360de5a58161e589c2760cd6b0f57502583155b1204ab7b6290147d2540f12d8d6dc8778cb58bc1322ca330dfb33605184d937e599c6770080c12188639b81e884780b02da30028820508c268a4248c07e09833a060d0ac188da2c8e05b18496a7262a7800c7b02c8324c352b56d614405e0586d1f08b011224162384d31464371e57f65c9d1906e8b88c8a63420838a7a270c67f89e32200108ba1b0e42f0e65e9929927c6527e034850548d0408805c8f274432ed7b64c465f85e7d9c28e85b1c8d33a9f39aa0ba08a02f9967123c358ec83a84721cea82a6742a8124c118cdb130c4194dd31c6d3945a1ccd23adc973c701d9cc911da94a41ae247af8ca3a0d43b9d27725492ac0785f996e73791fc976757fe659f5f29ae0aa0ea1a9e40ae646afe689baa4af2b2b2a02a020ca1aaa922c2ad2cc6258f6e4b12de3126ca5264cf81cb33858b9e5916ecb98cca73460938e7b27cc9804bd39d959fca12fd977163d35ced83e85746a932ce9354ef74ddd9564bb0603a060da1eab926c3ad6cd
def hW31 : ℕ := 0xe101c1038087008e009c00b4806840d041a0234026801ca0192032106410c80590070c06140c18180c30146018b4016102c105810b0056006b005480a8415022a025401a50149028605024a045401a7004d00982130226024c02960129024a048149023201638046808b01102a204c40386210c22182430285410a22142428184c109421214241846108a210c41a08321060a0c0c160829105120a0c1248245041a06840c88189030a04a4091810b012a024c0437400e401c4038087004e005b0035006880d041a0234016420c82188231026030c0197002c805880b0816022c025440a82144228815050a015310261048849105218240347008d01188230845808a81144226044a08891111221444228829104a1304250849109120b041308251048a06840b08129024a032406280b1014a0264038806900aa00b3a007200e201c2038207020c90190231206204c1118112a405410a241441284850249c0134026084c089181228244848888e011a0230445808a211302250445088511052206429084a1086210a41888251046208640e0819102c204a408c80b1015201c402c6480c841890310860a0c0a17002b005420a811460286050a0a11138026404c089241228241848288d0118822c0452089811122218441885110922114421883810622098412881c102c204c406880b0e801b0032106410c50186030506090b8015202a085220a14141828184c8098412442448485090611a0231045808a21118222843808521098211841a082a104c207040d07100e081c0835006880d0418c030605c00b1016102a8050a09c01218232046208b011482260438086810a820b03c007400e401a2032205900a48138026404b00928123022c0454087010b01a8032805c00b1014c029404e009601260234045807800d20198031805a00aa014c027004d
end Erdos128.Uncolored

/- ### Neg31 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab32 -/
namespace Erdos128.Uncolored
def aW32 : ℕ := 0x420f02407806000
def rW32 : ℕ := 0x5a16a5d1b00c0320f22801808151ec004040000e129e201c120c4605a6585ad756c4330f629024557b40503c4b78c13186590080c121e0028140d0625b25a00c0b0d56d5e1b41022c161f004416134647965c1086c5ea64034150401710d7b1197e70a3a179f616c727ce6a722a012463130651b45a1cdc91c076731da94a44906b87865b7925d995f29aea1902b99a26ea92bcacaca
def hW32 : ℕ := 0xf081e023c017801e901d043a027401da01b0836026c02c38180e2f005c20b82170229605026968120563c0440b87110e0a1c0c35086890d0617042c4858508e20f041d08391049a04ac04b7c00f401e403c406430c41951428854c60910d1e02318455089c11192231445888a510e221a4270849905c209540f0812cc9118912a4851249e01306247048988d11164226444b08929123222c4438853109520cc412c64a0c4a17802a1451c0a151322249848a88d41162229444e08961126223442a884b0f80190c31c060b0a92149828584ca092a122c234846308b4114c227044d
end Erdos128.Uncolored

/- ### Neg32 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab33 -/
namespace Erdos128.Uncolored
def aW33 : ℕ := 0x429083c8f0248901e8780681800800
def rW33 : ℕ := 0x60c168004070c569020325a804028345b03c5d012050425e9b0180621b1c89625a992a0024335ac0b0d56d0f575054435edb118c6d7265b996a1101781197e6d07073268a91c276ab2
def hW33 : ℕ := 0xc001400240044008401040204040406000a0012002200404080410041800280044008101004200430004400810100820042200408080410041800280048008801080208030005000900104020403000480084010201200210041006000a0012002200300050008800a001200180028003
end Erdos128.Uncolored

/- ### Neg33 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab34 -/
namespace Erdos128.Uncolored
def aW34 : ℕ := 0x6800
def rW34 : ℕ := 0x2489c24096278981e8c61e0ae320b00099e0018668188214c1035990dd6f220c40419c0e972210c01f8a8338b603198019806998e1ecc700d9f0c5690588e349aa1117c0d96e0c1686f9b824c9d0058701d811906e370ea751ca244971e4af1fca9972669d2a2a0aac27c99324b168589224c50459d0ed7333cb769d8f05c8f34dab1157d6fdb91946f374eb755cb976679d6a3a0ead218c2200cc2a8b40399a021a46098c0147d329a204c8b351ac0d0425b17a0e1700c9bc5a9b6010952818a1840a1b0d93b1d6611c81f094268b296482992712b2a0a12ae21cc303d9b32da30e5712858b26cb3054632365b345a9359ae1c66936e732e447704ee762a56457f6edcda1ab00f9760f1b25d1b0048600506228ca6650df389d0649ce22a582325a288a42f2772eaa69eaa8204cd025a5355ad02c6d20e65341a835daf1c2680fd7729d95294bd3967d104bf3a1c777ab35e597a01c576eb63627036a7237a763927c380e69e27e2acb50d4430cdbd3b5d72b6a12e046700ef766a40f5b338dd12eea7100be3a5c677eb2384e76d5d3aa9c3776b460d8d5b57b5adb7615c9a16af6417e6e9cca1eb15d5b164dcf9eea95e196a05c476ab79e67f6d1d2aadc2772b5
def hW34 : ℕ := 0xe111c20b8287044e025c0334846901d0c1a113410e80cca2194072506482c843904b0c16181c289850706260c2c06580c70166029c039806ad015a01b0c16142c10d812ac095806a505488a84350329445281a4a1490686850c8a06540b2812d023a02d403a7024e029a2134226094c0c96112c0a5304a4292c12522418c8259039205a409c80d8e211c1235046848b411642214c4238835104e207440d86250c32150c28c84c3094a1194231845908a610e421a8343064a0b0c14c826504b2092c123822d043a06940cc8163029604e409681270236034c06380b5014e027404d7404e805c8439017110e209b0236016a20d405a2834446510c941908b2096304c511882b1036130c21982c30465c08b8096502c8258c0b1115842a605444a8294c0a928520aa311443288350d0a11538826a04c4898512a0a5304a0693092582483488c91151c1238146888d05188a30945888b09151228a44c889510d1219142c88525098a129424a848d08aa10b41a8832905920a641348259049a08b40d8819902e2055409c8134e881d0839407220e301c5036046a04d111a1132c064a0c8518d031306224c3118512e085904b1216092b4054c0a8a14c829485224a2c145127104e049a81341260a4c0c954128524e0490c9189229244a488c90a920b23a047208d4118a22e0455086a10ca217042b084e108e211a422c83c107220b4415882a90531d08390870a0e0a1b20352068a0d0a196032906340c6217102e0858c0b0615c02b085430a8314e0290c5190a26143428585098a0b13c027204cc098912c8252449c092c12382438486890b11e0239043c087110d2219843288630ea01d1038c07060dc01b1035406850c8c191431606260c381854307060d0bc017402d105910ab0154429c05320a34145828a851309d0138825c04b10952129825284a3
end Erdos128.Uncolored

/- ### Neg34 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab35 -/
namespace Erdos128.Uncolored
def aW35 : ℕ := 0x218842007e1e8780380c0200600800
def rW35 : ℕ := 0x183c01e3d920004193c41f3dd21080f848804070f4088fa4912c0482a4082c4113218066540685495c9625ea2260a2a94084f948c233ed254b42d415331a55357661a2e954c13658298
def hW35 : ℕ := 0xe001a0032005800a80130021804280848106020a040c07000d001600222044208821018202840307000890110422044090811100611202210440881410222014224044208821028204840307000d001600230045008600e001240244041804a0091010a012802480430070009800a800b
end Erdos128.Uncolored

/- ### Neg35 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab36 -/
namespace Erdos128.Uncolored
def aW36 : ℕ := 0x158541404e128480f83c0e0360c830098240801e068180380c0200600800
def rW36 : ℕ := 0x78240960047924497260041f09426812228a229060360de382589c2769e09926ca538679
def hW36 : ℕ := 0x3c007400d80170021c0434085810701e0022304450886101c11242244441881308941122221440a844a0892110c20583c00470049804a804b
end Erdos128.Uncolored

/- ### Neg36 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Tab37 -/
namespace Erdos128.Uncolored
def aW37 : ℕ := 0x8da348c22e8aa2887a1c8621684a1081a04801fe7e9f87b9ec7a1e6789e06f9bc6e1b66c9b0699a46819e669986398c62186609805d9745c16e5a968519445013e4e9384b92c4a12648920459144410e429083f8fc3e0f63c8f0338cc320c6308c02d8b42c0ae2a8a82789c2609624890218842007e1e878158541404e128480f83c0e0360c830098240801e068180380c0200600800
def rW37 : ℕ := 0x10101218258
def hW37 : ℕ := 0x3e0043c04470449844a844b
end Erdos128.Uncolored

/- ### Neg37 -/
namespace Erdos128.Uncolored
end Erdos128.Uncolored

/- ### Canonical orbit tables and two independent certificate sums -/
namespace Erdos128.Uncolored
set_option maxHeartbeats 1800000 in
theorem six_orbit_tables :
    (((((OrbitOK 0 720 1 aW0 rW0 hW0 ∧ OrbitOK 1184 48 15 aW1 rW1 hW1) ∧ (OrbitOK 3440 12 60 aW2 rW2 hW2 ∧ OrbitOK 3840 8 90 aW3 rW3 hW3)) ∧ ((OrbitOK 4608 16 45 aW4 rW4 hW4 ∧ OrbitOK 5792 2 360 aW5 rW5 hW5) ∧ (OrbitOK 6656 4 180 aW6 rW6 hW6 ∧ (OrbitOK 6816 10 72 aW7 rW7 hW7 ∧ OrbitOK 7672 72 10 aW8 rW8 hW8)))) ∧ (((OrbitOK 7680 12 60 aW9 rW9 hW9 ∧ OrbitOK 7840 2 360 aW10 rW10 hW10) ∧ (OrbitOK 7904 4 180 aW11 rW11 hW11 ∧ (OrbitOK 11008 2 360 aW12 rW12 hW12 ∧ OrbitOK 12032 2 360 aW13 rW13 hW13))) ∧ ((OrbitOK 13056 16 45 aW14 rW14 hW14 ∧ OrbitOK 13057 16 45 aW15 rW15 hW15) ∧ (OrbitOK 14164 8 90 aW16 rW16 hW16 ∧ (OrbitOK 14208 4 180 aW17 rW17 hW17 ∧ OrbitOK 14728 2 360 aW18 rW18 hW18))))) ∧ ((((OrbitOK 15104 2 360 aW19 rW19 hW19 ∧ OrbitOK 15232 12 60 aW20 rW20 hW20) ∧ (OrbitOK 15240 4 180 aW21 rW21 hW21 ∧ OrbitOK 16128 4 180 aW22 rW22 hW22)) ∧ ((OrbitOK 16256 6 120 aW23 rW23 hW23 ∧ OrbitOK 16320 48 15 aW24 rW24 hW24) ∧ (OrbitOK 16384 48 15 aW25 rW25 hW25 ∧ (OrbitOK 17568 4 180 aW26 rW26 hW26 ∧ OrbitOK 20224 8 90 aW27 rW27 hW27)))) ∧ (((OrbitOK 20236 4 180 aW28 rW28 hW28 ∧ OrbitOK 20992 4 180 aW29 rW29 hW29) ∧ (OrbitOK 22176 2 360 aW30 rW30 hW30 ∧ (OrbitOK 23040 2 360 aW31 rW31 hW31 ∧ OrbitOK 24064 6 120 aW32 rW32 hW32))) ∧ ((OrbitOK 24576 12 60 aW33 rW33 hW33 ∧ OrbitOK 25760 2 360 aW34 rW34 hW34) ∧ (OrbitOK 28672 12 60 aW35 rW35 hW35 ∧ (OrbitOK 30720 24 30 aW36 rW36 hW36 ∧ OrbitOK 31744 120 6 aW37 rW37 hW37)))))) := by
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩, ⟨⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩, ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩, ⟨⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩⟩
  all_goals unfold OrbitOK LocInc; decide +kernel
theorem orb0 : OrbitOK 0 720 1 aW0 rW0 hW0 := six_orbit_tables.1.1.1.1.1
theorem orb1 : OrbitOK 1184 48 15 aW1 rW1 hW1 := six_orbit_tables.1.1.1.1.2
theorem orb2 : OrbitOK 3440 12 60 aW2 rW2 hW2 := six_orbit_tables.1.1.1.2.1
theorem orb3 : OrbitOK 3840 8 90 aW3 rW3 hW3 := six_orbit_tables.1.1.1.2.2
theorem orb4 : OrbitOK 4608 16 45 aW4 rW4 hW4 := six_orbit_tables.1.1.2.1.1
theorem orb5 : OrbitOK 5792 2 360 aW5 rW5 hW5 := six_orbit_tables.1.1.2.1.2
theorem orb6 : OrbitOK 6656 4 180 aW6 rW6 hW6 := six_orbit_tables.1.1.2.2.1
theorem orb7 : OrbitOK 6816 10 72 aW7 rW7 hW7 := six_orbit_tables.1.1.2.2.2.1
theorem orb8 : OrbitOK 7672 72 10 aW8 rW8 hW8 := six_orbit_tables.1.1.2.2.2.2
theorem orb9 : OrbitOK 7680 12 60 aW9 rW9 hW9 := six_orbit_tables.1.2.1.1.1
theorem orb10 : OrbitOK 7840 2 360 aW10 rW10 hW10 := six_orbit_tables.1.2.1.1.2
theorem orb11 : OrbitOK 7904 4 180 aW11 rW11 hW11 := six_orbit_tables.1.2.1.2.1
theorem orb12 : OrbitOK 11008 2 360 aW12 rW12 hW12 := six_orbit_tables.1.2.1.2.2.1
theorem orb13 : OrbitOK 12032 2 360 aW13 rW13 hW13 := six_orbit_tables.1.2.1.2.2.2
theorem orb14 : OrbitOK 13056 16 45 aW14 rW14 hW14 := six_orbit_tables.1.2.2.1.1
theorem orb15 : OrbitOK 13057 16 45 aW15 rW15 hW15 := six_orbit_tables.1.2.2.1.2
theorem orb16 : OrbitOK 14164 8 90 aW16 rW16 hW16 := six_orbit_tables.1.2.2.2.1
theorem orb17 : OrbitOK 14208 4 180 aW17 rW17 hW17 := six_orbit_tables.1.2.2.2.2.1
theorem orb18 : OrbitOK 14728 2 360 aW18 rW18 hW18 := six_orbit_tables.1.2.2.2.2.2
theorem orb19 : OrbitOK 15104 2 360 aW19 rW19 hW19 := six_orbit_tables.2.1.1.1.1
theorem orb20 : OrbitOK 15232 12 60 aW20 rW20 hW20 := six_orbit_tables.2.1.1.1.2
theorem orb21 : OrbitOK 15240 4 180 aW21 rW21 hW21 := six_orbit_tables.2.1.1.2.1
theorem orb22 : OrbitOK 16128 4 180 aW22 rW22 hW22 := six_orbit_tables.2.1.1.2.2
theorem orb23 : OrbitOK 16256 6 120 aW23 rW23 hW23 := six_orbit_tables.2.1.2.1.1
theorem orb24 : OrbitOK 16320 48 15 aW24 rW24 hW24 := six_orbit_tables.2.1.2.1.2
theorem orb25 : OrbitOK 16384 48 15 aW25 rW25 hW25 := six_orbit_tables.2.1.2.2.1
theorem orb26 : OrbitOK 17568 4 180 aW26 rW26 hW26 := six_orbit_tables.2.1.2.2.2.1
theorem orb27 : OrbitOK 20224 8 90 aW27 rW27 hW27 := six_orbit_tables.2.1.2.2.2.2
theorem orb28 : OrbitOK 20236 4 180 aW28 rW28 hW28 := six_orbit_tables.2.2.1.1.1
theorem orb29 : OrbitOK 20992 4 180 aW29 rW29 hW29 := six_orbit_tables.2.2.1.1.2
theorem orb30 : OrbitOK 22176 2 360 aW30 rW30 hW30 := six_orbit_tables.2.2.1.2.1
theorem orb31 : OrbitOK 23040 2 360 aW31 rW31 hW31 := six_orbit_tables.2.2.1.2.2.1
theorem orb32 : OrbitOK 24064 6 120 aW32 rW32 hW32 := six_orbit_tables.2.2.1.2.2.2
theorem orb33 : OrbitOK 24576 12 60 aW33 rW33 hW33 := six_orbit_tables.2.2.2.1.1
theorem orb34 : OrbitOK 25760 2 360 aW34 rW34 hW34 := six_orbit_tables.2.2.2.1.2
theorem orb35 : OrbitOK 28672 12 60 aW35 rW35 hW35 := six_orbit_tables.2.2.2.2.1
theorem orb36 : OrbitOK 30720 24 30 aW36 rW36 hW36 := six_orbit_tables.2.2.2.2.2.1
theorem orb37 : OrbitOK 31744 120 6 aW37 rW37 hW37 := six_orbit_tables.2.2.2.2.2.2
set_option maxHeartbeats 1800000 in
theorem sparse_pentagon_sums_0 :
    (((((((720:ℤ) * sumScore pentSlab0 1 hW0 ≤ -1) ∧ ((48:ℤ) * sumScore pentSlab0 15 hW1 ≤ -1)) ∧ (((12:ℤ) * sumScore pentSlab0 60 hW2 ≤ -1) ∧ ((8:ℤ) * sumScore pentSlab0 90 hW3 ≤ -1))) ∧ ((((16:ℤ) * sumScore pentSlab0 45 hW4 ≤ -1) ∧ ((2:ℤ) * sumScore pentSlab0 360 hW5 ≤ -1)) ∧ (((4:ℤ) * sumScore pentSlab0 180 hW6 ≤ -1) ∧ (((10:ℤ) * sumScore pentSlab0 72 hW7 ≤ -1) ∧ ((72:ℤ) * sumScore pentSlab0 10 hW8 ≤ -1))))) ∧ (((((12:ℤ) * sumScore pentSlab0 60 hW9 ≤ -1) ∧ ((2:ℤ) * sumScore pentSlab0 360 hW10 ≤ -1)) ∧ (((4:ℤ) * sumScore pentSlab0 180 hW11 ≤ -1) ∧ (((2:ℤ) * sumScore pentSlab0 360 hW12 ≤ -1) ∧ ((2:ℤ) * sumScore pentSlab0 360 hW13 ≤ -1)))) ∧ ((((16:ℤ) * sumScore pentSlab0 45 hW14 ≤ -1) ∧ ((16:ℤ) * sumScore pentSlab0 45 hW15 ≤ -1)) ∧ (((8:ℤ) * sumScore pentSlab0 90 hW16 ≤ -1) ∧ (((4:ℤ) * sumScore pentSlab0 180 hW17 ≤ -1) ∧ ((2:ℤ) * sumScore pentSlab0 360 hW18 ≤ -1)))))) ∧ ((((((2:ℤ) * sumScore pentSlab0 360 hW19 ≤ -1) ∧ ((12:ℤ) * sumScore pentSlab0 60 hW20 ≤ -1)) ∧ (((4:ℤ) * sumScore pentSlab0 180 hW21 ≤ -1) ∧ ((4:ℤ) * sumScore pentSlab0 180 hW22 ≤ -1))) ∧ ((((6:ℤ) * sumScore pentSlab0 120 hW23 ≤ -1) ∧ ((48:ℤ) * sumScore pentSlab0 15 hW24 ≤ -1)) ∧ (((48:ℤ) * sumScore pentSlab0 15 hW25 ≤ -1) ∧ (((4:ℤ) * sumScore pentSlab0 180 hW26 ≤ -1) ∧ ((8:ℤ) * sumScore pentSlab0 90 hW27 ≤ -1))))) ∧ (((((4:ℤ) * sumScore pentSlab0 180 hW28 ≤ -1) ∧ ((4:ℤ) * sumScore pentSlab0 180 hW29 ≤ -1)) ∧ (((2:ℤ) * sumScore pentSlab0 360 hW30 ≤ -1) ∧ (((2:ℤ) * sumScore pentSlab0 360 hW31 ≤ -1) ∧ ((6:ℤ) * sumScore pentSlab0 120 hW32 ≤ -1)))) ∧ ((((12:ℤ) * sumScore pentSlab0 60 hW33 ≤ -1) ∧ ((2:ℤ) * sumScore pentSlab0 360 hW34 ≤ -1)) ∧ (((12:ℤ) * sumScore pentSlab0 60 hW35 ≤ -1) ∧ (((24:ℤ) * sumScore pentSlab0 30 hW36 ≤ -1) ∧ ((120:ℤ) * sumScore pentSlab0 6 hW37 ≤ -1))))))) := by
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩, ⟨⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩, ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩, ⟨⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩⟩
  all_goals decide +kernel
theorem negative0_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 0) ≤ -1 := score_bound _ orb0 sparse_pentagon_sums_0.1.1.1.1.1
theorem negative1_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 1184) ≤ -1 := score_bound _ orb1 sparse_pentagon_sums_0.1.1.1.1.2
theorem negative2_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 3440) ≤ -1 := score_bound _ orb2 sparse_pentagon_sums_0.1.1.1.2.1
theorem negative3_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 3840) ≤ -1 := score_bound _ orb3 sparse_pentagon_sums_0.1.1.1.2.2
theorem negative4_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 4608) ≤ -1 := score_bound _ orb4 sparse_pentagon_sums_0.1.1.2.1.1
theorem negative5_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 5792) ≤ -1 := score_bound _ orb5 sparse_pentagon_sums_0.1.1.2.1.2
theorem negative6_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 6656) ≤ -1 := score_bound _ orb6 sparse_pentagon_sums_0.1.1.2.2.1
theorem negative7_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 6816) ≤ -1 := score_bound _ orb7 sparse_pentagon_sums_0.1.1.2.2.2.1
theorem negative8_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 7672) ≤ -1 := score_bound _ orb8 sparse_pentagon_sums_0.1.1.2.2.2.2
theorem negative9_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 7680) ≤ -1 := score_bound _ orb9 sparse_pentagon_sums_0.1.2.1.1.1
theorem negative10_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 7840) ≤ -1 := score_bound _ orb10 sparse_pentagon_sums_0.1.2.1.1.2
theorem negative11_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 7904) ≤ -1 := score_bound _ orb11 sparse_pentagon_sums_0.1.2.1.2.1
theorem negative12_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 11008) ≤ -1 := score_bound _ orb12 sparse_pentagon_sums_0.1.2.1.2.2.1
theorem negative13_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 12032) ≤ -1 := score_bound _ orb13 sparse_pentagon_sums_0.1.2.1.2.2.2
theorem negative14_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 13056) ≤ -1 := score_bound _ orb14 sparse_pentagon_sums_0.1.2.2.1.1
theorem negative15_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 13057) ≤ -1 := score_bound _ orb15 sparse_pentagon_sums_0.1.2.2.1.2
theorem negative16_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 14164) ≤ -1 := score_bound _ orb16 sparse_pentagon_sums_0.1.2.2.2.1
theorem negative17_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 14208) ≤ -1 := score_bound _ orb17 sparse_pentagon_sums_0.1.2.2.2.2.1
theorem negative18_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 14728) ≤ -1 := score_bound _ orb18 sparse_pentagon_sums_0.1.2.2.2.2.2
theorem negative19_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 15104) ≤ -1 := score_bound _ orb19 sparse_pentagon_sums_0.2.1.1.1.1
theorem negative20_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 15232) ≤ -1 := score_bound _ orb20 sparse_pentagon_sums_0.2.1.1.1.2
theorem negative21_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 15240) ≤ -1 := score_bound _ orb21 sparse_pentagon_sums_0.2.1.1.2.1
theorem negative22_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 16128) ≤ -1 := score_bound _ orb22 sparse_pentagon_sums_0.2.1.1.2.2
theorem negative23_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 16256) ≤ -1 := score_bound _ orb23 sparse_pentagon_sums_0.2.1.2.1.1
theorem negative24_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 16320) ≤ -1 := score_bound _ orb24 sparse_pentagon_sums_0.2.1.2.1.2
theorem negative25_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 16384) ≤ -1 := score_bound _ orb25 sparse_pentagon_sums_0.2.1.2.2.1
theorem negative26_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 17568) ≤ -1 := score_bound _ orb26 sparse_pentagon_sums_0.2.1.2.2.2.1
theorem negative27_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 20224) ≤ -1 := score_bound _ orb27 sparse_pentagon_sums_0.2.1.2.2.2.2
theorem negative28_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 20236) ≤ -1 := score_bound _ orb28 sparse_pentagon_sums_0.2.2.1.1.1
theorem negative29_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 20992) ≤ -1 := score_bound _ orb29 sparse_pentagon_sums_0.2.2.1.1.2
theorem negative30_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 22176) ≤ -1 := score_bound _ orb30 sparse_pentagon_sums_0.2.2.1.2.1
theorem negative31_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 23040) ≤ -1 := score_bound _ orb31 sparse_pentagon_sums_0.2.2.1.2.2.1
theorem negative32_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 24064) ≤ -1 := score_bound _ orb32 sparse_pentagon_sums_0.2.2.1.2.2.2
theorem negative33_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 24576) ≤ -1 := score_bound _ orb33 sparse_pentagon_sums_0.2.2.2.1.1
theorem negative34_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 25760) ≤ -1 := score_bound _ orb34 sparse_pentagon_sums_0.2.2.2.1.2
theorem negative35_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 28672) ≤ -1 := score_bound _ orb35 sparse_pentagon_sums_0.2.2.2.2.1
theorem negative36_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 30720) ≤ -1 := score_bound _ orb36 sparse_pentagon_sums_0.2.2.2.2.2.1
theorem negative37_0 : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 31744) ≤ -1 := score_bound _ orb37 sparse_pentagon_sums_0.2.2.2.2.2.2
set_option maxHeartbeats 1800000 in
theorem sparse_pentagon_sums_1 :
    (((((((720:ℤ) * sumScore pentSlab1 1 hW0 ≤ -1) ∧ ((48:ℤ) * sumScore pentSlab1 15 hW1 ≤ -1)) ∧ (((12:ℤ) * sumScore pentSlab1 60 hW2 ≤ -1) ∧ ((8:ℤ) * sumScore pentSlab1 90 hW3 ≤ -1))) ∧ ((((16:ℤ) * sumScore pentSlab1 45 hW4 ≤ -1) ∧ ((2:ℤ) * sumScore pentSlab1 360 hW5 ≤ -1)) ∧ (((4:ℤ) * sumScore pentSlab1 180 hW6 ≤ -1) ∧ (((10:ℤ) * sumScore pentSlab1 72 hW7 ≤ -1) ∧ ((72:ℤ) * sumScore pentSlab1 10 hW8 ≤ -1))))) ∧ (((((12:ℤ) * sumScore pentSlab1 60 hW9 ≤ -1) ∧ ((2:ℤ) * sumScore pentSlab1 360 hW10 ≤ -1)) ∧ (((4:ℤ) * sumScore pentSlab1 180 hW11 ≤ -1) ∧ (((2:ℤ) * sumScore pentSlab1 360 hW12 ≤ -1) ∧ ((2:ℤ) * sumScore pentSlab1 360 hW13 ≤ -1)))) ∧ ((((16:ℤ) * sumScore pentSlab1 45 hW14 ≤ -1) ∧ ((16:ℤ) * sumScore pentSlab1 45 hW15 ≤ -1)) ∧ (((8:ℤ) * sumScore pentSlab1 90 hW16 ≤ -1) ∧ (((4:ℤ) * sumScore pentSlab1 180 hW17 ≤ -1) ∧ ((2:ℤ) * sumScore pentSlab1 360 hW18 ≤ -1)))))) ∧ ((((((2:ℤ) * sumScore pentSlab1 360 hW19 ≤ -1) ∧ ((12:ℤ) * sumScore pentSlab1 60 hW20 ≤ -1)) ∧ (((4:ℤ) * sumScore pentSlab1 180 hW21 ≤ -1) ∧ ((4:ℤ) * sumScore pentSlab1 180 hW22 ≤ -1))) ∧ ((((6:ℤ) * sumScore pentSlab1 120 hW23 ≤ -1) ∧ ((48:ℤ) * sumScore pentSlab1 15 hW24 ≤ -1)) ∧ (((48:ℤ) * sumScore pentSlab1 15 hW25 ≤ -1) ∧ (((4:ℤ) * sumScore pentSlab1 180 hW26 ≤ -1) ∧ ((8:ℤ) * sumScore pentSlab1 90 hW27 ≤ -1))))) ∧ (((((4:ℤ) * sumScore pentSlab1 180 hW28 ≤ -1) ∧ ((4:ℤ) * sumScore pentSlab1 180 hW29 ≤ -1)) ∧ (((2:ℤ) * sumScore pentSlab1 360 hW30 ≤ -1) ∧ (((2:ℤ) * sumScore pentSlab1 360 hW31 ≤ -1) ∧ ((6:ℤ) * sumScore pentSlab1 120 hW32 ≤ -1)))) ∧ ((((12:ℤ) * sumScore pentSlab1 60 hW33 ≤ -1) ∧ ((2:ℤ) * sumScore pentSlab1 360 hW34 ≤ -1)) ∧ (((12:ℤ) * sumScore pentSlab1 60 hW35 ≤ -1) ∧ (((24:ℤ) * sumScore pentSlab1 30 hW36 ≤ -1) ∧ ((120:ℤ) * sumScore pentSlab1 6 hW37 ≤ -1))))))) := by
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩, ⟨⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩, ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩, ⟨⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩⟩
  all_goals decide +kernel
theorem negative0_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 0) ≤ -1 := score_bound _ orb0 sparse_pentagon_sums_1.1.1.1.1.1
theorem negative1_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 1184) ≤ -1 := score_bound _ orb1 sparse_pentagon_sums_1.1.1.1.1.2
theorem negative2_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 3440) ≤ -1 := score_bound _ orb2 sparse_pentagon_sums_1.1.1.1.2.1
theorem negative3_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 3840) ≤ -1 := score_bound _ orb3 sparse_pentagon_sums_1.1.1.1.2.2
theorem negative4_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 4608) ≤ -1 := score_bound _ orb4 sparse_pentagon_sums_1.1.1.2.1.1
theorem negative5_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 5792) ≤ -1 := score_bound _ orb5 sparse_pentagon_sums_1.1.1.2.1.2
theorem negative6_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 6656) ≤ -1 := score_bound _ orb6 sparse_pentagon_sums_1.1.1.2.2.1
theorem negative7_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 6816) ≤ -1 := score_bound _ orb7 sparse_pentagon_sums_1.1.1.2.2.2.1
theorem negative8_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 7672) ≤ -1 := score_bound _ orb8 sparse_pentagon_sums_1.1.1.2.2.2.2
theorem negative9_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 7680) ≤ -1 := score_bound _ orb9 sparse_pentagon_sums_1.1.2.1.1.1
theorem negative10_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 7840) ≤ -1 := score_bound _ orb10 sparse_pentagon_sums_1.1.2.1.1.2
theorem negative11_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 7904) ≤ -1 := score_bound _ orb11 sparse_pentagon_sums_1.1.2.1.2.1
theorem negative12_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 11008) ≤ -1 := score_bound _ orb12 sparse_pentagon_sums_1.1.2.1.2.2.1
theorem negative13_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 12032) ≤ -1 := score_bound _ orb13 sparse_pentagon_sums_1.1.2.1.2.2.2
theorem negative14_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 13056) ≤ -1 := score_bound _ orb14 sparse_pentagon_sums_1.1.2.2.1.1
theorem negative15_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 13057) ≤ -1 := score_bound _ orb15 sparse_pentagon_sums_1.1.2.2.1.2
theorem negative16_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 14164) ≤ -1 := score_bound _ orb16 sparse_pentagon_sums_1.1.2.2.2.1
theorem negative17_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 14208) ≤ -1 := score_bound _ orb17 sparse_pentagon_sums_1.1.2.2.2.2.1
theorem negative18_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 14728) ≤ -1 := score_bound _ orb18 sparse_pentagon_sums_1.1.2.2.2.2.2
theorem negative19_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 15104) ≤ -1 := score_bound _ orb19 sparse_pentagon_sums_1.2.1.1.1.1
theorem negative20_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 15232) ≤ -1 := score_bound _ orb20 sparse_pentagon_sums_1.2.1.1.1.2
theorem negative21_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 15240) ≤ -1 := score_bound _ orb21 sparse_pentagon_sums_1.2.1.1.2.1
theorem negative22_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 16128) ≤ -1 := score_bound _ orb22 sparse_pentagon_sums_1.2.1.1.2.2
theorem negative23_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 16256) ≤ -1 := score_bound _ orb23 sparse_pentagon_sums_1.2.1.2.1.1
theorem negative24_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 16320) ≤ -1 := score_bound _ orb24 sparse_pentagon_sums_1.2.1.2.1.2
theorem negative25_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 16384) ≤ -1 := score_bound _ orb25 sparse_pentagon_sums_1.2.1.2.2.1
theorem negative26_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 17568) ≤ -1 := score_bound _ orb26 sparse_pentagon_sums_1.2.1.2.2.2.1
theorem negative27_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 20224) ≤ -1 := score_bound _ orb27 sparse_pentagon_sums_1.2.1.2.2.2.2
theorem negative28_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 20236) ≤ -1 := score_bound _ orb28 sparse_pentagon_sums_1.2.2.1.1.1
theorem negative29_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 20992) ≤ -1 := score_bound _ orb29 sparse_pentagon_sums_1.2.2.1.1.2
theorem negative30_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 22176) ≤ -1 := score_bound _ orb30 sparse_pentagon_sums_1.2.2.1.2.1
theorem negative31_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 23040) ≤ -1 := score_bound _ orb31 sparse_pentagon_sums_1.2.2.1.2.2.1
theorem negative32_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 24064) ≤ -1 := score_bound _ orb32 sparse_pentagon_sums_1.2.2.1.2.2.2
theorem negative33_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 24576) ≤ -1 := score_bound _ orb33 sparse_pentagon_sums_1.2.2.2.1.1
theorem negative34_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 25760) ≤ -1 := score_bound _ orb34 sparse_pentagon_sums_1.2.2.2.1.2
theorem negative35_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 28672) ≤ -1 := score_bound _ orb35 sparse_pentagon_sums_1.2.2.2.2.1
theorem negative36_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 30720) ≤ -1 := score_bound _ orb36 sparse_pentagon_sums_1.2.2.2.2.2.1
theorem negative37_1 : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 31744) ≤ -1 := score_bound _ orb37 sparse_pentagon_sums_1.2.2.2.2.2.2
end Erdos128.Uncolored

/- ### FinitePent -/
namespace Erdos128.Uncolored
open SparseHalfSample SparseHalfGraph Finset
open Erdos128.H2Cert
def isPent {V : Type} (G : SimpleGraph V) (x : Fin 5 → V) : Prop :=
  G.Adj (x 0) (x 1) ∧ G.Adj (x 1) (x 2) ∧ G.Adj (x 2) (x 3) ∧
  G.Adj (x 3) (x 4) ∧ G.Adj (x 4) (x 0)
noncomputable def pentHoms {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (isPent G)).card
theorem uniform_pent {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    pentMass uniformW G = (pentHoms G:ℚ)/(Fintype.card V:ℚ)^5 := by
  classical
  have he (v : Fin 5 → V) : ((fiveCycle (observed G v)).toNat:ℚ) =
      if isPent G v then 1 else 0 := by
    have h : (fiveCycle (observed G v) = true) ↔ isPent G v := by
      simp only [fiveCycle,observed,Bool.and_eq_true,decide_eq_true_eq,isPent,and_assoc]
    by_cases h0 : fiveCycle (observed G v) = true
    · simp [h0,h.mp h0]
    · have h1 : fiveCycle (observed G v) = false := Bool.eq_false_iff.mpr h0
      simp [h1,show ¬isPent G v from fun h' => h0 (h.mpr h')]
  simp only [pentMass,E,uniformW,Finset.prod_const,Finset.card_univ,Fintype.card_fin,he]
  rw [←Finset.mul_sum]
  simp [pentHoms,div_eq_mul_inv,inv_pow,mul_comm]
  left;congr 1;ext v;simp
theorem dense_enough {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hs : ¬Sparse G) : 4/25 < density uniformW G.Adj := by
  let f : V → ℚ := fun _ => 1/2
  have hm : L uniformW f = 1/2 := by simp [L,f,←Finset.sum_mul,uniform_mass]
  have hh := heavy_of_no_sparse G hs f (fun _ => by norm_num [f]) (by rw [hm];norm_num)
  rw [ordered_density_eq]
  have eq : Q (K uniformW G.Adj) f f = Q (K uniformW G.Adj) 1 1 / 4 := by
    change (∑ u : V, ∑ v : V, K uniformW G.Adj u v * (1/2) * (1/2)) = (∑ u : V, ∑ v : V, K uniformW G.Adj u v * 1 * 1)/4
    simp only [mul_one,Finset.sum_div]
    apply Finset.sum_congr rfl;intro u _
    apply Finset.sum_congr rfl;intro v _
    ring
  linarith
theorem density_at_most_half {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (tf : G.CliqueFree 3) (hs : ¬Sparse G) :
    density uniformW G.Adj ≤ 1/2 := by
  classical
  have bound (v : V) : 2*(G.neighborSet v).ncard ≤ Fintype.card V := by
    by_contra! h
    apply hs
    refine ⟨G.neighborSet v,by omega,?_⟩
    have hb : G.induce (G.neighborSet v)=⊥ := by
      ext x y
      simp only [SimpleGraph.bot_adj,iff_false]
      intro hh
      exact tf {v,x.val,y.val} (SimpleGraph.is3Clique_triple_iff.mpr ⟨x.property,y.property,hh⟩)
    simp [hb]
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => bound v)
  rw [←Finset.mul_sum,←Rounding.two_mul_edgeSet_ncard] at e
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  have ee : (2:ℚ)*(2*G.edgeSet.ncard) ≤ (Fintype.card V:ℚ)*(Fintype.card V:ℚ) := by exact_mod_cast e
  rw [uniform_edge_density,div_le_iff₀ (sq_pos_of_pos (by exact_mod_cast Fintype.card_pos : 0<(Fintype.card V:ℚ)))]
  linarith [sq (Fintype.card V:ℚ)]
theorem sparse_of_pent_bounds
    (n0 : ∀ i : Fin reps6.length, symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 reps6[i]) ≤ -1)
    (n1 : ∀ i : Fin reps6.length, symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 reps6[i]) ≤ -1)
    {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (count : 10000*pentHoms G ≤ (Fintype.card V)^5) : Sparse G := by
  classical
  cases isEmpty_or_nonempty V with
  | inl he =>
    let _ := he
    have ed : (G.induce (∅ : Set V)).edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false,iff_false]
      induction e using Sym2.ind with | _ u v => exact u.property.elim
    exact ⟨∅,by simp,by simp [ed]⟩
  | inr hv =>
    let _ := hv
    by_contra no
    have rn : (0:ℚ)<Fintype.card V := by exact_mod_cast Fintype.card_pos
    have hp : pentMass uniformW G ≤ 1/10000 := by
      rw [uniform_pent,div_le_iff₀ (pow_pos rn 5)]
      have hc : (10000:ℚ)*pentHoms G ≤ (Fintype.card V:ℚ)^5 := by exact_mod_cast count
      linarith
    have hw (v : V) : 0≤ uniformW v := by simp [uniformW]
    have hn : ∑ v : V,uniformW v = 1 := uniform_mass
    have heavy : LargeHalf uniformW G := heavy_of_no_sparse G no
    have lo := dense_enough G no
    have hi := density_at_most_half G tf no
    by_cases h : density uniformW G.Adj ≤ 33/100
    · apply six_cone_impossible G tf uniformW hw hn _ 1 (by decide) _ n0
      apply total_nonneg _ hw hn G heavy
      · change (16000:ℚ)/100000 ≤ _;linarith
      · change _≤(33000:ℚ)/100000;linarith
      · change (4:ℚ)/25≤33000/100000; norm_num
      · exact pentSlab0_ok
      · exact hp
    · apply six_cone_impossible G tf uniformW hw hn _ 1 (by decide) _ n1
      apply total_nonneg _ hw hn G heavy
      · change (32000:ℚ)/100000 ≤ _;linarith
      · change _≤(50000:ℚ)/100000;linarith
      · change (4:ℚ)/25≤50000/100000; norm_num
      · exact pentSlab1_ok
      · exact hp
end Erdos128.Uncolored

/- ### Conclude -/
namespace Erdos128.Uncolored
theorem slab0_negative (i : Fin reps6.length) : symmetric (fun a => (pentSlab0.total a : ℚ)) (repr 6 reps6[i]) ≤ -1 := by
  rcases i with ⟨i,hi⟩
  change i < 38 at hi
  interval_cases i
  · exact negative0_0
  · exact negative1_0
  · exact negative2_0
  · exact negative3_0
  · exact negative4_0
  · exact negative5_0
  · exact negative6_0
  · exact negative7_0
  · exact negative8_0
  · exact negative9_0
  · exact negative10_0
  · exact negative11_0
  · exact negative12_0
  · exact negative13_0
  · exact negative14_0
  · exact negative15_0
  · exact negative16_0
  · exact negative17_0
  · exact negative18_0
  · exact negative19_0
  · exact negative20_0
  · exact negative21_0
  · exact negative22_0
  · exact negative23_0
  · exact negative24_0
  · exact negative25_0
  · exact negative26_0
  · exact negative27_0
  · exact negative28_0
  · exact negative29_0
  · exact negative30_0
  · exact negative31_0
  · exact negative32_0
  · exact negative33_0
  · exact negative34_0
  · exact negative35_0
  · exact negative36_0
  · exact negative37_0
theorem slab1_negative (i : Fin reps6.length) : symmetric (fun a => (pentSlab1.total a : ℚ)) (repr 6 reps6[i]) ≤ -1 := by
  rcases i with ⟨i,hi⟩
  change i < 38 at hi
  interval_cases i
  · exact negative0_1
  · exact negative1_1
  · exact negative2_1
  · exact negative3_1
  · exact negative4_1
  · exact negative5_1
  · exact negative6_1
  · exact negative7_1
  · exact negative8_1
  · exact negative9_1
  · exact negative10_1
  · exact negative11_1
  · exact negative12_1
  · exact negative13_1
  · exact negative14_1
  · exact negative15_1
  · exact negative16_1
  · exact negative17_1
  · exact negative18_1
  · exact negative19_1
  · exact negative20_1
  · exact negative21_1
  · exact negative22_1
  · exact negative23_1
  · exact negative24_1
  · exact negative25_1
  · exact negative26_1
  · exact negative27_1
  · exact negative28_1
  · exact negative29_1
  · exact negative30_1
  · exact negative31_1
  · exact negative32_1
  · exact negative33_1
  · exact negative34_1
  · exact negative35_1
  · exact negative36_1
  · exact negative37_1
/-- A triangle-free graph with at most n⁵/10000 labelled pentagons has a sparse half.
Each unlabelled pentagon is counted ten times. In a triangle-free simple graph
every closed five-walk is a pentagon: repetition creates a loop or a triangle. -/
theorem sparse_of_few_pentagons {V : Type} [Fintype V] (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (count : 10000*pentHoms G ≤ Fintype.card V^5) : Erdos128.H2Cert.Sparse G :=
  sparse_of_pent_bounds slab0_negative slab1_negative G tf count
end Erdos128.Uncolored

/- ### PentCount -/
namespace Erdos128.Uncolored
/-- Number of oriented, rooted closed five-walks, written as a subtype cardinal. -/
theorem eq_pent_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    pentHoms G = Nat.card {p : Fin 5→V // G.Adj (p 0) (p 1) ∧ G.Adj (p 1) (p 2) ∧
      G.Adj (p 2) (p 3) ∧ G.Adj (p 3) (p 4) ∧ G.Adj (p 4) (p 0)} := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold pentHoms;congr 1;ext p;simp [isPent]
end Erdos128.Uncolored

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R2.H1 := by
  intro V _ G tf few
  apply Erdos128.Uncolored.sparse_of_few_pentagons G tf
  rw [Erdos128.Uncolored.eq_pent_card]
  exact few
