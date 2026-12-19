import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic

/-! # Erdős 128: sparse halves of three-colourable graphs under the two-neighbourhood bound

This proves the noncovering-pair H2 step in the three-colourable branch of the merged reduction R3.H1.R1.H2.R1. Assume that every half is too dense. A random relabelling of the three colours gives moments of labelled triangle-free graphs on at most six sampled vertices. Colour mass, bounded density, half profiles, harmonic-mean witnesses and positive squares give 399 signed rows (and nine zero-weight padding rows). Their exact kernel-checked combination is negative, a contradiction. The rounding argument for a finite set is adapted from the previously merged reduction cited below. This step does not claim the unrestricted sparse-half conjecture.
-/

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

/-- Duplicate entries are interpreted additively, so expanding by appending
inclusion and exclusion children does not presuppose any canonical labeling. -/
abbrev IntExpr := List (ℤ × Pattern)
def intEval (X : Pattern → ℚ) (e : IntExpr) : ℚ := (e.map fun p => (p.1 : ℚ) * X p.2).sum
theorem intEval_append (X : Pattern → ℚ) (u v : IntExpr) :
    intEval X (u++v) = intEval X u + intEval X v := by simp [intEval]
def expandIE (c : List (Fin 3)) (g : Nat) (a : ℤ) : List Nat → IntExpr
  | [] => [(a, ⟨c,g⟩)]
  | i::is => expandIE c g a is ++ expandIE c (g ||| 2^i) (-a) is
theorem expandIE_eval (X : Pattern → ℚ) (c : List (Fin 3)) (g : Nat) (a : ℤ) (is : List Nat) :
    intEval X (expandIE c g a is) = (a : ℚ) * ieFold X c g is := by
  induction is generalizing a g with
  | nil => simp [intEval, expandIE, ieFold]
  | cons i is ih => simp only [expandIE, intEval_append, ih, Int.cast_neg, ieFold]; ring

/-- Each induced-event value is nonnegative, so directed rounding before expanding
the missing-edge factors gives a valid integer upper envelope. -/
def roundedTerms (M : ℤ) (ts : List Term) : IntExpr := ts.flatMap fun t =>
  expandIE t.required.colors t.required.mask ⌈(M : ℚ) * t.coeff⌉ (forbBits t.required t.absent)
theorem roundedTerms_bound (X : Pattern → ℚ)
    (hi : ∀ t : Term, 0 ≤ I X t.required t.absent) (M : ℤ) (ts : List Term) :
    (M : ℚ) * termsEval X ts ≤ intEval X (roundedTerms M ts) := by
  induction ts with
  | nil => simp [roundedTerms, termsEval, intEval]
  | cons t ts ih =>
    change (M:ℚ) * (t.coeff * I X t.required t.absent + termsEval X ts) ≤
      intEval X (expandIE t.required.colors t.required.mask ⌈(M:ℚ)*t.coeff⌉
        (forbBits t.required t.absent) ++ roundedTerms M ts)
    rw [mul_add, ← mul_assoc, intEval_append, expandIE_eval]
    exact add_le_add (mul_le_mul_of_nonneg_right (Int.le_ceil _) (hi t)) ih

def capped (C : List (ℤ × Row)) : IntExpr :=
  C.flatMap fun r => roundedTerms (10*r.1) (terms r.2)
theorem capped_nonneg (X : Pattern → ℚ) (C : List (ℤ × Row))
    (hi : ∀ t : Term, 0 ≤ I X t.required t.absent)
    (hrow : ∀ r ∈ C, 0 ≤ (r.1 : ℚ) * termsEval X (terms r.2)) :
    0 ≤ intEval X (capped C) := by
  induction C with
  | nil => simp [capped,intEval]
  | cons p tail ih =>
    change 0 ≤ intEval X (roundedTerms (10*p.1) (terms p.2) ++ capped tail)
    rw [intEval_append]
    apply add_nonneg
    · apply LE.le.trans _ (roundedTerms_bound X hi (10*p.1) (terms p.2))
      simpa [mul_assoc] using mul_nonneg (by norm_num : (0:ℚ) ≤ 10) (hrow p (by simp))
    · exact ih (fun r hr => hrow r (by simp [hr]))

end Sparse128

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

theorem E_prod (w : V → ℚ) (P : I → V → ℚ) :
    E w (fun x => ∏ i : I, P i (x i)) = ∏ i : I, ∑ v : V, w v * P i v := by
  classical
  unfold E
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i v => w v * P i v)).symm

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

end SparseHalfSample

namespace Sparse128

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

end Sparse128

namespace Sparse128

/-- An untrusted, potentially sparse table of suggested reindexings or of local
contradictions. Every suggestion is checked against the actual input pattern. -/
inductive CanonHint where
  | unchanged
  | mono (i j : ℕ)
  | triangle (i j k : ℕ)
  | rename (target : Pattern) (positions colors : ℕ)
  deriving Repr, Inhabited

/-- Decode base-eight digits as transpositions (i, digit_i), in position order.
An out-of-range digit is ignored. Every input therefore denotes a permutation. -/
def decodeSwaps (n code : ℕ) : Equiv.Perm (Fin n) :=
  (List.finRange n).foldl (fun u i =>
    let j := (code >>> (3*i.val)) % 8
    if h : j < n then (Equiv.swap i (⟨j,h⟩ : Fin n)).trans u else u)
    (Equiv.refl _)

def monoPass (p : Pattern) (i j : ℕ) : Bool :=
  decide (i < p.colors.length ∧ j < p.colors.length ∧ i ≠ j ∧
    p.mask.testBit (bitIndex i j) = true ∧ p.colors[i]? = p.colors[j]?)

def triPass (p : Pattern) (i j k : ℕ) : Bool :=
  decide (i < p.colors.length ∧ j < p.colors.length ∧ k < p.colors.length ∧
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p.mask.testBit (bitIndex i j) = true ∧
    p.mask.testBit (bitIndex i k) = true ∧ p.mask.testBit (bitIndex j k) = true)

instance reqAdjDec (p : Pattern) (i j : Fin p.colors.length) : Decidable (reqAdj p i j) :=
  inferInstanceAs (Decidable (i ≠ j ∧ p.mask.testBit (bitIndex i.val j.val) = true))

variable {V : Type} [Fintype V] (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
  (hproper : ∀ u v, adj u v → color u ≠ color v)
  (hfree : ∀ u v z, adj u v → adj u z → adj v z → False)

include hproper in
theorem X_zero_mono {p : Pattern} {i j : ℕ} (h : monoPass p i j = true) :
    X w color adj p = 0 := by
  obtain ⟨hi,hj,hn,he,hl⟩ := of_decide_eq_true h
  let a : Fin p.colors.length := ⟨i,hi⟩
  let b : Fin p.colors.length := ⟨j,hj⟩
  apply SparseHalfSample.moment_mono_forbidden w color adj hproper p.colors.get (reqAdj p) a b
  · exact ⟨fun h => hn (congrArg Fin.val h),he⟩
  · change p.colors[i] = p.colors[j]
    simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some.injEq]
      using hl

include hfree in
theorem X_zero_triangle {p : Pattern} {i j k : ℕ} (h : triPass p i j k = true) :
    X w color adj p = 0 := by
  obtain ⟨hi,hj,hk,hij,hik,hjk,ha,hb,hc⟩ := of_decide_eq_true h
  let a : Fin p.colors.length := ⟨i,hi⟩
  let b : Fin p.colors.length := ⟨j,hj⟩
  let c : Fin p.colors.length := ⟨k,hk⟩
  exact SparseHalfSample.moment_triangle_forbidden w color adj hfree p.colors.get (reqAdj p) a b c
    ⟨fun h => hij (congrArg Fin.val h), ha⟩ ⟨fun h => hik (congrArg Fin.val h),hb⟩
    ⟨fun h => hjk (congrArg Fin.val h),hc⟩

end Sparse128

namespace Sparse128

-- Finite lookup hints, verified against each pattern when used; not axioms.
def colorKeys : Array Nat := #[
  0x5b05a07404008c0a108903007105805d02807302005907008b0880a005501c01b01405101801301005000d009008000,
  0x7d0610c81030f81230650790c00910a90d00f010012014b14016b1381481681831801980a508a08d07205c048075038,
  0x980ab0aa0d409d1041240f90850c906014c16c14118419918113916915006d0c10780f11211080900d80a80ad0950d3,
  0x3ab3883983a83c33c03d819d18218516a15414516d13d15312210c0fd0dc0ac0990cd0810681250f510b0c50690800db,
  0x21822924825b2682982782892a82b82c82d83253133433032f03383633583732f330033031032134035036037039b390,
  0x11c1cb0ec0b11b820b1f824028d27b2ab26b2582a02cb2c02db0b50e41bb1141291c81fb20823815c1711d81891a11e9,
  0x2101131d012825c2992702b92d92c92802a928815b1e01702202492281881e81a01a518d1ed1751641db22d21b24b12d,
  0x3223443143643743593043392f839c3ac3913c43d93c13893a93992f43313083513713613183413200bd1bc0e31fc239,
  0x1581781eb1901a31a21ea19522a24c21c17d1dc16328a2ac27c2cc2dc2c126c2a12601351cc11b20c2412000eb1c00b0,
  0x1602452142031d41311181c30e80b82dd2bd2cd29d2642732ad28328b23d2042131c40b90e01d311013024d22322b1e3,
  0x34232431c33d30c2fb3753553653352fc30b34531b3232da2ca2c52aa28c2842a527426324a22c2241ec1a41911e4179,
  0x9e89fb9a39a89c89b09b89d89e09f09f8a13a08a1ba00a10a18a23a20a283dd3c23c53aa39a3953ad38d39d37236235d,
  0x8db8588898e09039089288908c18e88c98d18f09109189389439489689509589789809909989bb9b39db9ab9a09d09f3,
  0x8008108188d58cd8f38c58988eb91b91393b88d8608e38308218d890b90093095b95397b94b94097099398899b825828,
  0x6216486296316506706786986a56a875b6d87097607837887a87107417687497517707907987b87c37c87e87d07d87f8,
  0x4514d850956058558863b5b85e964066366868832a34c45836c3794895105415683a43b14913c93e14995495515705f0,
  0x70d6e07636b06a175878b7807b07db7d37fb7cb7c07f081380881b1ad1f23ed2322543f04a54a855b2922b44202d42e1,
  0x29442850d4e05632522343f81f41a93e94b04a15585ed5c064359058163866b66069075574d77374571876b79b7937bb,
  0x3e03e53cd49d3b53a249555554d57337d36a48d34a32c46054551856b63562d6536255f864b67b67369b2e52d24552b2,
  0x7917b97a074877875032d46834b52056954036b4883786006496206716996806286586303a34903b05485785503c8498,
  0x6415e82954302b34e85615082d34502e06a275c6b87847a97896e87617087c47e97c98018198117d17f97e0720769740,
  0x9499819999919519799608a08e98c09119399208c88f88d01b53ea1f54a255c4b823540025358263c5986646896695c8,
  0x9ac9d19a1a14a1ca09a24a29a21a01a19a119a49c99a99e19f99f19b19d99c08228dc8389049299098688e1888944969,
  0x8f48ca91c93c9148c28ec8b095c97c95499499c98994c97194188a8e487890c9319018488d98209bc9dc9b49f49fc9e9,
  0x7816c87596a02ed4522d550a5644f82b54402935ea6445d866c6916615a86395802554102334c85594a01f33e81a88d2,
  0x38548a36d54256c53034d47832b75277474a79c7bc79474276c7307dc7fc7d481481c8097cc7f17c170a7646f878c7b1,
  0x32934848b36838057b54b5534933a03b849b3d03e33e249a3d555257454a3bd4923a563265462a67c69c67462264c610,
  0x5eb55a4a44c03ec1b11f14082312505654f050b4382912b04532d02e869d67568364d60862365b62b63356d528543470,
  0x7ed7c27cd7fd7d57e37ad78278d75a6a46c07656f070b7bd7957a376d72874377b74b75368d66266d63a5845a06455d0,
  0x34932869566a6656425ec5e063d5b058356250c5004542e92d14482b129055d4d04a34182512303eb1f01b081d805815,
  0x78576270c70075d6d06a369a68467265c63462c64a62461857c55454c49c3e43d14943b93a156a54453848c381369480,
  0x8e587088b93d9159238ed8a88c38fb8cb8d381a81280d7fa7e47d27f57ca7c57ba7a479277c75474c76a7447387b578a,
  0x9249128fc8d48cc8ea8c48b893590a9058e288c8808dd85082399d98599596d94294d97d95596392d90290d8da824840,
  0xa0da1da05a159fa9f29ed9da9c49b29d59aa9a59fd9e59f59cd9a29ad9dd9b59c399a99298d97a96495297594a94593a,
  0xa2da22a25a1aa12
]
def colorSkeletons : Array Nat := #[
  0x2000000002a460020c80da4700200000000260a4004c80d367001800012d0ea820230888d24b001800010f2ca280222c08da0b001800000000a820030880d248001800000000a280022c00da08001000000004a280022c00da0700100000000480a2014c00d307000e0000130eca86234408d10c000e000012a870ec1c4409110c000e000000000a86034400d109000e0000000000000044001106000800000006a820030880d24700080000000620a8006880db6700080000000000200008801245000400000008a640032800d20700040000000840a6016800db070004000000000040002800120500020000000a8642034400d10700020000000a4286026400d907000200000000004200440011050002000000000000000400010300000000000004200044001104000000000000040200280012040000000000000240004080112400000000000002040008801244000000000000004200210012240000000000000024000500114400000000000000000004000102000000000000000000008001220000000000000000000000000100000000000000000000000000,
  0x1040000a72904c01a10891a4b00e81d5b9730e6216068d8db7100e800000130e620206888db6d00c00000e08530620c0d09144b00c0000084e127020b5008d40b00a0000102a52e60140c89224b00a00000a50326e0133008e20b0088000126a90e201c0889124b00880000a92702e01a30091a0b007e001db97530ed634458d113007e001d30edb9752b445ad113007e0000000130ec234408d10e007e000000000000034400d10a006800000d30e620206888db6c006800000c62130e046889248c0068000000000620006880db69005400000f30c840216808db0c005400000e84130c0c6809240c0054000000000840016800db090042000130ec8642234408d10b00420000ed308462210d08d34b0042000000008642034400d1080042000000008462010d00d3480040000000008462010d00d3470040000000006284002d00da6700320000112eca42226408d90c0032000010a432ec146409210c0032000000000a42026400d909002400012f0ca640232808d20b002400010d2ea460220c88da4b002400000000a640032800d208002400000000a460020c80da48,
  0x40200010a42ec86146409210b04020000430ae8c6111189234b038e001bd9752a875c44591113038e001b2a87d974ec445b5113038e000000012a861c4409110e03181b5d972a8c215888d91b7103180000012a8c201888891b6d03080000072a8c201888891b6c0308000006c212a8038888e48c02a41b7d952a6e415988591b1102a40000012a6e401988091b0d02840000092a6e401988091b0c0284000008e412a60b8808e40c02321d9b752eca43626458d91102320000012eca42226408d90d02200000c2612ea4044c89148b0220000060c32ae4033108e28b02100000e4812ca20c4c09140b0210000080e52ac20b1108d44b020200012a86ec421c4409110b02020000872ae4c2191109134b01c21b9d752870435a8459191101c20000012870421a8409190d018200000b2870421a8409190c018200000b043286138408e10c01541d7b9530c841616858db11015400000130c840216808db0d01400000c0633084042d09228b0140000062c12904035088d48b0110000104a32c80142c09220b01100000a30528c0131088e24b0104000128a70c401c2809120b,
  0x94131cc8561a7830b545ad410094129a70583cd60d4345b621008681cd30fb966212868dadb7107fe0000001db975634458d11507fe000000000000234408d10f07680015db96c6214468d9249307680014c621db962c68db6db3076800000000c620046889248e06d40017db94e8414c6859241306d40016e841db946c685b6d1306d400000000e8400c6809240e0642175db8e84c63488d591c710642000000e84c62088d091c6d0640000000e84c62088d091c6c0640000000c62e84018d08e38c05b20019db750a43546459211305b200190a43db74ac645b691305b2000000010a42146409210e0524195db70a4c61508cd8e37105240000010a4c60108c88e36d05200000030a4c60108c88e36c0520000002c610a4028c891c8c0498197db50a2e81518c58e31104980000010a2e80118c08e30d04900000050a2e80118c08e30c0490000004e810a20a8c091c0c040e1db9750eca87634458d111040e0000010eca86234408d10d04080000c6210ea8046889248b0408000020c70ae80231891a8b04040000e8410ca60c6809240b0404000040e90ac60a1188dc4b,
  0x1211cf2d84a3b481152c5b22101211b5d880e52ac34b1158d4501211a92b40c3d8e4c53159629012112dcea385a9411314dae25012112ba8c341cf84c454db549010c1d5b8e08530634c0d59145010c1cf314063b885052d5b229010c1b9d484e127034b5058d41010c1a9278503d4e0d53059621010c131ce6341a9850354dad49010c127a90385cf40d414db625010541cf30db9484129685adb110f680001db96c6214468d924940e40160e85db8c62688d5b5d710d201830a5db6c60a88cdaeb710c09db96c6210ea94468d924900c09cd0fa6a996211d08db12500c0997da20c70ae94231d91a900c09830b60e9dac68d11d96c500c090fcca9a783611a345b1a100c090b82e961cda68c745b6c100b081a72a9d96c20e888db5b710a21d9b6c2612ea5444cd914900a21cd2f82a5b661150cdb22500a21b7d860c32ae5433158e2900a21a72b60e5d8c2cd115954500a212fcca583a76113345ae2100a212ba6e561cd82cc545b54100941d7b8c0633085442d5922900941cd316085b8630d0d5b14500941b9d662c129054350d8d4900941a7298305d6c0d510d96250,
  0x2402edd087ab654319155b13502402e964c743d1aa447559259021821ab287d75042ea845b59112111d7b504a32c81542c5922102111d12d6481b4a30d4c5b14102111b5d6a30528c15310d8e2502111ab2942c1d704c550d9549021112dd08165ab430b155ad450211129aac143d164c4355b629020a1d5b702a52e61540cd9225020a1d12f4261b6a5054cdb149020a1b7d4a50326e1533058e21020a1ab2764e1d502cd5059541020a12fd06143ab6503355ae29020a127aae165d142cc155b545020321d12edb74a432a645ad9111e42001db8e84c63488d591c721e42001ceda878431aa45b19121c0210b843ceda86a3a458e9111a0212ba87ced842e2a45959111842131ceda878431aa45b191116d40001db94e8414c685924141640140c63db8e84298d5aebb114901850a3db4e80a98c5aeb111405db94e8410ca74c685924101405cf0da8a794411d285b1210140595da40e90ac74a11d8dc501405850b40c7dae88531db2a9014050dcea7a985411a14db1a5014050b84c741cfa88474db6c9012841a92a7d94e40e9885b5b111211d9b4e4812ca34c4c591410,
  0x4105d30d684194a70d685b2410410595d6a72904c15a10d91a5041058b0546c1d7288570d96c9041050dd241698b470a15dadc504105058ac147d3688435d92a904089d59726a90e215c08d912504089d30f462196a90568db2490408997d4a92702e15a30591a1040898b0368e1d5268d70596c1040890fd221478b690235db1a904089038ae169d3468c15db6c50400e1d30ed974a872b445ad1113c0e0001d0edaa871d445b1114380e0013d0edaa871d445b1113380e0013aa87d0ece5445951133498001db50a2e81518c58e3123498001d0faa942118a8db1b7234080c7421d0faa823a8d8edb13088127aa9d0f420e0a8d95b71301812dd0faa942118a8db1b712d24001db70a4c61508cd8e3722d24001d0daa764119a85b1b122c040e9641d0daa663a858ed112904129aa7d0d640e1a8595b11282412fd0daa764119a85b1b1125b20001db750a4354645921142520142c61db70a42a8cdb5db12490164e81db50a26a8c5b5d112403db750a42ec8754645921102403d0edaa8774431d445b1110240375da430ae8c75111d92350240364e942c7db0a4551db1590,
  0x69540001d30d68410d685b24146854000fd30d68410d685b24136854000f6841d30c6568596d1361c2001d752870435a8459191261c2001d3168546308ad5b1c7261400c1463d3168421ad58ebb160c00e1685d3146260ad595d7160420edd3168546308ad5b1c715a320001d2ed8a4315645b211458320011d2ed8a4315645b2113583200118a43d2eca56459691352a4001d952a6e415988591b1252a4001d2f8a546110acdae37252200c3461d2f8a422acd95db150a01038a5d2f460a0acd8eb71502410dd2f8a546110acdae3714b18001d972a8c215888d91b724b18001d2d8a368111ac5ae3124a100e5681d2d8a262ac595d1149101058a3d2d680a1ac58eb11481810fd2d8a368111ac5ae311438e0001d9752a875c445911144308146c21d972a82b88daedb14284168e41d952a66b885aed114203d9752a86ec435c445911104203d2ed8a43748715645b2110420375d8872ae4c35911591350420368e546c3d92a45715b25904202edd2438b69471115db23504202e568c347d38a4455d91590418218b043d75286ab845ae9114105d79528a70c415c28591210,
  0x88e8001b9730e6216068d8db7288e8001b279036e0d1b05b631288c00856e1b279025ab05b1d1188a00a5903b276e099b0592b1188880a9b279036e0d1b05b6311807e0001b97530ed634458d114806814c621b9730e2c68db6db1805416e841b9530c6c685b6d118043b97530ec8643634458d1108043b287904374ecd584596110804375b8ed308463610d58d35080436e854c63b930458d596590804287b243916f4cd1165963508042856e634db390435658d5908032190a43b752ecac645b69118025b7952f0ca641632858d2108025b2a76e41950ccd88596410802595b70d2ea461620cd8da50802590a54c61b72e858cdb2c908024a7b2416f914cca165b5c508024a590614db36e833658ea908019b5972d0ea8216308d8d2508019b2a94c21970ec588d96490801997b50f2ca281622c58da10801990a36e81b52c8d8c5b2c108018a9b2214d916ec236595a908018a390816fb34c8b165aec50800e1b2a879750ecec445b5111787e0000001d30ed2b445ad11570e80001d30f46210568db24947068000dd30f46210568db24937068000d4621d30e2568d96db3,
  0xddb2000000190a42ac645b6915d524000190a54c60858cdb2c94d520000390a54c60858cdb2c93d52000034c6190a4158cd965b3cc98000190a36e808d8c5b2c14cc90000590a36e808d8c5b2c13cc9000056e8190a2558c596513c40e0019750eca87634458d112c40e00190b6e94c688b1d8ec72c4080214c790b6e811b1db63b1c4040416e990b4c650b1dae571c40204390b6e94c688b1d8ec71bb8e0000001b2a86ec445b5115b3180001b2a94c20c588d96494b3080007b2a94c20c588d96493b30800074c21b2a81d88db2db3aaa40001b2a76e40cd88596414aa840009b2a76e40cd88596413aa8400096e41b2a65d885b2d13a232001b752eca43626458d912a232001b2b6e54c2c8b1595c72a2200614c3b2b6e419b1592bb1a2100816e5b2b4c258b15b1d71a202087b2b6e54c2c8b1595c7199c20001b2879042d5845961149982000bb2879042d5845961139982000b9043b2869d845b29139154001b9530c841616858db129154001b299054c0d0b0db637291400634c1b299041ab0db1db191100a3905b294c098b0d92b7191040a7b299054c0d0b0db6371,
  0xfffe000000000001634458d116f76800000014c6202c68db6db5eed400000016e8406c685b6d15e64200016e854c62458d596594e64000016e854c62458d596593e64000014c636e840d8d5b2cb3
]
def colorSwaps : Array Nat := #[
  0x12491482291288
]
def shapeTemplates : Array Nat := #[
  0x3e780060000000edcbaf8e2834000372ea61dbc39014000edcba9876e0e49300032ea1d950f43921b0edcba87654390e594f72ea61d90c8443989200000000000010d80140000000261d841680c0000008765430e5b04c0000261d950c296e4b000098764321025c148000000000000094004000000000543021182c000000010c840648120000000543210092928000000000000022003000000000021006902800000000084000a64900000000000000200080000000000000042090000000000000008004000000000000000000
]
def directTargets : Array Nat := #[
  0x22810c08404101c80e006a03301900a004a023011008403201800b8054026012008804001c00d004001800a0040018008002000,
  0x5d82a414a0a3050827413608a041020410007e03e01ec0d406603281880c206002f01740b805b02d01480a204e026012c094049,
  0xf307683b21d60ea87503a41ce0e6072c3321950c9063831818b0c505a82d01660ad05642ac1550aa054829c14c0a584ec18e0bf,
  0x13a09c84dc25b12989484a224f11d88dc46c23311908c445e22e11688ac44622210f887443821b10d084841c20c10588283d41e8,
  0x1cc0e247103851bd0de06ec3721b58da86ce3661b28d906c63621ad8d5c6a634b1a18d0867633719b0ccc66430c14c0a404f4276,
  0x932c98e4c525f92f49764b925b91dc8e646f22b915489e44d225911c87e43b21c3e117d8bd65e32f115e8ab64011fb0fac7ce3e6,
  0x97c4bde5d72ea974cba25cf2e6972cb8e5c32e096fcb765b929b949ca4a4f727a93cc9de4e7272938c9c24df26e935c9aa4cf266,
  0xa15d0aa84f426a12d09284741fa0ed0728373fb9fccfde7d73ea9f3cf9a7cb3e39efcf767b931b985cc2a613303980cc025f72f9,
  0xa705372935496a4a524a91d48ca3d51e28ed474a3951c28dd46ca35519a8c9462a2f51728b7457a2ad152877439a1c50de86b434,
  0xc3861bb0c585ec2e616f077839c1be0af055827c13609704781fc0ee072c295f4af25772a31514a845412a014fca7c53d29d14e4,
  0xe0dec6f617b0ad4dea4f525a7bd3d69cf4e3a70d35e9ab4b7a3bd1ce8df457a2ad13e89b447a1fd0ee8733b9900c706373125872,
  0xf0e7563a75d32e9774afa47d1fe8ef473a37c9be4bf24f8b7c59e2c714f8a3c4fe1df0eb867c32e17f0bb85bc2be11f07f83bc1c,
  0xf9e7cefe57f23f8ffc77e39f1bf4dfa5fd27e5bf2cf963ca7e51f27f8efc75e33f1978bfc5de2df15f88fc3fe1d
]
def canonSelectors : Array Nat := #[
0x8838220f080342210078341c0d06830160a0482411ff0381c0c07030180a04018080200,
0xd86436190d060361a0c86032180c05fffffff857ffff0b053fe16ff8502a140a04c2411,
0x148ac54291409c4c26120984825118984a2411890462311084401f0f8783e1e0f074381b,
0x198d06633190c45c30158b8582d148c05a2f150ac522a140c4602e158c05e2d150b85a2c,
0x1d7fc75ff1c8c46030178b8562d150b85a2b150b05229140e06e371a0dc6a36198dc6c35,
0x207ffffff1fffffe3e1effffe3b1d7fffe3d1e7fffe3a1cffc7dff1effc7bff1e7fc77ff,
0xff8f4783a1c8c45c2e160c0562d148c05a2b148bc542a147ffffff20fffffff207ffffff,
0xff90480401fffffffffffffffffff8f8763d1d0f4743c1cfffffffff8f87a3b1d7ffffff,
0xffffc81ff1f8e06e371a8dc6836198dc6c34198d46633197ffffffffffffffffffffffff,
0xfffffffff217fffffffffffffffffffffe41207fffe401ffffffffffffc83ff207ffffff,
0x241248e482212c9449241249047221188a4522114884421fffffffffffffffffffffffff,
0x24934924a229389a4c2493494492292c9249239289048221389a4d2513092492292c924a,
0x2a7fffe5428ffcabff2a7fca9ff2894ca45228948a2512813c9c4e25938964b23138984d,
0xffffffe55297ffffffffffcabff297ffffffff954a85428fffffff2afffffff297fffe55,
0x2d970b45b2b978ba5c2d970b65a2b964b0582b960ae572b7fffffffffffffff29fffffff,
0x2e180b85d2c184c05f2e180ba5c2c178b85c2d174b65b2b984c0602e97cb85c2c178b85d,
0x359a8d4693419ccc6632998ca6532198ca6532194c86431988c2612f184bc5e2c984be60,
0x389bce06a3b9d8e8713b1d4e6703a1cce46f389c0de6a371b4da6b369acd86a369b0d66a,
0x391bcde6a3e1ecf6783d9e4f4713d9e8f2713c1c4e26b3b9d0ec713a1c8e66f3b1ccea70,
0xffffcfa6fffa07fe80ffa03fe7fff9fbfe7dff9f7fe6f3b9d8ec753a1c4e6703a1cce270,
0x3a9c0e06affffffe83ffffffe82ffffffe82ffffffe72ffffd0280ffffcfc7dffffd007f,
0x401f4fe6ffffffffff40a00fc7dfffffffff401fcfa6f3b9d0e8723b1c4e66f3b1cce26f,
0x3c9c4e26bfffffffffffffffffffffffffff41a090472ffffffffffffffffff409f9007d,
0xffffd0472fffffffffffa0ffe82fffffffffffa0bfe723e1ecf6793d9e0f4713d9e8f071,
0x389c0de6afffffffffffffffffffffffffffffffffe84ffffffffffffffffffffffd0682,
0x3d1cce66c44a210c794421d0a754321508723c9d4e46b3b9d8e8713b1d4e6703a1cce46f,
0x411fcfa7047a391a7b47221167646a2d0c743d9d8e86d4622d167a45a15147345a290a73,
0xffffcfc73ffa6ffe9affa67fe94ffa63fe82ffa03fe714ba592a944aa51269248a41047f,
0x4a248fe70ffffffe9fffffffe95ffffffe91ffffffe74ffffd3c9dffffd3893ffffd3090,
0x4ea4d2073fffffffff4da653080fffffffff4d25104714ba5522824b251207f4aa4d047d,
0x4d2510075fffffffffffffffffffffffffff4fa552274ffffffffffffffffff4f271307e,
0xffffd3085fffffffffffa8ffe9afffffffffffa6bfe79512853e9a50a813a944fa750680,
0x389bce06afffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd4898,
0x3c9c8ea6b4622d167a45a15147345a290a733d1cce66c3b9d0ec713a1c8e66f3b1ccea70,
0x411f4fe7047a351c7b46a1916744722d10763d9d0ec6d44a191079432110a72442150e75,
0xffffd0071ffa7bfe9dffa63fe90ffa73fe93ff9fbfe734ba552c9448a09207f4aa4d2892,
0x4a1fd2470ffffffe9fffffffe91ffffffe95ffffffe74ffffd369affffd3082ffffd3294,
0x4d2092871fffffffff4f261387efffffffff4ea4126734ba452a824aa09267d4b241287f,
0x4d2012875fffffffffffffffffffffffffff4fa452a74ffffffffffffffffff4da613280,
0xffffd3479fffffffffffa93fe98fffffffffffa63fe855127d429a4fa0d3a8050a754094,
0x3c1c4e26bfffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd469a,
0x3d9d0ec6d47a391a7b47221167646a2d0c743d9d8e86d3e1ecf6783d9e4f4713d9e8f271,
0x41a01007552a3d1e7c47a25187747a3112773e1dcee6e47a351c7b46a1916744722d1076,
0xffffd0276ffa9bfea1ffa6ffe96ffa7bfe95ffa07fe765128542a04fa693a944fa753494,
0x502512875ffffffea2ffffffe97ffffffe97ffffffe77ffffd4ca1ffffd3c95ffffd3696,
0x50a552c76fffffffff5326d3c81fffffffff50a592a765127d3e8350a693a8050a753480,
0x51a653287fffffffffffffffffffffffffff5125d2e77ffffffffffffffffff532793681,
0xffffd3688fffffffffffaabfe9bfffffffffffa6ffe8854aa150a35428d4e995429d4699,
0x391bcde6afffffffffffffffffffffffffffffffffe89ffffffffffffffffffffffd549b,
0x411f4fe704ba592a944aa51269248a41047f411fcfa703b9d8ec753a1c4e6703a1cce270,
0x421c8e46b5128542a04fa693a944fa75349441a0100754ba552c9448a09207f4aa4d2892,
0xffffd0471ffa6ffe99ffa6bfe94ffa63fe80ffa0bfe7144a211087431e50a7543214f275,
0x429cce66cffffffea3ffffffe9affffffe9affffffe79ffffd3699ffffd3080ffffd3494,
0x4c1f92073fffffffff4f2753893fffffffff4c240fc734622d1685459e9147345a28f473,
0x431d0e86dfffffffffffffffffffffffffff522613085ffffffffffffffffff4f2713a93,
0xffffd2274fffffffffffa7ffe95fffffffffffa47fe7447a391c88469ed167646a2cf676,
0xff9f7fe6ffffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd3e95,
0xff9fbfe73ffa6ffe9affa67fe94ffa63fe82ffa03fe71ffa07fe80ffa03fe7fff9fbfe7d,
0xffa0bfe71ffa9bfea1ffa6ffe96ffa7bfe95ffa07fe76ffa7bfe9dffa63fe90ffa73fe93,
0xffffffe7affaabfea3ffa8ffea0ffa93fe83ffa0ffe78ffa6ffe99ffa6bfe94ffa63fe80,
0xffa4ffe73ffffffea8ffffffea1ffffffe9fffffffe7bffffffea7ffffffe9dffffffe9d,
0xffa73fe8afffffffffffa9ffe9dfffffffffffa77fe7affa7bfe98ffa77fe90ffa73fe7e,
0xffa57fe76fffffffffffffffffffffffffffffa7bfe8bffffffffffffffffffffaaffe9c,
0xffffffe8bfffffffffffaa3fea1fffffffffffa7ffe7bffa9bfe9bffa87fe96ffa7bfe81,
0xffffcfa6ffffffffffffffffffffffffffffffffffe8dffffffffffffffffffffffffe9e,
0xffffd0071ffffd3c9dffffd3893ffffd3090ffffcfc73ffffd0280ffffcfc7dffffd007f,
0xffffd0471ffffd4ca1ffffd3c95ffffd3696ffffd0276ffffd369affffd3082ffffd3294,
0xffffd0678ffffffea7ffffffe9dffffffe9dffffffe7affffd3699ffffd3080ffffd3494,
0xffffd2673ffffffea8ffffffe9fffffffea1ffffffe7bffffd54a3ffffd4883ffffd46a0,
0xffffd3a7afffffffffffffd569cfffffffffffffd388affffd3c98ffffd387effffd3a90,
0xffffd2a76fffffffffffffffffffffffffffffffd3c8bffffffffffffffffffffffd4e9d,
0xffffd3e7bfffffffffffffffe9efffffffffffffffe8bffffd4c9bffffd3c81ffffd4296,
0xffffffe72fffffffffffffffffffffffffffffffffe8dffffffffffffffffffffffd50a1,
0xffffffe74ffffffe9fffffffe95ffffffe91ffffffe74ffffffe83ffffffe82ffffffe82,
0xffffffe79ffffffea2ffffffe97ffffffe97ffffffe77ffffffe9fffffffe91ffffffe95,
0xffffffe7bffffffea8ffffffea1ffffffe9fffffffe7bffffffea3ffffffe9affffffe9a,
0xffffffe85ffffffea9ffffffea2ffffffea2ffffffe7cffffffea8ffffffe9fffffffea1,
0xffffffe8bfffffffffffffffe9efffffffffffffffe8bffffffea4ffffffe98ffffffe98,
0xffffffe88fffffffffffffffffffffffffffffffffe8cffffffffffffffffffffffffe9e,
0xffffffe8efffffffffffffffea6fffffffffffffffe8effffffeaaffffffe9bffffffe9b,
0x3a9c0e06afffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffea6,
0x4a1fd24704ba5522824b251207f4aa4d047d4a248fe703b9d0e8723b1c4e66f3b1cce26f,
0x429cce66c5127d3e8350a693a8050a7534805025128754ba452a824aa09267d4b241287f,
0xffffd2673ffa7bfe98ffa77fe90ffa73fe7effa4ffe734622d1685459e9147345a28f473,
0x439d4ea6bffffffea4ffffffe98ffffffe98ffffffe85ffffd3c98ffffd387effffd3a90,
0x4ca012871fffffffff4da693082fffffffff4ca51007144a190c84441e50a7244214f272,
0x441d8ec6dfffffffffffffffffffffffffff51a693479ffffffffffffffffff4da613482,
0xffffd2a74fffffffffffa7ffe91fffffffffffa57fe7447a351a86471ed16744722cf674,
0x401fcfa6ffffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd3e91,
0x4ea412673fffffffff4da653080fffffffff4d2510471fffffffff40a00fc7dfffffffff,
0x4c240fc73fffffffff5326d3c81fffffffff50a592a76fffffffff4f261387efffffffff,
0xffffd388afffffffffffa9ffe9dfffffffffffa77fe7afffffffff4f2753893fffffffff,
0x4ca510071fffffffffffffffe9efffffffffffffffe8bfffffffffffffd569cfffffffff,
0x53a753a7afffffffff5528d4883fffffffff51a810678fffffffff4da693082fffffffff,
0x4da590276fffffffffffffffffffffffffff542853e7bfffffffffffffffffffffffffff,
0xffffd3c8bfffffffffffaa3fe9ffffffffffffa87fe7bfffffffff532853c95fffffffff,
0x401f4fe6ffffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffff,
0x4d2092871ffffffffffffffffff4f271307e4ea4d2073ffffffffffffffffff409f9007d,
0x4c1f92073ffffffffffffffffff53279368150a552c76ffffffffffffffffff4da613280,
0xffffd3a7affffffffffffffffffffaaffe9cffa73fe8affffffffffffffffff4f2713a93,
0x4ca012871ffffffffffffffffffffffffe9effffffe8bffffffffffffffffffffffd4e9d,
0x51a0d4078fffffffffffffffffffffffffff53a753a7affffffffffffffffff4da613482,
0x4da052c76fffffffffffffffffffffffffff5427d427bffffffffffffffffff552914683,
0xffffd427bfffffffffffffffffffffffffffffa7bfe8bffffffffffffffffff532794295,
0x41a090472fffffffffffffffffffffffffffffffffe8dffffffffffffffffffffffd509f,
0x4fa452a74fffffffffffffffffffffffffff4fa552274fffffffffffffffffffffffffff,
0x522613085fffffffffffffffffffffffffff5125d2e77fffffffffffffffffffffffffff,
0xffffd3c8bfffffffffffffffffffffffffffffa7bfe8bfffffffffffffffffffffffffff,
0x51a693479fffffffffffffffffffffffffffffffffe8cfffffffffffffffffffffffffff,
0x5427d427bfffffffffffffffffffffffffff542853e7bfffffffffffffffffffffffffff,
0x5526d3688fffffffffffffffffffffffffff54a89447cfffffffffffffffffffffffffff,
0xffffd4c8efffffffffffffffffffffffffffffa9bfe8efffffffffffffffffffffffffff,
0x3c9c4e26bfffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffff,
0x4d2012875512853e9a50a813a944fa7506804d25100753e1ecf6793d9e0f4713d9e8f071,
0x431d0e86d54aa150a35428d4e995429d469951a6532875127d429a4fa0d3a8050a754094,
0xffffd2a76ffa9bfe9bffa87fe96ffa7bfe81ffa57fe7647a391c88469ed167646a2cf676,
0x441d8ec6dffffffeaaffffffe9bffffffe9bffffffe88ffffd4c9bffffd3c81ffffd4296,
0x4da052c76fffffffff532853c95fffffffff4da59027647a351a86471ed16744722cf674,
0x449dcee6efffffffffffffffffffffffffff5526d3688ffffffffffffffffff532794295,
0xffffd2e77fffffffffffa8bfe97fffffffffffa5ffe7752a3d1e89479f1187747a30f877,
0xffa0bfe72fffffffffffffffffffffffffffffffffe89ffffffffffffffffffffffd4497,
0xffa63fe85fffffffffffa8ffe9afffffffffffa6bfe79fffffffffffa0ffe82fffffffff,
0xffa47fe74fffffffffffaabfe9bfffffffffffa6ffe88fffffffffffa93fe98fffffffff,
0xffffffe8bfffffffffffaa3fea1fffffffffffa7ffe7bfffffffffffa7ffe95fffffffff,
0xffa57fe74fffffffffffffffea6fffffffffffffffe8efffffffffffffffe9efffffffff,
0xffa7bfe8bfffffffffffaa3fe9ffffffffffffa87fe7bfffffffffffa7ffe91fffffffff,
0xffa5ffe77fffffffffffffffffffffffffffffa9bfe8efffffffffffffffffffffffffff,
0xffffffe8cfffffffffffaa7fea2fffffffffffa8bfe7cfffffffffffa8bfe97fffffffff,
0xffffd0472fffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffff,
0xffffd3479ffffffffffffffffffffffd4898ffffd3085ffffffffffffffffffffffd0682,
0xffffd2274ffffffffffffffffffffffd549bffffd3688ffffffffffffffffffffffd469a,
0xffffd3e7bffffffffffffffffffffffffe9effffffe8bffffffffffffffffffffffd3e95,
0xffffd2a74ffffffffffffffffffffffffea6ffffffe8effffffffffffffffffffffd50a1,
0xffffd427bfffffffffffffffffffffffffffffffd3c8bffffffffffffffffffffffd3e91,
0xffffd2e77fffffffffffffffffffffffffffffffd4c8effffffffffffffffffffffd509f,
0xffffd447cfffffffffffffffffffffffffffffffffe8cffffffffffffffffffffffd4497,
0xffffffe84fffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffd52a2,
0xffffffe86fffffffffffffffffffffffffffffffffe86fffffffffffffffffffffffffff,
0xffffffe86fffffffffffffffffffffffffffffffffe89fffffffffffffffffffffffffff,
0xffffffe8dfffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffff,
0xffffffe86fffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffff,
0xffffffe8dfffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffff,
0xffffffe89fffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffff,
0xffffffe8ffffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffff,
0x572b55aacfffffffffffffffffffffffffffffffffea5fffffffffffffffffffffffffff,
0x59ac562ad5bad96cb35aac964ae5a2c966b1592c162ad5a2cd64b1592c560ad57ab95cad,
0x5e2ed74b95c2dd6eb45bad168af5bad56cb25b2c966ae5bad96ab25b2cd64ae5a2c964b0,
0x63b1980bb66b3196c76531582bc64b218ec662b1180bb61b0982c060b017eba5f2f578bb,
0x5e2e976b96833d9ac966b2586be67b3998c86632184bd66b3194c565b1d82bc64b218ac4,
0x63b018cbb66b2d98c7653058abc61b0584c060afd80ba64b1d90c662b0188bb5f2f17abb,
0x69b49a4d1683359ec966b0d92be66b2998c565b058ebc67b319cc86630990bd64b1590c4,
0x6fb69b4d470b81c0df6f365b2d36eb6db8da6cb5db0d26eb71b6da6cb61aed26b355aad4,
0x5eaed76b97439dcee470b75bad673b95cce37036db8d573b99cae370371b6d57238dc6e2,
0x6130180ba67b3198c26732190bd64b158ec0643118cbb64b1d8ac06431988bb5f2f178ba,
0x6ab51a4d1683359ac367b2592be66b2996c1663158ebc66b2d94c16631d8abc61b0582bf,
0x6e369b0d273b99c0dc72b8db6d57238dbeda71b89b4d46eb71b2d86db69aed26b355a6d2,
0x6ab49a8d17439dc2dd73b91bad673b95c0db7338db8d570b81bcd97037db2d36eb6db2d7,
0x6e361b4d273b81ccdc72b6dc6d56eb65b8d86db5db4d27237dc6da71b69c4d46b34daad2,
0x75ba9d4e974385cedd73b75c8d670b79c0d970365bed373b81cadb73371c6d56eb65b6d7,
0x783b9dcea7a3cde6f0793bddeeb78bbde0ee77bb5dcea78bc1deee77bb9daea763add6ea,
0x7c3ddeef67abd1e8f17a3c5e2ec7a3c9e6ef79bbde0eb7a3cde4ef79bc1deeb78bbddeed,
0x7f3f1f8fa82c1209038140603007fbf5fcfc7ebedf8fa7fbf9fafc7ebf1f6fa7cbe1f0f7,
0xffc2fff0a84c2211078441e0f0682c0a090182406070082c1205018240e03007fbf5fafb,
0xffc4bff10ffc5fff16ffc57ff14ffc4fff12ffc47ff10ffc3fff0effc3bff0dffc33ff0b,
0xffffe170affc77ff1cffc73ff1bffc6bff19ffc67ff18ffc5fff15ffc5bff14ffc4fff11,
0xffffe2510ffffe2f16ffffe2b14ffffe1f0effffe1d0dffffe2712ffffe2310ffffe190b,
0xfffffff1effffe3b1cffffe391bffffe2f15ffffe2d14ffffe3519ffffe3318ffffe2711,
0xfffffff24fffffff23fffffff22fffffff21fffffff20fffffff21fffffff20fffffff1f,
0x8642e170afffffff29fffffff28fffffff27fffffff26fffffff27fffffff26fffffff25,
0x87c3a1d0dfffffffff8d4663318fffffffff89c462510fffffffff89c4a2310fffffffff,
0xffc7fff1efffffffff8ec72391bfffffffff8bc562d14fffffffff8bc5a2b14fffffffff,
0xffc87ff20fffffffffffc9fff26fffffffffffc97ff24fffffffffffc87ff20fffffffff,
0xffffe3f1efffffffffffca7ff28fffffffffffc9fff26fffffffffffc8fff22fffffffff,
0xffffe4320fffffffffffffe4f26fffffffffffffe4320fffffffffffffe4b24fffffffff,
0xfffffff2afffffffffffffe5328fffffffffffffe4722fffffffffffffe4f26fffffffff,
0xfffffff2bffffffffffffffff2cffffffffffffffff2bffffffffffffffff2bfffffffff,
0x803e9f4f6ffffffffffffffff2dffffffffffffffff2cffffffffffffffff2cfffffffff,
0x81bf1f8f78441208fe813f5faf883c0606fc80bedf8f783c0e02fc80bf1f6f78340200fa,
0x8a4421b0a84c160aff82bfdfef98440a08fd823f5fcf88441204fd823f9faf883c0602fb,
0x8b44a1d0bffffffffffffffffff8e4662d128ac461d0bffffffffffffffffff8dc622910,
0x8a436210affffffffffffffffff8ec6a2f138bc4e1f0cffffffffffffffffff8e4662b11,
0x8b43a250bffffffffffffffffffffffffffffffffffff8e45a33128ac3a230b8dc523110,
0x91482411effffffffffffffffffffffffffffffffffff8ec5e35138bc3e270c8e4563311,
0x91c86431fffffffffffffffffffffffffffffffffffffffffffffffffffffff9449a4d24,
0x8c442210affffffffffffffffffffffffffffffffffffffffffffffffffffff94c9e4f25,
0xfffffffff8ec5e2f0f8d44e270c8e4562d0e8cc46250b8e45a2b0e8cc4a230b8dc52290d,
0x93492411efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
0xfffffffffffffffffffffffffff94c9e472193c96431fffffffffffffffffff9449a4520,
0x93482491efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
0xfffffffffffffffffffffffffffffffffffffffffffff94c8e4f2193c864b1f9448a4d20,
0x964ae572afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff96cb2592b,
0x984be5f2efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
0x9acce672f9cce271359bcd269309b4d26b339a4ca672f9b4d669339a4ce652f98cc2612f,
0xffcf3ff3b9d4e673369ccda6d319ccde71349c4d26b309cce26f349c4d669309b4d26932,
0xffcffff3cffffffffffffffffffffd03ff3fffcfbff3cffffffffffffffffffffcf7ff3c,
0xffffe793bffffffffffffffffffffd07ff40ffd03ff3dffffffffffffffffffffd03ff3e,
0xffffe7f3cffffffffffffffffffffffffffffffffffffffffe813fffffe7d3cffffe7b3c,
0xfffffff42ffffffffffffffffffffffffffffffffffffffffe8340ffffe813dffffe813e,
0xfffffff43fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff43,
0x9ecf2793bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff44,
0xffffffffffffffffffa0d02813dfffffffffa04fa7f3cfffffffffa04fe7d3cfffffffff,
0xffd0fff42fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
0xffffffffffffffffffffffffffffffffffffffd13ff43fffffffffffffffffffffffffff,
0xffffe8742fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe8943fffffffff,
0xfffffff45fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
0xa451e8f46fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
0xa652a9547a853e9f4ca752e9748a6d2e994aa5d229547a6d32974aa5d2a9147a4d229147,
0xa5d2a9147a8d42a14da85369b49a853a9f4ba7d2e9948a853e9d4ba7d329748a6d2e9748,
0xaad52994aac55ead55a853e9b4bab556ab54a7d32994aa9d4a9b4ca6d329348a6d32974a,
0xa5d229547add6ab156ac55aa74dad566af55abd56a54cac55ea14fab5569b4bab5569f4c,
0xaad32a94aac55aaf55a85369f4ba9d36a54ca6d269948ab556ab54a7d32994aa6d2e994a,
0xa752e9748add62b556ac54ead4dac542af4fab536ab4bad55eb355abd4aab4cab53eab4c,
0xacd56ab4cadd6ab559a8d42a14eac55aaf55a85369f4bac55ead55a853e9b4ba853e9f4c,
0xa652a9547af576bb5aadd62b150aed6ab957ad55aaf4faed72b557ad55ead4fad55eaf52,
0xa95329948ad55eaf52acd56ab4cab53eab4caad32a94aab5569f4caad52994aa6d2e9748,
0xa7d329748add62b153ad55aad4dac542ad4dabd3eab4bac55aa14dabd569f4ba9d369b49,
0xabd569f4baed72b557ad55ead4fad55eb355abd4aab4cac55ea14fab5569b4ba853e9d4b,
0xa7d2e9948af576b758aed6ab150aed6ab556ae55eaf4fadd6aa350ad566a14eac55aa14d,
0xabd3eab4baed6ab957ad55aaf4fac542af4fab536ab4bad566af55abd56a54ca853a9f4b,
0xa85369b49af56ebb58aed62b550add46b550ad542b34eaed6ab556ae55eaf4fac542ad4d,
0xad55aad4daf576bb5aadd62b150add62b556ac54ead4dadd6ab156ac55aa74da8d42a14d,
0xb1586c360afd7abd5baf56eb751af56ebb58aed62b550af576b758aed6ab150add62b153,
0xb3d96cd61b5daad368b4da2cf66b4da2cf66b3d9acb61b258ec762b1d8ac561b1d8ac561,
0xb459acd61b8dc2e16fb75b6db68b75b6db68b659ecf62b5da6d568b4d9ed166b4d9ed166,
0xb6d9ed162b8dc2dd6db85bedb68b75b6d967b6da2cf62b5da6d367b55a2d166b4d9ecf65,
0xb459acd61ba5cee770b9dc2e16ab95badd69b75a6d363b8dbae16db85b6df68b75b2db67,
0xb6d9ed162b8dc2dd6db75b6d967b85bedb68b6da2cf62b5da6d367b4d9ecf65b55a2d166,
0xb7da2d162ba5cee770b95badd69b9dc2e16ab75a6d363b8dbae16db75b2db67b85b6df68,
0xb85a6d563ba5cee56eb9dc2dd69b9dc2dd69b85aad363b8dbadd6cb85b6db67b85b6db67,
0xbc5deef76badd2e971ba5c6e36bba5c6e36bb8daed764ba5cae76eb9dbae169b9dbae169,
0xffffef777ffdf7ff7cffdf3ff7bffdf3ff7bffdefff77bd5e6f378bcde2f177bcde2f177,
0xbe5eef777fffffff7efffffff7cfffffff7cfffffff78ffffefb7cffffef97bffffef97b,
0xffffef978fffffffffffdfbff7cfffffffffffdf3ff78fffffffffbedf2f97bfffffffff,
0xbe5eef777ffffffffffffffff7dffffffffffffffff79fffffffffffffefd7cfffffffff,
0xffffef978ffffffffffffffffffffdfbff7cffdf3ff78ffffffffffffffffffbedf2f97b,
0xbf5f2f978fffffffffffffffffffffffff7dfffffff79ffffffffffffffffffffffefd7c,
0xffffefb79fffffffffffffffffffffffffffffdf7ff79fffffffffffffffffffffffffff,
0xc0e03017fffffffffffffffffffffffffffffffffff7afffffffffffffffffffffffffff,
0xc36130b80c56271187c461f0d85c461f0d85c36170980c1e0b0581c16070380c16070380,
0xc3e170b80c863f1f8ec6e331987c6e331987c5e1b0d81c56231387c461b0f85c461b0f85,
0xc661b0f81c863f1b8cc7e3b1987c6e331786c661f0d81c56231186c4e1f0f85c461b0d84,
0xc3e170b80c9e4b258fc963f1f89c8e371b88c6e231182c86371f8cc7e331d87c6e2f1986,
0xc661b0f81c863f1b8cc6e331786c7e3b1987c661f0d81c56231186c461b0d84c4e1f0f85,
0xc761f0f81c9e4b258fc8e371b88c963f1f89c6e231182c86371f8cc6e2f1986c7e331d87,
0xc7e231382c9e4b238dc963f1b88c963f1b88c7e271182c86371b8bc7e331986c7e331986,
0xcbe5b2d95ca64f2790c9e43218ac9e43218ac862b1583c9e47258dc96371f88c96371f88,
0x19bcd6673398cce633197cce633197cc65f2f96cce633197cc65f2f96cc65f2f96
]
end Sparse128

namespace Sparse128

def field (z off span : Nat) : Nat := (z >>> off) &&& (2^span - 1)
def packedEntry (tab : Array Nat) (k width : Nat) : Nat :=
  field (tab[k/32]?.getD 0) ((k%32)*width) width

def colorTemplate (j : ℕ) : ℕ :=
  let k := packedEntry colorKeys j 12
  let v := packedEntry colorSkeletons (k >>> 3) 104
  field v 0 23 ||| (packedEntry colorSwaps (k%8) 9 <<< 23) ||| (v >>> 23 <<< 32)

def colorWord : List (Fin 3) → Nat
  | [] => 0
  | c::cs => 1+c.val+3*colorWord cs

def colorList (shape : Nat) : List (Fin 3) :=
  List.replicate (field shape 0 3) 0 ++ List.replicate (field shape 3 3) 1 ++
    List.replicate (field shape 6 3) 2

def spreadMask (dense n gather : Nat) : Nat :=
  (List.range n).foldl (fun u i =>
    if dense.testBit i then u ||| (1 <<< (field gather (4*i) 4)) else u) 0

/-- 0..7996: first order by n, then by a, then b, where a≥ b≥ c≥ 0;
within each block compress the intercolor edges by increasing triangular bit. -/
def decodeDense (idx : Nat) : Pattern :=
  let sid := ((List.range 23).reverse.find? fun i =>
    field (packedEntry shapeTemplates i 74) 13 13 ≤ idx).getD 0
  let sh := packedEntry shapeTemplates sid 74
  ⟨colorList sh, spreadMask (idx - field sh 13 13) (field sh 9 4) (sh >>> 26)⟩

variable {V : Type} [Fintype V] (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
  (hproper : ∀ u v, adj u v → color u ≠ color v)
  (hfree : ∀ u v z, adj u v → adj u z → adj v z → False)

end Sparse128

namespace Sparse128

/-- Additive sparse expressions. Sorting can use any computable comparison;
its only needed correctness property below is preservation of the multiset. -/
abbrev Lin (α : Type) := List (α × ℤ)
def linVal (x : α → ℚ) (e : Lin α) : ℚ := (e.map (fun p => (p.2:ℚ)*x p.1)).sum
@[simp] theorem linVal_nil (x : α → ℚ) : linVal x [] = 0 := rfl
@[simp] theorem linVal_cons (x : α → ℚ) (v : α×ℤ) (e : Lin α) :
    linVal x (v::e) = (v.2:ℚ)*x v.1 + linVal x e := rfl
@[simp] theorem linVal_append (x : α → ℚ) (e q : Lin α) :
    linVal x (e++q) = linVal x e + linVal x q := by simp [linVal]
def joinFirst [DecidableEq α] (v : α×ℤ) : Lin α → Lin α
  | [] => if v.2 = 0 then [] else [v]
  | u::us => if v.1 = u.1 then let k := v.2+u.2
                               if k = 0 then us else (u.1,k)::us
               else if v.2=0 then u::us else v::u::us

theorem linVal_joinFirst [DecidableEq α] (x : α → ℚ) (v : α×ℤ) (e : Lin α) :
    linVal x (joinFirst v e) = (v.2:ℚ)*x v.1 + linVal x e := by
  rcases v with ⟨i,k⟩
  cases e with
  | nil => by_cases h : k=0 <;> simp [joinFirst,h]
  | cons u us =>
    rcases u with ⟨j,l⟩
    by_cases h : i=j
    · subst j
      by_cases hl : k+l=0
      · have hk : k = -l := by omega
        simp [joinFirst,hk]
      · simp [joinFirst,hl,add_mul]; ring
    · by_cases hk : k=0 <;> simp [joinFirst,h,hk]

def compress [DecidableEq α] (lt : α → α → Bool) (e : Lin α) : Lin α :=
  (e.mergeSort (fun x y => lt x.1 y.1)).foldr joinFirst []

end Sparse128

namespace Sparse128.Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def colorTable : Array (List (Fin 3)) := #[[],[0],[0,0],[0,0,0],[0,0,0,0,1],[0,0,0,1],[0,0,0,1,1],[0,0,0,1,2],[0,0,1],[0,0,1,1],[0,0,1,1,2],[0,0,1,1,2,2],[0,0,1,2],[0,1],[0,1,2],[0,1,2,2],[0,2],[1],[1,1],[1,1,2],[1,1,2,2],[1,2],[1,2,2],[1,2,2,2],[2],[2,2]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def patternTable : Array ℕ := #[0,32768,32772,32784,32800,32816,32832,32896,32960,33024,33088,33152,33280,33344,33408,33472,33536,33600,33664,65536,65556,98304,131584,131840,131968,132032,163840,163872,163888,163896,196864,196880,196896,196992,197000,197024,197032,197040,197056,197088,197104,197112,229632,229648,229664,229760,229768,229792,229800,229808,229824,229856,229872,229880,229888,230144,230160,230272,230280,230336,262144,262146,262148,262150,294912,294928,294930,294936,294940,294942,327696,327698,327704,327708,327710,328192,328196,328198,328208,328210,328212,328214,328216,328220,328222,328320,328322,328328,328330,328332,328334,328448,328464,328466,328468,328472,328476,328478,328576,328584,328586,328640,360534,361756,393232,393234,393236,393240,393244,393246,393248,393264,393266,393272,425984,425985,425996,426016,426020,426024,426028,426032,426040,458752,458753,458754,458755,458756,458757,458758,491520,491521,491522,491523,491526,491530,491531,491532,491533,491534,491550,524300,524308,524316,524320,524324,524328,524332,524336,524344,557060,557062,557064,557072,557080,557088,557096,557120,557184,557312,557376,557440,557568,557632,557696,557824,557888,557952,589834,589854,622598,655360,655362,655366,655372,655374,655390,688129,688142,688146,688154,688156,688160,688168,688176,688178,720899,753664,753665,753667,753675,786434,786438,786440,786448,786456,786464,786472,786480,786488,786496,786560,786624,819210,819212,819220,819222,819230]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def probeValues : Array ℕ := #[0,91672479,115403915,150900233,609814729,654918734,905594000,976228055,1204725715,1561658058,1568679235,1584376005,2046627177,2048800468,2224783932,2642627965,2648164110,2682574535,2726039113,2738592077,2743538531,2761069074,2873963374,3145658344,3195044440,3242866343,3289600620,3649458295,4131387351,4525962983,4541178074,4549199299,4740364082,4746595660,5000000000,5152438005,5154159401,5154414544,5188749962,5198978665,7091343343,7223331112,7611961140,8038059218,8767772641,8771293879,8772314584,8817787954,8826458318,9501193318,9873809509,10000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def probeTypes : Array ℕ := #[0,1088,1216,1920,3264,3,1795,3267,6,1734,3270,9,3273,12,1484,2700,3276,15,18,1042,1170,2066,2514,3282,24,920,1368,1432,2008,3160,3288,27,3291,30,222,286,1310,1566,1886,2142,2462,3294,33,3297,36,484,548,676,2660,2980,3236,3300,39,42,1642,3306,1,129,2177,3265,4,3268,71,3271,13,845,2829,3277,16,595,2387,3283,25,409,793,1689,2585,2905,3289,28,3292,31,735,2335,37,357,2277,2789,3301,40,43,1003,2,3266,5,3077,3269,8,3016,3272,11,3275]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rt (i : ℕ) : Pattern :=
 let a:=patternTable[i]?.getD 0
 ⟨colorTable[a >>> 15]?.getD [], a%32768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def pt (i : ℕ) : Probe :=
 let a:=probeTypes[i]?.getD 0
 ⟨⟨(a%64)%3, Nat.mod_lt _ (by decide)⟩,(a%64)/3,((probeValues[a >>> 6]?.getD 0):ℚ)/10000000000⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fv (q : List Pattern) (v : List Int) : List (Pattern × ℚ) := List.zipWith (fun h z => (h, (z:ℚ)/10000000)) q v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Array (ℤ × Row) := #[
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(723917,.addMarg (rt 0)),
(985063,.profile (rt 0) [pt 4,pt 58,pt 92] (1000000/10000000000)),
(723917,.addMarg (rt 1)),
(6962379117,.addMarg (rt 115)),
(-7294288718,.addMarg (rt 114)),
(-1125630064,.addMarg (rt 19)),
(-13352552300,.addMarg (rt 129)),
(7831858665,.addMarg (rt 127)),
(-95661958,.addMarg (rt 123)),
(-4393671874,.addMarg (rt 63)),
(18406170893,.addMarg (rt 62)),
(-2665620951,.addMarg (rt 60)),
(44138877120,.addMarg (rt 113)),
(29605866261,.addMarg (rt 112)),
(-53488570826,.addMarg (rt 111)),
(1069077339,.addMarg (rt 110)),
(41370824261,.addMarg (rt 109)),
(-23769500998,.addMarg (rt 108)),
(3664279909,.addMarg (rt 107)),
(-34992777196,.addMarg (rt 106)),
(-31774350055,.addMarg (rt 105)),
(1457486162,.addMarg (rt 104)),
(9426383241,.square (rt 124) (fv [(rt 0),(rt 193),(rt 152)] [-4650746,6444421,6069596]) none),
(11890216011,.square (rt 60) (fv [(rt 154),(rt 199),(rt 193),(rt 153)] [-4836516,8034678,-2678290,2208808]) none),
(-1164401053,.addMarg (rt 69)),
(22188608606,.addMarg (rt 68)),
(6639480252,.addMarg (rt 67)),
(-24893182326,.addMarg (rt 66)),
(7784200028,.addMarg (rt 65)),
(3346281796,.square (rt 19) (fv [(rt 151),(rt 192),(rt 191),(rt 150)] [-6059480,6059480,-3644544,3644544]) (some (1,0))),
(-8363873401,.addMarg (rt 29)),
(4482331471,.addMarg (rt 28)),
(-4289358610,.addMarg (rt 27)),
(10944764530,.host (rt 102)),
(124447020054,.host (rt 103)),
(11578167058,.square (rt 172) (fv [(rt 13),(rt 16),(rt 18),(rt 6)] [-5193298,-5425096,5774285,3202439]) none),
(6879028314,.square (rt 171) (fv [(rt 10),(rt 16),(rt 17),(rt 7)] [2302362,4518822,-8599927,-566243]) none),
(17025443426,.mass (rt 76) 2 true),
(2411600759,.mass (rt 73) 2 true),
(583398045,.mass (rt 70) 2 false),
(7884175882,.square (rt 131) (fv [(rt 159),(rt 162)] [-7071068,7071068]) none),
(18781907109,.square (rt 136) (fv [(rt 7),(rt 16),(rt 18)] [-1946802,-3098587,9306381]) none),
(9460756947,.square (rt 130) (fv [(rt 157),(rt 160),(rt 163)] [-6277025,5504496,5504496]) none),
(134273138644,.square (rt 133) (fv [(rt 11),(rt 16),(rt 18)] [-999629,-5277510,8434965]) none),
(29913661656,.mass (rt 92) 0 true),
(2344660020,.mass (rt 91) 0 true),
(3078077935,.mass (rt 81) 1 true),
(9532603305,.square (rt 130) (fv [(rt 163),(rt 12),(rt 14)] [-4349589,-2555172,8634360]) none),
(13559629275,.square (rt 131) (fv [(rt 160),(rt 9),(rt 11)] [4801183,-6154423,6250738]) none),
(6066916279,.square (rt 115) (fv [(rt 147),(rt 184),(rt 182)] [-8198075,-4540464,3489377]) none),
(14542950621,.square (rt 132) (fv [(rt 162),(rt 163),(rt 14)] [2891038,-8898197,3530438]) none),
(144361624431,.square (rt 135) (fv [(rt 157),(rt 9),(rt 18)] [-2533898,-2247225,9409003]) none),
(84156090728,.square (rt 133) (fv [(rt 165),(rt 14),(rt 18)] [-4789811,-1725767,8606942]) none),
(67722148347,.square (rt 133) (fv [(rt 165),(rt 9),(rt 18)] [-5268427,-774958,8464226]) none),
(190670897222,.square (rt 132) (fv [(rt 163),(rt 16),(rt 18)] [-1184078,-5123826,8505549]) none),
(3805456140,.square (rt 131) (fv [(rt 165),(rt 9),(rt 16)] [-6227786,-1157127,7737941]) none),
(78647924,.square (rt 131) (fv [(rt 159),(rt 11),(rt 14),(rt 162)] [-4626465,5347506,-5347506,4626465]) none),
(103415128892,.square (rt 134) (fv [(rt 165),(rt 9),(rt 16),(rt 163)] [5669848,2588505,-6537836,-4290591]) none),
(36486990688,.square (rt 132) (fv [(rt 157),(rt 162),(rt 14),(rt 159)] [-4376518,4189235,6847754,-4050268]) none),
(52435701329,.square (rt 135) (fv [(rt 165),(rt 9),(rt 16),(rt 7)] [-6131333,-3855014,5772876,3770879]) none),
(86489142930,.square (rt 139) (fv [(rt 162),(rt 165),(rt 16),(rt 12)] [3173310,-6705107,6156937,-2657775]) none),
(45289571350,.square (rt 137) (fv [(rt 162),(rt 165),(rt 9),(rt 16)] [-4649211,5327742,4649211,-5327742]) none),
(48612714040,.square (rt 134) (fv [(rt 163),(rt 165),(rt 16),(rt 14)] [-3874984,5914769,-5914769,3874984]) none),
(16551003333,.square (rt 131) (fv [(rt 157),(rt 166),(rt 18),(rt 7)] [-2693014,6538171,-6538171,2693014]) none),
(81170441251,.square (rt 138) (fv [(rt 159),(rt 165),(rt 16),(rt 14)] [2298857,-6733388,5954551,-3730961]) none),
(45384751823,.square (rt 140) (fv [(rt 165),(rt 7),(rt 16),(rt 157)] [-6490364,2806274,6490364,-2806274]) none),
(36898220517,.square (rt 131) (fv [(rt 159),(rt 7),(rt 14),(rt 160)] [-4790024,5173772,-5879239,3965136]) none),
(14021980171,.square (rt 133) (fv [(rt 157),(rt 163),(rt 14),(rt 7)] [6491894,-7291524,-1480254,-1580454]) none),
(246855375807,.square (rt 139) (fv [(rt 159),(rt 165),(rt 12),(rt 16)] [-4982463,6774952,3680573,-3965913]) none),
(10587090772,.square (rt 132) (fv [(rt 163),(rt 7),(rt 14),(rt 157)] [-6502009,4454519,-5712132,2291873]) none),
(41799323225,.square (rt 132) (fv [(rt 159),(rt 163),(rt 9),(rt 12)] [-3244979,8454211,-3572138,2288288]) none),
(164780504651,.square (rt 131) (fv [(rt 166),(rt 14),(rt 18),(rt 160)] [-6569942,-2614549,6569942,2614549]) none),
(19622356424,.square (rt 130) (fv [(rt 159),(rt 166),(rt 18),(rt 12)] [-1944783,6798369,-6798369,1944783]) none),
(50908664637,.square (rt 114) (fv [(rt 147),(rt 144),(rt 180),(rt 185)] [-7803740,1310906,-4608845,4017674]) none),
(18650301157,.square (rt 114) (fv [(rt 0),(rt 144),(rt 182)] [-4672282,6251791,6251791]) none),
(8610251817,.addMarg (rt 101)),
(-103663831878,.addMarg (rt 100)),
(28640764016,.addMarg (rt 99)),
(4281987959,.addMarg (rt 98)),
(15295327501,.addMarg (rt 97)),
(-169044987622,.addMarg (rt 96)),
(58735579801,.addMarg (rt 95)),
(3115785139,.addMarg (rt 94)),
(2777425705,.addMarg (rt 93)),
(-5857186573,.addMarg (rt 92)),
(3806332610,.addMarg (rt 91)),
(-64771664749,.addMarg (rt 90)),
(-17641981324,.addMarg (rt 89)),
(6174799477,.addMarg (rt 88)),
(5763691348,.addMarg (rt 87)),
(-18409629845,.addMarg (rt 86)),
(9617888542,.addMarg (rt 85)),
(17639770520,.addMarg (rt 84)),
(3420812373,.addMarg (rt 83)),
(25939849933,.addMarg (rt 82)),
(20492092524,.addMarg (rt 81)),
(9219426633,.addMarg (rt 80)),
(17394239133,.addMarg (rt 79)),
(2896461764,.addMarg (rt 78)),
(13517897977,.addMarg (rt 77)),
(-5187385162,.addMarg (rt 76)),
(173418313,.addMarg (rt 75)),
(-14040249479,.addMarg (rt 74)),
(15836675581,.addMarg (rt 73)),
(-9055012147,.addMarg (rt 72)),
(-4053501218,.addMarg (rt 71)),
(3230875963,.addMarg (rt 70)),
(7354107605,.union2 (rt 99) 4 2),
(140787045845,.union2 (rt 96) 2 1),
(38937301292,.union2 (rt 96) 3 1),
(42421597690,.union2 (rt 95) 3 0),
(15659613133,.union2 (rt 95) 4 3),
(12761226993,.union2 (rt 94) 2 1),
(54685188579,.union2 (rt 94) 4 2),
(28303843514,.union2 (rt 93) 4 2),
(100923502266,.union2 (rt 92) 4 2),
(11160583355,.union2 (rt 91) 4 2),
(10728491050,.union2 (rt 90) 2 1),
(13034533578,.union2 (rt 88) 2 0),
(58546390141,.union2 (rt 88) 3 0),
(8522289671,.union2 (rt 86) 2 0),
(27100536332,.union2 (rt 86) 4 1),
(30990410221,.union2 (rt 85) 4 1),
(23553836526,.union2 (rt 84) 2 0),
(156806464231,.union2 (rt 84) 3 0),
(43057352187,.union2 (rt 83) 2 1),
(86746041379,.union2 (rt 83) 3 0),
(29924931235,.union2 (rt 83) 3 1),
(85143732918,.union2 (rt 81) 2 0),
(111957639379,.union2 (rt 81) 2 1),
(3174700619,.union2 (rt 81) 4 3),
(37281202077,.union2 (rt 80) 3 1),
(2383266946,.union2 (rt 80) 4 3),
(982363944,.union2 (rt 79) 2 0),
(27585887336,.union2 (rt 76) 4 3),
(3971595365,.union2 (rt 75) 4 3),
(16154532420,.union2 (rt 74) 2 0),
(33820329716,.union2 (rt 73) 2 1),
(33828965881,.union2 (rt 73) 3 1),
(61300097,.union2 (rt 72) 3 0),
(11361470369,.union2 (rt 71) 2 0),
(8047233059,.square (rt 63) (fv [(rt 196),(rt 193)] [-7338626,6792979]) (some (2,0))),
(38223834387,.square (rt 63) (fv [(rt 196),(rt 195)] [6636754,-7480207]) (some (2,0))),
(6066203291,.square (rt 131) (fv [(rt 0),(rt 160),(rt 11)] [-2818031,6784493,6784493]) none),
(2576747472,.square (rt 132) (fv [(rt 0),(rt 159),(rt 9)] [-4578808,7054382,5410195]) none),
(62559399566,.square (rt 133) (fv [(rt 0),(rt 162),(rt 12)] [-4640203,5835653,6664358]) none),
(70385245160,.square (rt 135) (fv [(rt 0),(rt 159),(rt 9)] [-4511054,7430497,4943491]) none),
(56579564567,.square (rt 132) (fv [(rt 0),(rt 163),(rt 12),(rt 14)] [2127899,-7847433,-3889656,4331329]) none),
(19215026611,.square (rt 134) (fv [(rt 0),(rt 162),(rt 14),(rt 163)] [-2407279,5474478,6470932,-4728862]) none),
(65315662791,.square (rt 63) (fv [(rt 0),(rt 193)] [4615973,-8870896]) (some (2,0))),
(689913236,.square (rt 62) (fv [(rt 0),(rt 194)] [4237858,-9057624]) (some (2,1))),
(11539915420,.square (rt 62) (fv [(rt 0),(rt 196)] [4858426,-8740463]) (some (2,1))),
(16660108935,.square (rt 62) (fv [(rt 0),(rt 195),(rt 194)] [-3159727,7782429,5426778]) (some (2,1))),
(8827312932,.square (rt 62) (fv [(rt 0),(rt 196),(rt 195)] [-3338969,4898222,8053490]) (some (2,1))),
(11204266760,.square (rt 115) (fv [(rt 119),(rt 117),(rt 183)] [-8190726,4463267,-3604340]) none),
(5422170308,.square (rt 114) (fv [(rt 119),(rt 117),(rt 143)] [5741435,-3705332,7301125]) none),
(678275055,.square (rt 189) (fv [(rt 165),(rt 167),(rt 16)] [-6702185,6090730,4240721]) none),
(231423792063,.square (rt 188) (fv [(rt 165),(rt 13),(rt 17),(rt 159)] [4532430,4212484,-7614145,-1933096]) none),
(11292736514,.square (rt 189) (fv [(rt 161),(rt 164),(rt 167),(rt 13)] [-3009217,-2935725,8625547,2815327]) none),
(41182746860,.square (rt 187) (fv [(rt 164),(rt 13),(rt 15),(rt 158)] [4739001,3765400,-7768700,-1735204]) none),
(57645922217,.square (rt 114) (fv [(rt 120),(rt 118),(rt 143),(rt 145)] [-5371394,6063214,-5595688,-1753238]) none),
(37558781453,.square (rt 189) (fv [(rt 164),(rt 165),(rt 14),(rt 16)] [5554233,-5554233,-4376128,4376128]) none),
(4942872304,.density (rt 64) true),
(10603383093,.square (rt 114) (fv [(rt 192),(rt 120),(rt 117),(rt 144)] [3438428,7796591,-4819675,2039880]) none),
(24325608929,.harmonic (rt 19) 0 2 (245/1000)),
(9150749435,.square (rt 115) (fv [(rt 117),(rt 141),(rt 179)] [-4642821,6262756,6262756]) none),
(61754119110,.square (rt 115) (fv [(rt 147),(rt 144),(rt 185),(rt 117)] [-4115287,5139358,-7021073,-2712185]) none),
(23182016770,.square (rt 114) (fv [(rt 118),(rt 117),(rt 149),(rt 185)] [-5516332,3813336,-6106485,-4211816]) none),
(157429663,.square (rt 115) (fv [(rt 120),(rt 141),(rt 179),(rt 117)] [6322632,-5199821,-5199821,2438862]) none),
(42744243788,.square (rt 114) (fv [(rt 207),(rt 206),(rt 205)] [-7142180,6840705,-1481223]) none),
(67419445218,.square (rt 137) (fv [(rt 200),(rt 201),(rt 202)] [-2504205,-2504205,9351893]) none),
(32811353504,.square (rt 137) (fv [(rt 0),(rt 202)] [2073669,-9782632]) none),
(6296673707,.square (rt 133) (fv [(rt 200),(rt 12)] [-7110129,7031790]) none),
(41258809942,.square (rt 130) (fv [(rt 202),(rt 16),(rt 18)] [-1625955,-4518051,8771744]) none),
(10614239615,.square (rt 130) (fv [(rt 157),(rt 165),(rt 166),(rt 202)] [663607,3971323,-9086669,1104838]) none),
(55452496539,.square (rt 132) (fv [(rt 201),(rt 202),(rt 12),(rt 11)] [-3902081,8341865,-2489060,2998606]) none),
(27679612182,.square (rt 137) (fv [(rt 200),(rt 202),(rt 157),(rt 160)] [-2445440,7443136,-4388403,4400168]) none),
(22296567372,.addMarg (rt 59)),
(17245841739,.addMarg (rt 58)),
(7427307343,.addMarg (rt 57)),
(-4483198160,.addMarg (rt 56)),
(6079032425,.addMarg (rt 55)),
(-129445958,.addMarg (rt 54)),
(57589564298,.addMarg (rt 53)),
(-99497302224,.addMarg (rt 52)),
(59894332623,.addMarg (rt 51)),
(-15210656260,.addMarg (rt 50)),
(-2483830733,.addMarg (rt 49)),
(-4836523690,.addMarg (rt 48)),
(16607687056,.addMarg (rt 47)),
(20484028445,.addMarg (rt 46)),
(3529105633,.addMarg (rt 45)),
(931259379,.addMarg (rt 44)),
(-10605113891,.addMarg (rt 43)),
(-118169316,.addMarg (rt 42)),
(22374800157,.union2 (rt 56) 3 1),
(18740673820,.union2 (rt 55) 4 2),
(1844036770,.union2 (rt 54) 4 3),
(13805128888,.union2 (rt 48) 3 0),
(80223627821,.union2 (rt 48) 3 2),
(25610025027,.union2 (rt 47) 3 2),
(95712129353,.union2 (rt 47) 4 2),
(3537608367,.union2 (rt 46) 4 1),
(9037642475,.union2 (rt 45) 4 1),
(21138957933,.union2 (rt 44) 3 2),
(7132660100,.union2 (rt 43) 3 1),
(3405530817,.union2 (rt 42) 4 2),
(33867260784,.square (rt 127) (fv [(rt 4),(rt 3)] [-7071068,7071068]) (some (2,1))),
(348993190356,.square (rt 129) (fv [(rt 195),(rt 193)] [-8314446,5556077]) (some (2,0))),
(896246087,.square (rt 130) (fv [(rt 0),(rt 202),(rt 157)] [-3779984,7124507,5912117]) none),
(8190824574,.square (rt 130) (fv [(rt 0),(rt 200),(rt 163)] [-3828091,6618482,6445263]) none),
(12460440932,.square (rt 132) (fv [(rt 0),(rt 200),(rt 157)] [-4628713,5423520,7011451]) none),
(33975493267,.square (rt 135) (fv [(rt 0),(rt 201),(rt 7)] [-4626042,6313689,6223910]) none),
(20442420802,.square (rt 131) (fv [(rt 0),(rt 200),(rt 157)] [-4629625,6589972,5927802]) none),
(68896124258,.square (rt 133) (fv [(rt 0),(rt 201),(rt 7)] [-4660351,6431279,6076165]) none),
(88921458006,.square (rt 132) (fv [(rt 0),(rt 202),(rt 11)] [-2656252,8966001,3543325]) none),
(9644251365,.square (rt 130) (fv [(rt 0),(rt 202),(rt 157)] [-3386162,8349325,4338511]) none),
(177277405786,.square (rt 139) (fv [(rt 0),(rt 201),(rt 7)] [-4650571,5692956,6779561]) none),
(27741155218,.square (rt 139) (fv [(rt 0),(rt 202),(rt 14)] [-2803821,5195525,8071252]) none),
(61228145040,.square (rt 135) (fv [(rt 0),(rt 200),(rt 157),(rt 201)] [-5298329,4607384,6099218,3674135]) none),
(8158543910,.square (rt 130) (fv [(rt 0),(rt 202),(rt 157),(rt 159)] [-2520786,8265569,4460458,-2330304]) none),
(122885272187,.square (rt 136) (fv [(rt 0),(rt 201),(rt 7),(rt 200)] [-5097469,6410570,5450800,1791419]) none),
(6792153765,.harmonic (rt 115) 2 2 (270/1000)),
(66929158600,.harmonic (rt 114) 2 2 (270/1000)),
(18434368845,.square (rt 127) (fv [(rt 0),(rt 195)] [2533602,-9673720]) (some (2,1))),
(277180441,.square (rt 133) (fv [(rt 200),(rt 162),(rt 12)] [-8174091,3399928,4650240]) none),
(99294925220,.square (rt 135) (fv [(rt 202),(rt 157),(rt 18)] [-3667460,-2669632,8911947]) none),
(42798686668,.square (rt 137) (fv [(rt 202),(rt 162),(rt 16)] [-6870711,3255431,6495806]) none),
(94946384369,.square (rt 138) (fv [(rt 201),(rt 162),(rt 12),(rt 7)] [-5707244,5021290,4904166,-4261828]) none),
(18291318347,.square (rt 132) (fv [(rt 165),(rt 12),(rt 18),(rt 200)] [5389974,3510521,-7026231,-3042450]) none),
(60793010613,.square (rt 132) (fv [(rt 200),(rt 202),(rt 163),(rt 11)] [-2848509,6876908,-5612181,3619053]) none),
(7577823684,.square (rt 115) (fv [(rt 148),(rt 205),(rt 203),(rt 183)] [5121145,-4875845,-4875845,5121145]) none),
(2406730903,.square (rt 130) (fv [(rt 200),(rt 201),(rt 11),(rt 163)] [-5609782,5609782,4304689,-4304689]) none),
(89829183261,.square (rt 135) (fv [(rt 202),(rt 12),(rt 14),(rt 159)] [-4925431,3982363,-7230942,2755792]) none),
(18335288150,.square (rt 133) (fv [(rt 157),(rt 163),(rt 7),(rt 201)] [7627943,-5552223,-2553811,-2113138]) none),
(20008149222,.square (rt 137) (fv [(rt 200),(rt 160),(rt 165),(rt 9)] [-3434485,2471272,8934792,1505531]) none),
(177043441844,.square (rt 136) (fv [(rt 165),(rt 12),(rt 18),(rt 201)] [3907160,3329982,-8263017,-2316868]) none),
(17368042633,.square (rt 132) (fv [(rt 202),(rt 159),(rt 12),(rt 11)] [-8131835,3156055,3569011,-3342864]) none),
(6951353247,.square (rt 133) (fv [(rt 200),(rt 159),(rt 12),(rt 11)] [-8400561,2816038,3725866,2760151]) none),
(17076030402,.square (rt 132) (fv [(rt 202),(rt 159),(rt 9),(rt 7)] [7719640,-5184676,-2330397,2845266]) none),
(32642034864,.square (rt 133) (fv [(rt 201),(rt 157),(rt 163),(rt 11)] [-4475406,7555006,-4401270,-1876550]) none),
(3331681232,.square (rt 114) (fv [(rt 147),(rt 183),(rt 207),(rt 143)] [-6718921,4851573,-4970743,-2571003]) none),
(31958671420,.square (rt 139) (fv [(rt 202),(rt 157),(rt 165),(rt 9)] [5337975,2971861,-7444388,-2693538]) none),
(24810199579,.square (rt 135) (fv [(rt 201),(rt 157),(rt 18),(rt 16)] [2648796,4879314,-7158780,-4234152]) none),
(63846883881,.square (rt 131) (fv [(rt 201),(rt 166),(rt 18),(rt 9)] [1860919,-6641570,7000713,-1848390]) none),
(8566436978,.profile (rt 140) [pt 3,pt 10,pt 13,pt 24,pt 44,pt 59,pt 61,pt 66,pt 77,pt 84,pt 92,pt 94,pt 99,pt 101] (762464116/10000000000)),
(7024171545,.profile (rt 139) [pt 4,pt 8,pt 16,pt 30,pt 33,pt 51,pt 56,pt 60,pt 67,pt 72,pt 84,pt 93,pt 96,pt 97,pt 100] (1086647530/10000000000)),
(10941586717,.profile (rt 138) [pt 0,pt 8,pt 13,pt 24,pt 41,pt 44,pt 59,pt 60,pt 67,pt 68,pt 78,pt 88,pt 93,pt 94,pt 99] (686546157/10000000000)),
(11732639838,.profile (rt 139) [pt 0,pt 8,pt 16,pt 24,pt 33,pt 51,pt 56,pt 60,pt 67,pt 72,pt 88,pt 93,pt 96,pt 99,pt 100] (646740664/10000000000)),
(4089702163,.profile (rt 138) [pt 0,pt 10,pt 13,pt 24,pt 41,pt 44,pt 59,pt 61,pt 67,pt 68,pt 78,pt 88,pt 92,pt 94,pt 99] (686546157/10000000000)),
(5004180906,.profile (rt 139) [pt 4,pt 10,pt 15,pt 29,pt 41,pt 44,pt 56,pt 61,pt 64,pt 72,pt 84,pt 92,pt 96,pt 97,pt 101] (715799472/10000000000)),
(3011418698,.profile (rt 134) [pt 0,pt 8,pt 16,pt 24,pt 33,pt 44,pt 59,pt 60,pt 67,pt 75,pt 79,pt 88,pt 93,pt 94,pt 99,pt 100] (880828155/10000000000)),
(17300947830,.profile (rt 136) [pt 4,pt 10,pt 16,pt 21,pt 30,pt 39,pt 49,pt 53,pt 56,pt 61,pt 64,pt 72,pt 84,pt 92,pt 96,pt 97] (619887913/10000000000)),
(2061668129,.profile (rt 139) [pt 0,pt 8,pt 14,pt 25,pt 34,pt 51,pt 59,pt 60,pt 67,pt 78,pt 88,pt 93,pt 94,pt 99,pt 100] (637167315/10000000000)),
(2993209428,.profile (rt 134) [pt 4,pt 10,pt 13,pt 30,pt 41,pt 44,pt 59,pt 61,pt 64,pt 78,pt 80,pt 84,pt 92,pt 94,pt 97,pt 101] (707563158/10000000000)),
(1418026876,.profile (rt 137) [pt 4,pt 10,pt 13,pt 30,pt 41,pt 46,pt 59,pt 61,pt 64,pt 68,pt 78,pt 87,pt 92,pt 94,pt 99,pt 100] (738291650/10000000000)),
(2145836441,.profile (rt 135) [pt 4,pt 10,pt 16,pt 18,pt 30,pt 33,pt 44,pt 53,pt 59,pt 61,pt 64,pt 72,pt 84,pt 92,pt 96,pt 97,pt 100] (1352327636/10000000000)),
(496046648,.profile (rt 137) [pt 4,pt 8,pt 13,pt 30,pt 35,pt 47,pt 59,pt 60,pt 67,pt 68,pt 78,pt 85,pt 93,pt 94,pt 99,pt 100] (713522502/10000000000)),
(2419106695,.profile (rt 133) [pt 4,pt 10,pt 16,pt 18,pt 30,pt 33,pt 51,pt 53,pt 56,pt 61,pt 64,pt 72,pt 79,pt 84,pt 93,pt 96,pt 97] (796543151/10000000000)),
(5814428777,.profile (rt 133) [pt 0,pt 8,pt 13,pt 23,pt 24,pt 33,pt 44,pt 55,pt 59,pt 60,pt 67,pt 78,pt 79,pt 88,pt 93,pt 94,pt 99] (638668781/10000000000)),
(1099714887,.profile (rt 135) [pt 4,pt 8,pt 16,pt 18,pt 30,pt 33,pt 51,pt 53,pt 59,pt 60,pt 65,pt 74,pt 84,pt 93,pt 96,pt 97,pt 100] (900655643/10000000000)),
(633762672,.profile (rt 133) [pt 0,pt 10,pt 16,pt 23,pt 24,pt 33,pt 51,pt 55,pt 57,pt 60,pt 67,pt 72,pt 79,pt 88,pt 93,pt 94,pt 99] (1126308845/10000000000)),
(335842221,.profile (rt 132) [pt 4,pt 8,pt 16,pt 18,pt 30,pt 33,pt 50,pt 53,pt 59,pt 60,pt 64,pt 76,pt 79,pt 84,pt 93,pt 96,pt 97,pt 100] (864062340/10000000000)),
(596862957,.profile (rt 132) [pt 0,pt 8,pt 16,pt 19,pt 24,pt 33,pt 51,pt 53,pt 59,pt 60,pt 67,pt 78,pt 79,pt 88,pt 93,pt 94,pt 99,pt 100] (851401040/10000000000)),
(1824704261,.profile (rt 132) [pt 0,pt 8,pt 16,pt 23,pt 24,pt 33,pt 48,pt 53,pt 59,pt 60,pt 67,pt 73,pt 79,pt 88,pt 93,pt 94,pt 99,pt 100] (852999875/10000000000)),
(1129031848,.profile (rt 135) [pt 0,pt 8,pt 16,pt 20,pt 30,pt 36,pt 51,pt 54,pt 59,pt 60,pt 67,pt 78,pt 88,pt 93,pt 94,pt 99,pt 100] (1293652897/10000000000)),
(439514143,.profile (rt 131) [pt 4,pt 10,pt 16,pt 22,pt 30,pt 40,pt 44,pt 53,pt 59,pt 61,pt 64,pt 68,pt 72,pt 79,pt 84,pt 89,pt 93,pt 94,pt 97] (812857707/10000000000)),
(4944419098,.square (rt 125) (fv [(rt 4),(rt 152)] [6157226,-7879630]) (some (2,0))),
(37964065090,.square (rt 129) (fv [(rt 3),(rt 155)] [-8104648,5857873]) (some (2,0))),
(8299209215,.square (rt 123) (fv [(rt 5),(rt 4),(rt 156)] [-8610760,2633243,4349810]) (some (1,0))),
(28861860183,.square (rt 127) (fv [(rt 3),(rt 156),(rt 155)] [-4258870,-6612060,6175977]) (some (2,1))),
(16707323280,.square (rt 126) (fv [(rt 5),(rt 155),(rt 194)] [7222191,-6324666,2799742]) (some (1,0))),
(42905992303,.square (rt 126) (fv [(rt 4),(rt 152),(rt 194)] [-6771324,-3643263,6393419]) (some (1,0))),
(3574188865,.square (rt 127) (fv [(rt 3),(rt 152),(rt 194)] [5214895,-7978152,3025551]) (some (2,0))),
(55325757545,.square (rt 128) (fv [(rt 4),(rt 3),(rt 193)] [-5460496,-5621792,6211154]) (some (1,0))),
(27432872925,.square (rt 127) (fv [(rt 156),(rt 195),(rt 193)] [-3581236,-7080236,6086461]) (some (2,0))),
(5227961638,.square (rt 123) (fv [(rt 4),(rt 3),(rt 193),(rt 194)] [-6435118,3725892,5897901,-3149882]) (some (1,0))),
(13798168293,.square (rt 127) (fv [(rt 155),(rt 152),(rt 193),(rt 194)] [3811384,-5955951,-5955951,3811384]) (some (2,1))),
(5806087683,.square (rt 124) (fv [(rt 3),(rt 155),(rt 194),(rt 193)] [-6290389,6378496,-2856783,3403614]) (some (2,1))),
(15797314814,.square (rt 132) (fv [(rt 0),(rt 201),(rt 7),(rt 159)] [-3106330,6454142,5622707,-4132786]) none),
(55081090443,.square (rt 114) (fv [(rt 192),(rt 144),(rt 207),(rt 182)] [4609279,-754420,-8810008,-754420]) none),
(3693071456,.square (rt 123) (fv [(rt 0),(rt 5),(rt 155)] [-3581650,7855299,5046391]) (some (1,0))),
(32321657653,.square (rt 125) (fv [(rt 0),(rt 3),(rt 152)] [-4732282,6646911,5781356]) (some (2,0))),
(109426310198,.square (rt 127) (fv [(rt 0),(rt 156),(rt 195)] [-2811179,6785915,6785915]) (some (2,1))),
(12622626117,.square (rt 129) (fv [(rt 0),(rt 4),(rt 155)] [-3170272,-4781016,8190926]) (some (2,0))),
(3153633664,.square (rt 127) (fv [(rt 0),(rt 152),(rt 193)] [-4404223,6348339,6348339]) (some (2,1))),
(32417449262,.square (rt 127) (fv [(rt 0),(rt 4),(rt 193)] [-4300905,8270015,3620645]) (some (2,1))),
(27088635645,.square (rt 129) (fv [(rt 0),(rt 4),(rt 155),(rt 3)] [-3568283,5736032,6654775,-3174785]) (some (1,0))),
(25935454379,.square (rt 123) (fv [(rt 0),(rt 3),(rt 156),(rt 195)] [-4003219,5228176,6878448,3054074]) (some (1,0))),
(2680407173,.square (rt 123) (fv [(rt 156),(rt 155),(rt 193),(rt 0)] [-6628480,5354751,-5083738,1243182]) (some (2,0))),
(17945216679,.square (rt 126) (fv [(rt 0),(rt 4),(rt 155),(rt 194)] [-5082740,3771235,6978343,3353545]) (some (2,1))),
(35649210289,.square (rt 115) (fv [(rt 0),(rt 116),(rt 204)] [-1921334,7099069,6775817]) none),
(24768907217,.square (rt 175) (fv [(rt 165),(rt 7),(rt 14)] [931975,-4921125,8655285]) none),
(95438893355,.square (rt 173) (fv [(rt 202),(rt 7),(rt 15),(rt 200)] [4148494,3884755,-7597660,-3158203]) none),
(8603705995,.square (rt 174) (fv [(rt 162),(rt 165),(rt 6),(rt 16)] [-5145952,5332054,4923435,-4565979]) none),
(12085813391,.square (rt 19) (fv [(rt 169),(rt 181),(rt 178),(rt 207)] [-2496917,-6615543,6615543,2496917]) none),
(103684605036,.square (rt 171) (fv [(rt 11),(rt 16),(rt 18),(rt 165)] [1700392,3449589,-9149223,1225042]) none),
(22269858298,.square (rt 176) (fv [(rt 202),(rt 8),(rt 9),(rt 6)] [-7005437,5814382,3451747,-2280848]) none),
(30599062072,.square (rt 0) (fv [(rt 177),(rt 186),(rt 128)] [-4582425,5102388,7277844]) none),
(11046913688,.square (rt 172) (fv [(rt 0),(rt 201),(rt 7)] [-4667209,6601861,5884947]) none),
(120941953715,.square (rt 19) (fv [(rt 192),(rt 178),(rt 206)] [-4672486,6279106,6224204]) none),
(4892983045,.square (rt 171) (fv [(rt 0),(rt 159),(rt 9),(rt 12)] [-5161990,6474975,5158324,2195506]) none),
(3170684760,.square (rt 172) (fv [(rt 0),(rt 162),(rt 12),(rt 6)] [-3672657,6667648,5866401,-2763948]) none),
(67294363950,.square (rt 172) (fv [(rt 0),(rt 200),(rt 6),(rt 13)] [-3470375,4668962,6998050,-4145431]) none),
(49811055884,.square (rt 172) (fv [(rt 202),(rt 11),(rt 15),(rt 0)] [5775899,4569518,-6689367,-1005421]) none),
(9319215309,.square (rt 0) (fv [(rt 177),(rt 170),(rt 129),(rt 128)] [-2835048,3622903,7938669,-3976758]) none),
(235345488013,.harmonic (rt 114) 0 2 (270/1000)),
(17572701437,.square (rt 175) (fv [(rt 201),(rt 162),(rt 165),(rt 202)] [-4968952,4968952,-5030857,5030857]) none),
(17260546763,.addMarg (rt 41)),
(-37409971290,.addMarg (rt 40)),
(11343353067,.addMarg (rt 39)),
(-4055839658,.addMarg (rt 38)),
(14749978746,.addMarg (rt 37)),
(-19900552881,.addMarg (rt 36)),
(-12234007646,.addMarg (rt 35)),
(24914934692,.addMarg (rt 34)),
(-8493145521,.addMarg (rt 33)),
(2270298704,.addMarg (rt 32)),
(-10045246346,.addMarg (rt 31)),
(2832904965,.addMarg (rt 30)),
(64244549529,.union2 (rt 40) 4 0),
(14619217201,.union2 (rt 40) 4 1),
(6598233220,.union2 (rt 39) 4 0),
(86013557960,.union2 (rt 39) 4 2),
(5728011818,.union2 (rt 36) 3 2),
(25675974389,.union2 (rt 35) 3 2),
(22173089,.union2 (rt 35) 4 1),
(1903773215,.union2 (rt 33) 4 1),
(5626997653,.union2 (rt 32) 3 2),
(509070580,.union2 (rt 30) 4 2),
(9135440383,.square (rt 62) (fv [(rt 154),(rt 152)] [-9327710,3604695]) (some (2,1))),
(55163558224,.square (rt 175) (fv [(rt 200),(rt 202),(rt 16),(rt 165)] [-3527118,6713891,5581420,-3366134]) none),
(79789836137,.square (rt 173) (fv [(rt 202),(rt 7),(rt 15),(rt 162)] [3612178,3522635,-8329479,-2272222]) none),
(2499856991,.profile (rt 174) [pt 4,pt 6,pt 10,pt 12,pt 13,pt 17,pt 30,pt 41,pt 44,pt 59,pt 64,pt 78,pt 84,pt 92,pt 94,pt 99,pt 100] (827670242/10000000000)),
(400832493,.profile (rt 173) [pt 4,pt 5,pt 10,pt 11,pt 16,pt 26,pt 31,pt 33,pt 42,pt 51,pt 56,pt 67,pt 72,pt 84,pt 93,pt 94,pt 99,pt 100] (891697384/10000000000)),
(2004589767,.profile (rt 173) [pt 2,pt 5,pt 8,pt 11,pt 16,pt 28,pt 31,pt 33,pt 42,pt 51,pt 56,pt 67,pt 72,pt 88,pt 93,pt 95,pt 98,pt 100] (799449282/10000000000)),
(1841100858,.profile (rt 172) [pt 4,pt 7,pt 9,pt 12,pt 13,pt 18,pt 30,pt 32,pt 38,pt 43,pt 45,pt 53,pt 59,pt 64,pt 78,pt 84,pt 92,pt 96,pt 97,pt 100] (763026192/10000000000)),
(15813657066,.square (rt 62) (fv [(rt 152),(rt 194)] [7033543,-7108394]) (some (2,1))),
(4453275391,.square (rt 63) (fv [(rt 154),(rt 195)] [-7390458,6736552]) (some (2,0))),
(12278377436,.square (rt 62) (fv [(rt 153),(rt 196),(rt 194)] [5238551,-6309446,5722628]) (some (2,1))),
(7616256840,.square (rt 62) (fv [(rt 152),(rt 197),(rt 194)] [-4599982,-4976976,7353222]) (some (2,1))),
(1134362922,.square (rt 61) (fv [(rt 152),(rt 194),(rt 193)] [-6619409,5847416,-4689472]) (some (2,0))),
(19155504500,.square (rt 63) (fv [(rt 153),(rt 196),(rt 193)] [-5831657,-4196787,6955483]) (some (2,0))),
(713005436,.square (rt 62) (fv [(rt 153),(rt 152),(rt 194)] [6202399,-6656629,4149643]) (some (2,1))),
(38726272896,.square (rt 63) (fv [(rt 154),(rt 196),(rt 194)] [9722469,-1631467,-1676878]) (some (2,0))),
(31411370474,.square (rt 60) (fv [(rt 154),(rt 153),(rt 195),(rt 193)] [-6195348,3968497,5697806,-3661107]) (some (1,0))),
(9316046593,.square (rt 60) (fv [(rt 154),(rt 196),(rt 195),(rt 193)] [7236095,-1652636,-6506518,1604041]) (some (2,0))),
(63776420893,.square (rt 60) (fv [(rt 154),(rt 199),(rt 198),(rt 152)] [-4963641,7924085,-3246722,1424760]) (some (2,0))),
(31234410839,.square (rt 62) (fv [(rt 154),(rt 152),(rt 195),(rt 194)] [6610250,-2564125,-6591987,2505108]) (some (1,0))),
(40221156221,.square (rt 173) (fv [(rt 0),(rt 162),(rt 12),(rt 200)] [-2712275,6280010,5681452,-4574510]) none),
(201403984142,.square (rt 0) (fv [(rt 177),(rt 186),(rt 128),(rt 170)] [-5334387,4439157,6315917,3456501]) none),
(7424875196,.square (rt 176) (fv [(rt 0),(rt 202),(rt 165),(rt 8)] [-2438612,7475628,5050098,-3558746]) none),
(463579901,.square (rt 171) (fv [(rt 0),(rt 200),(rt 6),(rt 159)] [-5215734,6259161,5150753,2662475]) none),
(11168652140,.square (rt 172) (fv [(rt 0),(rt 201),(rt 7),(rt 159)] [-4161727,7179980,5406453,-1377743]) none),
(643937706,.square (rt 60) (fv [(rt 0),(rt 153),(rt 194)] [-4580429,7047615,5417637]) (some (2,0))),
(30907886053,.square (rt 63) (fv [(rt 0),(rt 152),(rt 193)] [-4888943,6050536,6284047]) (some (2,0))),
(13191399578,.square (rt 62) (fv [(rt 0),(rt 152),(rt 196)] [-5673958,5921231,5722344]) (some (2,1))),
(3844609900,.square (rt 62) (fv [(rt 0),(rt 154),(rt 195)] [-273393,-7449362,6665753]) (some (2,1))),
(8297967733,.square (rt 62) (fv [(rt 0),(rt 153),(rt 196)] [-3411322,-4760440,8105621]) (some (2,1))),
(22772093810,.square (rt 60) (fv [(rt 154),(rt 199),(rt 193),(rt 0)] [-5239918,7645581,-3542449,1240725]) (some (2,0))),
(62544001352,.square (rt 62) (fv [(rt 0),(rt 152),(rt 193),(rt 153)] [-3316758,7087162,3905759,-4849361]) (some (2,1))),
(50002479095,.square (rt 62) (fv [(rt 0),(rt 152),(rt 193),(rt 197)] [-3615526,5429042,6368407,-4110579]) (some (1,0))),
(544627245,.square (rt 60) (fv [(rt 0),(rt 153),(rt 194),(rt 196)] [-3987755,6402155,6304334,-1834557]) (some (2,0))),
(19478030332,.square (rt 60) (fv [(rt 0),(rt 152),(rt 193),(rt 196)] [-3666619,7732905,4661632,-2242157]) (some (2,0))),
(4942872304,.density (rt 26) true),
(10123826253,.square (rt 19) (fv [(rt 121),(rt 117),(rt 144),(rt 184)] [5103391,-6969449,3800755,3307030]) none),
(2670024858,.square (rt 19) (fv [(rt 122),(rt 149),(rt 206)] [5123364,-8006051,3107135]) none),
(3142660163,.square (rt 21) (fv [(rt 0),(rt 153),(rt 194),(rt 196)] [-4886563,6137779,6149499,795509]) (some (1,0))),
(18219460734,.square (rt 115) (fv [(rt 191),(rt 20),(rt 147)] [-1639743,-1324814,9775281]) none),
(1678555186,.square (rt 190) (fv [(rt 0),(rt 200),(rt 6)] [-4672137,5855287,6624708]) none),
(9114926888,.square (rt 187) (fv [(rt 0),(rt 200),(rt 6),(rt 7)] [-3825850,6990242,5634938,-2178729]) none),
(215643082390,.square (rt 114) (fv [(rt 2),(rt 20),(rt 142),(rt 145)] [-5262711,5218268,6018334,2975435]) none),
(40048635574,.harmonic (rt 19) 1 2 (270/1000)),
(14991247676,.addMarg (rt 25)),
(-16822610550,.addMarg (rt 24)),
(6565442459,.addMarg (rt 23)),
(-550479545,.addMarg (rt 22)),
(5261742456,.union2 (rt 22) 4 3),
(26243581426,.square (rt 62) (fv [(rt 0),(rt 4),(rt 194)] [-4499943,6899628,5669713]) (some (2,1))),
(24482932213,.square (rt 62) (fv [(rt 0),(rt 4),(rt 196)] [-4631278,5218576,7163640]) (some (1,0))),
(7903292405,.square (rt 63) (fv [(rt 0),(rt 4),(rt 194)] [-5199754,6814335,5150476]) (some (2,0))),
(11388251514,.square (rt 60) (fv [(rt 0),(rt 4),(rt 196),(rt 193)] [-3095967,7846022,4203220,-3344828]) (some (2,0))),
(11813993510,.square (rt 60) (fv [(rt 0),(rt 4),(rt 196),(rt 194)] [-3627197,7947134,4330756,-2220598]) (some (2,0))),
(4261829933,.square (rt 62) (fv [(rt 4),(rt 196),(rt 193),(rt 0)] [7793859,4557988,-3939562,-1720569]) (some (2,1))),
(3657756045,.square (rt 115) (fv [(rt 20),(rt 116),(rt 168),(rt 146)] [3160432,-8604992,3700365,1507675]) none),
(5898880470,.profile (rt 190) [pt 1,pt 7,pt 8,pt 13,pt 18,pt 24,pt 33,pt 44,pt 53,pt 59,pt 63,pt 67,pt 70,pt 78,pt 83,pt 86,pt 90,pt 92,pt 96] (694944635/10000000000)),
(1326884187,.profile (rt 189) [pt 4,pt 5,pt 10,pt 16,pt 23,pt 27,pt 31,pt 37,pt 51,pt 55,pt 56,pt 62,pt 67,pt 71,pt 72,pt 81,pt 84,pt 91,pt 93,pt 94] (784932506/10000000000)),
(2032953118,.profile (rt 188) [pt 4,pt 5,pt 10,pt 16,pt 17,pt 23,pt 30,pt 31,pt 41,pt 44,pt 52,pt 55,pt 56,pt 63,pt 64,pt 69,pt 72,pt 82,pt 84,pt 90,pt 93,pt 94] (830793925/10000000000)),
(34793744907,.square (rt 62) (fv [(rt 4),(rt 154),(rt 152)] [5526682,-7959573,-2470019]) (some (2,1))),
(761813019,.square (rt 187) (fv [(rt 0),(rt 200),(rt 6),(rt 158)] [-3545039,7023687,5432022,-2931494]) none),
(12961947059,.square (rt 63) (fv [(rt 0),(rt 4),(rt 154)] [-3037372,4669483,8304836]) (some (2,0))),
(50648536931,.square (rt 62) (fv [(rt 4),(rt 153),(rt 152),(rt 0)] [-5494320,5479597,-5742220,2610244]) (some (2,1))),
(15098893270,.square (rt 62) (fv [(rt 4),(rt 153),(rt 194)] [-8463650,4932184,2010023]) (some (2,1))),
(5351329387,.square (rt 62) (fv [(rt 4),(rt 152),(rt 193),(rt 196)] [-5467852,4746899,5200579,-4530290]) (some (2,0))),
(21435670895,.square (rt 62) (fv [(rt 4),(rt 154),(rt 195),(rt 194)] [-3488601,7390850,-5164723,2555512]) (some (1,0))),
(16411130324,.square (rt 63) (fv [(rt 4),(rt 196),(rt 193),(rt 153)] [-4913752,-3189408,7449333,-3192202]) (some (2,0))),
(19235811214,.square (rt 63) (fv [(rt 4),(rt 195),(rt 193),(rt 153)] [-5153111,-2673965,7186933,-3826663]) (some (2,0))),
(805878566,.square (rt 60) (fv [(rt 0),(rt 153),(rt 194),(rt 4)] [-2694979,6336988,5514523,-4708471]) (some (2,0))),
(11929222492,.square (rt 62) (fv [(rt 0),(rt 4),(rt 152),(rt 197)] [2966737,-5986326,-7044298,2395879]) (some (2,1)))
]
end Sparse128.Data

namespace Sparse128

structure State where
  colors : List (Fin 3)
  mask : ℕ
  bits : List ℕ
  deriving DecidableEq, Ord, Repr, Inhabited

def stateVal (X : Pattern → ℚ) (s : State) : ℚ := ieFold X s.colors s.mask s.bits

def states (M : ℤ) (ts : List Term) : Lin State := ts.map fun t =>
  (⟨t.required.colors, t.required.mask,forbBits t.required t.absent⟩,⌈(M:ℚ)*t.coeff⌉)

theorem states_val (X : Pattern → ℚ) (M : ℤ) (ts : List Term) :
    linVal (stateVal X) (states M ts) = intEval X (roundedTerms M ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (↑⌈(M:ℚ)*t.coeff⌉:ℚ) * _ + linVal _ (states M ts) =
      intEval X (expandIE t.required.colors t.required.mask _ (forbBits t.required t.absent) ++ roundedTerms M ts)
    rw [intEval_append,expandIE_eval,ih]; rfl

def sourceStates (C : List (ℤ × Row)) : Lin State := C.flatMap fun p => states (10*p.1) (terms p.2)
theorem source_val (X : Pattern → ℚ) (C : List (ℤ × Row)) :
    linVal (stateVal X) (sourceStates C) = intEval X (capped C) := by
  induction C with
  | nil => rfl
  | cons p tail ih =>
    change linVal (stateVal X) (states _ (terms p.2) ++ sourceStates tail) =
      intEval X (roundedTerms _ (terms p.2) ++ capped tail)
    rw [linVal_append,intEval_append,states_val,ih]

/-- Fail-open normalization: unresolved or out-of-range moments are retained
with their full original semantics rather than silently discarded. -/
inductive FinalTerm where
  | indexed (i : ℕ)
  | spill (s : State)
  deriving DecidableEq, Ord, Repr, Inhabited

def finalVal (X : Pattern → ℚ) : FinalTerm → ℚ
  | .indexed i => X (decodeDense i)
  | .spill s => stateVal X s

end Sparse128

namespace Sparse128

def capCost (p : FinalTerm × ℤ) : ℤ :=
  match p.1 with
  | .indexed 0 => p.2
  | .indexed i => (3:ℤ)^(decodeDense i).colors.length * max 0 p.2
  | .spill _ => 0

def clean : FinalTerm → Bool | .indexed _ => true | .spill _ => false
def upperCost (e : Lin FinalTerm) := (e.map capCost).sum

theorem capCost_sound (X : Pattern → ℚ) (he : X (decodeDense 0) = 1)
    (hx : ∀ p : Pattern, 0 ≤ X p ∧ X p ≤ 3^p.colors.length)
    (t : FinalTerm × ℤ) (hc : clean t.1 = true) :
    (t.2:ℚ)*finalVal X t.1 ≤ (capCost t : ℚ) := by
  rcases t with ⟨t,k⟩
  cases t with
  | spill s => contradiction
  | indexed i =>
    cases i with
    | zero => simp [finalVal,capCost,he]
    | succ i =>
      have h := hx (decodeDense (i+1))
      have hk : (k:ℚ) * X (decodeDense (i+1)) ≤
          3 ^ (decodeDense (i+1)).colors.length * (max 0 k : ℤ) := by
        by_cases ha : 0 ≤ k
        · rw [max_eq_right ha, mul_comm (k:ℚ)]
          exact mul_le_mul_of_nonneg_right h.2 (by exact_mod_cast ha)
        · rw [max_eq_left (le_of_not_ge ha), Int.cast_zero,mul_zero]
          exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge ha) h.1
      simpa only [finalVal,capCost, Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using hk

theorem upperCost_sound (X : Pattern → ℚ) (he : X (decodeDense 0) = 1)
    (hx : ∀ p : Pattern, 0 ≤ X p ∧ X p ≤ 3^p.colors.length)
    (e : Lin FinalTerm) (hc : e.all (fun t => clean t.1) = true) :
    linVal (finalVal X) e ≤ (upperCost e : ℚ) := by
  induction e with
  | nil => simp [upperCost]
  | cons p tail ih =>
    rw [List.all_cons, Bool.and_eq_true] at hc
    simpa only [linVal_cons, upperCost, List.map_cons,List.sum_cons,Int.cast_add] using
      add_le_add (capCost_sound X he hx p hc.1) (ih hc.2)

def verdict (e : Lin FinalTerm) : Bool := e.all (fun t => clean t.1) && decide (upperCost e < 0)

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

/-- Adjacency mask agreement under two coordinate labelings.
Diagonal/self loops never enter the stored graph patterns. -/
def edgeAgree {n m : ℕ} (e : Fin n ≃ Fin m) (g h : ℕ) : Prop :=
  ∀ i j : Fin n, i≠j → g.testBit (bitIndex i.val j.val) = h.testBit (bitIndex (e i).val (e j).val)
def bitAgree {n m : ℕ} (e : Fin n ≃ Fin m) (z u : ℕ) : Prop :=
  ∀ i j : Fin n, i≠j → (z=bitIndex i.val j.val ↔ u=bitIndex (e i).val (e j).val)

theorem agree_or {n m : ℕ} {e : Fin n ≃ Fin m} {g h z u : ℕ}
    (hg : edgeAgree e g h) (hz : bitAgree e z u) :
    edgeAgree e (g ||| 2^z) (h ||| 2^u) := by
  intro i j hij
  simp only [Nat.testBit_or,Nat.testBit_two_pow,hg i j hij]
  exact congrArg (fun b => h.testBit (bitIndex (e i).val (e j).val) || b) (decide_eq_decide.mpr (hz i j hij))

variable {V : Type} [Fintype V] (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)

theorem isoIE {c d : List (Fin 3)} (e : Fin c.length ≃ Fin d.length) (σ : Equiv.Perm (Fin 3))
    (hl : ∀ i, c.get i = σ (d.get (e i))) {g h : ℕ} (hg : edgeAgree e g h)
    {bs ds : List ℕ} (hz : List.Forall₂ (bitAgree e) bs ds) :
    ieFold (X w color adj) c g bs = ieFold (X w color adj) d h ds := by
  induction hz generalizing g h with
  | nil =>
    apply SparseHalfSample.moment_iso w color adj c.get d.get _ _ e σ hl
    intro i j
    by_cases hij : i=j
    · simp [reqAdj,hij]
    · have h' : e i ≠ e j := fun z => hij (e.injective z)
      simp [reqAdj,hij,h',hg i j hij]
  | cons hz _ ih => simp only [ieFold]; rw [ih hg,ih (agree_or hg hz)]

theorem ie_permute (X : Pattern → ℚ) (c : List (Fin 3)) (g : ℕ)
    {u v : List ℕ} (h : u.Perm v) : ieFold X c g u = ieFold X c g v := by
  induction h generalizing g with
  | nil => rfl
  | cons z _ ih => simp only [ieFold,ih]
  | swap a b t =>
    simp only [ieFold]
    have h : g ||| 2^a ||| 2^b = g ||| 2^b ||| 2^a := by ac_rfl
    rw [h]; ring
  | trans _ _ h1 h2 => exact (h1 _).trans (h2 _)

def buildBits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => buildBits f n ||| (if f n then 2^n else 0)

theorem test_buildBits (f : ℕ → Bool) (n i : ℕ) :
    (buildBits f n).testBit i = (decide (i<n) && f i) := by
  induction n with
  | zero => simp [buildBits]
  | succ n ih =>
    by_cases h : i=n
    · subst i; by_cases hf : f n <;> simp [buildBits,ih,hf]
    · by_cases hf : f n <;> by_cases hi : i<n <;> simp [buildBits,ih,hf,hi,Ne.symm h] <;> omega

theorem bitAgree_map {n m : ℕ} (e : Fin n ≃ Fin m) (f b : ℕ → ℕ) (z : ℕ)
    (hz : b (f z) = z)
    (hf : ∀ i j : Fin n, i≠j → f (bitIndex i.val j.val) = bitIndex (e i).val (e j).val)
    (hb : ∀ i j : Fin n, i≠j → b (bitIndex (e i).val (e j).val) = bitIndex i.val j.val) :
    bitAgree e z (f z) := by
  intro i j hij
  constructor
  · intro h; rw [h,hf i j hij]
  · intro h; rw [← hz,h,hb i j hij]

end Sparse128

namespace Sparse128

/-- Word-coded tables contain four-bit bit positions (up to 15).
Templates index only positions, not edge masks, and are reused throughout. -/
structure Shape where
  target : List (Fin 3)
  pos : ℕ
  col : ℕ
  fwd : ℕ
  back : ℕ
  deriving Inhabited,Repr,DecidableEq

def look (t : ℕ) (i : ℕ) := (t >>> (4*i)) % 16
def slot (ord i : ℕ) := (ord >>> (3*i)) % 8
def goodShape (c : List (Fin 3)) (t : Shape) : Bool :=
  if hl : c.length=t.target.length then
    let e := (decodeSwaps _ t.pos).trans (finCongr hl)
    let σ := decodeSwaps 3 t.col
    decide ((∀ i, c.get i = σ (t.target.get (e i))) ∧
      (∀ i j : Fin c.length, i≠j →
        look t.fwd (bitIndex i.val j.val) = bitIndex (e i).val (e j).val ∧
        look t.back (bitIndex (e i).val (e j).val) = bitIndex i.val j.val))
  else false

end Sparse128

namespace Sparse128

/-- Patricia accumulation uses only structural recursion on the previous tree.
Correctness needs no balance invariant, prefix order, or injectivity of keys. -/
inductive Pat (α : Type) where
  | empty
  | leaf (rep : ℕ) (xs : Lin α)
  | fork (rep bit : ℕ) (lo hi : Pat α)
  deriving Inhabited

def patVal (x : α → ℚ) : Pat α → ℚ
  | .empty => 0
  | .leaf _ e => linVal x e
  | .fork _ _ a b => patVal x a + patVal x b

def newFork (key rep : ℕ) (v : α×ℤ) (p : Pat α) :=
  let bit := Nat.log2 (key ^^^ rep)
  if key.testBit bit then Pat.fork rep bit p (.leaf key [v])
  else .fork rep bit (.leaf key [v]) p

theorem val_newFork (x : α → ℚ) (key rep : ℕ) (v : α×ℤ) (p : Pat α) :
    patVal x (newFork key rep v p) = (v.2:ℚ)*x v.1 + patVal x p := by
  unfold newFork; dsimp only; split <;> simp [patVal,add_comm]

def insPat [DecidableEq α] (key : ℕ) (v : α × ℤ) : Pat α → Pat α
  | .empty => .leaf key [v]
  | .leaf r e => if r=key then .leaf r (joinFirst v e) else newFork key r v (.leaf r e)
  | .fork r bit a b =>
    if (r >>> (bit+1)) != (key >>> (bit+1)) then newFork key r v (.fork r bit a b)
    else if key.testBit bit then .fork r bit a (insPat key v b) else .fork r bit (insPat key v a) b

theorem val_insPat [DecidableEq α] (x : α → ℚ) (key : ℕ) (v : α×ℤ) (p : Pat α) :
    patVal x (insPat key v p) = (v.2:ℚ)*x v.1 + patVal x p := by
  induction p with
  | empty => simp [insPat,patVal]
  | leaf r e => by_cases h : r=key <;> simp [insPat,h,patVal,linVal_joinFirst,val_newFork]
  | fork r bit a b ha hb =>
    unfold insPat
    split
    · exact val_newFork _ _ _ _ _
    · split <;> simp [patVal,ha,hb] <;> ring

def patDump : Pat α → Lin α
  | .empty => []
  | .leaf _ e => e
  | .fork _ _ a b => patDump a ++ patDump b

theorem val_patDump (x : α → ℚ) (p : Pat α) : linVal x (patDump p) = patVal x p := by
  induction p <;> simp_all [patDump,patVal]

def patPack [DecidableEq α] (key : α → ℕ) (xs : Lin α) : Lin α :=
  patDump (xs.foldl (fun r v => insPat (key v.1) v r) .empty)

theorem val_patPack [DecidableEq α] (x : α → ℚ) (key : α → ℕ) (e : Lin α) :
    linVal x (patPack key e) = linVal x e := by
  have hh (t : Lin α) (p : Pat α) :
      patVal x (t.foldl (fun q v => insPat (key v.1) v q) p) = linVal x t + patVal x p := by
    induction t generalizing p with
    | nil => simp
    | cons u us ih => simp only [List.foldl_cons,ih,val_insPat,linVal_cons]; ring
  simp [patPack,val_patDump,hh,patVal]
end Sparse128

namespace Sparse128

def setBitsLE (g h : ℕ) := ∀ i, g.testBit i=true → h.testBit i=true
lemma bits_or_le (g h : ℕ) : setBitsLE g (g ||| h) := by
 intro i hi; simp [hi]

theorem ieFold_zero (X : Pattern → ℚ) (c : List (Fin 3)) (g : ℕ) (bs : List ℕ)
    (hz : ∀ h, setBitsLE g h → X ⟨c,h⟩=0) : ieFold X c g bs = 0 := by
  induction bs generalizing g with
  | nil => exact hz g (fun _ hi => hi)
  | cons b bs ih =>
    rw [ieFold,ih _ hz,ih]
    · ring
    · exact fun h hh => hz h (fun i hi => hh i (bits_or_le g _ i hi))

variable {V : Type} [Fintype V] (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)

theorem ie_mono_zero (hp : ∀ u v, adj u v → color u ≠ color v)
    (s : State) (i j : ℕ) (hm : monoPass ⟨s.colors,s.mask⟩ i j = true) :
    stateVal (X w color adj) s = 0 := by
  apply ieFold_zero
  intro h hh
  apply X_zero_mono w color adj hp (i:=i) (j:=j)
  change decide _ = true
  apply decide_eq_true
  have H := of_decide_eq_true hm
  obtain ⟨hi,hj,hij,hbit,hcol⟩ := H
  exact ⟨hi,hj,hij,hh _ hbit,hcol⟩

end Sparse128

namespace Sparse128

def descendingBits (b : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if b.testBit n then n :: descendingBits b n else descendingBits b n
inductive Wire where
  | compact (c : List (Fin 3)) (g b : ℕ)
  | spill (s : State)
  deriving DecidableEq, BEq, Repr, Inhabited

end Sparse128

namespace Sparse128
def tableOfGeo : Array Nat := #[
  0x101030302010202030101050304010302020100000000000000000000000000,
  0x90c0f0d0d0c0c091008070f0e0d0c0a0a090b0a090808070102020301010306,
  0x1107070f110d0c0d120f0c0a090a0807080b09070710090e0c1208110707080f,
  0x1517161514141307080809070a090b070c120d1107110f12070c0e1210071211,
  0x2b2a29282726252423222120131c1b1e1f1b1919181f1e1d1c131b1a19181616,
  0x373236203430312924252327282321212020353433183231302f2e152d14132c,
  0x3d333c1828263b2220213a23242e391538292a142c1313142c15132d2a2b2918,
  0x131b1c1918191e1b181615161413141715161f1d151a1819141b13133435312f,
  0x2e2a2c2c13132c2c2a292b2a2d1324232521202127232024323730293f363e20,
  0x13293d3f3c24373e361320222126203b233a242f3f3d3e13353c332429382a39,
  0x1b13141b1518181a191d18151b141320212123243a233b20292a382c132c392a,
  0x4645494c4b4a4948474645434342444342414140131414151616151716181919,
  0x585e455d565c5b5a42594140585756555154535251504f4e4d494a484c494846,
  0x65646340415842625956575545615d604d585c56555152505451504e4e4d4d5f,
  0x81807f7e7d7c7b7a63796e7877766c7574737271706f6e6d6c6b676a69686766,
  0x9a99989796957d9493927b9190408f8e8d458c8b8a8988428741408685848382,
  0x77a776a6636e756c6b6768666a676664646363a5a4a3a2a1a09f839e9d9c9b4d,
  0x9eae98ad97a2a3aca563a4aba08393aa92a9967d917b7a6f706e72a8716c6d6b,
  0x40404186428887848583458d8c8f40b18ab0897e7f7d81af807b7c7a4d9b9a9d,
  0x6d6b9d709b6f40b48fb3898a8d8c45b280817c7a8f7f8d7e8887428588844186,
  0x92939eb99db897989b9a4d636eb76c7475b6767767696a6563646866a2b57172,
  0x544f4d4e52509e4359425755a341a54040a4a5a083bda3bca2967dbb7b9091ba,
  0x4c4849434243414041444243494b4c4745464a48404d5848565b5c465d455153,
  0x58415655574259555150524e4d4e545051455d505c55564e584d49484a464546,
  0x6c646e636f9a9b9897c39dc29e9392c1917a7bc07d96a2bfa3be83a0a5a46340,
  0x7e8c8d8a89c58fc4406f6e706c6b6d72716b6766686463646a6667777666756b,
  0x408f8c8d7e8885848788848686404086868483858487887e7d7f7b7a7c81807a,
  0x9383a0cca440a5cba3a297ca98c99e9d9a9b6f7a7c8f80c8818d7f7e89c78ac6,
  0x69676a6668a2746c756e63d176d0776b6d9d71cf729b706f907b917d96ce92cd,
  0x8f407a917b9293d77dd6969798d59a6f9bd49d9e83d3a0d2a2a3a4a540636564,
  0x6c7677d96ed8637a8f7c8d7e7f80817e888485864086878488898a848c7e8d86,
  0x5ddb455557a359da42a5414063646466a268666a676b9d6d9b6f7071726f6b75,
  0xa357a54041594240555c565d45de58dd4d4d4f4e53515450529e5b565c584ddc,
  0x4342444345464648404a484c494547464b494c484a404d4e4e509e5250545155,
  0x4041414243
]
def compactMaps : Array Nat := #[
  0x2185074639000000742631985000002074185639000000472361958000002740851963000002581470936000001063285749000000427316598000002851740963000002851740963000001630852974000002518407396000001852630974000002815704693000008521976430000005943821760000000631742985000002158047369000000742631985000002185074639000007420986531000005493281706000006310987542000005439218076000009876543210000009876543210000000000453201000000000453201000000000354102000000000435021000000000240513000000000240513000000000251403000000000420531000000000130524000000000204153000000000152304000000000402351000000000521430000000000521430000000000031425000000000024135000000000042315000000000042315000000000420531000000000251403000000000310542000000000215043000000000543210000000000543210000000000000120000000000000120000000000000021000000000000102000000000000012000000000000012000000000000201000000000000201000000000000102000000000000021000000000000210000000000000210000000000000000000000000000000,
  0x9453786201000009453786201000009354687102000009435768021000008251796403000004953720861000008152697304000004935702681000007240896513000004593270816000006130897524000004539207186000007042698315000004395072618000006031798425000004359027168000009786453201000009786453201000009687354102000009768435021000008796251403000007986420531000005493281706000007420986531000008697152304000007968402351000005281493706000004720953861000005394182607000007402968351000005182394607000004702935681000005821943760000005821943760000007698042315000007698042315000004270593816000004270593816000006987310542000008769215043000003160594827000004207539186000007986420531000008796251403000005943821760000008521976430000004395072618000007042698315000004072395618000004072395618000004720953861000005281493706000003061495728000004027359168000008976521430000008976521430000004953720861000008251796403000003610954872000005218439076000003954610872000008215769043000009543876210000009543876210,
  0x251c840b73d9a6e04b723a61d95ec8152c830a64d9b7e04b273a16d59ce852c814d93b70ea628c517b40e96da351c823d94a60eb728c157b04e69ad35c821d943eba76059d438c21e76ba0042b731a65d9c8e042b731a65d9c8e42b705d93c81ea6285c174b09e6d3a54d932c81b70ea62c851b740eda96331a605d94c82eb72851c740b96e3da53d941c82a60eb72c815b704ead6935d943c821eba7605d943c821eba76040b723d95a61ec8281c570b46e9a3d4b720d953eca861594d382c17e6b0a30a614d95b72ec82815c704b69e3ad43d950b72a61ec82c185b074aed6394d953b720eca8615d493c281bea7063a610d954ecb8725943d821c76e0ba3d954a610ecb8725d439c218bae076d9543ecba8762109e876d543cba21020b741c85a63ed9218c507b46a3e9d2b740c851eda963549d328c17b0e6a10a632c85b74ed92185c074b63a9ed21c850b74a63ed921c850b74a63ed92c851b740eda96354d932c81b70ea61a630c852edb9745493d281c70b6ea1c852a630edb97454d392c18b07ae6c8521edba97643098e765d43c21ba00a631b742edc9855439d218c07b6ae0b742a631edc985543d921c80b7a6eb7420edca986531987e654d32c1b0aa6310edcb9875429876e543d21c0baedcba9876543210edcba9876543210,
  0xa1630cedb8529748796e251c40b3dacedba8521976430dceba594382176097e864d53b20ca1c8251ebda79640363a109e87d54cb28521c976e43d0ba96e873d54a10cb2c8215ebad7690439e876d543cba210d9543ecba876210281c570b46e9a3d40b723d95a61ec8182c560a37e9b4d40b273d59a16ce8c5821deba94376089e765c21d43ba082c517e96b40da382c517e96b40da381c526e97a30db482c157e69b04ad38c521e976dba43095d438e76c21ba0072b461a38e9c5d402b735d91a6c8eb4720deca953861897e652c14d3b0a72b408e96c51da3825c179e64b0d3aa3610decb9548728976e521c43d0badecba9543876210decba954387621087e962c51b40da3c2851beda74096361a308e97c52db48251c796e40b3da86e971c52a30db4c2815bead7046938e976c521dba430d5943ceba82176070b426e98a31dc5821c576e90b4a3d7b420e986dca531954d387e62c1b0a60a317e98b42dc58215c769e04b3ad76e980b42a31dc5c2185baed0746397e986b420dca531d5493cbea2817066a310e987dcb5429543d876e21c0ba6e987a310dcb542d5439cbae218076e9876dcba543210e9876dcba543210543d921c80b7a6e0b742a631edc985453d920b71c8a6e0b472a361dec958354d910a62c8b7e0b427a316dce598,
  0x593d481c26e7a0b4b702d935eac681ecdba8976521430ecdba8976521430dbeca4953720861cebda8251796403495d372b08e6c1a4b270d593cea816daecb3954610872cebad8215769043d3954aecb6108728e769c215bad043395d461a08e7c2b4b207d539cae186d4953beca7208618e796c251bda40395d438e76c21ba08c521e976dba430e8976cdba521430e8976cdba521430493d570b26e8a1c4b072d395aec618394d560a17e8b2c4b027d359ace168d5943ceba8217608e976c521dba43094d537e86b20ca18c251e796bda40393d546e87a10cb28c215e769bad0439d543e876cba2109d543e876cba210cbeda2851740963cbeda2851740963285c174b09e6d3a42b705d93c81ea6caedb1852630974cbead2815704693c1852aedb63097487e692c15b04ad3185c263a09e7d4b42b075d39c18ae6c2851beda74096387e962c51b40da385c219e76d43ba085c219e76d43ba0baedc0742631985cbaed2185074639b0742aedc631985876e921c50b4a3daedcb6310987542dcbae5439218076a0631bedc7429858769e215c04b3adbedca7420986531dcbea549328170698e765d43c21ba0c8521edba976430074b263a19e8d5c420b753d91c8a6eb2740ceda851963879e625c14b0d3a74b209e86d53ca1852c197e64d3b0a,
  0x7e698b042adc315d4395baec0726186e798a031bdc425d4359bace0271685d493c281bea7064d953b720eca8615d394c182aeb6074d935b702eac6814d593b270cea8164d593b270cea8163d594a160ceb8274d539b207cae1864d395b072aec6184d395b072aec6183d495a061bec7284d359b027ace1682c581b470dea93645d932b70c81ea61c582a360deb94745d392b07c18ae60b472a361dec958453d920b71c8a6e2c185b074aed63943d950b72a61ec81c285a063bed74943d590b27a16ce80b274a163ced859435d902b71a6c8e987e654d32c1b0ab7420edca986531986e753d41c2a0bb7402edac968351976e843d50b2a1cb7042eadc698315897e652c14d3b0ab4720deca953861896e751c23d4a0bb4702deac935681798e642b05d3c1ab4270dcea593816698e731a05d4c2bb4207dcae539186796e840b23d5a1cb4072daec395618697e830a14d5b2cb4027dace359168876e921c50b4a3db0742aedc631985786e920b41c5a3db0472adec361958687e910a32c5b4db0427adce316598eadcb6987310542ecbad8769215043e6987adcb310542e8769cbad215043ebdca7986420531ecbda8796251403dceba5943821760cedba8521976430594d382c17e6b0a4b720d953eca861e7986bdca420531e8796cbda251403,
  0xedbca9786453201edbca9786453201edacb9687354102edbac9768435021ecbda8796251403ebdca7986420531ecadb8697152304ebdac7968402351ebadc7698042315ebadc7698042315debca9453786201debca9453786201deacb9354687102debac9435768021cebda8251796403dbeca4953720861ceadb8152697304dbeac4935702681becda7240896513dbcea4593270816aecdb6130897524dbcae4539207186beadc7042698315dbaec4395072618aebdc6031798425dbace4359027168dcbea5493281706bedca7420986531dcaeb5394182607bedac7402968351dbaec4395072618beadc7042698315cdbea5281493706bdeca4720953861cdaeb5182394607bdeac4702935681bdcea4270593816bdcea4270593816adceb3160594827bdcae4207539186bdaec4072395618bdaec4072395618adbec3061495728bdace4027359168cbaed2185074639baedc0742631985bcaed2074185639badec0472361958acbed1063285749badce04273165989e786d453bca201d9453ebca7862019e687d354acb102d9435ebac7680218e796c251bda403d4953beca7208618e697c152adb304d4935beac7026817e896b240cda513d4593bcea2708166e897a130cdb524d4539bcae207186
]
def usedWord : Nat := 0x990482530010482002004c824129800825300100a6412090402412080082130010482002090400400990082410090482002094c82412080482410010426002010400402080080130010082002010400402980082010090402002084ca24129940a2410010426402090480412080080532010482402010400410994482412010482002090482413fff
end Sparse128

namespace Sparse128

def unWord : ℕ → ℕ → List (Fin 3)
  | 0,_ => []
  | n+1,w => if w=0 then [] else ⟨(w-1)%3,by omega⟩ :: unWord n ((w-1)/3)

theorem unWord_ok (c : List (Fin 3)) (n : ℕ) (h : c.length≤ n) :
    unWord n (colorWord c) = c := by
  induction n generalizing c with
  | zero =>
    have : c=[] := List.length_eq_zero_iff.mp (by omega)
    simp [this,unWord]
  | succ n ih =>
    cases c with
    | nil => simp [colorWord,unWord]
    | cons u us =>
      simp only [colorWord,unWord]
      have hpos : 1+u.val+3*colorWord us ≠ 0 := by omega
      simp only [hpos,reduceIte]
      congr 1
      · apply Fin.ext; change (1+u.val+3*colorWord us-1)%3=u.val; omega
      · have hdiv : (1+u.val+3*colorWord us-1)/3=colorWord us := by omega
        rw [hdiv]; exact ih _ (by simpa using h)

def quickShape (c : List (Fin 3)) : Shape :=
  let w := colorWord c
  let cw := colorTemplate w
  let e := packedEntry compactMaps (packedEntry tableOfGeo w 8) 120
  ⟨colorList (packedEntry shapeTemplates (field cw 0 5) 74),
    field cw 5 18,field cw 23 9, e%2^60,e>>>60⟩

def goodWord (w : ℕ) : Bool :=
  if usedWord.testBit w then goodShape (unWord 6 w) (quickShape (unWord 6 w)) else true

def geometryValid := ∀ w : Fin 1093, goodWord w.val = true

end Sparse128

namespace Sparse128

def shapeIndex (c : List (Fin 3)) := (colorTemplate (colorWord c) % 32) % 23
def inShape (sid : ℕ) (e : Lin State) := e.filter fun p => shapeIndex p.1.colors == sid
def badMono (s : State) (i j : Nat) := monoPass ⟨s.colors,s.mask⟩ i j
def badAnchor (s : State) : Option (ℕ×ℕ) :=
  if (s.mask &&& (colorTemplate (colorWord s.colors) >>> 98)) = 0 then none
  else (edgePairs s.colors.length).find? fun ij => badMono s ij.1 ij.2

theorem sum_shapes (X : State → ℚ) (e : Lin State) :
    (∑ i : Fin 23, linVal X (inShape i.val e)) = linVal X e := by
  induction e with
  | nil => simp [inShape]
  | cons p tail ih =>
    let j : Fin 23 := ⟨shapeIndex p.1.colors, Nat.mod_lt _ (by decide)⟩
    have hh (i : Fin 23) : linVal X (inShape i.val (p::tail)) =
        (if i=j then (p.2:ℚ)*X p.1 else 0) + linVal X (inShape i.val tail) := by
      by_cases h : i=j
      · subst i; simp [inShape,j]
      · have hk : shapeIndex p.1.colors ≠ i.val := fun e => h (Fin.ext e.symm)
        simp [inShape,h,hk]
    simp only [hh,Finset.sum_add_distrib,ih,linVal_cons]
    simp
end Sparse128

namespace Sparse128

def shapeHit (m : ℕ) (tr : ℤ × Row) : Bool :=
 (terms tr.2).all fun t => m.testBit (shapeIndex t.required.colors)

def admissible (get : ℕ → ℕ) : ℕ → List (ℤ × Row) → Prop
 | _, [] => True
 | j, p :: q => shapeHit (get j) p = true ∧ admissible get (j+1) q

def slimRows (get : ℕ → ℕ) (sid : ℕ) : ℕ → List (ℤ × Row) → List (ℤ × Row)
 | _, [] => []
 | j, p :: q =>
    let tail := slimRows get sid (j+1) q
    if (get j).testBit sid then p::tail else tail

lemma inShape_source_cons (p : ℤ × Row) (q : List (ℤ × Row)) (sid : ℕ) :
 inShape sid (sourceStates (p::q)) =
    inShape sid (states (10*p.1) (terms p.2)) ++ inShape sid (sourceStates q) := by
 simp [inShape,sourceStates,List.filter_append]

lemma inShape_miss (m sid : ℕ) (p : ℤ × Row) (h : shapeHit m p = true) (hs : m.testBit sid = false) :
 inShape sid (states (10*p.1) (terms p.2)) = [] := by
 apply List.filter_eq_nil_iff.mpr
 intro v hv
 rcases List.mem_map.mp hv with ⟨t,ht,rfl⟩
 intro he
 have he' : shapeIndex t.required.colors = sid := beq_iff_eq.mp he
 have hb := List.all_eq_true.mp h t ht
 rw [he',hs] at hb
 contradiction

theorem inShape_slim (get : ℕ → ℕ) (sid j : ℕ) (c : List (ℤ × Row)) (h : admissible get j c) :
 inShape sid (sourceStates (slimRows get sid j c)) = inShape sid (sourceStates c) := by
 induction c generalizing j with
 | nil => rfl
 | cons p q ih =>
   have h1 := h.1
   have h2 := h.2
   simp only [slimRows]
   split
   · rw [inShape_source_cons,inShape_source_cons,ih _ h2]
   · rename_i hn
     have hh : (get j).testBit sid = false := Bool.eq_false_iff.mpr hn
     rw [inShape_source_cons,inShape_miss _ _ _ h1 hh,List.nil_append,ih _ h2]

end Sparse128

namespace Sparse128
/-- Expected signed row totals for 12 blocks of 34 rows, split by colour multiplicities. Each word stores its integer width, occupancy pattern over the shape's canonical coordinates, and signed coefficient digits. All totals are verified from the original rows. -/
def blockCodes : Array Nat := #[
0x14b6205da,
0,
0x309f5afeaddda5aaf8f8e7,
0xbfd9a672665,
0x14f16c9eb0086fd28c45e4142b63d5fe8,
0x7ac1fd7af18093fb8c06525b4b6e97e8,
0x29eed845fe3,
0x3068dfa817f1ac282c6ddca91e7654980ac47e0670483e331b056b26b3651c0377c3dc9c48d5553863700c0dc6e73d645250c291a01b7f903067ffea,
0x208872019851d6a8fc9eadaeeca820c69aaf4cb9e7,
0x1475aa3f27ab6bbb2a0831a6abd32de7,
0,
0x2256cf462f0ac20b64a0c0eafc971c73bf81ce54c113b9e2bb483e44d618f1c23be54b2d400fe3021189814bbb3ac81babdd025dc1110297be403960969e5014e531db5b00a512ebd98262c83702f01a3430cf20c990e3ca9e1815d39878d2e790067df8fbe282829c10be5680a0015b04c010c1508ea004601b25d5e9a3c39fffcea,
0x123ad748f589dcf15da4226698dd3ddfc47b97f6f9135863c704fa70831cc0a5dd9d64102bc194476eaf74097793f5fa1a0ba2f2a41e6f102bc194481110297be406c9757a68fc6fe8,
0x33ce7da0625bbb20ffb2f51ccff3021b7967903a1ff377182b3899df92f51ccff2c2b3899df90ace2677ebf9a6,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x89505dc55d296cb9d20c6b24f8561c25,
0x112a0bb8b0a54f2c66a3d6f03d45ea0ad161e77be6cbe77f98ffa9,
0x74d78acc5c7d3c220d06efafc460e3a7,
0,
0x5d05d905d0c2006ae9448f8321f78c174176417359a1cc633ec1b06999088ad9865aad6592940b94a2c94a05ca490ea2d3d56572f737ec0031b2d6d16316c78fe9f588fbc28dcec195b27eb900ba0bb20ba2337a42dfaa9876731f40aa0b13779a4ab208e9fa2acdf7430a823774b14bcbbc6b9020a592940b94a025d0de3de02662a72e24d862dff64c718dee795911d27e2d3608789bdbd4bfeffff7e9,
0x26f2839973537d6c08b13f9505d670001e6,
0x2dc5749730929a1b96dc370f3268c0479e0e5ea0108edbf5cf3a970fbac39f57e2e9bc7bab824ac0ac58ea5b9ccf28ee5370d216a923e3bfe8,
0x9bca0e65cd4df5b022c4fe541759de6,
0,
0x1269bdff90a247575f3b028c5b884a20994d4d8fe708192d16858fd048927d609db0873aa784d3511517f0147fb00db8f2213781ac21b5f6bffd5824f12d5d6b1252a911cb810de3579ccc15185a699a017b370b3d09f3680ddf160e0e4774c0025beb889601cb005c81534cb20e0f7083b8b924765c0318f5ed7c066460c45d80991d6ccc9e175a6396cedf0c1002060065ee5a21d044a7d03fa3644172eabcbc4c5b404b6c065d6d6d3df0c5332b39720b69106c324000d25867a04ba60c2bac00468822102015b4d9b44477e3b86f220bfcba322732666a4b26084ded5fd923c28ffaff9f607f1676d1470bd298600980267715560054041eb15a054b6d6e82f0b41384909a14c10942f2c147720ea7385ec562dbb30a5bd30d4c800dbedfdea02ca7f9be1200ac1d948a615db93771d0152db5ba0bc02b776f44380f0de5ac3c00628ea90fe00adddbd10c02aa516dc9802b776f444ffffdfbfffffffffeb,
0x6fe7daae940dfcfb55d303a0500f2670221dd26f2c27fd19b95bc008da568a3860983b39ff0eaeb84517e1dda366978830d85d6dde015d61ae8200ff172334a048a2672a68c1cd42caaf608060cf9cd0151824dbcac0db737c1c34bb1bb0b12f8af1e1b7eac0eaeb845180070be6202a81c80f741fb05f9fa7409f015d61ae81e07c44e0c2c00bc93dad4a03f0f642a35004586f06cc11286399ff41edbbe536783ce32ca6d0076b48bca16008b0de0d94203cc1f3bf002a8d1fb4e0043d6cfe160029bcf774c1e7196536803a10014595004586f06ca25b208f8f200936ea160786af7311ad611cf15f0b200ec83b7decc0fa6a2d1ac8ed793b3b5f0e84900505e039556b5ab007a0badfd583f6897356010aee1305f00f93531905c2affc39a6f0923bbffdd9078787191f81a638af20a8748cdeb13c8015e3be46d04128f0d67a48a2672a6901cd42caaf581913e0eaae04128f0d67c330ee33a9d4105775dea1039a85955eb00e959b16ec063e5b662a9a31276c1e2a1c9fe553e00f8ac245a1607ec411989c20002f77628061ff293e6079c6594da015f2cd2e4bc07058dded1823004ca1240b3480058ce17e6a36a0f008add8405a93add77598b12e7e85f6a806ac9a503900546a0623e02e0c2af850079c6594d9e0456ec202d9e3fd696b3d013ec91746001caab5ad561197613920c0c332487eb83ce32ca6d001caab5ad5806ac9a503901398d8ef7781fe4a334e00456ec202d6110c0ed43801e719653678115bb080b66b57448b50c177ad95686c08bddbaff0425581a267300658bcd8c807c2f35dd94072aad6b5601069d587db00658bcd8c6151807d99b010b71b960580e555ad6ab02c9141febc0e880afed44125290ad6483a202bfb520272c67e87e3a466f589e4748cdeb13d024d8a1f08e005cbdb41c200b97b683840172f6d0717ffffffffffffb37f3a67ffffdeeffffd8e331ab,
0,
0,
0,
0,
0,
0,
0,
0x25eafa547b2f57d2a3ee5,
0,
0,
0,
0,
0x657906cba0caf20d973e04a7,
0,
0,
0,
0x1e122a3e66d6a0ab0291a06406d6a68fc0ef46543f8ce236618b6301590b370dac404b7de0bb03d9d291334014212441ebc21970ffcc1c356b16a3c2e4e61ff1f7a009b3364b66ccd21b356f6c0ae1ba9f7cc1474bb9dc300d4b20655dc3d9b2f0fe7fffff0002c,
0,
0,
0,
0,
0x1a268276e3dc5ee9b7fd309174ab108c94a6c946dfe58829b77ad413ba3f3e80d204d49e7c1b48370ac823966e7577ee4f20d01c43aa9e17187c2836b27aef2d1b07ff2704437a9e08311fcfc401620123f932bc3177220957c7c798f94580ab96a261fc3052c80c602e40fd02c0c5a4bcd5b4330457ae26902a1ee4deab0f3e7e3565c0217965f8b02843d9957fe6240be113b56203d503185d25c15ab0ce4fc1886d0b44491ce414856d5bc0dc64962964c5f99ca8791c06e96e4163018c520dec02d0e176bc80141e4c8a9de2b8eae17722245c07d112d9dd7648300e95f49b3c55b9fd2ba3043a1d8045c1ad6db0290196829dd61ee63f3729f3033bbcc3cd166abf95ef403a0938a7f052243ebfe0156518b58c04756d8683705f7e40640c05042df6a31044149eca01b464f7d030f3e7e356602cc96aa65802cb743279c11b9808728dffffffffffffffaaa,
0x203e36b3380d3fb00709803bd8b03c1026ccc140f30a87c559f5208dfac31a9e78ae3ab85dc1a80e53b510855e7388c0027e10e0a9867355d5fffea0195767e90456306f17414608a4bffd2dd34120c641d546c7887b132d5429f7019dde61e6803a0938a7f0a1e4957e37103eccb3ea00368c9efa06046e6021ca0b895f3a7fe175f653e769135f1ae2e64165a8c642ac1df0a2c6af8e13a9ee6230ff261f918613fd85fca3017a4992f4280c5f3dea811adb8e7a7de50b0bc6e08c4949ed6bd8076ad015304018be7bd50205a1dd4a738c49944aab707503fc13ef09aa58ae81035274d2d75c237eb0c6a802082e2ffe50d2c00746f612be6a7d7012d9dd7648381cc0ef412408dfac31aa007303bd049055b9fd2ba384ed2e75d5e21e32fea39606b5b6c0a401a80e53b5081ad6db02900b325aa99601ad8d15d214777e98d4e38afffbb720a023d9960bd277016b85e90884c30919f81c8a57c8280a4487d7fc001ba5b9059c276c2da9ff8633738d60804cd764f94a03655e4d55141ec09df40716e9383d0f2b12e345630936405f6da16e98248f790cdf7385ee144eaa41ca36212b01facf00bd6cbec508bf4f83122924fad85919c38c17fa98441c95fd6eba054763deedc16d43ed29f01a93a696bac080afc319381916ac2e08031e02083081e266cf457c182964062b84096ab42601375f62e7c01c65db7249c20a252de68077502999a80322d585c0ec4cb550a7dc067779879a111824473f4082894b79a01051296f33c04e427e30000e824e29fc0368c9efa06046e6021ca028afc6ba7c86a4e9a5aec078b60e1f2804202d638b029121f5ff0046fd618d4f0215d40c21611fd93b77b427c9cf83c302ab40bf751060a59018ae0e564711cdc1041717ff30515f8d74fa0d95b9e37d607f4849f8b00415bd231001c8a57c82708fec9dbbdc047b32c17a80374b720b47efffffffffff7fffb867ffefffffedb9cc3b5ab,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x9335eccbd8198b7af913f034ee42daec9335eccbd7cc4589cae789b345db296a040b6cf50e8361dcafe718d8772bf9c58d8772bf9c6911f6f2c6f600aca39c1a8afaa5b341588f56a168a509bd8adca3e6247a4a089026fa56cef516122cb797223c8ade129e2f35f14e96dad706365cc0f2fea58ccb2d4c043d0162032cf4b46c243bc47aac028768df1ef004d8626a363108f613e906e9e2ec3a5838a07333f80fcfe7e6fe80b48a0d274ffffffffeb,
0,
0,
0,
0,
0x4e583d3ad20121d174d94cbd76604012597bd32a441069b10a56d08b167d4f404ab1636540f0c8780410a2ad3674bdc121d174d934fb9475577ceb6c87a64b1691fb27e8c121d174d945c587f9a8fc4f5eb8d117c17f3ee5ea34d33254dc7d2d9b1960b05ad200a104086e0720cb1463e88474f687f6f39fb39aa7e3fa030edb245ab4c904f72a6842413dca9a1033f2e498c02413dca9a110e98ced0df0fbca5c4dd1701f2eb798143fe32111078cab5f8041958423b33c1827d851c7035f367ed404161481a8b057195864a012e02666a70a8a9a99fec0fda3c2a5001eefb3fb4d0a7ffea,
0x3111f99947e14733fefe3a4a96c053b6c447e66520052c138f0b60e73593d55c47c3c7dbc037afbb01ca0f86fe2555006ea03c42d867f0e77d3782fe7dcbd469a664a9b8fa5b3632c165186c6d056819f9724c602dc0a92529ea1375351138cfe1cefa7019fc39df4d851ccffbf8e3081bce25db111f9994809cb07a75a4048745d36501592451af8048745d364e121d174d940243a2e9b28e185b7a08fa413dca9a10d8772bf9c62413dca9a0e8458b3ea7a1fbe8c700e609562c6ca809ebd71a22e78643c02080243a2e9b26915ee9d3ab8243a2e9b284827b953419209ee54d084827b953421209ee54d062d6900508228c7d108e9e64402e8bcd8bed8f4b0e01f794b89ba327e2ade57607f6f68b520a1ff190888157734dcda0304fb0a38e3c655afc0201af9b3f6a000675d88da052c138f0b68da2081c4b9d470f33590928cc93ea60debeec0728830a30d60b867f0e77d3797aecc08024b2f7a65488a00210f3a398b14f86f0e1db648b5699d6d90f4c96c9f8ab795d8bed8f4b0e01f794b89ba19100ba2f3607f6f68b520a1ff1908883c655afc02055dcd373680c13ec28e381af9b3f6a000675d88da10585206a2e49bec9d7c404b80999a9e15153533fd85454d4cff60f0b81189c7ff6f73bf7b799b2677b89dc06508050773c4eea,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x1d698e57334cc4a4c5b5a6,
0,
0x15e5714cfb87a28e1c12e25747173b58047c8be86849ea0cb4144601d31e3920739029a1189cea1637e21a203c4ffd01ce40a6849ffaa,
0x9cdda1d125996e19733526,
0x2737687449665b865ccf26,
0,
0xf5382f9253fa39d2df72c8c943d5b106d5718dcbb48bdadf3c1f4373aa124b449be20773cce0e4a9be16049cdbf30db06ef7104f56f20568466eabea9e97ede9c609ceaa38795532d4e081d7472550bc9da5d404d581bbdc413d5205ca1d2f92dea801eafb84fb6b1bb538798fd5f6843a0bfb444ae225822413a86602f6527508933e0ec8407e77cf67be06ef7104f588bf32742e88d853bf32020477d9f045c016110626c7fffffffab,
0x3b159001373b159001383c42d079f33c42d079f4dc037d10201d125d96a031a828,
0,
0,
0,
0x7c585e4370018f43b85461b7d9b800f0fce5d2437995484207b440767c06580917e9fd63a8032c2ee680d979ca42596730d0b95ce5807cf1ad5bfc6df66e003ba2ec9742dab109312253b85521081ed0c0af858db1385bc0fe966c0d39fb662500535a1973d0a3e9e572ac28563c0bbd100beae49e16dea95d223310e06801d3e393be13830f0ca799304105bdd12f551c364a06b02786df66e003c1a4b4d2825e2f1a0ad52501a6cdc7db58ad5194aa301b5ca43e19e06804d0b3f02dbbf5a42c0a0d776e78c0b9e5797800001244d3850512dbc38d997533135d1805027c0790816ddfad215c681cd181bf869cfdb312705bb9412968092cfc886d0093f415bf20127e82b7e381efffbffff4efe2ab,
0x1d2c08b00baa2429cd56444e12e83878d4cb824af6b8b7e0c0490bac5d42916581453fb59870f54e1b01053c11bf22822fbc0d190093f415bf250ac78177a202fab927858e77ab2c499c0c64a67db3a13a736416099fa34cf38b6efd690b00d984ec9f5300d87bd65e450051f359024fd056fc85e209d4dbf1a678ce47ec364b2a2b818d4cb824af64d19e7eb7b29f23363162df9c52642c29973bad676a65ceeb59d96ddfad2161436bc0a72082a1701179415e62536280d45da547580776eaee91893f415bf200cc51302c66a9549bf6b826ab539ef703e2e5042686ff2b2d91f9a256c3394064106e7b2e0ab0a29db6022386342ed888e18d0bb82b23336539804144c335834b7128afe0e90e70e0468a20e4b2298b6efd690b02b77e129b2893f415bf20093f415bf1c381a0074f93174f93209806740c6042b7ba25eaa3872b2fab5c06313d2899d00092269c286fbd5b728012ee54a879c2e795e5dff8b6efd690ae1a966189df855eb48f9cc093f415bf1918530a844e25b75f39b0096dd7ce6beb8c153966e0c7707c393aa14f846289834026859f61b2ed1e09986cf5cbb120093f415bf20034361ba9600d0d86ea60512318914418b6c523319bf38a4c85636fb37001e3f00009ea76a95c4074c6062db148cc848df0aa5ff818eca03e164917b40b618b6efd690b00420296a23057f43bacfe56a8ca55180a0bdafdc602dbbf5a42b849fa0adf90093f415bf18651e18b9ae424c4894ee243ea283cd619b20585ea147f77673e0002489a70a02212c39c581c8909a84b9dd329100185f613e948d00092269c285845cd6d28aea6626ba3019b20585e9a924e21da1220f9ac844980092269c26019d0318117ff7ff7fffffffbbf5e70fff7f7bed775c81b92a,
0x1425d77c86b066ffb5f339f99bf500a6b966e54b46269134d253449aefcfd9280260e24ea668ab9788c607ab23aaa5e140105c5a1e4a7b8376a44f4e113f82e019113f82e01897ea46dbc53ad68e2ec5c545e107951588c254a301689d52e808fd55648a0fc509857f81bbb7ee0c02e316ad8082e316ad817fffffa8,
0,
0,
0,
0,
0,
0,
0,
0x487ef77e6e4,
0,
0,
0,
0xd23e6782b8d0c097f1a47ccf056d23e6782d1c24,
0xb822e75617045ceabf5c1173ab05c1173ab02e08b9d57e5c1173ab0fe5,
0x64b057bde0a5,
0,
0x1a792eefa482ec00d2f9bb4a8c2a0280010025,
0x7875f7d6c983ea12a80c026ef57a339e19f087bda0c2a7628344d801ceef50686c503619f3f7a7c3331d4002c9b2da48022b2def40c6896da68106478a2609b2c7400dbcedf89426d7c03406ef8f7ca60351f62ee3c018a6885a5d801a69b3d70ffffeb,
0x111fbb5487c0227,
0,
0,
0xa62d30de6ccf8760e00737872b000821d29b94e4101080200000000028,
0x6f71489605208aeab5869d82fac26001bdc5226058d11a4dc620d1aed8b187e10e33c881781bc9d020bc0de4e80e14207392d005e06f2740807ffb9f83881ffee7e0e42a9b78ce6394063c6adc81a1946be6b8d0860b4d1015823a39a40a8face871810702cbd2194063c6adc62aaf2480680054ba51c301345d9b1d3802e62964f0191469499c002e62964ee285f0b413a0444d3213284f60a888a99025d74fb4e005cc52c9e0b1a2349b9020d1aed8b20b5d213ade01345d9b1d41025d74fb5000b98a593b86ebd5572f0191469499b88346bb62c610f4580ab38017314b2782827529cee053818e00fe0e2762bc1a0bc0de4e80e2f03793a0401ffee7e0e42f03793a0401ffee7e0e22f03793a0385aa26cd99c16a89b36668cfa728bbe0114b0529160389d8af068009a4fc57797947191746ccebe1aa7015a545440287cd5266fbf904e5f4a68c2555376f4d87c2981965e191469499c04f21b4192900902bab3f39ea40de07e8bab86846208e18791936bc4c2431804c62b01059e5daacf66841ecc120303041397d29a286ebd5572f0013199b76999e78c97cce60cf37fed99d10c64d7f85e51c645d20d6763238662e2190aeb007c29819660437f5168f380bebee37f6dc0d12dc9685a1657951e2f79b60cd602e43d3f00e26aaf3efa00214d7c6bc0757c1a88af8fd2f396340232c00f947aede55667c00d4ad08bc3977e977aeb6359d8c8e1a002828beb9861dab8bb2184248aa84d408ed5decf7802ffd817100f885f190805d310b28468b73cde016095da6aea6826aaf3efa00871d6be776045625cefc0158f64c0ae1781bc9d020bc0de4e80e1781bc9d0201ffee7e0e207ffb9f8390041bf26338236a41f427820de0b232800466f34e7fe8fc07ffffdfd7f5987fffffff9ffefb9ff75ea,
0x2718233d864de540adcdd7d1ae4bf7afa35c97f101c0d05a620d95803013988eadb401c0f5c667506cac018141e018be9b5f40e90de4ba621650b028eb4fda19f384b67,
0x3b7dde3c1696d253e30a3f5a7f3a014e063803f04cc29f5bac76a644e2fe08a582948b01c4ec57834002693f15dda3b9f6b47ad0de00e384d700e3a197418f669aeb20939c5a3d920d0045c8114000edf779022908c4205cbea078309301788d011c4301a4bf10101f10873b58ef9660833821ad0627ce04d55e7df400c5891faaec045625cefc01177dd477846d483e84f041bc164650008cde69cffffffffea,
0,
0,
0,
0,
0,
0x2cce3930718eedca93fe5,
0,
0x421fa3bf4d087e8efd5a5,
0,
0,
0x1da0f2e3eaa1c2e388013354fa4c21a9d8c5dc13ca36678d953fb1b3f198c1f1835a38986c6b66c5d00db0e37e8b6f97a1b7f903069ffe7,
0,
0,
0,
0x1d7df23d9c13c0d78a0a1bdf87f90fc25a200cd539d65d4a31be2444a3d8ce9ebca1d84f0ba47103b9836f469b8c1691bf6fe588ad12c2e0309659b760e13932876b6c763f314de0651f260d270e5279c287982f44ce9d0dc7d5e335608ed3cc017101b0f63c6011da7980306d51f48dc62647fa1fe00ba47103b985e6a6dbfec08ed3cc01804769e600b023b4f3005811da798033ff7effbe9,
0x176c60113fa17dd7377d5d07d46960de708f222ce6c6008ececbffd00ce1650afc6f188c33e7c861919a187b1455a135f6e17875a7b20130cb7a4e9ea091510601b508cc6f7933c028e693b29405064b5cd480a8bc85793f091ef200f2500475ce7d72ffffec,
0,
0,
0,
0x2a2505a89d8707314c9a000d0f78ef600687bc77c9826deb320151282d44ee609b7acc7e544a0b513c0004103b8000000029,
0x256f6dace186f5bb41fe48c2d97c147d82c9ddcc401814381fbd35814381fbd36010453568fe000de0e986e8ace274e0d401b3df4120c02a0c12b6bf02a0c12b6be80b979397f600b979397f588e48fae4f3067952e80d4819c2ca15f800896435ca79b156d685018e9a04f96c20d0f3073cac828ede181780f5de3b33bb00cd258000a893d1ab6dd780e728f26b5811e1e14255065b51e2872007ec192ead0da6402beb501c820b1c4385b1cec54f781102cfd8018271bc13b618c12bf8971e8838c7604d9855d3864833014381fbd36044015eae010838c7604da0188216cdb582cc74085418182b0a116d813a6aed624003333a4c240526c815363823ebe43f2202cf618ca6d802ead89650814381fbd36007eddac38982a0c12b6be82a0c12b6bf0010811bde68010811bde70010811bde70010811bde6843d94a135380b19fa269805c73c50c4a023b4751f8d8010811bde70010811bde68b79de5b47f858f2a445d7858f2a445d84434006bac8849470183a0241f9535bb6029ea1f12bb85575875c27812124c3f96807ec192eac8385b9932b7007fd4ef8000b79de5b480058f2a445d8058f2a445d7802b4e661500459f2953e58300e66ed2600f3d66d1cea6e8d090fc207232df07f181ca6f3fe3b810ec59f15613d2daff04201d1bd8786404fab9a5041812124c3f97003f2ea543780d858b3457807ec192ead0052f254619808bc3ac448029ea1f12bb8099b0c4e34007514da322003f2ea543801d1bd87864000bfb00813859c2de8af8809d956955204fab9a504180810fdab3585293e4796f8010811bde7002ead89651003f2ea5437807eddac38980e2511c78b0010811bde68052f254619807eddac3898010811bde68010811bde77bfcc7fffff67fff93d677ffb97ffc07ffd83bac,
0,
0x1444fcbcbac52ed652cb4279aa32b3d03385942bf00f040518b0859cb2a17e1012fa20f1b8112c86b94f2605897935e3e041af16f0329c60c16cd61ba9aeffe0e95b55b012ab78a72bb21e79d41861a3d7abbe2013c7432afd03b617dc2225c8ab9f9b842d236c404c2ca187196cc22e9ad000b14a4f91e5bc566423ef1c13b60ecc3b000d970f0deff7fff3aa,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x114791c5393b60b4cc929c724e7ef52f1bb5e1d5aa023a9f4ea681bdeee83a4c1d07beb85f2b8d15e4cc00892bcbf53167862a872c90eb9134101b65270969010d4b175d72990236cbfc1def9f895c29ad5f4c7d01a1394494004f030d53d05f795ef0482b2ae14583c271b9fce1305dd73c55a00b6d5d65ff014c6b511e0134e852e64321bf5206108e37a712181fc7f821cd0498af0a59712e3caca8cc12384466f70bef2bde0904997e5d14711ec73e9e30256f49687b04cdc14060c59330ddf5003347b94d4c1775cf156805dd73c559c6128de4a442b5eed24f0c203bb2ce68097361a223c2fbcaf78231265f974520347acaa607048e1119be013370501847fffdfbff7d9ddc02a,
0x147e343b7ee3fb7f7306a02fc31370860dc0b0de2c5bc391af6fd043d9de1d78bd8b939d1403366ce4561828bc2ff3841f6352dc58e3f9be51581ab0a40b3796d4cbe2b904728bb6ba7894d9ec2b1421fbc58788868288c2db8073d13d0970156d84dea000fda413df004ac6d35ac082a38283daf041b1604caeadeddb34910e0803f40e3d3989f958336bee1b2a51ded5555209a8888e1f6338a45cb2d857c225048814db235e9f87925d291b697ab3dad2180a46c34980249fd30bde0b58e308356adcbab43b8028e8c0a4ae15528c8ce185fa4e024d800318c641802698b251f6043c84ab82171c2ac9d80117720575013c6aca749e0a3a01eb54013416809600a3a01eb57837590003080d3cfde937815a69fa4002d8775237f81a6f4100880328e30a1a008a2fd85260c5f5e12f3848d4f073d804fc948d8d8317d784bd017c54d51278021348c54a1917ceda38815a69fa3ee10dfdb538e83adc6fc9159b4beaba3b299224bf75acf8f4d11eeae324008060775b0847648ce132cf3e09d5400a763810c86c046e006f3592b904449600c0e0f864cf8cb801bcd64ae292bc302c8c89d11a3c16603807bf14f0a2266dda312435ca456300145a3338e0337f8fc87e10328b0e622e80d589ba0897ea387581e6267ebee175b95b1f1847c656777e0771b6f368eb7e198000c0d25401479e52716e6e04022c7fb0dd60337f8fc88090e2daa16618a9b3f5f0033d44cfa86150259bf5a02698b251f8150259bf59ab74b33af560545bd30f206018d8d5be0e4e0c2c6385e9a3a283808f3a638e981cf3c0b88e00318c64178296cd18cd01db54fb4bc005355c23700228bf614a7feffe7fff7fff37fda67ffbfff6f2f758c2312a,
0,
0x2404cae21c04293f6a3140071295d3f01c370869301c08068e94039fb3e5ba4033dfeb8b62af598caf6e8e973bf564582d46aa014eabec91d7d313e44c655c80ab1a9e060043555ebd88ef2c8195e0386e10d25c368a4be8e824e13b1e7d013dd3623ad1fe9ed958f40e1b84349001c3708692c17cce90051042fc9b9808070dc21a50fe7ffebaa,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x416aee13e7e0b57709f40416aee13e7d40caf3810715b409ac45c945323754715b409ac4603f78685bac47609bb05b078233fd938213d0dfc83c36b851c5501b5c28e2a7c36b851c5500d62a79c490358a9e712330e8400000d3b0202a,
0xaedb919e86ea8f0b7b2832f3634643e1ec17e6217b2f3634643e7729fcfd1a16f375069c62bb6e467a1a0c92b4db983c119fec9ba0c92b4db9678233fd938043c654bc3e2bb6e467a20f0467fb26e10a6285a051d51e16f650576dc8cf439d51e16f650576dc8cf440aedb919e8882d5dc27d01cd9439f836cbcd8d190f96f375069c65bcdd41a71a0b57709f3e1b5c28e2a7b2f363464401b5c28e2a78cb35a712308ec13760b60a4998f5e76004b6cd50b20b57709f401b5c28e2a820b57709f3f05abb84fa020b57709f3e2b6813588c0ada04d622e82d5dc27cf86d70a38aa02b6813588ba0b57709f3e2b6813588c0dae147153e1b5c28e2a80f0467fb26e20b57709f4068b9d639f01ac54f3891a0b57709f400096d9aa1637adaf70df00ac700010021347f5d8010020002a,
0,
0xea8f0b7b28b79ba834e31953b8216a576dc8cf43576dc8cf4436b851c55036b851c54f0096d9aa150096d9aa167006e1028,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x985a706bdf2bd61236afc985a706be086931b1379e1a4c6c4de81aaddc9eb7044a0d65fe40c6c7ae9cae8791375c9850f226eb92cac5cacfd1b50f226eb92cac5cacfd1c0048020204c2b1202a,
0x57ac246d600985a706bdf15eb091b57e1aaddc9eb70355bb93d6da1a4c6c4de750f226eb9302b172b3f46c86931b137a143c89bae4b0ac5cacfd1c15eb091b5802bd61236b0044a0d65fe30d56ee4f5b61aaddc9eb6c4c2d3835f0025fa38c63408941acbfc801d4e6cb21086931b137a143c89bae4b0ac5cacfd1cda89961d600da89961d5fc3498d89bd043498d89bcea1e44dd725ca1e44dd7261b5132c3abf6d44cb0eafe86931b1379cda89961d601ad07a13f371ad07a13f3850f226eb930976beeb1300976beeb12f36a2658758035a0f427e704bb5f7589796a0af500b00107001502d30065598100420002b,
0,
0x57ac246d60355bb93d6d8720b0da7621a4c6c4de70d263626f46b41e84fce35a0f427e6c3f17e1ee6a1f8bf0f7367068a1029,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x25a3d72a9dbd3269ba321551a61998e011b85d5a7206fd63cfb92d1eb954f09478ec37fe72c8e5a527031abdecfe3f9a6ce8970293864e6280a6801db445574cf5554029a0076d0d040182873e19b6287767202deb1c13c0dfac79f81037eb1e7de81bf58f3ef206fd63cfba06fd63cfc081bf58f3ee40dfac79f8206fd63cfc1037eb1e7dd019b32a34e202070c30011ca921d840f971e1546c53b1980f463e5c78551c52bf14d10d9d0473c20e053b1980f462250b0398b0eee91fa52295f8a68870472a48760e507caacd2f14ec6603d208942c0e63002dc019e7e1c6f23256377ecda2fb6f7fde829,
0x6be39f84ee35f1cfc278206fd63cfba06fd63cfc081bf58f3ee5b4526a1882da29350c3849691cacd9f8a42111fa29189c7c8846c8b244de282c6479b382b8869900a93f9cc18a70b8370392a06052af374c60ad288ea63e5c78551c06deab5f4b1af8e7e13bcd7c73f09e015830eaa9340dfac79f8182b4a23a9c60ad288ea65a6aeba6392da29350c404640e216bc0ad003da40305694475414bf0269eb8d4e937b3e081bf58f3f040dfac79f7111788ec599129adb78d060c1bfcc1e2250b0398c206fd63cfb9037eb1e7e044a16073184b47ae553c2110afc4cb88942c0e62c44a1607316125a472b351965406cba0560c3aaa4d930f1f5f1429189c7c870ae21a6403236459226ec262caf4e408b2e833c394071ba38c405c1b81c94c132038256230569447541f2e3c2a8d84f9dc487c0968f5caa764b47ae553c206fd63cfb92d1eb954f176ed9d86f681bf58f3f017a7b9fa2416d149a8620b68a4d430ef4c9a6e8c82fa2c13bc592d1eb954ed621d99d070ba6b968a3f206fd63cfbb3521be6370778b6ceb46702f206e40324f3e941192ffd5769fe0d7cfa31705061a4598f17a7b9fa23836b627aedcb2507ff7d62250b0398b084f3c71b38702f206e3c3f15bd707e37867598bc7a64d3746382531f0166c32dd858cee4b47ae553c07c0fbefcb82e428d186d606ecbe4e0702f206e3f0ea5441f7802baf607450968f5caa76001b06739f2c941ffdf608942c0e630213cf1c6d01a9dc74c500b46cb089db7afff35df6dfdd77d773f9bf7ffdb7d5fa80029,
0,
0x35f1cfc27760ad288ea76d149a8621128581cc61eb40156716be39f84f0abba4968cc346bab69682f0c68a140006f5427,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x238e7371a80a4fc980be00fed9649581c0c43389f01a9410be870e955b7d78c1b807c429404fccbdb4d00fed964957023e98acc7c111647f2ec00b084a23a01e428ecb7b98f0ee9eacf6b582be687198e1ba755e8482b229c053effd2cfd039b2cb6a470e6cb2da92007fbe4ed6f1a14302250df5b1c05bf006c0b4bb1504ed2d902c8022427314d00c1c2ba3bc3a4273badcc1b02d2ec53366c8e2a25e19d602a,
0x270787075c203019183bb306032307768f870509f31c133fb286900267f650d1f107d6d252f0197880902211647296e1b806bb71153f0778fd4c8f6dc9f01e289d14ad8d574801516454f5f00b7c9220cc180c8c1dd9c3019183bb41f0e0a13e63004232bbb441333665d280133fb2869004ccd99749f04cfeca1a3e41f5b494bc0035897d41400f82f2675c02c68441f0600fed96495022688eeeb3809e87095c4004c2e9dc20160d87948ec035db88aa00224a02de00019ac5d83dea2514637d4009133193df80f57fc3efa29f7fe967e83a4273badcc064eb2aa580985f9a741b1cc205b65d039840e12cd02666ccba5004ccd99749f04cfeca1a40099fd94347c08e19f556e094b6206164011f4c566400a4fc980bdc2666ccba4f8289f44084406752b4a5401333665d280bad335c54b839b2cb6a4701f0c81971002df24883300ea40f77658111647f2eb04246818656044591fcbb00c146f080601765959a8f02acd970e46022427314d00f214765bd80c1c2ba3bc066b625c8800e6cb2da9200d81697629f8bfa93c1ee140076d56769b07cc9b7c55a0002b,
0,
0x1a0504af92cf870509f31a0fada4a5e06032307766267f650d2002df2488328c06460eed04cfeca1a3e05be4910660e04b5029,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x2b56dfacb815ab6fd66061a6b2b89148a9a7c3ff522a69f1000c34d65711c07b70c157669a6b75b001a69add6c001af5768a2227ac982d0037f1a5e28f1869acae238d34d6eb60289534ae5917d7d03717f34d35bad7f8d34d6eb6007d15d1be860c2839982070739b89660b3df4d4630c9d2f2683606bd5da288035eaed143cbfb4867fbc6fe34bc5207bfdbddeb06f8178347f84f00b53a0c2abccef7306f817834800aaf33bdcc0156e16da9c27805a9d089e9a5c17430aaf33bdcc1d5ef1d34a02444ccdee813c02d4e83148f4a650e055799dee5ceaf78e9a50155e677b97300eafe8c789113337b9c0ab70b6d500cc6e0b8cc067fdfcfb77ffff829,
0x93d487e9d2317e0f8a6835eaed14409e016a74270739b89660dfc6978a3cf4d2e0ba18aaf33bdcc09113337ba4bfb4867fbbabde3a69409113337b9832e98cc11835eaed1439a69add6c0018f251a880aaf33bdcb9e785c60ae967be9a8c60dfc6978a39a69add6c0131d3ad781861a6b2b860aaf33bdcc018f251a8811499f337b8dfc6978a3869a6b75af82adc2db538aaf33bdcb9002e1c4f0093d487e9c9fb932276324785321698dfc6978a4035eaed144035eaed14389e016a741948f4a650e0aaf33bdcbcbfb4867fb8dfc6978a43abde3a6940aaf33bdcb89113337b982adc2db543dfedeef58300eafe8c78663705c661869acae23b8f06f86d39af8c33375d876792f040c8c94413198da88bc3805ff4ca3dc018f251a881ab0486d30100114af638aaf33bdcbada4c090364bcc1c8fbd99da987a09b174acdc3c019f73b18a04edd3ebcc6b93b406861e577204ba1a69add6bfff7bfa0747895dfb7520018f251a88031e4a3510018f251a87f20088857811499f337bdd38ad2963900114af63aabccef72f8aaf33bdcc033c010c23b34ab0f4ec153b13e211afa4c1b8d21a69add6bf967be9a8c5967be9a8c60ffa81d2c8018f251a88018f251a87a14421064391499f337c5d38ad296391499f337c4bef0df5e80aaf33bdcb8aaf33bdcc334ab0f4ec1002e1c4efa347cf2ffb800fff05157975f7efff7fbbf7fffbee67f80028,
0,
0x1bf8d2f14722933e66f809482e510359f7b1e0a0ebe109a3cf53ea78d3d814a30f606853ea78d3d853ea78d3d7302460b6e845267ccdf02e534041ed1bf8d2f1471bf8d2f14822933e66f822933e66f73b379b67f309482e510414539f62f6707effc28,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x8c3d00154b2139b668b1953b860d19024f556c5fe5827fd10d315b26eb5e38ee58b7219c49eaad8bff0f1633a840ab4a77d871989abd78a81c0aea790de66b54432bf579f0b53c4049eaad8c016fb94e6898c5f66777c4127aab630018b48fb6660cd0af2209e7320722dbc3cf1b77d323a72d0a2cfc49eaad8bfe127aab6300145a1cb7378a2d0e5b9c03580729b389ce4cf1bb0098272326d84f9b23d6ac2609c8c9b84f0e65eed04ff04a7f9f93fc129fe7c6b0712e02033e3e8a5400d0815e05223ea9598f5c1f76e3bcee07ddb8ef3c0108c7f9fd90bd040172c2c5994848e1c4abdd78c0a36827428025c0046db07420c8d5b81a8af87d9327f8253fd001f76e3bcf00fbb71de7602d8114cb80970011b6b808463fcff0146d04e84e02d8114cb77fffffffb2fffff4a9,
0x28b4396e70145a1cb73780680f0ae96217da2af2c02f9bbaf2de0d366087c787986687ede19f1f452a0002d8114cb8372a302e5586d0294dd863e3649a19c094f784adf06a1d42025a106d0a9e8865be894319388967aabf8804b8008db6050d22f106e1e6b0e38440274d071f2600b604532d89ff3f502b24687a94a6004fa4a9bb3e051b413a138f081f74d6a0a31e65c790682ade374e14f8f8ea77828b4396e6e145a1cb7380476f3cbefe06fe2b3c540462bcae3900e7723359780fbb71de78068749e07000e2454fc5e4f7c023af6028b4396e6e087a09b66784221156d980a2d0e5b9c017f5aab3c61b1924e14003963af1e4e081b1f4db40017deb43661ac8486a638206c7d36d00fbb71de7783d0e5625a607ddb8ef3c004231fe7f603eedc779e008463fcfee5f22556e2608bd691a8e6286917883785734c865900198a65547880198d7d361b239b496e0b43ab1b6760516872dce00fbb71de7803eedc779d8018d02b1780108c7f9fe0146d04e84e068749e0700a1a45e20df214d55fdea22eb024ec8e32394c8915af11a6ca576320d76c19c1b44c9acf280a1f3a4250001c3c921a01dc1a2cba80c1635e13960bd3d97f058146d04e85028894c3de3a7e59a63b960af736129c02609c8c9b63b91c800d604aff1f8fb81cfc9338e981e92bd70de127aab630003515f0fb26614cb9fac202136741d901bb801147f916ef27bd301a43b89c71878ca54503e0b62e7369e01f76e3bcf003eedc779d86859395bae292f98e0f401a1d2781be46d81de40e0ecaa5ef5c027f3c94b8601e92bd70e0093d55b18002f475e6cc64de255eda5824f556c5fe1bb801147f849eaad8c000d457c3ec98c894ce6dae0a2d0e5b9c00fbb71de7803eedc779d802d8114cb80b62e7369d80fbb71de760afd03cce4008463fcff01ddddf5dc1850d22f106e09fe094ff409fe094ff4000b604532d8146d04e850068749e06fb7fffffffffffff76dfe7ffff7efff7fdff363aa,
0,
0xa2d0e5b9b07ddb8ef3c0108c7f9fd14348bc41b1e32951410089200a99714348bc41c50d22f106f1e32951410836854f4440a2d0e5b9b6275782b6b07ddb8ef3c099ac8a3965aff3d6c0b0a2d0e5b9c6275782b6c07ddb8ef3b133591472b0108c7f9fe14348bc41c1e3295140f089200a9987e6effba8,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x1687998d17caecf24b01e576792580f2d0f331a2fe335e0ca980aecf24b020e77f3e2fd02bb3c92c081687998d17cb43ccc68bf8f8e5706b040999234c7ef58c845480b43ccc68be576792580f2d0f331a2fb0b3545c0bd057c81cec6e33d4dd5ab32a55a12d03ef061c0daf3cfc825aee36f795f29451971ea6701687998d18250300b2ba0654ab4259f366c022f85c3d14829,
0x1c191c3c387015b69ee280e2c065febffb11c94d60d5e3e2e550206a4a8a504b52dd4f5805c1b04d74602b6d3dc4f55469a2afd9aae1be21bcfcf8a11a80245dea58df7c8559938dda2c98a6580b43ccc68be9afe5e01971037fe32bd92f1aabd341bd6321151e831b5b841818e5517a7bc7cd1bae351b1356d833e8bd5bb7d9c995c8e7b000062c71f750ab5e1b9a691650d7dbd7995c8e7affb626adb0680b43ccc68c05a1e66345f26d9899c73ae393ba5f2ca8ecbc312025ddb7c84c2d0f331a2f9687998d18144baaa1566e7380ccad8226d5be0118aecf24b01db505dbb850aecf24b01f9b0c91714fa0c6d6e106165fb8ebd10206ffc657b81d6a51d94081bff195ed859aa2e05e2ec14ea5471760a752a47ff7f8782f800bf800a776200086100001080029,
0,
0x2bb3c92c07b2fdc75e87d8ca69514c341df4328f8749fe327ff380a58ccc7fe49f275f13adf7cd14ff0000028,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x41283c60e0183089947f71894f89e041283c60df0a317e9f1096faf2569b03e3505cfc188dc9f1d714aa7994dc064e2e42140a78faf5cc9317a1f99f25b91f23789317a1f9a0039bd4063f1b40242dab28f7b2cc5f51ef6598c028f7b2cc5f0695aa98d00695aa98cf0c120dc03c07141d55272b56b4a9e4290420e06707208b69302173affbcb133299296c09b30be2b7090bd5dcf41ce5a50c240dfd5833ff17092e10f301eb4a73c479faf1003fd1f260a8,
0x898820ce386dbc74f5a293dcf82e994aa8fcd200d25cbdac7bfc9d506dc2636c7a5f799c8f01095b767cbc68fb102fb0a7c0683d97d0e82ff2f3f0616235997d99b04220a3c068f74f39e1b0422110c0c219b71e9a0ded317b394787385240485eaee7a0adf26f73d9a817a6c120a8ef1ce97807ad29cf111310419c820941e30700518bf4f88498bd0fccfa42ff236af97c6aeb298034ad54c679ed116309d8fa25374d38da01216d615ab5a54f20e72d2861186feac19ff91310419c828f7b2cc600c120dc03c0c120dc03c147bd96630060906e01e147bd9662f860906e01d947bd9662f80f5a539e180f5a539e1947bd9662f8898820ce3860906e01d8c1844ca3fb8c4a7c4f020941e306fa0941e306fa0941e306fc98bd0fcd00be357594b81f1a82e7e0c46e4f8eb9ed116309e039045b498032717210a2e34304746053c7d7ae60da01216d590b9d7fde589994c94b60fa25374d4060f3dea22087002aff78e72d28612057b90285c0b8497087980f5a539e228f7b2cc5f860906e01d947bd9662f807ad29cf0860906e01d81eb4a73c3947bd96630007ad29cf100f5a539e27fffffa7ff82a52012920253fffffc01296012a8,
0,
0x44c410671cc120dc03c03d694e7851310419c8898820ce3d1310419c830483700ed8241b807803d694e788c120dc03b07ad29cf0c0f5a539e2a207e30a6,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x64b338dc0192cce38009b341f600192cce385bdd6c5c40045c0205c3ba7f1b6d00b24d488f3e3aa5f28cf3582d85c00b24d4891dad2bd390ba4d8cf43cf48e95c475c8fb9a4cce0b1bd2ff01649a9121dd3f8db67022e0102e0045c0205b004d9a0fb005926a4473af5a46e3c0ea6d2f4b017bb3ba50032599c70011700817005eecee930117008170045c0205b01649a912001f01ad1b63f8ba980e33ef430785dd526cb018fe2ea604007c06b470a5fc73790405de2cccca97f5b2e47d563698aca97f5b2e42896890190a52359288011700816c045c0205c2896890190598afce875291ac943c5b7b17ba47ffeff2fb5fffd6826,
0x2cd52a97005a2e0618006095b1a000dd37d7c179c49fe733f6068f6f05ca8e1919c25459992c07fd17a1840aa5abd1500b68ad92fcbce0413004f5990d8276f7b1164504c11052b508857866282021808c2724b457f5464c11052b5024be36d958f168fbfd8275cad3606125f1b6cb03a2e4cc01a6547080a00eee37a5482947cee84c0229e37ba0e8b93300800304ad8ce983bc8e2dc0168b81858018a91d4f2e5470c8d08710924c8c7c3ede844096a9332e714fc8a67863c2cde968000020ec3980453c6f730e8b9330065e7127f9d0bab65db4580457e47e700581f42765ca8e1919c008762b9621c42493241e853ec22801c73f065c25459992b8056ac77880ebdeccc7616a60980c0096df0ef9831fd27e6f01e23b87060737a95cacbce041300179c0825ff2f38104bfe5e7020980078b47dfec13ae569b03092f8db65829fb2392ac7936f504c04a815bbeb0f168fbfd696e19d7e70f168fbfd78f168fbfd73c5a3eff5e5a875e7f116a1d79fc40f168fbfd70f168fbfd61e2d1f7fb078b47dfeb878b47dfec1e2d1f7fae3c5a3eff6053f6472561e2d1f7fb01e2d1f7fae3c5a3eff5cfbe2d57018a7ec8e4ac14fd91c9583c5a3eff5c78b47dfec0a7ec8e4ac14fd91c9561e2d1f7fac53f64725602eb59945f0f168fbfd829fb2392ac175acca307fffff7ffffffff86d577ff806f7d80015a80027,
0,
0x78b47dfeb497c6db2c00827706078b47dfebc230ebb1848f9f6acb00827705f7f0000024,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x1030cd258f0e162c961174f93d79b4099bffc7073dde256700783635dc764003f5ba669b6b5807a29af5136168c2eb60cf126622325f0dcec910a4b03edc49f93213ac94d8daf27e80e5ac261d47188ddbc9e6b11a0d4b0c2644c439ca8f4c10c2bdcc538d64401ddedf8a67c604a6c6d794094d8daf273b33268790ec8007eb700c3cc518000ff129bc008b5ac28c02935940800a4d6501ccac0ce02864ceb53dccc82d74c2005d9d4da6c17b3e59c80fcdc63e9c5f3296f9344fa74399d6d06bc05f6d69cc67603ee3dcaa80e7993b7ec13557644004aae1872c76a8d61ac14668d1f0c375c274b4077768059cbb8e8ef9b5c03430c113ec0b507b0e269cb57c39e64edfc3247f3e11002897e0b31ac62eec4095633b1e700330dc79000cc371e302dea1252c0b7a8494c7fffffffbffffffee6,
0xb0798f2580dd05a197d0a94526c86b557cc3d807c420a3e3f7cfca2f88bc719dfe072dc70304d4772d9298e524fb0390856e87ec03bd55ff28a77654fec3acbacf5b8308380d6e523ea309d803a0ccd3e5b855eafa0867d4cec80eeed00b38bf67b572078429417d9441228abc02dea125280eee264c875a29e0d9b288f703502c1e63c959d2f63680646529eb43c433d834491a8b4b47e0a89ff1f86be49e93efa4475457d85555be0f624b89ce9cf41ef7aebba2e67b6fbe7112bf0e40b70731aba6bba13f781194a7ad102147e6cce1305192fceb0c2a0087927692ecd1223aa2beba72f186d9e76046f125812c53eb50d174ee5240d06f647f8f6de6f23007347e12c068c2e62c41b705d60c0a6757ebeba9b6f77e6847d2fc6a080efc89ad00c77bec4c831d7c963003bb8993187aabe21923acbacf5c11ac38f9880b54a917806437de26e2c88a3d1411c30194201e4e09afe106acc01e685b60d9c184735c4c1c2e8a5c8878b0798f2565177329100ac584447e02dea12530000731b040145220b6808e8642fe0143559f61905ae9840023a190c01905ae983e2c1e63c9607e6e31f504bb9f04698745d814ecb8e2c711ba04cdffe3885a7b210e1ffc0a96614b9b0dc6d8dfe15a5e8022d56a4a9377b98a58ae8327da3821955a8a63a3434897b5de7810161186848a5c79cf542603a63fea1a0ed26808b84868a6bb5809fb1b95802c54e03e01cfb098b814ac125599e4efe85f005bd424a58745d814ea38f46924507d5b7a8f6821bb492221297e2a3e4a6c6d793971f66b726821f4d6a3a1b8046d415d064fb482ba0c9f68eb696905e80ed26808b63c63579a40a3dae19881c26f0519aace935486227a2da27009fb1b956221a5362a0a847650ee0f67fd6c58b7d2c8dca05bd424a60000731b020145220b700330dc7900143559f59905ae983e00cc371e39905ae984002dea1252816f509296089be36f97fffffffffffffffffffefdbffffffffffff7ee6,
0,
0x583cc792c583cc792cd6aaf987b44f45b44e05bd424a605bd424a5583cc792bb0798f258583cc792b3f3718fa87e6e31f4f05bd424a5583cc792c583cc792b9773e08d3d6aaf987c506edfd9a44f45b44d05bd424a505bd424a505bd424a6f307ffce4,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x58f083d08082c613b6405e35e7d582c7841e83e416309db2298692a993963c20f42007f10927963aa846ae303c907a44a1058c276c7029f6dd86e58f083d080124e9e4480249d3c88f27e49a571e0fdb89fb112fce036c98434adb21c0a9077000633692b22602f1af3eac1058c276c833ab5751ce3302aad130218c2dc7423f82c54540a93e10dd664f0f6c9f0660555a25929605ef672480e8ce3ecfaf5071b03c907a4498acb2d2c0c1639aa642e079ec7c1604e046faf78731a2774340dbc053809a214c6bdcdd8e8737985d55b3b1c30d6c255081cc689dd0c6837ed93005d55b3b1b16fec72fb5fbff7ae7,
0x3bd6e782b027e49a571c8d43cb1802c4eb8afdf20b184ed9006bac32cecb1e107a0f81e7b1f058014e731ca83c45a232702f1af3eac09da40fc1c2b41fbed964901d19c7c54a24c98e0b0d1ce8f4024c4a588027e49a5720660555a2584d1eef8c0015c473c26158fdc20e09f92695c79ba19ff8c84a3a2c7136158fdc20e0a070459e193f24d2b9013f24d2b901ebd4b34dcb1e107a101091c39be48568c5b8be4d2c4e74ec288abf38a34dca2634c20b184ed90628ce1055134a71b57387920f489420b184ed8e58f083d07c20b184eda1d526e502f073315698eb1e107a1002a4f8437607d8dc05972c7841e8402d55b747c0660555a261383927bcf20db5f9186178d79f55cad07efb6584b0eb15c313f24d2b8e29d58fe5bd5ee8f7576287c955b401e1192ebe63302aad1307ee42898f83dd2f789709c43fcdd6108f2d6aac163c20f4205d55b3b1b03631fc0e002b88e785005985f93a032f17a8a80303a6da3858f083d08163c20f41f8563f708370e6344ee881f63701660398d13ba200b30bf27324b3fab20858f083d07c2b1fb841b84952f8d8f2c7841e83e58f083d07c1b044c7d60e729a9b242c7841e83e09274f224215a316e3001320ae24f2c7841e8401cc689dd103a6aeffbc058f083d081e14fcf9b6139c3496ac913a59fd3888de9b36b2c7841e83e58f083d080879f2ba0d963c20f4202c7841e8404b6e5d91d02a41dc0018249d3c88f2c7841e84058f083d07c1173f56ad8731a277431e82c42b9611e149d7acb1e107a0f83bbfabaab01bc3a4e883302aad12c077270ab79ab534f3140206d884b805711cf0a0b1e107a10163c20f41f2c7841e83e27e49a57203ec6e02cc03bbfabaac058f083d0617556cec7012fd9bf41ffbfaffeffddfeffef5fe6bf67fffdfff7fdebe7,
0,
0x27e49a5720e6344ee860ae239e144fc934ae444ab24342cfbf8c2ab00ae239e134fc934ae3a7e49a5720e6344ee88731a2774305711cf09cfc934ae413f24d2b8f85c6b844f398d13ba224f035460015c473c260ae239e134fc934ae3c4ab243430fbf8c2aae0ae239e147f06fffe5,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x2e747f0b483ad83f738fbca3d430e43dd1d85a3359ef652fec407732ea183dd1d85a334a75dec2cb684e033be4e6831629bf43f9bc63205b55b6a907a71e96d90b81cb94bd543204cc51b0a462443c7f30d9939adb067c225fac1c90bea40f23b75deff00641099d63303443ecb029f8678d53c945800ec34e92f699f064ed061cac2f75ceaa0b3c19d512a488b1ee08e4c6438062c73755b5fa88a547d9eafb3755b5fa8826eb5cb70814160bf534b46ad028581e6c333ef3a08b6a0f404a5072bf93236516088c5c1d3125f31622ab638c223c02472b2094a65a93ad8003f69c0ec7e7f4333334bcfa177c827e2c3870a7b9a1536f7777a668236516088b75906572af8afbe2d49f3531d46eec4a84d983c806168639241c0373d76327b9ac04a011ccbe665f7ffeff2fbffffffee8,
0x5b446f7fec468bc88fd9a918910f2010e3c9578d6507f25ab2e4d41147b578329019a25cea47c6f98012ad4d50fa2e82012b0f8b7a7cb61c02b2fe9a00c41a2cafc082f2312492791efbd7cb7493673f8b5a19296fb0a657da811f4204fc27fc7ec41200d6c7e379594db4a2a02b62cd488a807948c004202f37de24a868a98d436da6d064b0b39a59c90e262ba3c560daa76b7be1813b0d13b3475f7bc4dd331135e388c46d471a3c42fb0f88ed8ab4132c9e8adef3a65bc5d41c9344f4cee2655b389ed431812d4256cf251860b4a6f4663e75d6daf38b05a6f898928f1c41c9aa7262f5f480956a6a87c8718ff874b0234dba03a686cd57db38557e84c64390d51b2d3cca13b859770732795d07b238b8a5bf00f7476168cc3830f8fe50367cf45480325e9a889e09f22f8058c641444209e005f9ced9158366a08d0a36b570a3386f2b29b69202b812081248ad6de896064a5bec29520e1560ff4c9d13111672a02b62cd50fa83e6862c0577560b6e13f09ff1fc0a9934202a082401ad8fc10fe6f18c811ccbe665f0296abd10e008405e6fc01fbf2a41c02df24339541ee8ec2d198dd56d7ea20f7476168ce81cb94bd543417a4cab1942770b2edc6eab6bf5103dd1d85a3407b8659f4a07cd7534f9c2bd9db3c80168b5cf98f0669d5f0ce0f7476168d0f69ee4bb4e3dd1d85a34186cc9cd6e0dd56d7ea1cafd5558d4e0abd211b5821fcde318f8390b104c421ec26b99e8bf9d6d17870052a7d7162525dfcbb6007631c655030091c712400fe26d62228a3c35adbcaa98d3a5500948e735a803220861bd88ea23b260c341a39ac3e1be41fbb242c990a22c990fe6f18c801489b1c7880abd211b57198a5b9f6e0e9bbc40830adca75868636b0664c5c21fcde319010fe6f18c7c2d5895ef6601fc4dac433aa8aff6f38f7476168d013ba3a271e30091c712305aecf3af59b4f1b27680c97a6a22760b88ada2e31edad5cfd200c750018b008405e6fc0153857e2733608fb86c40cc52dcfb6c91636a2a360558c2c1930e6becec4e02d7679d7b010fe6f18c611ccbe6660039eb79f05ffffffffffffffffff7fffffffffffffffffebe9,
0,
0x79b094aa90af676cf1f8210179bf03cd84a5548d1644b238cbfe829d180210179bef3cd84a554679b094aa90af676cf2015eced9e3f04202f37def361295520f36129551ca460067232bd9db3c807074d1c8401080bcdf78210179bef3cd84a5546d1644b2390bfe829d178210179bf07f06fffe7,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x2a0f496900541e92d1ff3d1d528a4b20b1b90c9067a5c70967a83d25a400270e686ed020bd4495b73d1d528a4c270e686ed0541e92d1ff270e686ecf2d102a6330970c5b8bcb7a3aa5149833614e3c48188b96e86033614e3c470a29a3daf83d1d528a4b2d102a63301085f3c5eb1085f3c5ec210be78bd708baf7f9901f6185de983f5f58011707315f228b032ad22a583f5f5801184518b011df17b752e8780e62be45180602216bab0c0442d75807315f228b366c8e2fb5e19d66a8,
0x10e60fe53185a2054c6609c39a1bb40ba426b812030110b5d58602216bac02b541481d95fae1d2ae3cadc1bcb5a9d2b3ddf205ed28d398051a97b20f8c2877c923820955bb2000979edb70004bcf6db78b440a98cc0180707d178e451b4ea205f24b53569507a4b47f9507a4b47f830110b5d5aa0f4969000602216bac1507a4b47f826971da65aeed4b9001aeed4b900207a3aa514bb0a48bd393c15c89eaee051a97b21045ac3088145f2607dfbd8b2f1200b78c2877c9240b440a98cc0a83d25a4004aa4a51af8842f9e2f58398af9146036753ab638cb980318e05f24a31f185f24b53569507a4b47faa0f496900030110b5d58f058348d3830110b5d5a130d1a03447276be56985f24a31f205f24b53571b474c9c53ba6debb3dc1507a4b480036af77b1c062972e6bbaa0f4968ff85ff04e2678842f9e2f61507a4b48004304e6cb5812f3db6e000979edb6fb87327f5b5ba6debb3dc65a24552a03a6debb3dbb5535401cb88ace0a83b862972e6bc05ff04e2680b440a98cc0a83d25a4002552528d79085f3c5eb87315f228c1aa9aa00e64a5af8b64bb5535401cc0541e92d200b440a98cb8a83d25a3f82552528d80842f9e2f60398af9145f8bfa9bc3fc140076d56769fa7ccbf7c55a3eba8,
0,
0x5a2054c65980885aeb012f3db6e0b440a98cc30110b5d5825e7b6dbed102a632ec0442d7580979edb702d102a6330c0442d7560979edb6f0e04b53a5,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x7e0c81f771711ae19c3c43ffe73a6c0fc1903ef02b6ccd1b88825b7708498ffeb97040c1a8f391a00718a1af44738c50d7a244adeed576e1172045605e0c0d6df7bb0a630d27fc05318693fdff67470029,
0x89ec033a6f0591ce0f38c798eb0a4101aaed4df9a3b4c91e4270692718bdd06be643afb06917a6b06505ef81a3c40692718bdccb081f1a7c4040502c632b3f9a9,
0,
0,
0,
0x1cf33367af0ee84da3930ee84da3941cfbe4e2d30ee84da3940f47774cf74d20f51d142cb8e8eabc3cd5169c075b04db8c941e6a8b4e034b0599a788337957e06f54b9bf64cb2201be06a82decc8f8749676926d140ee84da3930afdf835bb1f047b54e01f047b54df066d0eeefb35f5bcf2f417e4a8c8c4072d0e8b002e987806bc0fbd0407e80fbd0407e726f6d9d3645772ef020b20bf1126c0a560cb677f1b7e8bbc741464d3f45f05edd534cb037df21dfc0b6a5b85980c7a4d432c0dd39a9b80057c8650cc00b88eea7b263b97778c057c8650cc057c8650cc3ca2dcd30456d2d7eea702693f15e805edd534cc0b6a5b859704d27e2bcf105f88936001349f8af4fdffffbec6dff1f968,
0x16f6cf09c8108e1c5e2f3e7ed7a43709ab0bbac9420ade81d88679657eee02892ae461f851934fd17e0eb153ed6260c4b4cf4c009a4fc57a03ef4101f9c601784f81801a96cc8a705203edb8d8a00fab8160afd88fd7ca001c2779d80a3269fa30015f21943318501329db62a455e87b002be432865838d3365bad0db6421c7b7f5c21ac4423b4289f668543c79069ce76d2efcc03295d4a9ec3005942ec2047543632901fed5484de44b67d0bfc251981ae61aff3c5d5b903917a387a8223f1290c70c9efb108c07c11ed53808ec8bc09464b5594568100dd4ae8f00667cfa6a8c22b78a8e3c2279a6f8a002f31ddb92105f88935fc7d7fc51328b2aac9d3880b4828978f85c3d2dcc201749dfdade75e9855cfb05d277f6b804badda2cfc6382a0766e3de647c7c809530c63a78049fea052c024ff5029820bf1126c020bf1126bf88db44c00d8417e224d7e417e224d8011b689801988c7442df50003c419dfa170f4b73080b87a5b98385552d6849c2aa96b42500b6a5b85970c9efb108c040f366c59c04d27e2bd0072a2ac97c0e545592f7847a5aacea00e545592f811aa5b43ab0136c145f705b5dfd1a7c2842659da885d97a548501ca8ad46580e5456a33044698d25cc0ee84da393165c74755e03ba1368e4c1dd09b472601bb8b2d790553953b4782adbd74fd08fddaf94de057c8650cc27320f0dd787d7fabfe7cf0ece6a7561f5feaffa4083ac97931815f21943300af90ca19802ae01d97302be432866015f219432c1f047b54e01f047b54df07c11ed53807c11ed537c3e08f6a9c00f823daa703da100284405bee1d697c1afbee6a6e0f823daa700f8e76e26080414ac3c0016d4b70b2e0b6a5b8598009a4fc57a03e08f6a9bc1f047b54e00b6a5b859805b52dc2cb809a4fc579c02693f15e83ad5fb37e9015700ecb9ffffff7ffffffff9fffffffbf9ff3bf79ffc3029,
0,
0x895ea0a3e904ea1797a2a7d16a1b6b278b9440941afda52f54511b05c59d278b9440940dd39a9b7f009a4fc57a11c9e33fb7357df004e08f26b693956aa0ba756d07ea022fb123f76be5371186841fa8b45a02ddac09700987d902ae01d9733bfdf5b935ffb7da228,
0,
0,
0,
0,
0,
0,
0,
0x16ecaa340a276753fd4684142b63d55e8,
0,
0,
0x4765e57d3ecaa3ac27f5929251ba392afd63340ae205b04ce294a241ea2fae292604a97f0e1646218e26949e3fd2d2bdfaa,
0,
0,
0,
0x12940974b1c48db24cc0ba5f69cedeec78852bb97cc84b71e4d41d7e546cc1728867249e72b5bb1e77b32e3da6c434029e5f905809de790166dc834106a74c021887a2bb05f9f40fb441c17754434013ccf3264753a5bb16aee65170c776804b8cc659ec39dda9a1fc04b8cc659f002a0b20d0307a841dc143ff74fb32a,
0x8bbea57f39cede0072ea80a56cf9351912cb275918ea6d79d38e637cc1ae03c7040b28314c5f29c9490609717a1df514c6ab271f2274edd9df40380546a2931b4ecf43a0c9947a97fb2f3fdaa,
0,
0,
0,
0x6a731cfaaf106b3023dff07472665b2c27063aff5c031c1718f68142162118068ea36769590323fa4f256079f9d6bcd80c8fe93c95603327cd635cbab15f6aea066d4ebb2ff012e06f09282b6e75a1a202b6e75a1a1824f5ed6af4124621d0b3e088c05b6ad011180b6d5a0223016dab30793a5563360e67fbce5dc0a25140538002eb6d69b8010f53f2c65c01902b,
0xef5e507e14430fd0c66c81aa30d0ef63d694052c0883fc535bde0a06761e94444756a631c1d2180ef3981288e8d49c2c0ca0b9ea08b7230222e44359ac052c6f059306956010a9fd198ea72cfc81c01c8ba216f014a6bf784051d764c2c09145bd00316d73d99b9c41885b6957c4017199c5398ecfcdac2801b229654a7c3f7fd86f08309cb90da783d3d1c9896155354333cf713a9f642e438fa695800329dd26a78916ea9ddb98657bb0aa9617ecc08987839a483a6688d85e4dde1896317d6868d057de201804e7c89b91006483be0dc890cdf2006c331575443b090cdf2006a1069e36f4c8549ca5dab4594398889181920ef837206483be0dd7464a8da6c8c6e9072ee28b14e394aee0ab922e66391da97eee3412c07bcd6e31ba41cbb8a321d6e418e10f7b377a7a21a83b9c73960657e143658195f850e03d54fe888844bdadd6678593036a96e34abd0ba320847ecd79b034abd0ba3185f091c624056ab5bce110eaac19ab2a139f226e4404e7c89b90e0a33c38d8f847324756d60175b6b4dc7b60c67fffb6bba1938607c8397820079e00342a,
0,
0x622ce9a2c21bf436e3cfd6dd0fb3d1603406dc27d32d69dd95cb1dc6dc91d36dbc4733f01d81060e1e085fd8eb6a7deb5e356edeaac63bf54af3135a747370e1e7caf800bd5946ec67411207dc0beab414d403a8f222a087defd7e478316d726b4c361456d669ec7fde329,
0,
0,
0,
0,
0,
0x2ee68b47b557ac4b7413e7,
0,
0x40c3ab352d26,
0,
0,
0x1b418b0b7162b2d1cce20b6756c15eef389435ee6f389435ee91ca8,
0x4bbe6a616a5a46543d10817fab124d524734670796c3c0ebd806123d7b90fe8,
0,
0,
0x76f7615bab363e7a7ec8044d96c0b4414aa0e872704d95862b9411365b02d114a768bc5ab29a1f2a66d0b7da2b71cf4f7ef5b22112a70d3efdf8b385971c5c83e909562c254eda8b9200006006caf79ad90bd850114c606b6b4b2a5d7c19db641ff8aa,
0xa2e71caad8200910d33b200910d34031dcc47ae881a028,
0x2103e088c968b2aa014532049e4354844747efba85b88fa7a1f8107058527487811095fa1f2ff56e4d00810b1183c853c4987527b751d05b28cd007140afffe9,
0,
0,
0x4fed88dee032eb08a751012c742acd6e1598adc077c0e59455f2402256c87b19094b9d777ff03174b4cd6c89c85826d200df5bc735920ae9fdfb460ddaa0884fc225941940988eff7bb68b16ba063a6300a7d56801ad44565df5ba0701cfcff8f07adba5310e01326eb66c0341d89b2a801c1266fdd41fafc53421e04e11370c3c0edf4fa18408f4b1eeca8064c690648e1e0057a5200c152f17f570210da1dfc201f78b052a2223429975103242178e4a0936e03f845094b9d778002c419dbe59c2593657927804c9bad9af025056666f08664fa72d305d9fbde6d381cd507ab18063fb48f72a037d6f1cd6924510b94e186ab171a5f0011264d7d7c0c835679c602359016b2b82d5330b7ad0794e7137200199849d44c042e19bb2d00729316a9477fedf3fffedffc7ab,
0x190bab85600bc25f87afed85d00725f9f5003ff3c8361d807d53822afdc485e0655831841afc3ccac37018b85015200183455773022c176511c0c5c280a8fe10163b99c78519d175dd015fdd2996406fbc39efba1b5388002f82a45f9a2881b5388002f8823d440806239d29edfd986970a08781b538800300e9eccd7ed8312d6a60b58420ae92cb224818f6a95892063daa58547c854527807efcb32ae39fe3f2d6e184a0fe0a302e903f3daf8283abf4c681cd920b3a381b5388002e3ca6b017f5a7b748781a1393003923f9f01329ccf0598ecfc8a980c472648a6e0b621d0c8061b785b89096c8d24000151403d84a6067a63b40f909263f0ade1c5a35740614be03008d606bfcdeee202faa16c926033d31da0816e1ea5b63607b119f057819b306ecd81b5388002f86d4e2000c01b5388003006d4e2000c01b5388002f8da9c40017e1b538800300c6c83d4bde1e7558157806d4e2000be1b5388002f8ba40fcf6c01b538800300555856601e767813aee40ba40fcf6be09415999bc0d236c6975e01fbf2ccac06d4e2000c01b5388002f84a0acccdde09415999bc00ffad1f558d084d7cc098ba40fcf6c1042859702210eade3419833f7ebc7120c6e62e2e481f8700706817481f9ed7e4e4a28e4778ba40fcf6c01025602da3b08319f42ce11dc9e8c6805c7ada053e11ce53452c02faa16c926033f4ebbae0083f82e896012f6e0187861ab0c4878378f6de7e38f86beaf2e618f86b4008069a4a944b83a02755468026f61e88ce20c2afd81f81524d05c80535a899e0e04f193ca3a606988afe32368ff837d47ddda7ffff3f83f7fe03ffdfabffea,
0x1f54f614488abe4178ed1a1cd211c33e5f71fa5e481343c836c0f4d345fe00a02d2ae8c0a60a6330ab5d815c5a5d3287c27a5faf780fcbd9b70e186ac3121e04cc32a5ce8674707dde9857158815f815357cb56399e401f6a10056755e74588fd6e44aa6155bfdb6ed83eb2244d4606988afe3237f7ffea,
0x4c372bf15c642eae15762f89df14705f13be28c8be277c519c00610027,
0xa00d9b192856be163b4018fbe4c13f98a8c2e24e15bef68da3d02b8983728811528ad7542ee452c66aa0bb095179f8bbf0ceaa74dbd7a960659455f08b2ce52eff024470588c9e06b43a70b162758397977448e054934172006886ff1bca69e4fcecc7040bc0ac2be06988afe327ffffea,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x180023f5dc1e919ce6b0ff757f3f002ba2602306bfccd4ac735a1ce4425edb7d45026c8bccc84ddd3f5270c46bccd4b0e4df4c2c254f4661f7213de19070aa763860c4ed44c8a3040e6feae7235bb65a2d2f6dbea276a9f8b6fac20737f5736a9f8b6fb020737f57472bc6b4582bbaa8d3fb735a1ce441dc84335d83b90866bb1dc84335d79f1898bb11dc52150f712051fed63b429901a325edb7d45130394d47c2bbcbac271caf1ad15f2d28db3d8cb4a36cf640e415c3190c8961be9f15a2ce97613a1d97ae81c176b775d0eea41e1f18c5cf48b07e1d8174f6eaf51a85129f0863432648f171d02e5a2b654172d15b29c2e5a2b6547ffeff2fbff1ff66a6,
0x11a4d741dc14f00e3be8bdeb2d2efcd433f902e184752626b500d95e5f0129c840bc02c02547c9833a6049fc2fb197f5ee1d46ca2b601f05c6777824722f12c2349ae83b8262f0b6a701e5dba2939ba9eb1fe828b6171f2e29f11435bc360be7f17820f6746032373b197468f7ac4c01df34b71ff0014958e9bc008ad7ae36330d9ffa718dd6962303f8227d59b4ec0e4dc08a01b2bcbdc19d3024fd83e0b8cef04f0466f1d057f376057cc142b8d6d9c52455a34048e45e257e84caa86ff32fe345a2131cde74eb68bd6e235083da572fcc52afbd8c607d842e38b0f3f86c7a01e7f0d8f410a38e317382335ac857056c689b7651cdbf8d70d6fc3809dcb357b82ab0f3f86c79ee255ddea7181adfab8402335ac858056c689b79467890d980970738322377bbf6aab6449153059ca3950a1fc7a508d98e34a03c3b40482a83589e31ba3a0ebe1f2fab5d196ea4ee5f032cd5424291863f1acd06d2a505320c564abaac032d1dccfe1efb75bdf2054badc3fb80564e00749f7516a80c65b157c72a1c6634db93682145b4219a1582268448fc8e9079071a13831dc23268b03221a80663c790259512262692280a894556e419a785ed3654ada7877c42bd375a2268fae47487d7407ef567d63fed593fe75a3eba7,
0x15138875db97ba6a026394ed98782e36b9bd42d4489d47feca446e939631875eb2227e0d6dd848e7b100d6906f897364df51850a46e64a0ceb7fe305a21253c0020f99a697e40c4f777057b6a5f5a8,
0,
0xdb4d67be21b4293be3d85fe53af17846cb8d07c223afb547c04abe19ad18d786d62dd85e2b2056a01531a6413b469d2960dc2c33141bc172a79aa6381a51793c6153364e6ec1acd2335f3873ed5e2ce7ef57a8,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0xd80ad16e434b5cadaa005861d765c88911358003a516811ecf7baf3fcfc436d2c100c1161b4b5a0b68bad6696b80e714f1cbb1ff1d3f00db2beb8ecfd21c5e9c26625560d0eb8ab9e8660e2c658503fc6b1fc028,
0,
0x442bbd73590083990222033872550331fff60118c073b168b5a2b129,
0,
0,
0x1731bc282005cdc3890716e7b4066c083a2cb1a326294b9e9c0e6eed1dd5143aa28f352851d4bfa74c03e418103f930a27a3049a8827fa7638bf42972a8e6fda7b3ac31e1390103d392bcf7603c5518b6944383bf8246d6de4e85e95708dc842724c5ca030e582d2dc20154829e7308b4826df6375f03948459f4104443288f161eb59906a4b2c3f3a07779329da4b555b2c5e19b5c21c0a542eec06498a2b473cfff3b7860fe7ff71e5549a124e58396263dcee9712f843c541b553bf563832f5d39b2f458f80745dfda0aa5b2eb81129e810c22c8f9f10c22c8fa021c499ebb15d07ccade41355accddb355cca6b891355accddb3994b4210a581b34c6171edbcd29424c5ce687d32b25c703343d59f84bb03e7b73d11010c22c8f9f1a639a739303241eaec9096c5c0c5e03241eaec906483d5d9303241eaeca7fffffbfbfffffffe8,
0x2401cd92801f60a8be104c49fe7a38b616c47538b1e1e272c89b1d9edce09bad26be382cfa8474994abd9cffe02cfa8474a1633f7b62c4fc7adf97ca8fe2ce3d222bd19056a3bc862117815dee5aa38ce9990d18b8c89214f3e0c89214f3e01f2054d029f53567ce40c89214f3d835909292e04bc07c67a828ba52b098b616c47538f4ce916de125d6a11a79f42ed1268066b3f7d6f98c8a98f1783017cf4ea1a2ba82c6492e6caf38c042e4894a617854b510e1f0aa9fd46037d4c16c783ea1732c6006ccb1bfda55b8e8cea255b8e8ce980e72f6c2195c72c9a2d888b67b1e5869ef57fc38f000bc7942e62236e13a3bddca1441aaa56878a00c05f3d399b1015b7ae0571cb268c0dd2e16e5b85afddb2e499e9f74a4ff118f44ff6e0026a8c503d1e62bd24983f61b1ba0fd84a9036185d13c56381670fc75596d50beabdbadbe50f462406d92487ba78b3ebda119656aeb41ca13a2bf780a114349180a11434918dd2e16e5c66a8c91d10b0282b11e60d31cd39c9835909292e086307f5760f151a47d19722b77434a1833db8d1926e237100506aa0165c1739fba9518690de26f9926e2371002835500b2d95c72c9a2e1ee14b0999a491a6f0801930ef22b41930ef22b4091a1e6f6bc4bf48570f94dffd2e0c61b352abc857605051e5a24b0d9220288c217087d46358e55d82fcf76c8782fcf76c879739fba952575956bf78064113de67acacf117ac9f4e16259818c42406b615c72c9a2da88c217087864113de685b904cdfc6a2f65dd81c224b0d921fa5cf2d37ba0cc26621ef97def6bfb58e0eca9c7dbf50c2cbb9d2b89afbc25610434fc8224b0d921fa7f8c1e6ce19e9f74a4fa772472b712ce7cfc78b9030eb3e400d637a568195c4909e51960424c42c0c1715dbf3b059d82e9d99e9f74a5015c4909e520d31cd39ca279567ad5d8d31cd39ca141b5d16000d31cd39ca21ee7cce6b86e98fdc3606e98fdc3606e98fdc3606e98fdc35ffefff7fff7ffff7ffff7ffbfffffbfffffbeee8,
0x224b0d921fc4961b244016fa31bb86e635d87063a24b0d922042942a524b80ab5045fb8360de2cfb820a3da1041081bc2a1116b3d8115f95194058559baa12eaea30d37b57e20b0b91cd55cad10b66da22f65dd81bcefc86f8e18a0dae8b0022f65dd81bb711baee1c0a0dae8affb7f7ffe8,
0,
0x117b2eec0d81be88fec24d1c63310a64e7f7f14bf7a5e487461a60b5e5b0e85acf60457f316b38ee7838baee766d8e99087fafdca1cde5dd0432ee0fa27a19e07fec1917b2eec0e13c0dbe66600edb00c21b076d80610d964d3df39dd17b2eec0e054c7bc7253076d80610e7ffffe9,
0,
0,
0,
0,
0,
0,
0,
0x1c2080a054d591272cd22c9391c259e7,
0,
0xb1e93cc3e9301ca103892afa2709d61022c531683aeab6ffff5c44163ad9c1ee5838ea0e88af36529efd9cb327fea8,
0x2ccca2aa6bad4868000a4ef26e075b92e18593a25a32ae8b350096563e8cfe8,
0x14fa8282c2560f6965e01f20f0cf17045ceac3e6,
0,
0x880cb46765711ea31165c0bf08d574023a5b3f949008a04e14a8218328b519c23fa4f76243c06eb39cec0ec99083645cd79867290c42e1ab3b84a3307c883c9670ea878d2a4dcfbcc147281e4f63801a286df6f45fd3fed06c86e3a6e53ecf371bfd194516dd271ace55d3d8cd686775295652c5736657f6017200ba193cc6acf35270004a3b60fbc62c733020c1a47af7e3ac02c36bc2481ef12ccac53fefffffaa,
0xa0f212d6dcc8ac90f13b7a739eab83d234f991c0538589df80a70b13c07022cfa3788177beb9c158ba65da1ab174cbb44b9bc27,
0x8c5bc614bac9f427e44d869312c3b121f6d050e4424ecd67c7ad39db2e795be9bd04c7ac3daa834128b285d4f52d5f14e3adf9008093d06effde9,
0,
0,
0x13abe8022d4fa568034bcbf70fbf5e828d96c163406136d796a09d5f40115e6d18090f54e1650b89971805739ae00262cde5dbaf0a04a973808342cdbf738eef2b8e599fb2ab5bb0827e972086232bc9553707e7a8c6602805015cfb04e1fa549f6270fd2a4fc0e3a1fd90995e86cdec40559e7e1ef6012eb04fd00254fe3cb99c1a16d2fdc86975ea72899c4210e6783fe61e36783be3eec60b874f218b40206514b0483bab83fbd1c509d4aa580cf565f4896b1fc9226464ec0826c7a9ba4e320a68e074ead0f81f73d0d3e3088217468d8df1eb37015f96c4f19983d32ad6d774c1226b7648bcc2c5ea945f412bb7663d48ccaa5601f739a306098aa8fd5e0f08da7a37a00929d3eae5fffffffff59efc0a9,
0x27abf23ae4057e76db6e87b099aa26821d7774a8d8170055722f5c7c029d50012c5bc4781f4e347ec92f1cd97ac181751ebc1542411d6e00e09883fe4123b7d50b2b58bc7fa3ad3dce3cb86b2319c282c7da78cda2f848108982d7fac48327cd26c2b1ccce8ed0afcedb6dd040118097d043aeee951a2757d0045a13abe8022b8255164444c4fd6beac5812a8b2222012ee9d9e24cda30121ea884f160da6e15d8db164f1ec266a899a3d75fd8bb42242b4942639c4ae21664ce3516fe317dc90e2c2c11fc7120ca21cd237300410e11e11603fa686d020178835387e1a4d64c378000ed961560a714b96cc8960de9baa871d4531d2d6393f0bd842be7c75ddc0739da676088dd1ed9a542c7f393c4616c6831c89555dc537bbe24eeb5a12f00cc05b859020eec30058116597eb9e29aed10d173bd45c1f0203d60f7c730eae737dd68977a70c05d00b22a26aa01475a7ed0df0edce62e098cf9b09fb817005572287d38d1fb314ba633fe68306d81da270fa71a3f6481751ebc1700ba8f5e0aa0c6d74fadf0e6355527c00118e9bfa023795d16c6e1650b89972c7229a5fa0262cde5db872e177957e30629d2998004b16f11b89015f9b2882a855a681610046025fa3988538181c09b89997b143760d16065612628ebf2b093147601b47ccfe43ca57e0ef8e65278cd0c94368f2213a20025c76d020480afcd942a260947c4c5fdd533ec311948fcc3808ca47e61be1a63b839fe1b38c664dc8025e4a6f1c012f2537902f7c9ad93e572e8e6fae8f419801330b35f18b564157e668ba71ade99a534ffdff63ff77fbb27ffefbb5e5f5963f7bef3b129,
0xd0d8a66883988538181f8084f9ee63e7ffc1d639e644716ef9b4c7fb6404927eee6f5c984073d28005c185631bb498dcd0260e54c9911015c843638a54300a8eb805c185631805c18563227fe1e28,
0xa332200ef51d69fb442f1909f3c9a1786f5751d69fb4300100a864,
0x14ba7eaebc55cbe14657b98d01a80d87048bd93e94ca66c97806d08c6ca499f1e1992b926a6aed7da65433f4faa240f675d8f5b48b7cdb2212cb795722c31a19471ef1686db010301845331f88a8a008cea600ffade128028eb4fda1ffdebe9,
0,
0,
0,
0,
0,
0x775aaf22ae4,
0,
0x528be62ccf2dbdd58c124f667a0f9e6,
0x29eed846163,
0x18a44515fa99b6b14f741a835449da4c74835aaa30e806a1d74c3eb4d9e44bbab61747418a9ad1ee22e4e8ebddfea8,
0x18740350eb98d7fc0c3430878317bd2bba4d5fd8c52228af9fa7,
0x190d9c9c3e30f03bf6588454027a718818d9c99903e9,
0,
0x91c33c16fd2e97ade3f2ce58952a8c60b33cb5f55a866f459d650fca3c302372d14b6ea077ff48e06ccafd80cc3629979a51b518f1bc7c7c5758410c25cf09c7392e97ade3f0f86e16499c2339c2735b12a8abd10d613764e983028ec57470eaa286a2301319e3866c2beec1619c2372d14b5c07f118aadbde77ff1a8,
0xe5eae7ee30397ab9fb8ba008cd24443555481ee2b58c3fbe93a0124d02208b0dc6ed290d0371bb4a433037581da5dc49516c7e300e5b84580201966e1b8a706c45c9b030071371282cfdbe6a,
0x371bb4a4346e37694867af74f0591c1c124672bbd435086649ef3badc208921d5f151be27,
0x259dde1672166603e18fb0d3be0f2d5856f63d4703e9,
0,
0x37434035c037434035b0a94c27d4b0a94c27d4c0ee94585780ee94585773a818f126f311c550472005e0aa31d86cc98c22c1e2c654e692159d8e5fd0ee94585770ee94585782af130c9bf1666504e0b05eed975f7000003f03f48224028,
0x39f43e31e7e1d40c7893785def9b2ead1d7e308c9a006e86806b8136ef22ebc091b0d79b585245f45e2e812ca741bfa11a02fee7901af45b6d542a9ede2aad90be97695de11a01c85510c84e03b5a02b2b9245fc10adcc0f8e20effba7ad011fe1bf99a822379c664180bddb2ebf204ac3b594e842e751f1fe0deacabcc38297bc72540015b3ac60c814d7ff6b9816c6546fae80bddb2ebf02a9ede2aad8aa7b78aab8002f05518e8df7959135804d76d7dcd834fde068a6246c35e6d1814d7ff6b9610acec72fe8a22438705835c091dd47922c5e85e0009d7ed60fc017ca7c8db00a14a40c6c808d6c89d4e11e5def2d18b1cd4ea2584580ef797281dd28b0ae602e716a068000c63afcc0094d3e34b180b99f78b0608fe6d6d4d85a3fdb7e98013fb0a2380f6e43d36b00c8f8ff6b88cab40094fe01708a8be00464ff01d9602f76cbafd00c87ed06d0015b3ac60b804079288b002f76cbafbf97044b8e7120f60f1ec10cc081b6017bfc0132a,
0x2dd14e68816e8a733f84c47726a005ed5260161820f350caa057fdf586083cd1801e1925,
0x4363ef227510d8fbc89dac2968cb5afd56adce8b48c6a00c18ed023be202ac03505d7c92f082af96588079b48ff0df02e9a25770c23b632a4da016defe17b8566f28735c033b6cd6cec18807c5d5f1173bd6e2c04e561d513707a4a78207002903906736f061ffea,
0x1f0c5c482b3e18b89058d0f469f21122bc96d246b6512fb5586c7de44e32605d46080c403e2eafc5cef5b8b09cac3aa26e7a4a7820701481c8339861f7e7,
0x89dc6600bde320a145c28cdb78d991a1acf8f28ac01481c8339fe9,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0x10b1d617a6891f97a3b70e9c9b9f91750667e6db01afa5d40e6d25c605576892e302abb31f32e66eb3ac365717c80ab69ec6878b0d95c5f1f36cd234288156d3d8d0ec75e63d94c1095d7611a3239471efe605595ec7f9456de56d79835d94bdaac0d7652f6ab0d7652f6ab06bb297b5566bb297b5571aeca5ed5606bb297b558066ca32c9644a006f4672250037a340235c7683f8b63a2e9a10c290ee8cef30a43ba33b9390beedd30b63a2e9a0e614877467861487746781390beedd2c4d690c78b67bfa556b3c165bc8cdb5c00c047a00500006c0047fff0400834000830129,
0xcd8e3d453524d83186bd7e0287ea42bf01463991611f46f6c46b1905333869c54911874018128,
0xb68506f6706f5c2316a33af31eca5f6defecdd0028d31b9a5c17e2f227407a7952cf138dc92fbbff7a7952cf145545cf2edf288e3d93740c6c94328,
0x18efa521e519c8e729b8e45138e00b3b552f6ac0db750b32c6d1b780374b80613f37c7902366f2c197ec90329,
0x3e5b9d9e244c179f587f9458564b74728,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0xc3121e89398c3b1a57116042c645b0c487a25002955151fc7181f38e06c2034db07fb45fc33f8f11427c800e801ed618f11427c863c4509f1e0c86d6401c8a2c0a92116042c645a468fdcc181834edc058321b59008de527aebe48a2c0a91ec61d8d2b7c5810b191867c8b0c002468fdcc16496f4afa047181f38e00008dd5d047181f38df1890a0595c624281658ae3b7ba45805cc2b21f2804201f863c4509f1f212b366b381565b9406000c709b9e3c4509f2189b7d42c6626df50b16f48045e21bd2011788803395ce2801b693c70603b707f3218c93713ce03b707f323099a14e18630ec695b80cb268466649c16ae599f22c3000107e2eaa693cf7e4b9e57da6d77601898583566098685a40189858356bff7771e198c3b1a5711621923f24588648fc71621923f1c588648fc8b16815b601267d93d7e67c8b0bff841f8baa9c4c049c4c013a444103e028c73f5046242816571890a059646242816591890a0595ab8edee916ae3b7ba4609f4a39b76bc221acac24be7071a60155ca963a4be7071a692f9c1c6a1c29e676e070a799db7fe0fa07fe1ed10276d467d7ffe50e7e600c3e9a6,
0x3a564ac2a7b376fe671cb5c5a41e03939719e4bef181de6cdd97aebd7d5c08507007272e33be2700e393ec31650e5890b7b3803d3f7276607be946a5fe8023dcc83a6e7518d2d4f6be1265b907b1580d241ec560357ee5f5a6,
0x119cb2b9180eada1cc5448ea2281bec3121e893e17c83442e12347ee60b032c9a11a699adc712a24074517018095a3c2e800fca44ce71bc4742b5119cb2b9178e245d9dcf1b1d73b5d03ab6873150756d0e629a4751140df48ea2281c048d1fb9830b2a054853841f8baa9cee7fde3a7,
0x1b080d36c1002244eabeb715629c0048650d70b1b79830450ca3558664cd2fb984d59f82f016bc005572a58ec4dbea16321cb195f2f925f3838d43d20117886b293efded070a799db7fef53a7,
0x30c487a24f54b615b9a28888976b2107e2eaa77a6,
0,
0,
0,
0,
0,
0,
0x10b496eb2924,
0,
0x59187a3b5b230f476a8823,
0xb6b48168ec59187a3b5c26,
0x3f647dbd7e15663fb9a0ab31fdcc81c8854f7be5,
0,
0xf39b5736c0000100026,
0x127cd1581420ca41ced906520e7702bb857be711f0e9a203c2025,
0x16e1c5a980f26b41a14b8764200f27b21f45f6bef0cb26c0f6f402f3052440017982921f005e60a487802f3052443be69,
0x11cd343267c4eeab84a80a9979b9b00710fbd11fe7,
0,
0,
0x87a9990788977780e58042c8d4edb5117b2eebf8117b2eebf7c3fa4ee2b8c33e84c8bdf73ba530b301fe9033fa7cff4819fd3e7fa40cfe9f8b8dc6f21012eef01cafc0217ef2c1c45ecbbafdf22f65dd7f0065fb97265c379d4cea268bd9775fc010ced59bfa22f65dd7efc0b9e0985be2c6dd5e647197ee5c998117b2eebf808bd9775fbe45ecbbafdf22f65dd7f0065fb97266032fdcb932e40ffec52380ff5a6bad2096c4bac57a2bf172c1da58a0e29d7004f1441e2482728dd4450433b566fe63d1f5e4033158d778e1a027cbd85f600484e8929006f03ee78400909d12518b1b7579920b1b757991e2c6dd5e6482971bbeace46e8315630cebb3ab5b1898d033857c3aecead6c6406cd34352c8bd9775fc012eef01caf1fae63017c0b1b757991c0520720cdc75d9d5ad8bb0c6c084521d76756b62d778d22bad675d9d5ad8b80d9a686a6117b2eebf7c0d1feb59ce25dde0395f1636eaf32401481c8336cbff62f37e8ac92a48ed9117b2eebf81f69b9a7b4c7f6a4cf1d68e8bd1c548161e14a06b8b0f0a5036013c510789409e2883c490cbf72e4cc065fb97265c0520720cdc1179836d5c26f5b808d58abe1a4dbd055f0d26de82af86936f42efb1a6511865fb97266028bce7797628bce779780a2f39de5dec5fa8efc1da002f7dff7d7ff800e7f518c7ebe9,
0x8364cd3441c67e025f2d04dca03e48ffccc95ab07dcefe97c2e9084f649cc7f6a4cf1d709d1810664161e14a06c171dfd3c7181328fa3852501ba5380b97a53ef64012b85b1da5c95c2d8ed2f060be793c3004e0b201fa8ef4610ca05d6007992c442f2cefb30603d88a6376f7fde9,
0x45ecbbafdfb0f666af184bbbc072bf678b91b49aceb663921170cb9d6acc16c9ed2c2b4bbbc072bfe902461b205759c9f87f197ee5c9989d4685a85f116d0e48a045ecbbafe04c7cb15cc732fdcb93302453cea2267f79766e1ab0f666af174bbbc072bf4bbbc072c0197ee5c997381e3da00c23bfc9e34f0520720cdcbf7fd7be8,
0x19f42645efca1d249a260bf717f11f66e2a899143cace632fc69f948453b3813c5107892d2fa55238804ad5eff800830d5cef2c30eda049da2ac62fa3140162780dc700bafccee20ad626cd2fe0175f99dc30cbf72e4cc0b1b7579920da743f1296552abd5fc00a2f39de5dfffffe9,
0x22c514d0cf45d4449886a9a22cf4130e6faa7efd81481c83377e8,
0,
0,
0,
0,
0,
0,
0xf83b94530fa7b2613080d1520b41e5,
0,
0xb92a20e18a57d0d8cb509056a85c08b8c077b30350cc460f90b74874c0d4331143e42dd21beea5,
0x3a70eb8cd28aaf29ad7d527036a6da0231f8862d7a8,
0x264bd65024a695d237b0c049fbe78cba8,
0,
0xff4e8bd301321d32998ae8de9a32c1eaf8598181a75e4290c500a4ecbac8ba124a3cc04762d0e3d4fe5f20bd98bb66fe40c04762d0e41ba4c5ebfc8427b312c976fc66ed6dc18007db1d0fd470efe82cd08c0912098a7879e7512ff96411c132d677ee00fbc93fea004762d0e4006d8dbc6f3def1ff1a8,
0x20c03ee0fb00f3ce6bf846ebc6e4376bcd93fe0000f3ce6bf310ed399b6f35f4530c50bdbe0269a7127f73bd7b1b8f618fec02c295b8abf9bc28,
0x14726760f4d3dfece482834c89a32146314441a2fe4fbe1c05b22c4207820e01bf797b5f1f137abab60090ab5f253bda9,
0x10954884ec1a4320b16ed0012ea81b5ba9,
0,
0x319414694c03304ddc411254bd8ff312c026795011b6abfd6c460d9c4d0c2579a08f2c0f66d7a86ca67f37fec31f86357c145fa3e1b57c0b148832160dfad4d48f029f6dffc4048fbca2f45afde49abe012424a126501b8758ab1031c4ea1b174cd3f3cd0b5165bcc3029f6dffc3012424a125029f6dffc30289123fff48028028,
0x8769b8173819826ee2099188d045a08bad5fa028333c9f6ff9136c3ea501bd4f4b04582792a4ca0b27223650e8fc31abe0a26e1d7a8c302b05376fd2449a03f688defda13beb41ce61476028ea0775685def7965b8716032761891fab7f59019826ee2088f10d6f960afc9ef0d0029dc745d303d342a11f0960133ca8091641622a021815a81780f970dac40524f66f5700d988037fb0fc24e98015b8f0683aa975ed8ffb029dc745d2900b3cfdd0a664b056bdb207d87cc080c0e47eda8101c32fa11d6d410af0e33cc113980031123289b79c36ebe2952fe5a5c5b1bd6698ec07ecad9bef86eabba69391fc1baec611fc1baec3844969b34907c07cdbfa07c07cdbf98e76256ff011fc1baec3acde55d43986f33cc12c1402a63ec82a93129ed199bc988ac241273b5ea3e82fdc94de021815a81b90d1d2300b83118682e00092125092950e53758f2813c49a89f38ee144d6014fb6ffe1ab34e873208152f6cf6d8092125092fe4ec438f6129b27f3e409c05e790077bec01028,
0x66f2622b00cde4c455ff379311583b37931158453527c8958cee924ca9c11ea4cd5825316bb771c1025d41d7c933eb6e780c0e47eda86fe1827,
0x168d7b917200d4faf7325e3e16dbb69f99eaf1a900d4faf72f24d552d9790c25ec8e3ed84b5c163e068b0a5cc582cfec3123011de6be586e061e028,
0x1b43348146d1c99d83d31b43348145a1562ac8649aad00ebbdb3e9a1cd35ca5209f7671db6a84b6396d82c0a36000cbd2d1aabf5ccf1fbf71e228,
0x34ecd57a7349a0bff628806a7d7b97f28,
0
]
def blockCoords : Array Nat := #[
0x2000,
0x1,
0x4006002,
0x2004,
0x802000c005,
0x804001c00d,
0x2011,
0x80a004a023011008403201800b8054026012,
0x408203901c00d4066032,
0x10248114086042,
0x1,
0x109d831c17e0bb05482941460a104e826c11408204082000fc07c03d81a80cc06503101840c005e02e81700b605a029014409c04c,
0x43321950c9063831818b0c505a82d01660ad05642ac1550aa054829c14c,
0x110507a83d01e60ed07643ac1d50ea074839c1cc,
0x110d084841c20c,
0x1,
0x4f845f62f5978cbc457a2ad90047ec3eb1f38f987303891c40e146f43781bb0dc86d636a1b38d986ca3641b18d886b63571a98d2c68634219d8cdc66c3331990c3053029013d09d84e8272137096c4a6252128893c47623711b08cc46423111788b845a22b111888843e21d,
0x39dcc8063831b9892c3961c30dd862c2f61730b783bc1ce0df05782ac13e09b04b823c0fe077039614afa5792bb9518a8a5422a09500a7e53e29e94e8a7253829b949aa4b525292548ea4651ea8f1476a3a51ca8e146ea3651aa8cd464a31517a8b945ba2bd1568a943ba1cd0e286f435a1a50ae855427a135096849423a0fd07683941b9fdcfe67ef3eb9f54f9e7cd3e59f1cf7e7bb3dc98dcc2e615309981cc066012fb97ccbe25ef2eb9754ba65d12e79734b965c72e19704b7e5bb2dc94dca4e52527b93d49e64ef27393949c64e126f93749ae4d526793349964c726292fc97a4bb25c92dc8ee473237915c8aa44f226912c88e43f21d,
0x3c1bd8dec2f615a9bd49ea4b4f7a7ad39e9c74e1a6bd35696f477a39d1be8af455a27d13688f43fa1d,
0x7ab1d3ae9974bba57d23e8ff477a39d1be4df25f927c5be2cf1638a7c51e27f0ef875c33e1970bf85dc2de15f08f83fc1d,
0x3f1bf4dfa5fd27e5bf2cf963ca7e51f27f8efc75e33f1978bfc5de2df15f88fc3fe1d,
0x3f3bf95fc8fe3ff1d,
0x1
]

def blockUnpack (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Lin FinalTerm
  | 0, _, _, _ => []
  | n+1, ids, mask, vals =>
    if mask%2=0 then blockUnpack b n (ids >>> 13) (mask >>> 1) vals else
    let z := vals % (2^b)
    let coeff : ℤ := if z%2 = 0 then Int.ofNat (z/2) else -(Int.ofNat (z/2+1))
    (.indexed (ids%8192),coeff) :: blockUnpack b n (ids >>> 13) (mask >>> 1) (vals >>> b)

def blockE (g s : ℕ) : Lin FinalTerm :=
  let w := blockCodes[23*g+s]?.getD 0
  if w=0 then [] else
  let ids := blockCoords[s]?.getD 1
  let n := ids.log2/13
  blockUnpack (w%64) n ids (w >>> 6) (w >>> (n+6))

def groupE (g : ℕ) : Lin FinalTerm := (List.range 23).flatMap (blockE g)

def blockStart (g : ℕ) : ℕ := (#[0, 34, 68, 102, 136, 170, 204, 238, 255, 257, 259, 261, 263, 265, 267, 269, 270, 271, 272, 273, 274, 275, 283, 299, 343, 345, 354, 376, 394, 395, 396, 400, 408] : Array ℕ)[g]?.getD 408

def blockRows (g : ℕ) : List (ℤ × Row) :=
  (Data.cert.extract (blockStart g) (blockStart (g+1))).toList

end Sparse128

namespace Sparse128
def rowMaskTab : Array Nat := #[
0x312000620000c4000188000310000620000c4000188000310000620000c400003a0000740000e80000480000900001200001a00001a00003400001c000030000018000010000020000040000080000100000200000400000800001,
0x600000c0000180000300000600000c0000180000300000410000820001040002000004000008000010000010800021000042000080000100000200000400000390000720000e40000e6000148000290000520000a40001480002800,
0x610000c2000184000308000610000c2000184000308000610000c2000184000308000601080c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c000018000030000,
0x610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c200018400030800,
0x637400c6e80184400308800611000c2200184400308800610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c200018400030800,
0x142000284000508000a1000142000284000500000a000014000028000050000081080100000200000380000700000e00001c0000319040608800c0200180000300000600000c0000180000300000600000c00000c6e8018dd0031ba0,
0x14310028620050c400a1880143100286200508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000,
0x1600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c000050c480a188414310828620050c400a188014310028620050c400a1880,
0x1630002c600058c000b18001630002c600058c000b18001630002c600058c000b18001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b00001600002c0000580000b0000,
0x2c4000588000b10001400002653084ca400994801329002652004ca400994801329002652004c0000980001300002600004c0000980000d01841631202c624058c480b18901631202c624058c480b18901631202c624058c400b1880,
0x2e50005ca000b94001728002e50005ca000b80001700002e00005c0000b80001700002c4000588000b10001620002c4000588000b10001620002c4000588000b10001620002c4000588000b10001620002c4000588000b1000162000,
0x708000e1000152d442a520054a400a9480150c401e76403c00006c0000d0100173ba02e77405cee80b9dd0173ba02e77405cee80b9dd0173ba02e77405ca400b94801729002e52005ca400b94001728002e50005ca000b9400172800,
0x7ef740fdee81fbc003f78007ef000fde001fbc003e7ba07cf740f9c801f30003e00007c0000f80001f00003b7ba076f740edee81dbdd03b7ba076f740e10001c2000384000
]
def rowMask (j : ℕ) := packedEntry rowMaskTab j 23
end Sparse128

namespace Sparse128

def colorOK (m : ℕ) (c : List (Fin 3)) := m.testBit (shapeIndex c)
def extras (fs : List (Pattern × ℚ)) := (fs.map (fun x=>x.1.colors)).eraseDups
def maybeColor (m : ℕ) (tr : ℤ × Row) := match tr.2 with
 | .profile r _ _ => colors3.all fun a=>colors3.all fun b=>colorOK m (r.colors++[a,b])
 | .square r fs opt => (extras fs).all fun p=>(extras fs).all fun q=>
   let c:=r.colors++(p++q)
   colorOK m c && (match opt with | none => true | some _ => colors3.all fun a => colorOK m (c++[a]))
 | _ => shapeHit m tr

lemma allColors3 (i : Fin 3) : i∈colors3 := by fin_cases i <;> decide

lemma uterm_shapes {r : Pattern} {mask i j : ℕ} {u : Term} (h : u∈uterms r mask i j) :
 u.required.colors = r.colors ∨ ∃ col:Fin 3, u.required.colors = r.colors++[col] := by
 simp only [uterms,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at h
 rcases h with rfl | ⟨col,_,rfl|rfl|rfl⟩
 · exact Or.inl rfl
 all_goals exact Or.inr ⟨_,rfl⟩

lemma profile_covered (m : ℕ) (r : Pattern) (p : List Probe) (t : ℚ)
 (h : colors3.all (fun a=>colors3.all (fun b=>colorOK m (r.colors++[a,b])))=true) :
 ∀z∈profileTerms r p t, colorOK m z.required.colors=true := by
 intro z hz
 simp only [profileTerms,List.mem_flatMap] at hz
 obtain ⟨u,_,v,_,hm⟩:=hz
 have hc := List.all_eq_true.mp (List.all_eq_true.mp h u.col (allColors3 _)) v.col (allColors3 _)
 split at hm
 · simp only [List.append_nil,List.mem_singleton] at hm
   subst z; exact hc
 · simp only [List.mem_append,List.mem_singleton] at hm
   rcases hm with rfl|rfl <;> exact hc

lemma square_covered (m : ℕ) (r : Pattern) (fs : List (Pattern × ℚ)) (f : Option (ℕ×ℕ))
 (h : maybeColor m (0,Row.square r fs f)=true) :
 ∀z∈sqTerms r fs f, colorOK m z.required.colors=true := by
 intro z hz
 simp only [sqTerms,List.mem_flatMap] at hz
 obtain ⟨⟨p,zp⟩,hp,⟨q,zq⟩,hq,hm⟩:=hz
 have hmem {x : Pattern} {k : ℚ} (hm : (x,k)∈fs) : x.colors∈extras fs := by
    simp [extras]; exact ⟨x, ⟨k, hm⟩, rfl⟩
 have ha:=List.all_eq_true.mp (List.all_eq_true.mp h p.colors (hmem hp)) q.colors (hmem hq)
 have ha1:= (Bool.and_eq_true_iff.mp ha).1
 have ha2:= (Bool.and_eq_true_iff.mp ha).2
 cases f with
 | none =>
   simp only [List.mem_singleton] at hm; subst z; exact ha1
 | some a =>
   obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hm
   change colorOK m u.required.colors = true
   rcases uterm_shapes hu with he|⟨col,he⟩
   · rw [he]; exact ha1
   · rw [he]; exact List.all_eq_true.mp ha2 col (allColors3 col)

lemma maybeColor_sound (m : ℕ) (tr : ℤ × Row) (h : maybeColor m tr = true) : shapeHit m tr = true := by
 cases tr with
 | mk w r =>
   cases r with
   | profile r p t => exact List.all_eq_true.mpr (profile_covered m r p t h)
   | square r f opt => exact List.all_eq_true.mpr (square_covered m r f opt h)
   | _ => exact h

end Sparse128

namespace Sparse128

def quickAdm (get : ℕ → ℕ) : ℕ → List (ℤ × Row) → Bool
 | _, [] => true
 | j, p::q => maybeColor (get j) p && quickAdm get (j+1) q

lemma quickAdm_sound (get : ℕ → ℕ) (j : ℕ) (c : List (ℤ × Row)) (h : quickAdm get j c=true) :
 admissible get j c := by
 induction c generalizing j with
 | nil => trivial
 | cons p q ih =>
   have hk:=Bool.and_eq_true_iff.mp h
   exact ⟨maybeColor_sound _ _ hk.1, ih _ hk.2⟩

end Sparse128

namespace Sparse128
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blocks_supported (g : ℕ) (hg : g<32) : admissible rowMask (blockStart g) (blockRows g) := by
 apply quickAdm_sound
 interval_cases g <;> decide +kernel

lemma rows_filtered (g s : ℕ) (hg : g<32) : inShape s (sourceStates (slimRows rowMask s (blockStart g) (blockRows g))) =
  inShape s (sourceStates (blockRows g)) := inShape_slim rowMask s (blockStart g) _ (blocks_supported g hg)
end Sparse128

namespace Sparse128.Radix
open Sparse128

def mass : Lin ℕ → ℤ
  | [] => 0
  | (_,k)::t => |k| + mass t

def code (b : ℤ) : Lin ℕ → ℤ
  | [] => 0
  | (i,k)::t => k*b^i + code b t

def leading : Lin ℕ → ℤ
  | [] => 0
  | (0,k)::t => k+leading t
  | (_+1,_)::t => leading t

def down : Lin ℕ → Lin ℕ
  | [] => []
  | (0,_)::t => down t
  | (n+1,k)::t => (n,k)::down t

theorem leading_le (e : Lin ℕ) : |leading e| ≤ mass e := by
  induction e with
  | nil => simp [leading,mass]
  | cons p t ih =>
    rcases p with ⟨i,k⟩; cases i with
    | zero => exact (abs_add_le ..).trans (add_le_add_right ih _)
    | succ i => exact ih.trans (by simp [mass])

theorem down_le (e : Lin ℕ) : mass (down e) ≤ mass e := by
  induction e with
  | nil => simp [down,mass]
  | cons p t ih =>
    rcases p with ⟨i,k⟩; cases i with
    | zero => exact ih.trans (by simp [mass])
    | succ i => exact add_le_add_right ih _

theorem code_rec (b : ℤ) (e : Lin ℕ) : code b e = leading e + b*code b (down e) := by
  induction e with
  | nil => simp [code,leading,down]
  | cons p t ih =>
    rcases p with ⟨i,k⟩; cases i <;> simp only [code,leading,down,pow_zero,pow_succ,ih] <;> ring

def next (h z : ℤ) : ℤ := (z+h)/(2*h)
def digit (h z : ℤ) : ℤ := z-2*h*next h z

theorem next_code (h : ℤ) (e : Lin ℕ) (H : mass e < h) :
    next h (code (2*h) e) = code (2*h) (down e) := by
  have H' := (leading_le e).trans_lt H
  have hb : 0 < 2*h := by have := abs_nonneg (leading e); omega
  have h0 : 0 ≤ leading e + h := by have := neg_le_abs (leading e); omega
  have h1 : leading e + h < 2*h := by have := le_abs_self (leading e); omega
  unfold next
  rw [code_rec]
  have h2 : leading e + 2*h * code (2*h) (down e) + h =
        (leading e+h) + (2*h)*code (2*h) (down e) := by ring
  rw [h2,Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt h0 h1,zero_add]

theorem digit_code (h : ℤ) (e : Lin ℕ) (H : mass e < h) :
    digit h (code (2*h) e) = leading e := by
  rw [digit,next_code _ _ H,code_rec (2*h) e]
  ring

theorem lin_down (Y : ℕ → ℚ) (e : Lin ℕ) (off : ℕ) :
    linVal (fun n => Y (off+n)) e =
       (leading e : ℚ)*Y off + linVal (fun n => Y (off+1+n)) (down e) := by
  induction e with
  | nil => simp [leading,down]
  | cons p t ih =>
    rcases p with ⟨n,k⟩; cases n with
    | zero => simp [down,leading,ih]; ring
    | succ n =>
      have hn : off + (n+1) = off+1+n := by omega
      simp only [hn,linVal_cons,down,leading,ih]
      ring

def unpack (h : ℤ) (off : ℕ) (z : ℤ) : ℕ → Lin ℕ
  | 0 => []
  | n+1 =>
    let k := digit h z
    let tail := unpack h (off+1) (next h z) n
    if k=0 then tail else (off,k)::tail

theorem down_bounded (e : Lin ℕ) {n : ℕ} (H : ∀ p ∈ e, p.1<n+1) :
    ∀ p ∈ down e, p.1<n := by
  induction e with
  | nil => simp [down]
  | cons p t ih =>
    have ht := ih (fun q hq => H q (by simp [hq]))
    rcases p with ⟨i,k⟩; cases i with
    | zero => exact ht
    | succ i =>
      have hi := H (i+1,k) (by simp)
      simp only [down,List.mem_cons,forall_eq_or_imp]
      exact ⟨by simpa using hi,ht⟩

theorem unpack_val (h : ℤ) (Y : ℕ → ℚ) (e : Lin ℕ) (n off : ℕ)
    (H : mass e < h) (Hb : ∀ p ∈ e, p.1<n) :
    linVal Y (unpack h off (code (2*h) e) n) = linVal (fun j => Y (off+j)) e := by
  induction n generalizing e off with
  | zero =>
    cases e with
    | nil => rfl
    | cons p t => exact False.elim (Nat.not_lt_zero _ (Hb p (by simp)))
  | succ n ih =>
    rw [unpack,digit_code _ _ H,next_code _ _ H,lin_down]
    split <;> rename_i hh
    · simp [hh,ih _ _ ((down_le e).trans_lt H) (down_bounded e Hb)]
    · simp [ih _ _ ((down_le e).trans_lt H) (down_bounded e Hb)]

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

theorem or_eq_add_pow (g b : ℕ) (h : g.testBit b = false) : g ||| 2^b = g+2^b := by
  have hp : (g ||| 2^b).bitIndices.Perm (b::g.bitIndices) := by
    apply List.perm_ext_iff_of_nodup Nat.bitIndices_nodup
      (List.nodup_cons.mpr ⟨by simpa using h,Nat.bitIndices_nodup⟩) |>.mpr
    intro n; by_cases hnb : n=b
    · subst n; simp
    · simp [Nat.mem_bitIndices,Ne.symm hnb,hnb]
  have := (hp.map (fun i => 2^i)).sum_eq
  simpa [add_comm] using this

def ghost (g : ℕ) (k : ℤ) : List ℕ → Lin ℕ
  | [] => [(g,k)]
  | b::bs => ghost g k bs ++ ghost (g+2^b) (-k) bs

def phi (b : ℤ) : List ℕ → ℤ
  | [] => 1
  | v::vs => (1-b^(2^v))*phi b vs

theorem code_append (b : ℤ) (e t : Lin ℕ) : code b (e++t) = code b e + code b t := by
  induction e with
  | nil => simp [code]
  | cons p xs ih => cases p; simp [code,ih,add_assoc]

theorem mass_append (e t : Lin ℕ) : mass (e++t) = mass e + mass t := by
  induction e with
  | nil => simp [mass]
  | cons p xs ih => cases p; simp [mass,ih,add_assoc]

theorem code_ghost (base : ℤ) (bs : List ℕ) (g : ℕ) (k : ℤ) :
    code base (ghost g k bs) = k*base^g*phi base bs := by
  induction bs generalizing g k with
  | nil => simp [code,ghost,phi]
  | cons b t ih => rw [ghost,code_append,ih,ih,phi,pow_add]; ring

theorem mass_ghost (bs : List ℕ) (g : ℕ) (k : ℤ) :
    mass (ghost g k bs) = |k| * 2^bs.length := by
  induction bs generalizing g k with
  | nil => simp [mass,ghost]
  | cons b t ih => simp only [ghost,mass_append,ih,abs_neg,List.length_cons,pow_succ]; ring

def scatter (mp : ℕ → ℕ) (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => scatter mp g n ||| if g.testBit n then 2^(mp n) else 0

theorem scatter_or (mp : ℕ → ℕ) (g h n : ℕ) :
    scatter mp (g ||| h) n = scatter mp g n ||| scatter mp h n := by
  induction n with
  | zero => simp [scatter]
  | succ n ih =>
    simp only [scatter,Nat.testBit_or,ih]
    cases hg : g.testBit n <;> cases hh : h.testBit n <;> simp
    all_goals ac_rfl

theorem scatter_one (mp : ℕ → ℕ) (i n : ℕ) :
    scatter mp (2^i) n = if i<n then 2^(mp i) else 0 := by
  induction n with
  | zero => simp [scatter]
  | succ n ih =>
    by_cases h : i=n
    · subst i; simp [scatter,ih]
    · have h' : (i<n+1) ↔ i<n := by omega
      simp [scatter,ih,h,h']

def clean (n g : ℕ) (bs : List ℕ) : Prop :=
  bs.Nodup ∧ g<2^n ∧ ∀ b∈bs, b<n ∧ g.testBit b=false
instance (n g : ℕ) (bs : List ℕ) : Decidable (clean n g bs) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ b∈bs, _ ∧ _))

theorem clean_tail {g n b : ℕ} {bs : List ℕ} (H : clean n g (b::bs)) :
    clean n g bs ∧ clean n (g+2^b) bs := by
  obtain ⟨hd,hg,ha⟩ := H
  have hb := ha b (by simp)
  have he := or_eq_add_pow g b hb.2
  have hp : 2^b < (2:ℕ)^n := Nat.pow_lt_pow_right (by decide) hb.1
  obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
  refine ⟨⟨ht,hg,fun c hc => ha c (by simp [hc])⟩,ht,?_,?_⟩
  · rw [←he]; exact Nat.or_lt_two_pow hg hp
  · intro c hc
    obtain ⟨hci,hgc⟩ := ha c (by simp [hc])
    have hcb : c≠b := by intro h; subst c; exact hn hc
    exact ⟨hci,by rw [←he]; simp [Ne.symm hcb,hgc]⟩

theorem ghost_bounded {n g : ℕ} (k : ℤ) (bs : List ℕ) (H : clean n g bs) :
    ∀ p∈ghost g k bs, p.1<2^n := by
  induction bs generalizing g k with
  | nil => simpa [ghost] using H.2.1
  | cons b t ih =>
    obtain ⟨h1,h2⟩ := clean_tail H
    intro p hp
    rcases List.mem_append.mp hp with he|he
    · exact ih _ h1 p he
    · exact ih _ h2 p he

theorem ghost_semantic (X : Pattern → ℚ) (c : List (Fin 3)) (mp : ℕ → ℕ) (n g : ℕ)
    (k : ℤ) (bs : List ℕ) (H : clean n g bs) :
    linVal (fun j => X ⟨c,scatter mp j n⟩) (ghost g k bs) =
    (k:ℚ)*ieFold X c (scatter mp g n) (bs.map mp) := by
  induction bs generalizing g k with
  | nil => simp [ghost,ieFold]
  | cons b t ih =>
    obtain ⟨h1,h2⟩ := clean_tail H
    have hb := H.2.2 b (by simp)
    rw [ghost,linVal_append,ih _ _ h1,ih _ _ h2,←or_eq_add_pow _ _ hb.2,scatter_or,
        scatter_one,if_pos hb.1]
    simp [ieFold]; ring

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

def radixWidth : ℕ := 64
def radixBase : ℤ := 2^radixWidth
def radixHalf : ℤ := 2^63

def shiftProd (a : ℤ) : List ℕ → ℤ
  | [] => a
  | b::t => shiftProd (a - (a <<< (64*(2^b):ℕ))) t

theorem shiftProd_eq (a : ℤ) (bs : List ℕ) :
    shiftProd a bs = a*phi radixBase bs := by
  induction bs generalizing a with
  | nil => simp [shiftProd,phi]
  | cons b t ih =>
    rw [shiftProd,ih,Int.shiftLeft_eq,phi]
    have hb : (2:ℤ)^(64*2^b) = radixBase^(2^b) := by simp [radixBase,radixWidth,pow_mul]
    rw [hb]; ring

inductive Record where
  | zero
  | failed
  | datum (mask : ℕ) (coef : ℤ) (bits : List ℕ)
  deriving Inhabited, Repr

def recordGhost : Record → Lin ℕ
  | .zero | .failed => []
  | .datum m k bs => ghost m k bs

def recordCode : Record → ℤ
  | .zero | .failed => 0
  | .datum m k bs => shiftProd k bs <<< (64*m)

theorem recordCode_eq (r : Record) : recordCode r = code radixBase (recordGhost r) := by
  cases r with
  | zero | failed => rfl
  | datum m k bs =>
    rw [recordCode,recordGhost,code_ghost,Int.shiftLeft_eq,shiftProd_eq]
    have hb : (2:ℤ)^(64*m)=radixBase^m := by simp [radixBase,radixWidth,pow_mul]
    rw [hb]; ring

def recordBound : Record → ℤ
  | .zero | .failed => 0
  | .datum _ k bs => |k| * 2^bs.length

theorem recordBound_eq (r : Record) : recordBound r = mass (recordGhost r) := by
  cases r <;> simp [recordBound,recordGhost,mass_ghost,mass]

def shapeCode (s : ℕ) := packedEntry shapeTemplates s 74
def nDigits (s : ℕ) := field (shapeCode s) 9 4
def position (s i : ℕ) := field (shapeCode s >>> 26) (4*i) 4
def shapePattern (s g : ℕ) : Pattern := ⟨colorList (shapeCode s),scatter (position s) g (nDigits s)⟩

def good : Record → Bool
  | .failed => false
  | _ => true

def bounded (sid : ℕ) (r : Record) : Prop := match r with
  | .datum m _ bs => clean (nDigits sid) m bs
  | _ => True

def redundant (s : State) := (badAnchor s).any (fun b => badMono s b.1 b.2)
def foldCode (e : List Record) : ℤ := (e.map recordCode).sum
def foldBound (e : List Record) : ℤ := (e.map recordBound).sum

theorem foldCode_eq (e : List Record) : foldCode e = code radixBase (e.flatMap recordGhost) := by
  induction e with
  | nil => rfl
  | cons r rs ih => simpa [foldCode,code_append,recordCode_eq] using congrArg (recordCode r + ·) ih

theorem foldBound_eq (e : List Record) : foldBound e = mass (e.flatMap recordGhost) := by
  induction e with
  | nil => rfl
  | cons r rs ih => simpa [foldBound,mass_append,recordBound_eq] using congrArg (recordBound r + ·) ih

end Sparse128.Radix

namespace Sparse128
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def tileGood (i : ℕ) := (List.range 16).all (fun j => goodWord (16*i+j))
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxRecDepth 100000 in
theorem allGeo : geometryValid := by
 intro w
 let a := w.val / 16
 have ha : a≤ 68 := by dsimp [a]; omega
 have h : tileGood a = true := by interval_cases a <;> decide +kernel
 have hh := List.all_eq_true.mp h (w.val%16) (List.mem_range.mpr (by omega))
 have he : 16*a + w.val%16 = w.val := by dsimp [a]; omega
 simpa [he] using hh
end Sparse128

namespace Sparse128
open Radix

def takeMask (pos : ℕ → ℕ) (g n : ℕ) := buildBits (fun j => g.testBit (pos j)) n

lemma test_scatter {pos : ℕ → ℕ} (g n i : ℕ) :
 (scatter pos g n).testBit i = true ↔ ∃ j<n, pos j=i ∧ g.testBit j=true := by
 induction n with
 | zero => simp [scatter]
 | succ n ih =>
   cases hb : g.testBit n <;> simp only [scatter,hb,reduceIte,Bool.false_eq_true,Nat.or_zero,
     Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih]
   · constructor
     · rintro ⟨j,hj,h⟩; exact ⟨j,by omega,h⟩
     · rintro ⟨j,hj,h⟩; refine ⟨j,?_,h⟩
       have hne : j ≠ n := by intro e; subst j; simp [hb] at h
       omega
   · constructor
     · rintro (⟨j,hj,h⟩ | he)
       · exact ⟨j,by omega,h⟩
       · exact ⟨n,by omega,he,hb⟩
     · rintro ⟨j,hj,h⟩
       by_cases e : j=n
       · subst j; exact Or.inr h.1
       · exact Or.inl ⟨j,by omega,h⟩

lemma takeMask_lt (pos : ℕ → ℕ) (g n : ℕ) : takeMask pos g n < 2^n := by
 apply Nat.lt_pow_two_of_testBit; intro i hi
 simp [takeMask,test_buildBits,show ¬i<n by omega]

lemma scatter_take (pos : ℕ → ℕ) (g allow n : ℕ)
 (ha : allow = scatter pos (2^n-1) n) (h : g &&& allow = g) : scatter pos (takeMask pos g n) n = g := by
 apply Nat.eq_of_testBit_eq; intro i
 apply Bool.eq_iff_iff.mpr
 rw [test_scatter]
 constructor
 · rintro ⟨j,hj,he,hv⟩
   simpa [takeMask,test_buildBits,hj,he] using hv
 · intro hgi
   have hbit := congrArg (fun z : ℕ=>z.testBit i) h
   have hbi : allow.testBit i = true := by simpa [hgi] using hbit
   rw [ha,test_scatter] at hbi
   obtain ⟨j,hj,he,_⟩ := hbi
   exact ⟨j,hj,he,by simp [takeMask,test_buildBits,hj,he,hgi]⟩

lemma desc_mem (b n j : ℕ) : j∈descendingBits b n ↔ j<n ∧ b.testBit j=true := by
 induction n with
 | zero => simp [descendingBits]
 | succ n ih =>
   cases hh : b.testBit n
   · simp only [descendingBits,hh,Bool.false_eq_true,reduceIte,ih]
     constructor
     · rintro ⟨hj,hb⟩; exact ⟨by omega,hb⟩
     · rintro ⟨hj,hb⟩; have hne : j≠n := fun e => by subst j; simp [hh] at hb
       exact ⟨by omega,hb⟩
   · simp only [descendingBits,hh,reduceIte,List.mem_cons,ih]
     constructor
     · rintro (rfl | ⟨hj,hb⟩)
       · exact ⟨by omega,hh⟩
       · exact ⟨by omega,hb⟩
     · rintro ⟨hj,hb⟩; by_cases h : j=n
       · exact Or.inl h
       · exact Or.inr ⟨by omega,hb⟩

lemma desc_nodup (b n : ℕ) : (descendingBits b n).Nodup := by
 induction n with
 | zero => simp [descendingBits]
 | succ n ih =>
   cases h:b.testBit n <;> simp [descendingBits,h,ih,desc_mem]

def absentMask (t : Term) :=
 (t.absent ^^^ (t.required.mask &&& t.absent)) % 2^(t.required.colors.length*(t.required.colors.length-1)/2)

lemma absent_eq (t : Term) (i : ℕ) :
 (absentMask t).testBit i=true ↔ i∈forbBits t.required t.absent := by
 simp [absentMask,forbBits,allIndices,Nat.testBit_xor]

lemma sourceBits_nodup (t : Term) : (forbBits t.required t.absent).Nodup := List.Pairwise.filter _ List.nodup_range

end Sparse128

namespace Sparse128
open Radix

def oldAt (c : List (Fin 3)) (j : ℕ) := field (colorTemplate (colorWord c)) (50+4*j) 4
def oldAllow (c : List (Fin 3)) :=
   (2^(c.length*(c.length-1)/2)-1) ^^^ (colorTemplate (colorWord c) >>> 98)

def goodLayout (c : List (Fin 3)) : Bool :=
 let s:=shapeIndex c
 let n:=nDigits s
 let t:=quickShape c
 decide (t.target=colorList (shapeCode s) ∧ oldAllow c = scatter (oldAt c) (2^n-1) n ∧
  (∀ i : Fin n, look t.fwd (oldAt c i.val) = position s i.val ∧
     look t.back (position s i.val)=oldAt c i.val) ∧
  (∀ i j : Fin n, oldAt c i = oldAt c j → i=j))

def goodLayoutWord (v : ℕ) := if usedWord.testBit v then goodLayout (unWord 6 v) else true
def layoutValid := ∀ w : Fin 1093, goodLayoutWord w=true

lemma scatter_agree {c d : List (Fin 3)} (e : Fin c.length ≃ Fin d.length) (p q : ℕ→ℕ)
  (z n : ℕ) (H : ∀j<n, bitAgree e (p j) (q j)) :
  edgeAgree e (scatter p z n) (scatter q z n) := by
 induction n with
 | zero => intro i j hh; simp [scatter]
 | succ n ih =>
   have h:=ih (fun j hj => H j (by omega))
   cases hb : z.testBit n <;> simp only [scatter,hb,reduceIte,Bool.false_eq_true,Nat.or_zero]
   · exact h
   · exact agree_or h (H n (by omega))

theorem same_scatter {V : Type} [Fintype V] (w : V→ℚ) (cl : V→Fin 3) (adj : V→V→Prop)
 (c : List (Fin 3)) (z : ℕ) (hg : goodShape c (quickShape c) = true) (hl : goodLayout c = true) :
 X w cl adj ⟨c,scatter (oldAt c) z (nDigits (shapeIndex c))⟩ =
 X w cl adj (shapePattern (shapeIndex c) z) := by
 let t:=quickShape c
 let s:=shapeIndex c
 let k:=nDigits s
 have hg' : goodShape c t=true := hg
 have hs := of_decide_eq_true hl
 obtain ⟨ht,_ha,hpos,_hinj⟩ := hs
 change X w cl adj _ = X w cl adj ⟨colorList (shapeCode s),scatter (position s) z k⟩
 rw [←ht]
 unfold goodShape at hg'
 split at hg'
 · rename_i h
   let e := (decodeSwaps _ t.pos).trans (finCongr h)
   let σ := decodeSwaps 3 t.col
   obtain ⟨hlabels,hh⟩ := of_decide_eq_true hg'
   have hf : ∀ i j : Fin c.length, i≠j → look t.fwd (bitIndex i.val j.val) =
      bitIndex (e i).val (e j).val := fun i j h => (hh i j h).1
   have hb : ∀ i j : Fin c.length, i≠j → look t.back (bitIndex (e i).val (e j).val) =
      bitIndex i.val j.val := fun i j h => (hh i j h).2
   have key (j : ℕ) (hj : j<k) : bitAgree e (oldAt c j) (position s j) := by
     obtain ⟨h1,h2⟩ := hpos ⟨j,hj⟩
     have H1 : look t.fwd (oldAt c j) = position s j := h1
     have H2 : look t.back (position s j) = oldAt c j := h2
     rw [← H1]; exact bitAgree_map e _ _ _ (H1 ▸ H2) hf hb
   exact isoIE w cl adj e σ hlabels (scatter_agree e _ _ z k key) (List.Forall₂.nil)
 · contradiction
end Sparse128

namespace Sparse128
open Radix

def termState (t : Term) : State :=
 ⟨t.required.colors,t.required.mask,forbBits t.required t.absent⟩

def readyTerm (t : Term) (s : ℕ) : Prop :=
 let c:=t.required.colors; let a:=oldAllow c
 c.length≤ 6 ∧ colorWord c<1093 ∧ usedWord.testBit (colorWord c)=true ∧ s=shapeIndex c ∧
 (t.required.mask &&& a)=t.required.mask ∧ (absentMask t &&& a)=absentMask t
instance (t : Term) (s : ℕ) : Decidable (readyTerm t s) :=
 inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def rawRecord (s : ℕ) (t : Term) (z : ℤ) : Record :=
 let c:=t.required.colors; let k:=nDigits s; let f:=oldAt c
 if z=0 ∨ redundant (termState t)=true then .zero
 else if readyTerm t s then .datum (takeMask f t.required.mask k) z
   (descendingBits (takeMask f (absentMask t) k) k)
 else .failed

lemma direct_templates {t : Term} {s : ℕ} (H : readyTerm t s) (hv : layoutValid) (hg : geometryValid) :
 goodLayout t.required.colors=true ∧ goodShape t.required.colors (quickShape t.required.colors)=true := by
 obtain ⟨hn,hw,hu,_,_,_⟩:=H
 have A:=hv ⟨_,hw⟩
 have B:=hg ⟨_,hw⟩
 simp [goodLayoutWord,goodWord,hu,unWord_ok _ _ hn] at A B
 exact ⟨A,B⟩

lemma raw_data_clean (t : Term) (s : ℕ) :
 let c:=t.required.colors; let n:=nDigits s; let f:=oldAt c
 Radix.clean n (takeMask f t.required.mask n) (descendingBits (takeMask f (absentMask t) n) n) := by
 dsimp only
 refine ⟨desc_nodup _ _,takeMask_lt _ _ _,?_⟩
 intro j hj
 obtain ⟨h0,h1⟩:= (desc_mem _ _ _).mp hj
 refine ⟨h0,?_⟩
 simp [takeMask,test_buildBits,h0] at h1 ⊢
 have hmem := (absent_eq t _).mp h1
 have hc := (List.mem_filter.mp hmem).2
 simpa using (Bool.and_eq_true_iff.mp hc).2

lemma raw_record_bounded (s : ℕ) (t : Term) (z : ℤ) : bounded s (rawRecord s t z) := by
 unfold rawRecord; dsimp only
 split
 · trivial
 · split
   · exact raw_data_clean t s
   · trivial

lemma bits_align (t : Term) (s : ℕ) (H : readyTerm t s) (hc : goodLayout t.required.colors = true) :
 let p:=t.required; let f:=oldAt p.colors; let n:=nDigits s
 ((descendingBits (takeMask f (absentMask t) n) n).map f).Perm (forbBits p t.absent) := by
 dsimp only
 obtain ⟨_,_,_,rfl,_,hf⟩:=H
 obtain ⟨_,ha,_,hinj⟩:=of_decide_eq_true hc
 let c:=t.required.colors
 let f:=oldAt c
 let n:=nDigits (shapeIndex c)
 let b:=takeMask f (absentMask t) n
 let ds:=descendingBits b n
 have inj : (ds.map f).Nodup := by
   apply (desc_nodup b n).map_on
   intro x hx y hy he
   have h1 := (desc_mem _ _ _).mp hx
   have h2 := (desc_mem _ _ _).mp hy
   exact congrArg Fin.val (hinj ⟨x,h1.1⟩ ⟨y,h2.1⟩ he)
 apply (List.perm_ext_iff_of_nodup inj (sourceBits_nodup t)).mpr
 intro i; rw [←absent_eq]
 have hh : scatter f b n=absentMask t := scatter_take f _ _ n ha hf
 change i∈ds.map f ↔ (absentMask t).testBit i = true
 rw [←hh,test_scatter]
 constructor
 · intro h
   obtain ⟨j,hj,hq⟩ := List.mem_map.mp h
   obtain ⟨hlt,hb⟩ := (desc_mem _ _ _).mp hj
   exact ⟨j,hlt,hq,hb⟩
 · rintro ⟨j,hj,he,hb⟩; exact List.mem_map.mpr ⟨j,(desc_mem _ _ _).mpr ⟨hj,hb⟩,he⟩
end Sparse128

namespace Sparse128
open Radix

theorem raw_record_val {V : Type} [Fintype V] (w : V→ℚ) (cl : V→Fin 3) (adj : V→V→Prop)
 (hp : ∀u v, adj u v→cl u≠cl v) (hv : layoutValid) (s : ℕ) (t : Term) (z : ℤ)
 (H : good (rawRecord s t z)=true) :
 linVal (fun j => X w cl adj (shapePattern s j)) (recordGhost (rawRecord s t z)) =
       (z:ℚ)*stateVal (X w cl adj) (termState t) := by
 unfold rawRecord at H ⊢
 dsimp only at H ⊢
 split
 · rename_i h; rcases h with hk|hr
   · simp [recordGhost,hk]
   · unfold redundant at hr
     cases he : badAnchor (termState t) with
      | none => simp [he] at hr
      | some x =>
       have hm : badMono (termState t) x.1 x.2=true := by simpa [he] using hr
       simp [recordGhost,ie_mono_zero w cl adj hp _ _ _ hm]
 · split
   · rename_i ht
     obtain ⟨hl,hg⟩:=direct_templates ht hv allGeo
     have hclean:=raw_data_clean t s
     have hperm:=bits_align t s ht hl
     obtain ⟨_,_,_,rfl,hm,_⟩:=ht
     let c:=t.required.colors
     let f:=oldAt c
     let s:=shapeIndex c
     let n:=nDigits s
     let m:=takeMask f t.required.mask n
     let bs:=descendingBits (takeMask f (absentMask t) n) n
     let X':= X w cl adj
     have hfun : (fun j=>X' (shapePattern s j)) = fun j=>X' ⟨c,scatter f j n⟩ :=
       funext (fun j=>(same_scatter w cl adj c j hg hl).symm)
     have hbase : scatter f m n = t.required.mask := scatter_take f _ _ n (of_decide_eq_true hl).2.1 hm
     change linVal (fun j=>X' (shapePattern s j)) (ghost m z bs) =
       (z:ℚ)*ieFold X' c t.required.mask (forbBits t.required t.absent)
     rw [hfun,ghost_semantic X' c f n m z bs hclean,hbase,ie_permute X' c _ hperm]
   · rename_i h₁ h₂; simp [h₁,h₂,good] at H

def sourceAtoms (C : List (ℤ × Row)) : Lin Term := C.flatMap fun p =>
 (terms p.2).map fun t=>(t,⌈(10*p.1:ℤ)*(t.coeff:ℚ)⌉)

lemma sourceAtoms_eq (C : List (ℤ × Row)) :
    sourceStates C = (sourceAtoms C).map (fun p=>(termState p.1,p.2)) := by
 induction C with
 | nil => rfl
 | cons p tail ih =>
   change states _ _ ++ sourceStates tail = List.map _ (_ ++ sourceAtoms tail)
   rw [List.map_append,←ih,List.map_map]
   rfl

def sourceFor (C : List (ℤ × Row)) (s : ℕ) :=
 (sourceAtoms C).filter (fun p=>shapeIndex p.1.required.colors==s)
def rawRecords (C : List (ℤ × Row)) (s : ℕ) := (sourceFor C s).map (fun p=>rawRecord s p.1 p.2)
lemma sourceFor_eq (C : List (ℤ × Row)) (s : ℕ) :
 inShape s (sourceStates C) = (sourceFor C s).map (fun p=>(termState p.1,p.2)) := by
 rw [sourceAtoms_eq,inShape,sourceFor,List.filter_map]; rfl

end Sparse128

namespace Sparse128
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def tileLayout (i : ℕ) := (List.range 16).all (fun j => goodLayoutWord (16*i+j))
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxRecDepth 100000 in
theorem allLayout : layoutValid := by
 intro w
 let a := w.val / 16
 have ha : a≤ 68 := by dsimp [a]; omega
 have h : tileLayout a = true := by interval_cases a <;> decide +kernel
 have hh := List.all_eq_true.mp h (w.val%16) (List.mem_range.mpr (by omega))
 have he : 16*a + w.val%16 = w.val := by dsimp [a]; omega
 simpa [he] using hh
end Sparse128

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

/-- Three independent color classes of sizes x≥ y≥ z. If each whole class
with fractional fill from either other class costs more than 1/50, and the
total unordered density is at most 1/8, then every color mass is in
(.29,.355) and the unordered density is strictly above .12. -/
theorem three_color_sizes (x y z p q r : ℚ) (hm : x+y+z=1)
    (hy : y≤ x) (hz : z≤ y) (hx : x<1/2)
    (hp : y/50 < p*(1/2-x)) (hq : z/50 < q*(1/2-x))
    (hr : z/50 < r*(1/2-y)) (he : p+q+r≤ 1/8) :
    29/100 < z ∧ x < 71/200 ∧ 3/25 < p+q+r := by
  have ha : 0 < 1/2-x := by linarith
  have hb : 0 < 1/2-y := by linarith
  have hxlo : 1/3 ≤ x := by linarith
  have h1 := mul_lt_mul_of_pos_right (add_lt_add hp hq) hb
  have h2 := mul_lt_mul_of_pos_right hr ha
  have h3 : ((y+z)*(1/2-y)+z*(1/2-x))/50 <
      (p+q+r)*(1/2-x)*(1/2-y) := by linarith only [h1,h2]
  have h4 : 0 ≤ x*z - (1-x)*(1/2-y) := by
    have := mul_nonneg (show 0≤ 1-2*x by linarith) (show 0≤ y-(1-x)/2 by linarith)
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
  have h10 := mul_le_mul_of_nonneg_right he (show 0≤ 2*x*(1/2-x) by positivity)
  have hxhi : x < 71/200 := by
    by_contra! h
    have h11 := mul_nonneg (show 0≤ x-71/200 by linarith) (show 0≤ x+71/200-29/50 by linarith)
    nlinarith only [h9,h10,h11]
  refine ⟨by linarith, hxhi, ?_⟩
  by_contra! h
  have uh := mul_le_mul_of_nonneg_right h (show 0≤ 2*x*(1/2-x) by positivity)
  have h12 := mul_nonneg (show 0≤ x-1/3 by linarith) (show 0≤ x-1/4 by linarith)
  nlinarith only [h9,uh,h12]

end SparseHalfGraph

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

namespace Sparse128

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

end Sparse128

-- Reused finite rational rounding argument from the merged Left to Solve reduction:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R1.H2.R2.H2.R2.lean
-- The rounding proof is existing project work, not new mathematics in this submission.

namespace Sparse128.Rounding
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

end Sparse128.Rounding

namespace Sparse128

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

end Sparse128

namespace Sparse128

open SparseHalfSample SparseHalfGraph Finset

variable {V : Type} [Fintype V]

theorem edgeMass_deg (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V) (a b : Fin 3) :
    edgeMass w color G.Adj a b = ∑ v, wc w color b v * cdeg w color G.Adj a v := by
  classical
  unfold edgeMass
  rw [E_pair w (fun u v => χ (color u = a ∧ color v = b ∧ G.Adj v u)), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  simp only [cdeg, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _
  by_cases hu : color u=a <;> by_cases hv : color v=b <;> by_cases he : G.Adj u v <;>
    simp [χ,wc,hu,hv,he,G.adj_comm v u]
  ring

theorem edgeMass_swap (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V) (a b : Fin 3) :
    edgeMass w color G.Adj a b = edgeMass w color G.Adj b a := by
  unfold edgeMass
  rw [E_pair w (fun u v => χ (color u=a ∧ color v=b ∧ G.Adj v u)),
    E_pair w (fun u v => χ (color u=b ∧ color v=a ∧ G.Adj v u)),Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [mul_comm (w y) (w x),G.adj_comm x y]
  congr 2
  apply propext; tauto

theorem mass_triple (w : V → ℚ) (hw1 : ∑ v,w v=1) (color : V → Fin 3) (a b c : Fin 3)
    (hab : a≠b) (hcb : c≠b) (hac : a≠c) :
    colorMass w color a+colorMass w color b+colorMass w color c=1 := by
  have hh := total_colorMass w color (Equiv.refl (Fin 3))
  simp only [Equiv.refl_apply, Fin.sum_univ_three,hw1] at hh
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> linarith

theorem edge_triple (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V)
    (hc : ∀ u v, G.Adj u v → color u ≠ color v) (a b c : Fin 3)
    (hab : a≠b) (hcb : c≠b) (hac : a≠c) :
    density w G.Adj = 2*(edgeMass w color G.Adj a b + edgeMass w color G.Adj a c +
      edgeMass w color G.Adj b c) := by
  have hh := edgeMass_sum w color G.Adj (Equiv.refl (Fin 3))
  simp only [Equiv.refl_apply,Fin.sum_univ_three,edgeMass_diag w color G.Adj hc,zero_add,add_zero] at hh
  have h10 := edgeMass_swap w color G 1 0
  have h20 := edgeMass_swap w color G 2 0
  have h21 := edgeMass_swap w color G 2 1
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> linarith

theorem ordered_three (m : Fin 3 → ℚ) : ∃ a b c : Fin 3, a≠b ∧ c≠b ∧ a≠c ∧ m b ≤ m a ∧ m c ≤ m b := by
  rcases le_total (m 0) (m 1) with x|x <;> rcases le_total (m 1) (m 2) with y|y <;>
    rcases le_total (m 0) (m 2) with z|z
  all_goals first
    | exact ⟨0,1,2,by decide,by decide,by decide,by linarith,by linarith⟩
    | exact ⟨0,2,1,by decide,by decide,by decide,by linarith,by linarith⟩
    | exact ⟨1,2,0,by decide,by decide,by decide,by linarith,by linarith⟩
    | exact ⟨1,0,2,by decide,by decide,by decide,by linarith,by linarith⟩
    | exact ⟨2,0,1,by decide,by decide,by decide,by linarith,by linarith⟩
    | exact ⟨2,1,0,by decide,by decide,by decide,by linarith,by linarith⟩

theorem colors_from_graph (w : V → ℚ) (hw1 : ∑ v, w v=1)
    (color : V → Fin 3) (G : SimpleGraph V) (hc : ∀ u v, G.Adj u v → color u ≠ color v)
    (hn : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w G.Adj) f f)
    (hρ : density w G.Adj ≤ 1/4) :
    (∀ i, 29/100 ≤ colorMass w color i ∧ colorMass w color i ≤ 71/200) ∧ 6/25 ≤ density w G.Adj := by
  let m := colorMass w color
  let p := edgeMass w color G.Adj
  have small (i : Fin 3) : m i<1/2 := by
    by_contra! h
    have mass : 1 ≤ 2*L w (onColor color i 1) := by rw [on_mass_one]; change 1≤ 2*m i; linarith
    have hh := hn (onColor color i 1) (fun v => by by_cases h : color v=i <;> simp [onColor,h]) mass
    rw [same_class_zero w color G.Adj hc] at hh
    norm_num at hh
  obtain ⟨a,b,c,hab,hcb,hac,hba,hcb'⟩ := ordered_three m
  have hsum : m a+m b+m c=1 := mass_triple w hw1 color a b c hab hcb hac
  have hden : density w G.Adj=2*(p a b+p a c+p b c) := edge_triple w color G hc a b c hab hcb hac
  have hp (i j k : Fin 3) (hij : i≠j) (hkj : k≠j) (hik : i≠k) : m j/50 < p i j*(1/2-m i) := by
    have he : m i+m j+m k=1 := mass_triple w hw1 color i j k hij hkj hik
    have hp0 : 0 < m j := by linarith [small i, small k]
    let t := (1/2-m i)/m j
    have ht : 0 ≤ t ∧ t≤ 1 := ⟨div_nonneg (by linarith [small i]) hp0.le,
      (div_le_one hp0).mpr (by linarith [small k])⟩
    have hm : 1≤ 2*(colorMass w color i+∑ v, wc w color j v*t) := by
      rw [← Finset.sum_mul]
      change 1≤ 2*(m i + m j*t)
      dsimp [t]; field_simp [hp0.ne']; linarith
    have h := heavy_bound w color G.Adj (fun _ _ => G.adj_symm) hc hn i j hij (fun _ => t) (fun _ => ht) hm
    simp only [← mul_assoc, ← Finset.sum_mul, ← edgeMass_deg w color G] at h
    change 1/50 < p i j*t at h
    have hh := (lt_div_iff₀ hp0).mp (show (1:ℚ)/50 < p i j*(1/2-m i)/m j by
      rwa [← mul_div_assoc] at h)
    linarith
  obtain ⟨hz,hx,he⟩ := three_color_sizes (m a) (m b) (m c) (p a b) (p a c) (p b c)
    hsum hba hcb' (small a) (hp a b c hab hcb hac) (hp a c b hac hcb.symm hab)
    (hp b c a hcb.symm hac hab.symm) (by linarith)
  refine ⟨?_,by linarith⟩
  intro i
  have hi : i=a ∨ i=b ∨ i=c := by
    exact (by decide : ∀ a b c i : Fin 3, a≠b → c≠b → a≠c → i=a ∨ i=b ∨ i=c) a b c i hab hcb hac
  change 29/100 ≤ m i ∧ m i ≤ 71/200
  rcases hi with rfl|rfl|rfl <;> constructor <;> linarith

end Sparse128

namespace Sparse128

open SparseHalfSample SparseHalfGraph
variable {V : Type} [Fintype V]

theorem X_zero_columns (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop) :
    X w color adj ⟨[],0⟩ = 1 := by
  classical
  have hc : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by rw [Fintype.card_perm]; decide
  unfold X moment
  simp [E,hc]

theorem X_box (w : V → ℚ) (hw : ∀ v, 0≤ w v) (hw1 : ∑ v,w v=1)
    (color : V → Fin 3) (adj : V → V → Prop) (p : Pattern) :
    0 ≤ X w color adj p ∧ X w color adj p ≤ 3^p.colors.length := by
  refine ⟨moment_nonneg w hw color adj _ _,?_⟩
  have hh (i : Fin 3) : (∑v, if color v=i then w v else 0) ≤ 1 := by
    rw [←hw1]
    exact Finset.sum_le_sum fun v _ => by by_cases h : color v=i <;> simp [h,hw]
  simpa only [X,mul_one,Fintype.card_fin] using moment_upper w hw color adj p.colors.get (reqAdj p) 1 hh

/-- All input needed from the graph to validate a weighted certificate instance,
without appealing to any reduction premise not intrinsic to the target. -/
structure Context (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V) : Prop where
  nonneg : ∀ v, 0≤ w v
  massOne : ∑v,w v=1
  proper : ∀ u v, G.Adj u v → color u≠color v
  triangle : ∀ u v z, G.Adj u v → G.Adj u z → G.Adj v z → False
  heavy : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w G.Adj) f f
  masses : ∀ i, 29/100 ≤ colorMass w color i ∧ colorMass w color i ≤ 71/200
  densityRange : 6/25 ≤ density w G.Adj ∧ density w G.Adj ≤ 1/4
  unionBound : ∀ a b, E_vertex w (fun v => χ (G.Adj v a ∨ G.Adj v b)) ≤ 1/2

/-- Reduction to the weighted row-positivity and checked finite certificate. -/
def NumericSound (cert : List (ℤ × Row)) : Prop :=
  ∀ (V : Type) [Fintype V] [Inhabited V] (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V),
  (∀ u v z, G.Adj u v → G.Adj u z → G.Adj v z → False) → Context w color G →
    intEval (X w color G.Adj) (capped cert)<0

theorem finish_H2 (cert : List (ℤ × Row)) (hv : NumericSound cert)
    (rows : ∀ (V : Type) [Fintype V] [Inhabited V] (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V),
      Context w color G → ∀ r∈cert, 0 ≤ (r.1:ℚ)*termsEval (X w color G.Adj) (terms r.2)) :
    OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1.H2 := by
  intro V _ G hcf hdiv hcolor _ _ hlow _ _ _ _ _ hunion he
  classical
  change Sparse G
  by_contra hn
  let : Inhabited V := ⟨hlow.choose⟩
  have hc4 : 4 ≤ Fintype.card V := Nat.le_of_dvd Fintype.card_pos hdiv
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let color := hcolor.some
  have hproper (u v) (h : G.Adj u v) : color u ≠ color v := color.valid h
  have htri (u v z) (huv : G.Adj u v) (huz : G.Adj u z) (hvz : G.Adj v z) : False :=
    hcf {u,v,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv,huz,hvz⟩)
  have hw (v : V) : 0 ≤ uniformW v := by unfold uniformW; positivity
  have hw1 := uniform_mass (V:=V)
  have hhi : density uniformW G.Adj ≤ 1/4 := by
    rw [uniform_edge_density]
    have hpos : (0:ℚ)<Fintype.card V := by exact_mod_cast Fintype.card_pos
    apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
    have hh : 8*(G.edgeSet.ncard : ℚ)<(Fintype.card V:ℚ)^2 := by exact_mod_cast he
    linarith
  have hh := heavy_of_no_sparse G hn
  obtain ⟨hclasses,hlo⟩ := colors_from_graph uniformW hw1 color G hproper hh hhi
  have ctx : Context uniformW color G := ⟨hw,hw1,hproper,htri,hh,hclasses,⟨hlo,hhi⟩,distinct_to_all G hunion⟩
  have neg := hv V uniformW color G htri ctx
  have nn := capped_nonneg (X uniformW color G.Adj) cert (fun t => induced_nonneg _ hw _ _ _ _)
    (rows V uniformW color G ctx)
  exact (not_lt_of_ge nn) neg

end Sparse128

namespace Sparse128

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
/-- All 408 rows, split into the computational blocks used by the witness. -/
theorem merge_row_blocks : (List.range 32).flatMap blockRows = Data.cert.toList := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def allE : Lin FinalTerm := (List.range 32).flatMap groupE

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def totalE : Lin FinalTerm := patPack (fun t => match t with | .indexed n => n | .spill _ => 8000) allE

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
/-- Strict negativity at the endpoints of the independent moment boxes,
after collecting all repeated moment occurrences with their signed coefficients. -/
theorem block_verdict : verdict totalE = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem blockSum_eq (X : Pattern → ℚ) (gs : List ℕ)
    (h : ∀ g∈gs, linVal (finalVal X) (groupE g) = intEval X (capped (blockRows g))) :
    linVal (finalVal X) (gs.flatMap groupE) = intEval X (capped (gs.flatMap blockRows)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons,linVal_append,List.flatMap_cons]
    have ha (a b : List (ℤ × Row)) : capped (a++b) = capped a ++ capped b := List.flatMap_append
    rw [ha,intEval_append,h g (by simp),ih (fun g hg => h g (by simp [hg]))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
/-- Outstanding row-block computations may be proved in any order.  Their conclusion
is an equality of genuine graph moments; no assumptions about per-row positivity
or symbolic certificate labels are made here. -/
theorem numeric_of_blocks
    (hb : ∀ (V : Type) [Fintype V] [Inhabited V] (w : V → ℚ) (color : V → Fin 3)
      (G : SimpleGraph V), Context w color G → ∀ g : ℕ, g<32 →
      linVal (finalVal (X w color G.Adj)) (groupE g) =
        intEval (X w color G.Adj) (capped (blockRows g))) : NumericSound Data.cert.toList := by
  intro V _ _ w color G _ ctx
  let Y := X w color G.Adj
  have he : Y (decodeDense 0) = 1 := by
    have hh : decodeDense 0 = ⟨[],0⟩ := by decide +kernel
    rw [hh]
    exact X_zero_columns w color G.Adj
  have hx := X_box w ctx.nonneg ctx.massOne color G.Adj
  have hv := block_verdict
  rw [verdict,Bool.and_eq_true,decide_eq_true_eq] at hv
  have cap := upperCost_sound Y he hx totalE hv.1
  have sg := blockSum_eq Y (List.range 32)
    (fun g hg => hb V w color G ctx g (List.mem_range.mp hg))
  rw [merge_row_blocks] at sg
  rw [totalE,val_patPack,allE,sg] at cap
  exact lt_of_le_of_lt cap (by exact_mod_cast hv.2)

end Sparse128

namespace Sparse128.Radix
open Sparse128

theorem record_bounded {sid : ℕ} (r : Record) (h : bounded sid r) :
    ∀ q∈recordGhost r, q.1<2^nDigits sid := by
  cases r with
  | failed | zero => simp [recordGhost]
  | datum m k bs => exact ghost_bounded _ _ h

end Sparse128.Radix

namespace Sparse128
open Radix

theorem raw_all_bound (C : List (ℤ × Row)) (s : ℕ) :
 ∀ p∈(rawRecords C s).flatMap recordGhost, p.1<2^nDigits s := by
 intro p hp
 obtain ⟨r,hr,hp⟩:=List.mem_flatMap.mp hp
 obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hr
 exact record_bounded _ (raw_record_bounded _ _ _) p hp

theorem raw_all_val {V : Type} [Fintype V] (w : V→ℚ) (cl : V→Fin 3) (adj : V→V→Prop)
 (hp : ∀u v, adj u v→cl u≠cl v) (C : List (ℤ × Row)) (s : ℕ)
 (H : (rawRecords C s).all good=true) :
 linVal (fun j => X w cl adj (shapePattern s j)) ((rawRecords C s).flatMap recordGhost) =
       linVal (stateVal (X w cl adj)) (inShape s (sourceStates C)) := by
 rw [sourceFor_eq]
 unfold rawRecords at H ⊢
 generalize sourceFor C s = atoms at H ⊢
 induction atoms with
 | nil => rfl
 | cons p tail ih =>
   have ha:=Bool.and_eq_true_iff.mp H
   simp only [List.map_cons,List.flatMap_cons,linVal_append,linVal_cons,
      raw_record_val w cl adj hp allLayout s p.1 p.2 ha.1, ih ha.2]

end Sparse128

namespace Sparse128
open Radix

def filteredBlock (g s : ℕ) := slimRows rowMask s (blockStart g) (blockRows g)
def vacuousPass (g s : ℕ) :=
  if (filteredBlock g s).isEmpty then (blockE g s).isEmpty else true
def vacuousOK := ∀g : Fin 32, ∀s : Fin 23, vacuousPass g s = true
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allVacuous : vacuousOK := by
 intro g; fin_cases g <;> decide +kernel

theorem filteredInputs (g s : ℕ) (hg : g<32) :
  inShape s (sourceStates (filteredBlock g s)) = inShape s (sourceStates (blockRows g)) :=
 rows_filtered g s hg

theorem emptyEvidence {V : Type} [Fintype V] (w : V→ℚ) (cl : V→Fin 3) (adj : V→V→Prop)
 (g s : ℕ) (hg : g<32) (hs : s<23) (he : (filteredBlock g s).isEmpty=true) :
 linVal (finalVal (X w cl adj)) (blockE g s) =
 linVal (stateVal (X w cl adj)) (inShape s (sourceStates (blockRows g))) := by
  have hc:=allVacuous ⟨g,hg⟩ ⟨s,hs⟩
  have hh : (blockE g s).isEmpty=true := by simpa [vacuousPass,he] using hc
  rw [←filteredInputs _ _ hg,List.isEmpty_iff.mp he,List.isEmpty_iff.mp hh]
  rfl
end Sparse128

namespace Sparse128.Radix
open Sparse128
def PieceSound (g s : ℕ) := ∀ {V : Type} [Fintype V] (w : V → ℚ) (c : V → Fin 3)
    (adj : V → V → Prop), (∀ u v, adj u v → c u≠c v) →
    (∀ u v t, adj u v → adj u t → adj v t → False) →
    linVal (finalVal (X w c adj)) (blockE g s) =
      linVal (stateVal (X w c adj)) (inShape s (sourceStates (blockRows g)))

theorem vacuous_piece (g s : ℕ) (hg : g<32) (hs : s<23) (he : (filteredBlock g s).isEmpty=true) :
    PieceSound g s := by intro V _ w c adj _ _; exact emptyEvidence w c adj g s hg hs he

theorem numeric_of_pieces
    (H : ∀ g : ℕ, g<32 → ∀ s : ℕ, s<23 → PieceSound g s) :
    NumericSound Data.cert.toList := by
  apply numeric_of_blocks
  intro V _ _ w color G ctx g hg
  let Y:=X w color G.Adj
  have hh (f : ℕ → Lin FinalTerm) (n : ℕ) :
      linVal (finalVal Y) ((List.range n).flatMap f) =
        (Finset.range n).sum (fun i => linVal (finalVal Y) (f i)) := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,ih,Finset.sum_range_succ]
  rw [groupE,hh,←Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ s : Fin 23, linVal (stateVal Y) (inShape s.val (sourceStates (blockRows g))) := by
      apply Finset.sum_congr rfl; intro s _
      exact H g hg s s.isLt w color G.Adj ctx.proper ctx.triangle
    _ = _ := (sum_shapes _ _).trans (source_val _ _)

end Sparse128.Radix

namespace Sparse128

open SparseHalfSample

variable {V : Type} [Fintype V]

/-- A concrete finite condition checked on each input harmonic term. It
asserts exactly a disjoint rooted pattern followed by a labeled star. -/
def starOK (r : Pattern) (B : Fin 3) (word : List (Fin 3)) (g mask : ℕ) : Prop :=
  let cs := B::word
  let p := append r cs g
  let p0 := append r cs r.mask
  let center := newIndex r.colors cs 0
  let lf (k : Fin word.length) := newIndex r.colors cs k.succ
  forbBits p mask = forbBits p0 mask ∧
  ∀ i j : Fin (r.colors++cs).length, reqAdj p i j ↔ reqAdj p0 i j ∨
    ∃ k : Fin word.length, (i=lf k ∧ j=center) ∨ (i=center ∧ j=lf k)

instance (r : Pattern) (B : Fin 3) (word : List (Fin 3)) (g mask : ℕ) :
    Decidable (starOK r B word g mask) := by
  unfold starOK
  dsimp only
  simp only [reqAdj, append]
  infer_instance

omit [Fintype V] in
theorem star_split (color : V → Fin 3) (G : SimpleGraph V)
    (r : Pattern) (B : Fin 3) (word : List (Fin 3)) (g mask : ℕ)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : mask < 2^nbits r.colors.length)
    (hok : starOK r B word g mask) (σ : Equiv.Perm (Fin 3))
    (a : Fin r.colors.length → V) (b : Fin (B::word).length → V) :
    obsP color G.Adj (append r (B::word) g) mask σ (graft r.colors (B::word) a b) ↔
      obsP color G.Adj r mask σ a ∧ labEvent color (B::word) σ b ∧
        ∀ j : Fin word.length, G.Adj (b j.succ) (b 0) := by
  let cs := B::word
  let x := graft r.colors cs a b
  let p := append r cs g
  let p0 := append r cs r.mask
  let center := newIndex r.colors cs 0
  let lf (k : Fin word.length) := newIndex r.colors cs k.succ
  have hedge (q : Pattern) (y : Fin q.colors.length → V) :
      reqEvent G.Adj q.colors.length q.mask y ↔ ∀ i j, reqAdj q i j → G.Adj (y i) (y j) := by
    simp only [reqEvent,reqAdj,and_imp]
  obtain ⟨hb,hE⟩ := hok
  have hie : reqEvent G.Adj p.colors.length p.mask x ↔ reqEvent G.Adj p0.colors.length p0.mask x ∧
      ∀ j : Fin word.length, G.Adj (b j.succ) (b 0) := by
    rw [hedge p x,hedge p0 x]
    have hcenter : x center = b 0 := graft_new _ _ _ _ _
    have hf (k) : x (lf k) = b k.succ := graft_new _ _ _ _ _
    constructor
    · intro h
      constructor
      · exact fun i j h0 => h i j ((hE i j).mpr (Or.inl h0))
      · intro k
        have h1 := h (lf k) center ((hE _ _).mpr (Or.inr ⟨k,Or.inl ⟨rfl,rfl⟩⟩))
        simpa only [hf,hcenter] using h1
    · rintro ⟨h0,h1⟩ i j he
      rcases (hE i j).mp he with he | ⟨k, ⟨hi,hj⟩|⟨hi,hj⟩⟩
      · exact h0 i j he
      · subst i; subst j; change G.Adj (x (lf k)) (x center); rw [hf,hcenter]; exact h1 k
      · subst i; subst j; change G.Adj (x center) (x (lf k)); rw [hf,hcenter]; exact (h1 k).symm
  have hobs : obsP color G.Adj p mask σ x ↔ obsP color G.Adj p0 mask σ x ∧
      ∀ j : Fin word.length, G.Adj (b j.succ) (b 0) := by
    unfold obsP
    rw [hie,hb]
    tauto
  refine hobs.trans ?_
  have hroot := isolate_split color G.Adj r cs mask hg hm σ a b
  change (obsP color G.Adj ⟨r.colors++cs,r.mask⟩ mask σ x ∧ _) ↔ _
  rw [hroot]; tauto

theorem E_cons (w : V → ℚ) {n : ℕ} (F : V → (Fin n → V) → ℚ) :
    E w (fun x : Fin (n+1) → V => F (x 0) (Fin.tail x)) =
      E_vertex w (fun u => E w (F u)) := by
  classical
  unfold E E_vertex
  let : DecidableEq (Fin (n+1)) := Classical.decEq _
  let : DecidableEq (Fin n) := Classical.decEq _
  let e : (Fin (n+1) → V) ≃ V × (Fin n → V) :=
    { toFun := fun x => (x 0, Fin.tail x)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun x => by simp
      right_inv := fun p => by simp }
  calc
    _ = ∑ p : V × (Fin n → V), w p.1*(∏ j, w (p.2 j))*F p.1 p.2 := by
      apply Fintype.sum_equiv e
      intro x; rw [Fin.prod_univ_succ]; rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]; simp [Finset.mul_sum,mul_assoc]

omit [Fintype V] in
theorem star_cond (color : V → Fin 3) (G : SimpleGraph V) (B : Fin 3) (word : List (Fin 3))
    (σ : Equiv.Perm (Fin 3)) (b : Fin (B::word).length → V) :
    χ (labEvent color (B::word) σ b ∧ ∀ j : Fin word.length, G.Adj (b j.succ) (b 0)) =
      χ (color (b 0)=σ B) * ∏ j : Fin word.length,
        χ (color (b j.succ) = σ (word.get j) ∧ G.Adj (b j.succ) (b 0)) := by
  classical
  have eqn : labEvent color (B::word) σ b ↔ color (b 0)=σ B ∧
      ∀ j : Fin word.length, color (b j.succ) = σ (word.get j) := by
    constructor
    · exact fun h => ⟨h 0,fun j => h j.succ⟩
    · rintro ⟨h0,hs⟩ i
      exact Fin.cases h0 hs i
  rw [eqn]
  by_cases h0 : color (b 0)=σ B
  · have eq2 : ((color (b 0)=σ B ∧ ∀ j : Fin word.length, color (b j.succ)=σ (word.get j)) ∧
        ∀ j : Fin word.length, G.Adj (b j.succ) (b 0)) ↔
        ∀ j : Fin word.length, color (b j.succ)=σ (word.get j) ∧ G.Adj (b j.succ) (b 0) := by
      grind
    rw [eq2,show χ (color (b 0)=σ B)=1 from if_pos h0,one_mul]
    by_cases h : ∀ j : Fin word.length, color (b j.succ)=σ (word.get j) ∧ G.Adj (b j.succ) (b 0)
    · rw [show χ _=1 from if_pos h]
      symm; exact Finset.prod_eq_one fun j _ => if_pos (h j)
    · obtain ⟨j,hj⟩ := not_forall.mp h
      rw [show χ _=0 from if_neg h]
      symm; exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  · simp [χ,h0]

theorem star_inner (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V)
    (B : Fin 3) (word : List (Fin 3)) (σ : Equiv.Perm (Fin 3)) :
    E w (fun b => χ (labEvent color (B::word) σ b ∧ ∀ j : Fin word.length, G.Adj (b j.succ) (b 0))) =
      ∑ v, wc w color (σ B) v * ∏ j : Fin word.length, cdeg w color G.Adj (σ (word.get j)) v := by
  classical
  simp_rw [star_cond]
  let P (v : V) (ys : Fin word.length → V) := ∏ j : Fin word.length,
    χ (color (ys j)=σ (word.get j) ∧ G.Adj (ys j) v)
  have he (v : V) : E w (P v) = ∏ j : Fin word.length, cdeg w color G.Adj (σ (word.get j)) v := by
    unfold P
    rw [E_prod w (fun j y => χ (color y=σ (word.get j) ∧ G.Adj y v))]
    apply Finset.prod_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro u _
    rw [χ_and]
    by_cases h : color u=σ (word.get j)
    · rw [show χ (color u=σ (word.get j))=1 from if_pos h, if_pos h, one_mul]
    · rw [show χ (color u=σ (word.get j))=0 from if_neg h, if_neg h, zero_mul]
  change E w (fun x : Fin (word.length+1) → V => χ (color (x 0)=σ B) * P (x 0) (Fin.tail x)) = _
  rw [E_cons w (fun v ys => χ (color v=σ B) * P v ys)]
  unfold E_vertex
  apply Finset.sum_congr rfl; intro v _
  dsimp only
  rw [show (fun ys => χ (color v=σ B)*P v ys) = (fun ys => P v ys*χ (color v=σ B)) by funext; ring,
    E_mul_const,he]
  by_cases h : color v=σ B <;> simp [wc,χ,h]

theorem star_value (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V)
    (r : Pattern) (B : Fin 3) (word : List (Fin 3)) (g mask : ℕ)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : mask < 2^nbits r.colors.length)
    (hok : starOK r B word g mask) :
    I (X w color G.Adj) (append r (B::word) g) mask = named w (fun σ a =>
      χ (obsP color G.Adj r mask σ a) * (3^(word.length+1) *
        ∑ v, wc w color (σ B) v * ∏ j : Fin word.length, cdeg w color G.Adj (σ (word.get j)) v)) := by
  unfold append
  rw [conditional_glue w color G.Adj r (B::word) mask g mask
    (fun σ _ b => labEvent color (B::word) σ b ∧ ∀ j : Fin word.length, G.Adj (b j.succ) (b 0))
    (star_split color G r B word g mask hg hm hok)]
  simp_rw [star_inner]; rfl

end Sparse128

namespace Sparse128

/-- Bivariate polynomial, kept as a list of signed rational monomials. -/
structure HMon where
  c : ℚ
  i : ℕ
  j : ℕ
  deriving DecidableEq, BEq, Repr, Inhabited

def HMon.at (z : HMon) (p q : ℚ) : ℚ := z.c * p^z.i * q^z.j
def hpval (l : List HMon) (p q : ℚ) : ℚ := (l.map (·.at p q)).sum
def hsmul (c : ℚ) (l : List HMon) := l.map fun z => {z with c := c*z.c}
def hpmul (l r : List HMon) := l.flatMap fun x => r.map fun y => (⟨x.c*y.c, x.i+y.i, x.j+y.j⟩ : HMon)
def hconst (c : ℚ) : List HMon := [⟨c,0,0⟩]
def hvarD : List HMon := [⟨1,1,0⟩,⟨1,0,1⟩]
def hvarZ : List HMon := [⟨1,1,0⟩,⟨-1,0,1⟩]
def htarget (k : ℕ) (T : ℚ) : List HMon :=
  let d := hvarD
  let z2 := hpmul hvarZ hvarZ
  let d2 := hpmul d d
  let d3 := hpmul d d2
  if k=2 then d ++ hsmul (-1/T^2) (hpmul z2 (hconst (2*T) ++ hsmul (-1) d))
  else d ++ hsmul (-1/T^4) (hpmul z2
    (hconst (4*T^3) ++ hsmul (-6*T^2) d ++ hsmul (4*T) d2 ++ hsmul (-1) d3))

@[simp] theorem hpval_append (l r : List HMon) (p q : ℚ) :
    hpval (l++r) p q = hpval l p q + hpval r p q := by simp [hpval]
@[simp] theorem hpval_smul (c : ℚ) (l : List HMon) (p q : ℚ) :
    hpval (hsmul c l) p q = c*hpval l p q := by
  induction l with
  | nil => simp [hpval,hsmul]
  | cons a t ih => change c*a.c*p^a.i*q^a.j + hpval (hsmul c t) p q = c*(a.c*p^a.i*q^a.j+hpval t p q)
                   rw [ih]; ring

theorem hmul_one (x : HMon) (l : List HMon) (p q : ℚ) :
    hpval (l.map fun y => ⟨x.c*y.c,x.i+y.i,x.j+y.j⟩) p q = x.at p q * hpval l p q := by
  induction l with
  | nil => simp [hpval]
  | cons a t ih =>
    change x.c*a.c*p^(x.i+a.i)*q^(x.j+a.j)+hpval _ p q = x.at p q*(a.at p q+hpval t p q)
    rw [ih,pow_add,pow_add]; unfold HMon.at; ring

@[simp] theorem hpval_mul (l r : List HMon) (p q : ℚ) :
    hpval (hpmul l r) p q = hpval l p q*hpval r p q := by
  induction l with
  | nil => simp [hpmul,hpval]
  | cons a t ih => rw [show hpmul (a::t) r = _++hpmul t r by rfl,hpval_append,hmul_one,ih]
                   change _ = (a.at p q+hpval t p q)*hpval r p q; ring

theorem htarget_ge (k : ℕ) (hk : k=2 ∨ k=4) (T p q : ℚ) (hT : 0<T)
    (hp : 0≤ p) (hq : 0≤ q) : 4*(p*q/(p+q)) ≤ hpval (htarget k T) p q := by
  have hd := add_nonneg hp hq
  have hz : p+q=0 → p-q=0 := by intro h; linarith
  rw [SparseHalfHarmonic.harmonic_variance]
  rcases hk with rfl|rfl
  · have hh := SparseHalfHarmonic.cubic_minorant (p+q) (p-q) T hd hz
    simp only [htarget,if_true,hpval_append,hpval_smul,hpval_mul]
    simp [hvarD,hvarZ,hconst,hpval,HMon.at] at ⊢
    have hh' := (div_le_iff₀ (sq_pos_of_pos hT)).mpr
      (show (p-q)^2*(2*T-(p+q)) ≤ (p-q)^2/(p+q)*T^2 by linarith)
    linear_combination hh'
  · have hh := SparseHalfHarmonic.quintic_minorant (p+q) (p-q) T hd hz
    simp only [htarget,show ¬(4:ℕ)=2 by decide,if_false,hpval_append,hpval_smul,hpval_mul]
    simp [hvarD,hvarZ,hconst,hpval,HMon.at] at ⊢
    have hh' := (div_le_iff₀ (pow_pos hT 4)).mpr
      (show (p-q)^2*(4*T^3-6*T^2*(p+q)+4*T*(p+q)^2-(p+q)^3) ≤ (p-q)^2/(p+q)*T^4 by linarith)
    linear_combination hh'

/-- Accumulator. Sorted monomial keys, zeros dropped. -/
def insertMon (a : HMon) : List HMon → List HMon
  | [] => if a.c=0 then [] else [a]
  | b::t =>
    if (a.i,a.j) = (b.i,b.j) then
      if a.c+b.c=0 then t else {b with c:=a.c+b.c}::t
    else if a.i<b.i || (a.i==b.i && a.j<b.j) then
      if a.c=0 then b::t else a::b::t
    else b::insertMon a t
def normMon : List HMon → List HMon
  | [] => []
  | a::t => insertMon a (normMon t)

theorem val_insert (a : HMon) (l : List HMon) (p q : ℚ) :
    hpval (insertMon a l) p q = a.at p q + hpval l p q := by
  induction l with
  | nil => by_cases h : a.c=0 <;> simp [insertMon,h,HMon.at,hpval]
  | cons b t ih =>
    by_cases h : (a.i,a.j) = (b.i,b.j)
    · have h1 : a.i=b.i := congrArg Prod.fst h
      have h2 : a.j=b.j := congrArg Prod.snd h
      by_cases hz : a.c+b.c=0
      · simp only [insertMon,hz,if_true,hpval,List.map_cons,List.sum_cons,HMon.at,h1,h2]
        have hh : a.c= -b.c := by linarith
        rw [hh]; ring
      · simp only [insertMon,hz,if_true,if_false,hpval,List.map_cons,List.sum_cons,HMon.at,h1,h2]; ring
    · simp only [insertMon,h,if_false]
      split
      · split
        · rename_i hz; simp [HMon.at,hz]
        · rfl
      · change b.at p q+hpval (insertMon a t) p q = a.at p q+(b.at p q+hpval t p q)
        rw [ih]; ring

theorem val_norm (l : List HMon) (p q : ℚ) : hpval (normMon l) p q = hpval l p q := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [normMon,val_insert,ih]; rfl

end Sparse128

namespace Sparse128

open SparseHalfSample SparseHalfGraph
variable {V : Type} [Fintype V]

structure HSpec where
  word : List (Fin 3)
  g : ℕ
  z : ℚ
  deriving DecidableEq, BEq, Repr, Inhabited

def hspecs (r : Pattern) (B : Fin 3) (k : ℕ) (T : ℚ) : List HSpec :=
  let t := r.colors.length
  let a := colors3.filter (· != B)
  a.map (fun x => ⟨[x], r.mask ||| edgeBit (t+1) t, 1/9⟩) ++
    (List.range k).flatMap fun n => (words a (n+2)).map fun w =>
      let c : ℚ := -( (-1 : ℚ)^n * k.choose (n+1) / (T^(n+1) * 3^(n+3)))
      let m := ((List.range w.length).map fun i => edgeBit (t+i+1) t).sum
      ⟨w, r.mask ||| m, if w[0]? == w[1]? then c else -c⟩

def HSpec.toTerm (r : Pattern) (B : Fin 3) (s : HSpec) :=
  atom s.z (append r (B::s.word) s.g) (colorMask r.colors)

def HSpec.monom (a c : Fin 3) (s : HSpec) : HMon :=
  ⟨s.z*3^(s.word.length+1),s.word.count a,s.word.count c⟩

def hLocal (B : Fin 3) : Fin 3 × Fin 3 :=
  if B=0 then (1,2) else if B=1 then (0,2) else (0,1)

def hChecks (r : Pattern) (B : Fin 3) (k : ℕ) (T : ℚ) : Prop :=
  let a := (hLocal B).1
  let c := (hLocal B).2
  let ss := hspecs r B k T
  (k=2 ∨ k=4) ∧ 0<T ∧ r.mask<2^nbits r.colors.length ∧ colorMask r.colors<2^nbits r.colors.length ∧
  harmonicTerms r B k T =
    (atom (-(2/25)) r (colorMask r.colors)) :: ss.map (HSpec.toTerm r B) ∧
  (∀ s ∈ ss, starOK r B s.word s.g (colorMask r.colors) ∧ ∀ x∈s.word, x=a ∨ x=c) ∧
  normMon (ss.map (HSpec.monom a c)) = normMon (htarget k T)

instance (r : Pattern) (B : Fin 3) (k : ℕ) (T : ℚ) : Decidable (hChecks r B k T) := by
  unfold hChecks
  dsimp only
  infer_instance

theorem word_prod (l : List (Fin 3)) (d : Fin 3 → ℚ) (a c : Fin 3) (hac : a≠c)
    (h : ∀ x ∈ l, x=a ∨ x=c) :
    (∏ j : Fin l.length, d (l.get j)) = d a ^ l.count a * d c ^ l.count c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [show (∏ j : Fin (x::l).length, d ((x::l).get j)) =
      d x * ∏ j : Fin l.length, d (l.get j) from Fin.prod_univ_succ _ ,h']
    rcases h x (List.mem_cons_self ..) with rfl|rfl <;>
      simp [hac,Ne.symm hac,pow_succ] <;> ring

theorem hslist_value (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V)
    (r : Pattern) (B a c : Fin 3) (hac : a≠c) (ss : List HSpec)
    (hg : r.mask<2^nbits r.colors.length) (hm : colorMask r.colors<2^nbits r.colors.length)
    (hs : ∀ s ∈ ss, starOK r B s.word s.g (colorMask r.colors) ∧ ∀ x∈s.word, x=a ∨ x=c) :
    termsEval (X w color G.Adj) (ss.map (HSpec.toTerm r B)) = named w
      (fun σ x => χ (obsP color G.Adj r (colorMask r.colors) σ x) *
        ∑ v, wc w color (σ B) v * hpval (ss.map (HSpec.monom a c))
          (cdeg w color G.Adj (σ a) v) (cdeg w color G.Adj (σ c) v)) := by
  induction ss with
  | nil => simp [hpval,named,E]
  | cons s t ih =>
    have h := hs s (List.mem_cons_self ..)
    have ht := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    change s.z * I (X w color G.Adj) (append r (B::s.word) s.g) (colorMask r.colors) + termsEval (X w color G.Adj) (t.map (HSpec.toTerm r B)) = _
    rw [star_value w color G r B s.word s.g _ hg hm h.1,ht,mul_comm s.z,←named_const,←named_add]
    congr 1; funext σ x
    have wh (v : V) : (∏ j : Fin s.word.length, cdeg w color G.Adj (σ (s.word.get j)) v) =
        cdeg w color G.Adj (σ a) v ^ s.word.count a * cdeg w color G.Adj (σ c) v ^ s.word.count c :=
      word_prod s.word (fun i => cdeg w color G.Adj (σ i) v) a c hac h.2
    simp only [wh]
    simp only [hpval,List.map_cons,List.sum_cons,HSpec.monom,HMon.at,mul_add,Finset.sum_add_distrib]
    simp only [Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _; ring

theorem harmonic_valid (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v=1)
    (color : V → Fin 3) (G : SimpleGraph V) (hc : ∀ u v, G.Adj u v → color u ≠ color v)
    (hn : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w G.Adj) f f)
    (r : Pattern) (B : Fin 3) (k : ℕ) (T : ℚ) (h : hChecks r B k T) :
    0 ≤ termsEval (X w color G.Adj) (terms (.harmonic r B k T)) := by
  let a := (hLocal B).1
  let c := (hLocal B).2
  have hh : a≠B ∧ c≠B ∧ a≠c :=
    (by decide : ∀ B : Fin 3, (hLocal B).1 ≠ B ∧ (hLocal B).2 ≠ B ∧ (hLocal B).1 ≠ (hLocal B).2) B
  obtain ⟨hk,hT,hg,hm,ht,hs,hp⟩ := h
  change 0 ≤ termsEval _ (harmonicTerms r B k T)
  rw [ht,eval_cons,hslist_value w color G r B a c hh.2.2 _ hg hm hs,I_eq_named]
  simp only [atom]
  rw [mul_comm (-(2/25):ℚ),←named_const,←named_add]
  apply named_nonneg w hw
  intro σ x
  have hj := harmonic_J w hw hw1 color G.Adj (fun _ _ => G.adj_symm) hc hn
    (σ a) (σ B) (σ c) (σ.injective.ne hh.1) (σ.injective.ne hh.2.1) (σ.injective.ne hh.2.2)
  have dn (i v) : 0 ≤ cdeg w color G.Adj i v :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (ite_nonneg (χ_nonneg _) le_rfl)
  have hsum : 4 * (∑ v, wc w color (σ B) v * (cdeg w color G.Adj (σ a) v*cdeg w color G.Adj (σ c) v/
      (cdeg w color G.Adj (σ a) v + cdeg w color G.Adj (σ c) v))) ≤
      ∑ v, wc w color (σ B) v * hpval ((hspecs r B k T).map (HSpec.monom a c))
        (cdeg w color G.Adj (σ a) v) (cdeg w color G.Adj (σ c) v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    rw [mul_left_comm,← val_norm, hp, val_norm]
    exact mul_le_mul_of_nonneg_left (htarget_ge k hk T _ _ hT (dn _ _) (dn _ _))
      (ite_nonneg (hw v) le_rfl)
  rw [← mul_add]
  exact mul_nonneg (χ_nonneg _) (by linarith)

end Sparse128

namespace Sparse128

def hGuardB : Row → Bool
  | .harmonic r B k T => decide (hChecks r B k T)
  | _ => true

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem hGuards : Data.cert.toList.all (fun s => hGuardB s.2) = true := by decide +kernel

theorem hCertCheck {z : ℤ} {r : Pattern} {B : Fin 3} {k : ℕ} {T : ℚ}
    (h : (z,Row.harmonic r B k T) ∈ Data.cert.toList) : hChecks r B k T := by
  exact of_decide_eq_true (List.all_eq_true.mp hGuards _ h)

end Sparse128

namespace Sparse128

def rootFits (r : Pattern) := decide (r.mask<2^nbits r.colors.length ∧ colorMask r.colors<2^nbits r.colors.length)

def lightChecks (entry : ℤ × Row) : Bool :=
  let z := entry.1
  match entry.2 with
  | .addMarg r => rootFits r
  | .mass r _ _ | .density r _ => decide (0≤ z) && rootFits r
  | .union2 r i j => decide (0≤ z) && rootFits r && decide (i<r.colors.length ∧ j<r.colors.length)
  | _ => decide (0≤ z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem lightGuards : Data.cert.toList.all lightChecks = true := by decide +kernel

variable {V : Type} [Fintype V]
theorem all_rows (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V) (ctx : Context w color G)
    (profiles : ∀ z r tab rad, (z,Row.profile r tab rad) ∈ Data.cert.toList →
      0 ≤ termsEval (X w color G.Adj) (terms (.profile r tab rad)))
    (squares : ∀ z r f u, (z,Row.square r f u) ∈ Data.cert.toList →
      0 ≤ termsEval (X w color G.Adj) (terms (.square r f u))) :
    ∀ x∈Data.cert.toList, 0 ≤ (x.1:ℚ)*termsEval (X w color G.Adj) (terms x.2) := by
  rintro ⟨z,row⟩ hmem
  have hh := List.all_eq_true.mp lightGuards _ hmem
  cases row with
  | addMarg r =>
    simp only [lightChecks,rootFits,decide_eq_true_eq] at hh
    rw [add_marginal w ctx.massOne color G.Adj r hh.1,mul_zero]
  | mass r i u =>
    simp only [lightChecks,Bool.and_eq_true,rootFits,decide_eq_true_eq] at hh
    exact mul_nonneg (by exact_mod_cast hh.1) (mass_valid w ctx.nonneg color G.Adj r i u hh.2.1 hh.2.2 ctx.masses)
  | density r u =>
    simp only [lightChecks,Bool.and_eq_true,rootFits,decide_eq_true_eq] at hh
    exact mul_nonneg (by exact_mod_cast hh.1) (density_valid w ctx.nonneg color G.Adj (fun _ _ => G.adj_symm)
      ctx.proper r u hh.2.1 hh.2.2 ctx.densityRange)
  | union2 r i j =>
    simp only [lightChecks,Bool.and_eq_true,rootFits,decide_eq_true_eq] at hh
    exact mul_nonneg (by exact_mod_cast hh.1.1) (union_valid w ctx.nonneg color G.Adj (fun _ _ => G.adj_symm)
      r hh.1.2.1 hh.1.2.2 ⟨i,hh.2.1⟩ ⟨j,hh.2.2⟩ ctx.unionBound)
  | harmonic r B k T =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (harmonic_valid w ctx.nonneg ctx.massOne
      color G ctx.proper ctx.heavy r B k T (hCertCheck hmem))
  | host r =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (host_pos w ctx.nonneg color G.Adj r)
  | profile r p u =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (profiles _ _ _ _ hmem)
  | square r f u =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (squares _ _ _ _ hmem)

end Sparse128

namespace Sparse128

/-- Required ordered edge in a finite prefix, now indexed by naturals. -/
def reqN (n mask i j : Nat) : Prop :=
  i<n ∧ j<n ∧ i≠j ∧ mask.testBit (bitIndex i j) = true
instance (n mask i j : Nat) : Decidable (reqN n mask i j) :=
  inferInstanceAs (Decidable (i<n ∧ j<n ∧ i≠j ∧ mask.testBit (bitIndex i j) = true))

def reqNEvent {V : Type} (adj : V → V → Prop) (n mask : Nat) (f : Nat → V) : Prop :=
  ∀ i j, reqN n mask i j → adj (f i) (f j)

def extendSample {V : Type} [Inhabited V] {n} (f : Fin n → V) (i : Nat) : V :=
  if hi : i<n then f ⟨i,hi⟩ else default

def spliceNat {V : Type} (t : Nat) (a b : Nat → V) (i : Nat) : V :=
  if i<t then a i else b (i-t)

theorem reqN_spec {V : Type} {adj : V → V → Prop} {n m : Nat} {f : Fin n → V} {v : Nat → V}
    (h : ∀ i : Fin n, f i = v i.val) : reqEvent adj n m f ↔ reqNEvent adj n m v := by
  constructor
  · intro H i j ⟨hi,hj,hn,he⟩
    let x : Fin n := ⟨i,hi⟩
    let y : Fin n := ⟨j,hj⟩
    simpa only [h x,h y] using H x y (fun e => hn (congrArg Fin.val e)) he
  · intro H i j hn he
    rw [h i,h j]
    exact H i.val j.val ⟨i.isLt,j.isLt,fun k => hn (Fin.ext k),he⟩

theorem graft_as_splice {V : Type} [Inhabited V] (cl cs : List (Fin 3))
    (a : Fin cl.length → V) (b : Fin cs.length → V) (i : Fin (cl++cs).length) :
    graft cl cs a b i = spliceNat cl.length (extendSample a) (extendSample b) i.val := by
  by_cases h : i.val < cl.length
  · let j : Fin cl.length := ⟨i.val,h⟩
    have e : i = rootIndex cl cs j := Fin.ext rfl
    rw [e, graft_root]
    change a j = spliceNat cl.length (extendSample a) (extendSample b) i.val
    simp [spliceNat,h,extendSample,j]
  · have hh : i.val < cl.length + cs.length := i.isLt.trans_le (le_of_eq List.length_append)
    let j : Fin cs.length := ⟨i.val-cl.length,by omega⟩
    have er : (newIndex cl cs j).val = cl.length+j.val := rfl
    have e : i = newIndex cl cs j := Fin.ext (by rw [er]; dsimp [j]; omega)
    rw [e, graft_new, er]
    simp [spliceNat,extendSample,j,show i.val-cl.length < cs.length by omega]

def jointCode (r p q : Pattern) : Nat :=
  let t:=r.colors.length
  let k:=p.colors.length
  ((edgePairs (t+q.colors.length)).filter fun (i,j) => q.mask.testBit (bitIndex i j)).foldl
    (fun z (i,j) => z ||| edgeBit (i+k) (if j<t then j else j+k)) (r.mask ||| p.mask)

def jointFlag (r p q : Pattern) : Pattern := append r (p.colors++q.colors) (jointCode r p q)

def rightPos (t k i : Nat) : Nat := if i<t then i else i+k
def unRight (t k i : Nat) : Nat := if i<t then i else i-k
def rightOK (t k i : Nat) : Prop := i < t ∨ t + k ≤ i
instance (t k i : Nat) : Decidable (rightOK t k i) := inferInstanceAs (Decidable (i < t ∨ t + k ≤ i))

/-- This decidable compatibility guard has no graph parameter. It compares all
ordered edge slots; a root slot is shared, left extras unshifted, right extras
shifted by the whole left block. -/
def joinEdges (t k l a b c g : Nat) : Prop :=
  ∀ i j : Fin (t+k+l),
    reqN (t+k+l) g i.val j.val ↔
      reqN t a i.val j.val ∨ reqN (t+k) b i.val j.val ∨
      (rightOK t k i.val ∧ rightOK t k j.val ∧ reqN (t+l) c (unRight t k i.val) (unRight t k j.val))
instance (t k l a b c g : Nat) : Decidable (joinEdges t k l a b c g) :=
  inferInstanceAs (Decidable (∀ i j : Fin (t+k+l), reqN (t+k+l) g i.val j.val ↔ _))

def goodJoint (r p q : Pattern) (mask : Nat) : Bool :=
  decide (joinEdges r.colors.length p.colors.length q.colors.length r.mask p.mask q.mask (jointCode r p q)) &&
    (forbBits (jointFlag r p q) mask == forbBits r mask)

theorem join_reqN {V : Type} (adj : V → V → Prop) (t k l a b c g : Nat)
    (H : joinEdges t k l a b c g) (f v w : Nat → V) :
    reqNEvent adj (t+k+l) g (spliceNat t f (spliceNat k v w)) ↔
      reqNEvent adj t a f ∧ reqNEvent adj (t+k) b (spliceNat t f v) ∧
        reqNEvent adj (t+l) c (spliceNat t f w) := by
  let T := spliceNat t f (spliceNat k v w)
  have ht (i) (hi : i<t) : T i = f i := by simp [T,spliceNat,hi]
  have hl (i) (hi : i<t+k) : T i = spliceNat t f v i := by
    by_cases h : i<t
    · simp [T,spliceNat,h]
    · have h1 : i-t<k := by omega
      simp [T,spliceNat,h,h1]
  have hr (i) (hi : rightOK t k i) : T i = spliceNat t f w (unRight t k i) := by
    rcases hi with h|h
    · simp [T,spliceNat,unRight,h]
    · have h1 : ¬ i<t := by omega
      have h2 : ¬ i-t<k := by omega
      have h3 : ¬ i-k<t := by omega
      simp only [T,spliceNat,unRight,if_neg h1,if_neg h2,if_neg h3]
      congr 1; omega
  have he (i) : rightOK t k (rightPos t k i) ∧ unRight t k (rightPos t k i)=i := by
    by_cases h:i<t
    · simp [rightOK,unRight,rightPos,h]
    · have h1 : ¬ i+k<t := by omega
      simp [rightOK,unRight,rightPos,h,h1]; omega
  have hp (i) (hi:i<t+l) : rightPos t k i<t+k+l := by unfold rightPos; split <;> omega
  constructor
  · intro ht0
    change reqNEvent adj (t+k+l) g T at ht0
    refine ⟨?_,?_,?_⟩
    · intro i j hij
      have hi:=hij.1; have hj:=hij.2.1
      have hlat := (H ⟨i,by omega⟩ ⟨j,by omega⟩).mpr (Or.inl hij)
      simpa only [ht i hi,ht j hj] using ht0 i j hlat
    · intro i j hij
      have hi:=hij.1; have hj:=hij.2.1
      have hlat := (H ⟨i,by omega⟩ ⟨j,by omega⟩).mpr (Or.inr (Or.inl hij))
      simpa only [hl i hi,hl j hj] using ht0 i j hlat
    · intro i j hij
      obtain ⟨ai,ei⟩:=he i; obtain ⟨aj,ej⟩:=he j
      have h0 := (H ⟨_,hp i hij.1⟩ ⟨_,hp j hij.2.1⟩).mpr (Or.inr (Or.inr
        ⟨ai,aj,by simpa only [ei,ej] using hij⟩))
      simpa only [hr _ ai,hr _ aj,ei,ej] using ht0 _ _ h0
  · rintro ⟨h0,h1,h2⟩ i j hij
    change adj (T i) (T j)
    rcases (H ⟨_,hij.1⟩ ⟨_,hij.2.1⟩).mp hij with ha | hb | ⟨hi,hj,hc⟩
    · rw [ht i ha.1,ht j ha.2.1]; exact h0 i j ha
    · rw [hl i hb.1,hl j hb.2.1]; exact h1 i j hb
    · rw [hr i hi,hr j hj]; exact h2 _ _ hc

end Sparse128

namespace Sparse128
open SparseHalfSample

variable {V : Type} [Inhabited V]

def flagEvent (color : V → Fin 3) (adj : V → V → Prop) (r p : Pattern)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) (b : Fin p.colors.length → V) : Prop :=
  labEvent color p.colors σ b ∧ reqNEvent adj (r.colors.length+p.colors.length) p.mask
    (spliceNat r.colors.length (extendSample a) (extendSample b))

theorem graft3_splice (r p q : Pattern) (a : Fin r.colors.length → V)
    (b : Fin p.colors.length → V) (c : Fin q.colors.length → V)
    (i : Fin (jointFlag r p q).colors.length) :
    graft r.colors (p.colors++q.colors) a (graft p.colors q.colors b c) i =
       spliceNat r.colors.length (extendSample a)
        (spliceNat p.colors.length (extendSample b) (extendSample c)) i.val := by
  change Fin (r.colors++(p.colors++q.colors)).length at i
  rw [graft_as_splice r.colors (p.colors++q.colors) a (graft p.colors q.colors b c) i]
  by_cases hi : i.val < r.colors.length
  · simp [spliceNat,hi]
  · have hh : i.val < r.colors.length + (p.colors++q.colors).length :=
      i.isLt.trans_le (le_of_eq List.length_append)
    have hj : i.val-r.colors.length < (p.colors++q.colors).length := by omega
    simpa only [spliceNat, if_neg hi, extendSample, dif_pos hj] using
      graft_as_splice p.colors q.colors b c ⟨i.val-r.colors.length,hj⟩

theorem join_obsP (color : V → Fin 3) (adj : V → V → Prop)
    (r p q : Pattern) (mask : Nat) (hok : goodJoint r p q mask = true)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V)
    (b : Fin p.colors.length → V) (c : Fin q.colors.length → V) :
    obsP color adj (jointFlag r p q) mask σ
        (graft r.colors (p.colors++q.colors) a (graft p.colors q.colors b c)) ↔
      obsP color adj r mask σ a ∧ flagEvent color adj r p σ a b ∧ flagEvent color adj r q σ a c := by
  obtain ⟨hc,hm⟩ := Bool.and_eq_true_iff.mp hok
  have hedge : joinEdges r.colors.length p.colors.length q.colors.length r.mask p.mask q.mask
      (jointCode r p q) := of_decide_eq_true hc
  have hmask : forbBits (jointFlag r p q) mask = forbBits r mask := by simpa using hm
  let t:=r.colors.length; let k:=p.colors.length; let l:=q.colors.length
  let T:=graft r.colors (p.colors++q.colors) a (graft p.colors q.colors b c)
  have heq : (jointFlag r p q).colors.length=t+k+l := by simp [jointFlag,append,t,k,l, Nat.add_assoc]
  have reqRoot : reqEvent adj t r.mask a ↔ reqNEvent adj t r.mask (extendSample a) :=
    reqN_spec (fun (i : Fin r.colors.length) => by simp [extendSample,i.isLt])
  have reqTot := reqN_spec (adj:=adj) (m:=jointCode r p q) (graft3_splice r p q a b c)
  
  have hb (z) (hz : z ∈ forbBits r mask) : bitEvent adj (jointFlag r p q).colors.length z T ↔
      bitEvent adj t z a :=
    (bit_cast _ _ _ _).trans (bit_prefix adj _ (forb_small _ _ _ _ hz) a _)
  change (_ ∧ reqEvent adj (jointFlag r p q).colors.length (jointCode r p q) T ∧
      ∀ z ∈ forbBits (jointFlag r p q) mask, ¬bitEvent adj (jointFlag r p q).colors.length z T)
    ↔ (_ ∧ reqEvent adj t r.mask a ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _)
  rw [hmask, reqRoot]
  have hreq : reqEvent adj (jointFlag r p q).colors.length (jointCode r p q) T ↔
      reqNEvent adj t r.mask (extendSample a) ∧ _ :=
    reqTot.trans (by rw [heq]; exact join_reqN adj t k l _ _ _ _ hedge _ _ _)
  rw [hreq]
  change (labEvent color (r.colors++(p.colors++q.colors)) σ T ∧ _) ↔ _
  rw [lab_graft, lab_graft]
  have hz0 : (∀ z ∈ forbBits r mask, ¬bitEvent adj (jointFlag r p q).colors.length z T) ↔
      ∀ z ∈ forbBits r mask, ¬bitEvent adj t z a := forall_congr' fun z =>
    forall_congr' fun hz => not_congr (hb z hz)
  rw [hz0]
  tauto

end Sparse128

namespace Sparse128
open SparseHalfSample

variable {V : Type} [Inhabited V] [Fintype V]

omit [Inhabited V] in
theorem E_graft (w : V → ℚ) (cl cs : List (Fin 3)) (F : (Fin (cl++cs).length → V) → ℚ) :
    E w F = E w (fun b => E w (fun c => F (graft cl cs b c))) := by
  rw [E_relabel w (finCongr (show (cl++cs).length=cl.length+cs.length from List.length_append)) F,
    E_append (n:=cl.length) (k:=cs.length)]
  rfl

noncomputable def flagVal (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (r p : Pattern) (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) : ℚ :=
  3^p.colors.length * E w (fun b => χ (flagEvent color adj r p σ a b))

def rootOf (r p q : Pattern) (x : Fin (jointFlag r p q).colors.length → V) :
    Fin r.colors.length → V := fun i => x (rootIndex r.colors (p.colors++q.colors) i)

omit [Inhabited V] in
theorem E_sep {k l : Nat} (w : V → ℚ) (u v : ℚ)
    (P : (Fin k → V) → ℚ) (Q : (Fin l → V) → ℚ) :
    E w (fun a => E w (fun b => u*(P a * Q b)*v)) = u * E w P * E w Q * v := by
  have hh (a) : E w (fun b => u*(P a * Q b)*v) = E w Q * (u*P a*v) := by
    conv_lhs=>arg 2; ext b; rw [show u*(P a*Q b)*v = Q b * (u*P a*v) by ring]
    rw [E_mul_const]
  simp_rw [hh]
  rw [show (fun a => E w Q * (u*P a*v)) = fun a => P a * (E w Q*u*v) by funext a; ring,E_mul_const]
  ring

theorem joint_weight (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (r p q : Pattern) (mask : Nat) (hok : goodJoint r p q mask = true)
    (U : Equiv.Perm (Fin 3) → (Fin r.colors.length → V) → ℚ) :
    named w (fun σ x => χ (obsP color adj (jointFlag r p q) mask σ x) * U σ (rootOf r p q x)) =
     named w (fun σ a => (χ (obsP color adj r mask σ a)*U σ a) *
       (flagVal w color adj r p σ a * flagVal w color adj r q σ a)) := by
  let F := fun σ (x : Fin (r.colors++(p.colors++q.colors)).length → V) =>
    χ (obsP color adj (jointFlag r p q) mask σ x) * U σ (rootOf r p q x)
  change named w F = _
  rw [named_graft w r.colors (p.colors++q.colors) F]
  dsimp only [F]
  congr 1
  funext σ a
  rw [E_graft w p.colors q.colors]
  have hr (b : Fin p.colors.length → V) (c : Fin q.colors.length → V) :
      rootOf r p q (graft r.colors (p.colors++q.colors) a (graft p.colors q.colors b c)) = a :=
    funext fun i => graft_root .. 
  simp_rw [hr,join_obsP color adj r p q mask hok,χ_and]
  rw [E_sep]
  simp only [flagVal,List.length_append,pow_add]
  ring

theorem joint_unweighted (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (r p q : Pattern) (mask : Nat) (hok : goodJoint r p q mask = true) :
    I (X w color adj) (jointFlag r p q) mask =
      named w (fun σ a => χ (obsP color adj r mask σ a) *
      (flagVal w color adj r p σ a * flagVal w color adj r q σ a)) := by
  rw [I_eq_named]
  simpa only [mul_one] using joint_weight w color adj r p q mask hok (fun _ _=>1)

end Sparse128

namespace Sparse128
open SparseHalfSample

variable {V : Type} [Inhabited V] [Fintype V]

def sqPair (r : Pattern) (p q : Pattern × ℚ) (o : Option (Nat × Nat)) : List Term :=
  let m:=colorMask r.colors
  let joint:=jointFlag r p.1 q.1
  match o with
  | none => [atom (p.2*q.2) joint m]
  | some (i,j) => scaleTerms (p.2*q.2) (uterms joint m i j)

theorem sqFlat (r : Pattern) (flags : List (Pattern × ℚ)) (o) :
    sqTerms r flags o = flags.flatMap (fun p => flags.flatMap (fun q => sqPair r p q o)) := rfl

theorem eval_scaled (Y : Pattern → ℚ) (c : ℚ) (a : List Term) :
    termsEval Y (scaleTerms c a) = c*termsEval Y a := by
  induction a with
  | nil => simp [scaleTerms,termsEval]
  | cons h t ih =>
    change (c*h.coeff)*I Y h.required h.absent + termsEval Y (scaleTerms c t) =
       c*(h.coeff*I Y h.required h.absent + termsEval Y t)
    rw [ih]; ring

noncomputable def Ufactor (w : V → ℚ) (adj : V → V → Prop) (r : Pattern)
    (o : Option (Nat × Nat)) (a : Fin r.colors.length → V) : ℚ :=
  match o with
  | none => 1
  | some (i,j) => 3*(1/2 - E_vertex w (fun v => χ (adj v (extendSample a j) ∨ adj v (extendSample a i))))

def factorFits (r : Pattern) (o : Option (Nat×Nat)) : Prop :=
  match o with
  | none => True
  | some (i,j) => i<r.colors.length ∧ j<r.colors.length

def jointSmall (r p q : Pattern) : Prop :=
    (jointFlag r p q).mask < 2 ^ nbits (jointFlag r p q).colors.length ∧
    colorMask r.colors < 2 ^ nbits (jointFlag r p q).colors.length

theorem sqPair_sem (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (r : Pattern) (p q : Pattern × ℚ) (o : Option (Nat × Nat))
    (hf : factorFits r o) (hok : goodJoint r p.1 q.1 (colorMask r.colors)=true)
    (hl : jointSmall r p.1 q.1) :
    termsEval (X w color adj) (sqPair r p q o) = named w (fun σ a =>
       (χ (obsP color adj r (colorMask r.colors) σ a) * Ufactor w adj r o a) *
       (p.2*flagVal w color adj r p.1 σ a) * (q.2*flagVal w color adj r q.1 σ a)) := by
  let g:=jointFlag r p.1 q.1; let m:=colorMask r.colors
  suffices hh : termsEval (X w color adj) (sqPair r p q o) =
       (p.2*q.2)*named w (fun σ a => (χ (obsP color adj r m σ a)*Ufactor w adj r o a) *
         (flagVal w color adj r p.1 σ a*flagVal w color adj r q.1 σ a)) by
    rw [hh,mul_comm (p.2*q.2),← named_const]
    congr 1; funext σ a; ring
  cases o with
  | none =>
    change (p.2*q.2)*I _ g m+0 = _
    rw [add_zero,joint_unweighted w color adj r p.1 q.1 m hok]
    simp [Ufactor]
  | some ij =>
    obtain ⟨i,j⟩:=ij
    obtain ⟨hi,hj⟩:=hf
    let ia : Fin r.colors.length := ⟨i,hi⟩
    let ja : Fin r.colors.length := ⟨j,hj⟩
    let ib : Fin g.colors.length := rootIndex r.colors (p.1.colors++q.1.colors) ia
    let jb : Fin g.colors.length := rootIndex r.colors (p.1.colors++q.1.colors) ja
    change termsEval _ (scaleTerms (p.2*q.2) (uterms g m ib.val jb.val)) = _
    rw [eval_scaled,uterms_value w color adj hs g m hl.1 hl.2 ib jb]
    congr 1
    have hu (x : Fin g.colors.length → V) : Ufactor w adj r (some (i,j)) (rootOf r p.1 q.1 x) =
        3*(1/2-E_vertex w (fun v => χ (adj v (x jb) ∨ adj v (x ib)))) := by
      simp only [Ufactor,extendSample,dif_pos hi,dif_pos hj]; rfl
    simpa only [hu] using joint_weight w color adj r p.1 q.1 m hok
      (fun _ a=>Ufactor w adj r (some (i,j)) a)

omit [Inhabited V] in
theorem eval_collect {n : Nat} {A : Type} (R : Pattern → ℚ) (w : V → ℚ)
    (xs : List A) (ts : A → List Term) (U : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ)
    (F : A → Equiv.Perm (Fin 3) → (Fin n → V) → ℚ)
    (h : ∀ x∈xs, termsEval R (ts x) = named w (fun σ a=>U σ a * F x σ a)) :
    termsEval R (xs.flatMap ts) = named w (fun σ a=>U σ a * (xs.map (fun x=>F x σ a)).sum) := by
  induction xs with
  | nil => simp [termsEval,named,E]
  | cons x xs ih =>
    rw [List.flatMap_cons, eval_append,h x (by simp), ih (fun y hy=> h y (by simp [hy])), ← named_add]
    congr 1; funext σ a; simp [mul_add]

theorem square_valid (w : V → ℚ) (hw : ∀ v, 0≤ w v) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a)
    (hu : ∀ a b, E_vertex w (fun v=>χ (adj v a ∨ adj v b)) ≤ 1/2)
    (r : Pattern) (flags : List (Pattern × ℚ)) (o : Option (Nat × Nat)) (hf : factorFits r o)
    (hg : ∀ p∈flags, ∀ q∈flags, goodJoint r p.1 q.1 (colorMask r.colors)=true ∧ jointSmall r p.1 q.1) :
    0 ≤ termsEval (X w color adj) (terms (.square r flags o)) := by
  let R:=X w color adj; let m:=colorMask r.colors
  let U:=fun σ a=>χ (obsP color adj r m σ a)*Ufactor w adj r o a
  let F:=fun (p : Pattern×ℚ) σ a=>p.2*flagVal w color adj r p.1 σ a
  let S:=fun σ a=>(flags.map (fun p=>F p σ a)).sum
  change 0 ≤ termsEval R (sqTerms r flags o)
  rw [sqFlat]
  have hi (p) (hp : p∈flags) : termsEval R (flags.flatMap (fun q=>sqPair r p q o)) =
      named w (fun σ a=>(U σ a * S σ a)*F p σ a) := by
    rw [eval_collect R w flags (fun q=>sqPair r p q o) (fun σ a=>U σ a * F p σ a) F
      (fun q hq=>sqPair_sem w color adj hs r p q o hf (hg p hp q hq).1 (hg p hp q hq).2)]
    congr 1; funext σ a; change U σ a * F p σ a * S σ a = _; ring
  rw [eval_collect R w flags _ (fun σ a=>U σ a*S σ a) F hi]
  apply named_nonneg w hw
  intro σ a
  change 0 ≤ U σ a*S σ a*S σ a
  rw [mul_assoc]
  apply mul_nonneg _ (mul_self_nonneg _)
  apply mul_nonneg (χ_nonneg _)
  cases o with
  | none => exact zero_le_one
  | some ij =>
    obtain ⟨i,j⟩:=ij
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hu _ _))

end Sparse128

namespace Sparse128

def guardedSq : Row → Bool
  | .square r f o =>
    let m:=colorMask r.colors
    (match o with | none => true | some (i,j) => decide (i<r.colors.length ∧ j<r.colors.length)) &&
    f.all (fun p=>f.all (fun q=>goodJoint r p.1 q.1 m &&
      decide ((jointFlag r p.1 q.1).mask < 2 ^ nbits (jointFlag r p.1 q.1).colors.length ∧
        m < 2 ^ nbits (jointFlag r p.1 q.1).colors.length)))
  | _ => true

theorem square_of_guard {V : Type} [Inhabited V] [Fintype V] (w : V → ℚ) (hw : ∀ v, 0≤ w v)
    (color : V → Fin 3) (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    (hu : ∀ a b, E_vertex w (fun v=>χ (adj v a ∨ adj v b)) ≤ 1/2)
    (r : Pattern) (flags : List (Pattern × ℚ)) (o : Option (Nat × Nat))
    (h : guardedSq (.square r flags o)=true) :
    0 ≤ termsEval (X w color adj) (terms (.square r flags o)) := by
  obtain ⟨hf,hg⟩:=Bool.and_eq_true_iff.mp h
  apply square_valid w hw color adj hs hu r flags o
  · cases o with
    | none => trivial
    | some ij => unfold factorFits; exact of_decide_eq_true hf
  · intro p hp q hq
    have hh := List.all_eq_true.mp (List.all_eq_true.mp hg p hp) q hq
    obtain ⟨ha,hb⟩:=Bool.and_eq_true_iff.mp hh
    refine ⟨ha,?_⟩; unfold jointSmall; exact of_decide_eq_true hb

end Sparse128

namespace Sparse128

open SparseHalfSample SparseHalfGraph

variable {V : Type} [Fintype V]

theorem subKernel_symm (w : V → ℚ) (G : SimpleGraph V) (c : ℚ) (f g : V → ℚ) :
    Q (fun u v => w u*w v*(χ (G.Adj u v)-c)) f g = Q (fun u v => w u*w v*(χ (G.Adj u v)-c)) g f := by
  apply Q_symm
  intro u v
  rw [G.adj_comm u v,mul_comm (w u) (w v)]

theorem profile_graph_test (w : V → ℚ) (hnorm : ∑ v, w v=1) (G : SimpleGraph V)
    (hn : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w G.Adj) f f)
    (hρ : density w G.Adj ≤ 1/4) (q : V → ℚ) (hq : ∀ v, 0≤ q v ∧ q v≤ 1) (R : ℚ) (hR : 0<R) :
    0 ≤ E w (fun x : Fin 2 → V =>
      4*q (x 0)*q (x 1) * (χ (G.Adj (x 0) (x 1)) - 4/25) +
      ((1/4:ℚ)-4/25)/R * (2*q (x 0)-1-R) * (2*q (x 1)-1-R)) := by
  let s : V → ℚ := fun v => 2*q v-1
  let B := Q (fun u v => w u*w v*(χ (G.Adj u v)-(4:ℚ)/25))
  have hL : L w 1 = 1 := by simpa [L] using hnorm
  have hh (f : V → ℚ) (hf : ∀ v, 0≤ f v ∧ f v≤ 1) (hm : L w f=1/2) : 0 < B f f := by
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

end Sparse128

namespace Sparse128
open SparseHalfSample

def posBits (p : Pattern) := (allIndices p.colors.length).filter (p.mask.testBit ·)

theorem req_pos {V : Type} (adj : V → V → Prop) (p : Pattern) (x : Fin p.colors.length → V) :
    reqEvent adj p.colors.length p.mask x ↔ ∀ z ∈ posBits p, bitEvent adj p.colors.length z x := by
  constructor
  · intro h z hz i j hn he
    exact h i j hn (he ▸ (List.mem_filter.mp hz).2)
  · intro h i j hn hb
    let z := bitIndex i.val j.val
    have hz : z∈posBits p := List.mem_filter.mpr ⟨List.mem_range.mpr
      (bitIndex_less i.isLt j.isLt (fun e=>hn (Fin.ext e))),hb⟩
    exact h z hz i j hn rfl

def profPat (r : Pattern) (u v : Probe) : Pattern :=
  let t:=r.colors.length
  append r [u.col,v.col] (r.mask ||| (u.bits * 2^nbits t) ||| (v.bits*2^nbits (t+1)))
def profMask (r : Pattern) (u v : Probe) : Nat :=
  dropBit (colorMask (profPat r u v).colors) (bitIndex (r.colors.length+1) r.colors.length)

def starSrc (r : Pattern) (u : Probe) (positive : Bool) : List Nat :=
  (List.range r.colors.length).filter fun j =>
    if positive then u.bits.testBit j else r.colors[j]! != u.col && !(u.bits.testBit j)

def starList (r : Pattern) (u : Probe) (k : Nat) (positive : Bool) : List Nat :=
  (starSrc r u positive).map (fun i=>nbits k+i)

def profShape (r : Pattern) (u v : Probe) : Bool :=
  let p:=profPat r u v; let m:=profMask r u v; let t:=r.colors.length
  posBits p == posBits r ++ starList r u t true ++ starList r v (t+1) true &&
  forbBits p m == forbBits r (colorMask r.colors) ++ starList r u t false ++ starList r v (t+1) false &&
  !(m.testBit (bitIndex (t+1) t))

variable {V : Type} [Inhabited V]

def starEvent (adj : V → V → Prop) (r : Pattern) (u : Probe) (a : Fin r.colors.length → V) (b : V) : Prop :=
  (∀ i ∈ starSrc r u true, adj b (extendSample a i)) ∧
  (∀ i ∈ starSrc r u false, ¬ adj b (extendSample a i))

def probeHolds (color : V → Fin 3) (adj : V → V → Prop) (r : Pattern) (u : Probe)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) (b : V) : Prop :=
  color b = σ u.col ∧ starEvent adj r u a b

theorem starBit (adj : V → V → Prop) (hs : ∀ a b,adj a b→adj b a)
    (cl : List (Fin 3)) (c d : Fin 3) (a : Fin cl.length → V) (b : Fin [c,d].length → V)
    (k : Fin [c,d].length) (i : Nat) (hi : i<cl.length) :
    bitEvent adj (cl++[c,d]).length (nbits (cl.length+k.val)+i) (graft cl [c,d] a b) ↔
      adj (b k) (extendSample a i) := by
  let l : Fin cl.length := ⟨i,hi⟩
  let v:=newIndex cl [c,d] k; let u:=rootIndex cl [c,d] l
  have hv : v.val=cl.length+k.val := rfl
  have hu : u.val=i := rfl
  have hh : v≠u := by intro e; have he:=congrArg Fin.val e; rw [hv,hu] at he; omega
  have he : bitIndex v.val u.val = nbits (cl.length+k.val)+i := by rw [hv,hu,bitIndex_order (by omega)]
  rw [← he,bitEvent_at adj hs _ v u hh, graft_new, graft_root]
  simp [extendSample,hi,l]

theorem prof_obs (color : V → Fin 3) (adj : V → V → Prop) (hs : ∀ a b,adj a b→adj b a)
    (r : Pattern) (u v : Probe) (ok : profShape r u v=true)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) (b : Fin [u.col,v.col].length → V) :
    obsP color adj (profPat r u v) (profMask r u v) σ (graft r.colors [u.col,v.col] a b) ↔
      obsP color adj r (colorMask r.colors) σ a ∧ probeHolds color adj r u σ a (b 0) ∧
      probeHolds color adj r v σ a (b 1) := by
  simp only [profShape,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨hp,hn⟩,_⟩ := ok
  let t:=r.colors.length
  let x:=graft r.colors [u.col,v.col] a b
  let n:=(r.colors++[u.col,v.col]).length
  have rootB (z : Nat) (hz : z < nbits t) : bitEvent adj n z x ↔ bitEvent adj t z a :=
    (bit_cast _ _ _ _).trans (bit_prefix adj _ hz a b)
  have ex (p : Probe) (s : Bool) (k : Fin [u.col,v.col].length) (Q : Prop → Prop) :
      (∀ z∈starList r p (t+k.val) s, Q (bitEvent adj n z x)) ↔
      ∀ i∈starSrc r p s, Q (adj (b k) (extendSample a i)) := by
    simp only [starList, List.forall_mem_map]
    apply forall_congr'; intro i; apply forall_congr'; intro h
    exact congrArg Q (propext (starBit adj hs _ _ _ a b k i (List.mem_range.mp (List.mem_filter.mp h).1))) |> Iff.of_eq
  have rr (zs : List Nat) (Q : Prop→Prop) (hz : ∀ z∈zs,z<nbits t) :
      (∀ z∈zs,Q (bitEvent adj n z x)) ↔ ∀ z∈zs,Q (bitEvent adj t z a) := by
    apply forall_congr'; intro z; apply forall_congr'; intro h
    exact Iff.of_eq (congrArg Q (propext (rootB z (hz z h))))
  have e0 (s) (Q) := ex u s 0 Q
  have e1 (s) (Q) := ex v s 1 Q
  simp only [Fin.val_zero,Nat.add_zero,Fin.val_one] at e0 e1
  unfold obsP probeHolds starEvent
  rw [req_pos adj r a,req_pos adj (profPat r u v) (graft r.colors [u.col,v.col] a b),hp,hn]
  change ((labEvent color (r.colors++[u.col,v.col]) σ x) ∧ _) ↔ _
  rw [lab_graft, pair_color]
  simp only [List.mem_append, or_imp, forall_and]
  have preq := rr (posBits r) id (fun z hz => List.mem_range.mp (List.mem_filter.mp hz).1)
  have pneg := rr (forbBits r (colorMask r.colors)) Not (fun z hz => forb_small _ _ _ _ hz)
  dsimp only [id] at preq
  have e0p:=e0 true id; have e1p:=e1 true id
  dsimp only [id] at e0p e1p
  have e0n:=e0 false Not; have e1n:=e1 false Not
  change _ ∧ (((∀ z ∈ posBits r, bitEvent adj n z x) ∧ (∀ z∈starList r u t true,bitEvent adj n z x)) ∧
        (∀ z∈starList r v (t+1) true,bitEvent adj n z x)) ∧
    (((∀ z ∈ forbBits r (colorMask r.colors), ¬ bitEvent adj n z x) ∧
        (∀ z∈starList r u t false,¬bitEvent adj n z x)) ∧
        (∀ z∈starList r v (t+1) false,¬bitEvent adj n z x)) ↔ _
  rw [preq,pneg,e0p,e0n,e1p,e1n]
  tauto

end Sparse128

namespace Sparse128

def feasibleCell (r : Pattern) (c : Fin 3) (b : Fin r.colors.length → Bool) : Prop :=
  (∀ i, b i = true → r.colors.get i ≠ c) ∧
  ∀ i j, i ≠ j → r.mask.testBit (bitIndex i.val j.val) = true →
    b i = true → b j = true → False
instance (r) (c) (b) : Decidable (feasibleCell r c b) :=
  inferInstanceAs (Decidable ((_ : Prop) ∧ (∀ _i _j : Fin r.colors.length, _)))

def hits (r : Pattern) (c : Fin 3) (b : Fin r.colors.length → Bool) (u : Probe) : Bool :=
  u.col == c && decide (∀ i : Fin r.colors.length, u.bits.testBit i.val = b i)

def fullTable (r : Pattern) (tab : List Probe) : Prop :=
  ∀ c : Fin 3, ∀ b : Fin r.colors.length → Bool, feasibleCell r c b → (tab.filter (hits r c b)).length = 1

instance (r) (tab) : Decidable (fullTable r tab) :=
  inferInstanceAs (Decidable (∀ c : Fin 3, ∀ b : Fin r.colors.length → Bool,
    feasibleCell r c b → (tab.filter (hits r c b)).length = 1))

variable {V : Type} [Inhabited V]
noncomputable def probes (adj : V → V → Prop) (r : Pattern) (a : Fin r.colors.length → V) (x : V)
    : Fin r.colors.length → Bool := by classical exact fun i => decide (adj x (a i))

omit [Inhabited V] in
theorem probes_true (adj : V → V → Prop) (r : Pattern) (a : Fin r.colors.length → V) (x : V)
    (i : Fin r.colors.length) : probes adj r a x i = true ↔ adj x (a i) := by
  classical simp [probes]

omit [Inhabited V] in
theorem cell_ok (color : V → Fin 3) (adj : V → V → Prop)
    (hproper : ∀ a b, adj a b → color a ≠ color b)
    (hfree : ∀ a b c, adj a b → adj a c → adj b c → False)
    (r : Pattern) (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V)
    (hr : obsP color adj r (colorMask r.colors) σ a) (x : V) :
    feasibleCell r (σ.symm (color x)) (probes adj r a x) := by
  constructor
  · intro i hi h
    have hh := hr.1 i
    rw [h,σ.apply_symm_apply] at hh
    exact hproper x (a i) ((probes_true ..).1 hi) hh.symm
  · intro i j hn hb hi hj
    exact hfree x (a i) (a j) ((probes_true ..).1 hi) ((probes_true ..).1 hj) (hr.2.1 i j hn hb)

theorem hold_iff_hit (color : V → Fin 3) (adj : V → V → Prop)
    (hproper : ∀ a b,adj a b→color a ≠ color b) (r : Pattern) (u : Probe)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V)
    (hc : labEvent color r.colors σ a) (x : V) :
    probeHolds color adj r u σ a x ↔ hits r (σ.symm (color x)) (probes adj r a x) u = true := by
  simp only [hits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  have col : color x = σ u.col ↔ u.col=σ.symm (color x) := by
    constructor
    · intro h; rw [h,σ.symm_apply_apply]
    · intro h; rw [h,σ.apply_symm_apply]
  constructor
  · rintro ⟨hl,ha,hn⟩
    refine ⟨col.1 hl,fun i => ?_⟩
    by_cases h : u.bits.testBit i.val = true
    · have hmem : i.val∈starSrc r u true := by simp [starSrc,i.isLt,h]
      have hA := ha _ hmem
      have hh := (probes_true adj r a x i).2 (by simpa [extendSample,i.isLt] using hA)
      rw [h,hh]
    · have he : u.bits.testBit i.val=false := Bool.eq_false_iff.mpr h
      have hN : ¬ adj x (a i) := by
        by_cases hcol : r.colors.get i = u.col
        · intro hx; have hh:=hc i; rw [hcol,← hl] at hh; exact hproper x _ hx hh.symm
        · have hcol2 : r.colors[i.val] ≠ u.col := hcol
          have hmem : i.val ∈ starSrc r u false := by simp [starSrc,i.isLt,hcol2,he]
          simpa [extendSample,i.isLt] using hn _ hmem
      have hp : probes adj r a x i=false := Bool.eq_false_iff.mpr fun hh => hN ((probes_true ..).1 hh)
      rw [he,hp]
  · rintro ⟨hcol,hb⟩; refine ⟨col.2 hcol,?_,?_⟩
    · intro i hi
      have hi' := List.mem_filter.mp hi
      let k : Fin r.colors.length := ⟨i,List.mem_range.mp hi'.1⟩
      have hit : u.bits.testBit k.val = true := by simpa [k,starSrc] using hi'.2
      have hA := (probes_true adj r a x k).1 ((hb k).symm.trans hit)
      simpa [extendSample,k,k.isLt] using hA
    · intro i hi
      have hi' := List.mem_filter.mp hi
      let k : Fin r.colors.length := ⟨i,List.mem_range.mp hi'.1⟩
      have miss : u.bits.testBit k.val = false := by
        have htest := hi'.2; simp only [Bool.false_eq_true,if_false,Bool.and_eq_true,Bool.not_eq_true'] at htest
        exact htest.2
      intro hx
      have hA : adj x (a k) := by simpa [extendSample,k,k.isLt] using hx
      have hp := (probes_true adj r a x k).2 hA
      rw [← hb k,miss] at hp; contradiction

end Sparse128

namespace Sparse128
open SparseHalfSample
variable {V : Type} [Inhabited V] [Fintype V]

abbrev ProFun (V : Type) (r : Pattern) := Equiv.Perm (Fin 3) → (Fin r.colors.length → V) → (Fin 2 → V) → ℚ

omit [Inhabited V] in
noncomputable def profL (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop) (r : Pattern) :
    ProFun V r →ₗ[ℚ] ℚ where
  toFun F := named w (fun σ a => (χ (obsP color adj r (colorMask r.colors) σ a) * 9) * E w (F σ a))
  map_add' F G := by
    change named w _ = named w _ + named w _
    rw [←named_add]; congr 1; funext σ a
    change _ * E w (fun x => F σ a x + G σ a x) = _
    rw [E_add,mul_add]
  map_smul' c F := by
    change named w _ = c * named w _
    rw [mul_comm c, ←named_const]; congr 1; funext σ a
    change _ * E w (fun x => c * F σ a x) = _
    simp_rw [mul_comm c (F σ a _)]
    rw [E_mul_const]; ring

noncomputable def pHits (color : V → Fin 3) (adj : V → V → Prop)
    (r : Pattern) (u v : Probe) (e : Bool) : ProFun V r :=
  fun σ a x => χ (probeHolds color adj r u σ a (x 0) ∧ probeHolds color adj r v σ a (x 1) ∧
                   (e=true → adj (x 0) (x 1)))

def pGraph (r : Pattern) (u v : Probe) (e : Bool) : Pattern :=
  let p:=profPat r u v
  {p with mask:=if e then p.mask ||| edgeBit (r.colors.length+1) r.colors.length else p.mask}

theorem profileMoment (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop) (hs : ∀ a b,adj a b→adj b a)
    (r : Pattern) (u v : Probe) (e : Bool) (ok : profShape r u v=true) :
    I (X w color adj) (pGraph r u v e) (profMask r u v) =
        profL w color adj r (pHits color adj r u v e) := by
  let T:= fun σ (a : Fin r.colors.length → V) (x : Fin [u.col,v.col].length → V) =>
    probeHolds color adj r u σ a (x 0) ∧ probeHolds color adj r v σ a (x 1) ∧
      (e=true → adj (x 0) (x 1))
  have hz : (profMask r u v).testBit (bitIndex (r.colors.length+1) r.colors.length) = false := by
    have hh := (Bool.and_eq_true_iff.mp ok).2
    simpa using hh
  have hh (σ) a b : obsP color adj (pGraph r u v e) (profMask r u v) σ
      (graft r.colors [u.col,v.col] a b) ↔ obsP color adj r (colorMask r.colors) σ a ∧ T σ a b := by
    dsimp only [T]
    cases e with
    | false => simpa [pGraph] using (prof_obs color adj hs r u v ok σ a b)
    | true =>
      let i:=newIndex r.colors [u.col,v.col] 1; let j:=newIndex r.colors [u.col,v.col] 0
      have ei : i.val=r.colors.length+1 := rfl
      have ej : j.val=r.colors.length := by simp [j,newIndex]
      have hne : i ≠ j := by intro h; have h':=congrArg Fin.val h; rw [ei,ej] at h'; omega
      have hb := obsP_more_edge color adj hs (profPat r u v) (profMask r u v) i j hne (by simpa only [ei,ej] using hz) σ
        (graft r.colors [u.col,v.col] a b)
      change obsP color adj {profPat r u v with mask := (profPat r u v).mask ||| edgeBit i.val j.val}
        (profMask r u v) σ (graft r.colors [u.col,v.col] a b) ↔ _
      refine hb.trans ?_
      rw [prof_obs color adj hs r u v ok σ a b]
      change (_ ∧ adj (graft r.colors [u.col,v.col] a b (newIndex r.colors [u.col,v.col] 1))
                         (graft r.colors [u.col,v.col] a b (newIndex r.colors [u.col,v.col] 0))) ↔ _
      rw [graft_new,graft_new]
      have h1:=hs (b 0) (b 1); have h2:=hs (b 1) (b 0)
      tauto
  have he := conditional_glue w color adj r [u.col,v.col] (colorMask r.colors) (pGraph r u v e).mask
    (profMask r u v) T hh
  have eqn : pGraph r u v e = ⟨r.colors++[u.col,v.col],(pGraph r u v e).mask⟩ := by cases e <;> rfl
  rw [eqn,he]; change named w _ = named w _
  congr 1; funext σ a
  change _ * (3^(2:Nat) * E w _) = (_*9) * E w _
  change _*(9 * E w (pHits color adj r u v e σ a)) = (_ * 9) * E w (pHits color adj r u v e σ a)
  ring

end Sparse128

namespace Sparse128
open SparseHalfSample SparseHalfGraph
variable {V : Type} [Inhabited V] [Fintype V]

def pConst (R x y : ℚ) : ℚ := -4*(4/25)*x*y + ((1/4)-(4/25))/R*(2*x-1-R)*(2*y-1-R)
def pVal (R x y e : ℚ) : ℚ := 4*x*y*(e-4/25) + ((1/4)-(4/25))/R*(2*x-1-R)*(2*y-1-R)

def profPair (r : Pattern) (u v : Probe) (R : ℚ) : List Term :=
  let p:=profPat r u v; let mask:=profMask r u v
  [atom (pConst R u.val v.val) p mask] ++
    (if u.col = v.col then [] else [atom (4*u.val*v.val) (pGraph r u v true) mask])

theorem profile_flat (r : Pattern) (tab : List Probe) (R : ℚ) :
  profileTerms r tab R = tab.flatMap fun u => tab.flatMap fun v => profPair r u v R := rfl

noncomputable def pfVal (color : V → Fin 3) (adj : V → V → Prop) (r : Pattern) (u v : Probe)
    (R : ℚ) : ProFun V r := by
  classical
  exact fun σ a x =>
    if probeHolds color adj r u σ a (x 0) then
      if probeHolds color adj r v σ a (x 1) then pVal R u.val v.val (χ (adj (x 0) (x 1))) else 0
    else 0

theorem profile_pair_eval (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b,adj a b→adj b a) (hc : ∀ a b,adj a b→color a ≠ color b)
    (r : Pattern) (u v : Probe) (R : ℚ) (ok : profShape r u v=true) :
    termsEval (X w color adj) (profPair r u v R) = profL w color adj r (pfVal color adj r u v R) := by
  classical
  let L:=profL w color adj r
  let f:=pHits color adj r u v false
  let g:=pHits color adj r u v true
  let c:=pConst R u.val v.val; let t:=4*u.val*v.val
  have he := profileMoment w color adj hs r u v false ok
  have hh : I (X w color adj) (profPat r u v) (profMask r u v) = L f := he
  have ht := profileMoment w color adj hs r u v true ok
  by_cases eq : u.col = v.col
  · simp only [profPair,if_pos eq,List.append_nil,eval_cons,eval_nil,add_zero,atom,hh]
    change c • L f = L _
    rw [←L.map_smul]; apply congrArg L
    funext σ a x
    by_cases hu : probeHolds color adj r u σ a (x 0) <;> by_cases hv : probeHolds color adj r v σ a (x 1)
    · have hnot : ¬ adj (x 0) (x 1) := fun h => hc _ _ h (by rw [hu.1,hv.1,eq])
      change c * χ (_ ∧ _ ∧ _) = _
      simp [pfVal,hu,hv,hnot,χ,c,pConst,pVal]; ring
    all_goals
      change c * χ (_ ∧ _ ∧ _) = _
      simp [pfVal,hu,hv,χ]
  · simp only [profPair,if_neg eq,List.singleton_append,eval_cons,eval_nil,add_zero,atom,hh,ht]
    change c • L f + t • L g = L _
    rw [← L.map_smul,← L.map_smul,←L.map_add]; apply congrArg L
    funext σ a x
    change c * χ (_ ∧ _ ∧ _) + t * χ (_ ∧ _ ∧ _) = _
    by_cases hu : probeHolds color adj r u σ a (x 0) <;> by_cases hv : probeHolds color adj r v σ a (x 1) <;>
      by_cases he : adj (x 0) (x 1) <;> simp [pfVal,hu,hv,he,χ,c,t,pConst,pVal] <;> ring

theorem eval_linflat {M A : Type} [AddCommMonoid M] [Module ℚ M] (L : M →ₗ[ℚ] ℚ)
    (Y : Pattern → ℚ) (xs : List A) (ts : A → List Term) (F : A → M)
    (h : ∀ a ∈ xs, termsEval Y (ts a) = L (F a)) :
    termsEval Y (xs.flatMap ts) = L ((xs.map F).sum) := by
  induction xs with
  | nil => simp
  | cons a t ih => rw [List.flatMap_cons, eval_append,h a (by simp),ih (fun x hx=>h x (by simp [hx]))]
                   simp

theorem profile_collect (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b,adj a b→adj b a) (hc : ∀ a b,adj a b→color a ≠ color b)
    (r : Pattern) (tab : List Probe) (R : ℚ) (ok : ∀ u ∈ tab,∀ v∈tab,profShape r u v=true) :
    termsEval (X w color adj) (terms (.profile r tab R)) =
       profL w color adj r ((tab.map fun u => (tab.map fun v => pfVal color adj r u v R).sum).sum) := by
  change termsEval _ (profileTerms _ _ _) = _
  rw [profile_flat]
  apply eval_linflat; intro u hu
  apply eval_linflat; intro v hv
  exact profile_pair_eval w color adj hs hc r u v R (ok u hu v hv)

end Sparse128

namespace Sparse128
open SparseHalfSample SparseHalfGraph
variable {V : Type} [Inhabited V] [Fintype V]

noncomputable def hitList (color : V → Fin 3) (adj : V → V → Prop) (r : Pattern) (tab : List Probe)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) (x : V) :=
   tab.filter (hits r (σ.symm (color x)) (probes adj r a x))

noncomputable def selector (color : V → Fin 3) (adj : V → V → Prop) (r : Pattern) (tab : List Probe)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) (x : V) :=
   ((hitList color adj r tab σ a x).head?.getD default).val

theorem scalarFilter {A : Type} (xs : List A) (C : A → Bool) (f : A → ℚ) :
   (xs.map (fun x=>if C x then f x else 0)).sum = ((xs.filter C).map f).sum := by
   induction xs with
   | nil => simp
   | cons x xs ih => cases h:C x <;> simp [h,ih]

omit [Inhabited V] [Fintype V] in
theorem pointList {A : Type} (r : Pattern) (xs : List A) (f : A → ProFun V r)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) (x : Fin 2 → V) :
    (xs.map f).sum σ a x = (xs.map fun p=>f p σ a x).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change f p σ a x + (xs.map f).sum σ a x = _
    rw [ih]; rfl

omit [Fintype V] [Inhabited V] in
theorem chooseProfile (color : V → Fin 3) (adj : V → V → Prop)
    (hc : ∀ a b,adj a b→color a ≠ color b) (hfree : ∀ x y z,adj x y→adj x z→adj y z→False)
    (r : Pattern) (tab : List Probe) (ht : fullTable r tab)
    (hv : ∀ u∈tab,0≤ u.val ∧ u.val≤ 1)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V)
    (hr : obsP color adj r (colorMask r.colors) σ a) (x : V) :
    ∃ k, hitList color adj r tab σ a x=[k] ∧ selector color adj r tab σ a x=k.val ∧ 0≤ k.val ∧ k.val≤ 1 := by
  let l:=hitList color adj r tab σ a x
  have hh : l.length=1 := ht _ _ (cell_ok color adj hc hfree r σ a hr x)
  obtain ⟨k,hk⟩:=List.length_eq_one_iff.mp hh
  have hm : k∈tab := List.mem_of_mem_filter (show k ∈ hitList color adj r tab σ a x by change k∈l; simp [hk])
  refine ⟨k,hk,?_,hv _ hm⟩
  change (l.head?.getD default).val=k.val
  rw [hk]; rfl

omit [Fintype V] in
theorem collapse_profile (color : V → Fin 3) (adj : V → V → Prop)
    (hc : ∀ a b,adj a b→color a ≠ color b) (hfree : ∀ x y z,adj x y→adj x z→adj y z→False)
    (r : Pattern) (tab : List Probe) (R : ℚ) (ht : fullTable r tab)
    (hv : ∀ u∈tab,0≤ u.val ∧ u.val≤ 1)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V)
    (hr : obsP color adj r (colorMask r.colors) σ a) (x : Fin 2 → V) :
    ((tab.map fun u => (tab.map fun v => pfVal color adj r u v R).sum).sum) σ a x =
      pVal R (selector color adj r tab σ a (x 0)) (selector color adj r tab σ a (x 1)) (χ (adj (x 0) (x 1))) := by
  classical
  obtain ⟨p,hp,sp,_⟩ := chooseProfile color adj hc hfree r tab ht hv σ a hr (x 0)
  obtain ⟨q,hq,sq,_⟩ := chooseProfile color adj hc hfree r tab ht hv σ a hr (x 1)
  let hit := fun (y : V) u => hits r (σ.symm (color y)) (probes adj r a y) u
  let F:=fun u v : Probe => pVal R u.val v.val (χ (adj (x 0) (x 1)))
  have hp0 : tab.filter (hit (x 0))=[p] := hp
  have hq1 : tab.filter (hit (x 1))=[q] := hq
  have hvv (u v : Probe) : pfVal color adj r u v R σ a x =
      if hit (x 0) u then (if hit (x 1) v then F u v else 0) else 0 := by
    simp only [pfVal,hold_iff_hit color adj hc r _ σ a hr.1 _,hit,F]
  have hi (u) : (tab.map fun v => pfVal color adj r u v R σ a x).sum =
      if hit (x 0) u then F u q else 0 := by
    simp_rw [hvv]
    cases hit (x 0) u with
    | true => simp only [if_true,eq_self]; rw [scalarFilter,hq1]; simp
    | false => simp
  rw [pointList]; simp_rw [pointList,hi]; rw [scalarFilter,hp0,sp,sq]
  simp [F]

theorem profile_valid (w : V → ℚ) (hw : ∀ v,0≤ w v) (hw1 : ∑ v,w v=1)
    (color : V → Fin 3) (G : SimpleGraph V)
    (hc : ∀ a b,G.Adj a b→color a ≠ color b) (hfree : ∀ x y z,G.Adj x y→G.Adj x z→G.Adj y z→False)
    (heavy : ∀ f : V → ℚ, (∀ v,0≤ f v ∧ f v≤ 1) → 1≤ 2*L w f → 1/25 < Q (K w G.Adj) f f)
    (hd : density w G.Adj ≤ 1/4) (r : Pattern) (tab : List Probe) (R : ℚ) (hR : 0<R)
    (ht : fullTable r tab) (hv : ∀ u∈tab,0≤ u.val ∧ u.val≤ 1)
    (ok : ∀ u∈tab,∀ v∈tab,profShape r u v=true) :
    0 ≤ termsEval (X w color G.Adj) (terms (.profile r tab R)) := by
  classical
  rw [profile_collect w color G.Adj (fun _ _ h=>h.symm) hc r tab R ok]
  change 0 ≤ named w _
  apply named_nonneg w hw
  intro σ a
  by_cases h : obsP color G.Adj r (colorMask r.colors) σ a
  · have hb (x) : 0≤ selector color G.Adj r tab σ a x ∧ selector color G.Adj r tab σ a x≤ 1 := by
      obtain ⟨_,_,eq,lo,hi⟩:=chooseProfile color G.Adj hc hfree r tab ht hv σ a h x
      rw [eq]; exact ⟨lo,hi⟩
    apply mul_nonneg (mul_nonneg (χ_nonneg _) (by norm_num))
    have hh := profile_graph_test w hw1 G heavy hd (selector color G.Adj r tab σ a) hb R hR
    convert hh using 1
    congr 1; apply congrArg (E w); funext x
    exact collapse_profile color G.Adj hc hfree r tab R ht hv σ a h x
  · simp [χ,h]

end Sparse128

namespace Sparse128
open SparseHalfSample SparseHalfGraph

def guardedProf : Row → Bool
  | .profile r tab R =>
    decide (0<R) && decide (fullTable r tab) &&
    tab.all (fun u=>decide (0≤ u.val ∧ u.val≤ 1)) &&
    tab.all (fun u=>tab.all (fun v=>profShape r u v))
  | _ => true

theorem profile_of_guard {V : Type} [Inhabited V] [Fintype V] (w : V → ℚ) (hw : ∀ v,0≤ w v) (hw1 : ∑ v,w v=1)
    (color : V → Fin 3) (G : SimpleGraph V)
    (hc : ∀ a b,G.Adj a b→color a ≠ color b) (hfree : ∀ x y z,G.Adj x y→G.Adj x z→G.Adj y z→False)
    (heavy : ∀ f : V → ℚ, (∀ v,0≤ f v ∧ f v≤ 1) → 1≤ 2*L w f → 1/25 < Q (K w G.Adj) f f)
    (hd : density w G.Adj ≤ 1/4) (r : Pattern) (tab : List Probe) (R : ℚ)
    (h : guardedProf (.profile r tab R)=true) :
    0 ≤ termsEval (X w color G.Adj) (terms (.profile r tab R)) := by
  simp only [guardedProf,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact profile_valid w hw hw1 color G hc hfree heavy hd r tab R h.1.1.1 h.1.1.2 h.1.2 h.2
end Sparse128

namespace Sparse128

set_option maxRecDepth 10000 in
theorem mem_cert_guard (pred : Row → Bool)
    (guard : ∀ i : ℕ, i<408 → pred (Data.cert[i]!).2 = true)
    (z : ℤ) (r : Row) (h : (z,r) ∈ Data.cert.toList) : pred r = true := by
  obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h)
  have hc : Data.cert.size = 408 := rfl
  have hh := guard i (hc ▸ hi)
  simp only [getElem!_pos Data.cert i hi,he] at hh
  exact hh

theorem h2_from_numeric (numeric : NumericSound Data.cert.toList)
    (Gs : ∀ i : ℕ, i<408 → guardedSq (Data.cert[i]!).2 = true)
    (Gp : ∀ i : ℕ, i<408 → guardedProf (Data.cert[i]!).2 = true) :
    OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1.H2 := by
  apply finish_H2 Data.cert.toList numeric
  intro V _ _ w color G ctx
  apply all_rows w color G ctx
  · intro z r tab rad hmem
    exact profile_of_guard w ctx.nonneg ctx.massOne color G ctx.proper ctx.triangle ctx.heavy ctx.densityRange.2
      r tab rad (mem_cert_guard guardedProf Gp z _ hmem)
  · intro z r f u hmem
    exact square_of_guard w ctx.nonneg color G.Adj (fun _ _ => G.adj_symm) ctx.unionBound
      r f u (mem_cert_guard guardedSq Gs z _ hmem)

end Sparse128

namespace Sparse128

def noLow (t m : Nat) : Prop := ∀ j : Fin (nbits t), m.testBit j = false
instance (t m : Nat) : Decidable (noLow t m) :=
  inferInstanceAs (Decidable (∀ j : Fin (nbits t), m.testBit j = false))

theorem ePair_mem (n i j : Nat) : (i,j) ∈ edgePairs n ↔ i < n ∧ j < i := by
  simp [edgePairs]

theorem orEdges_bit (es : List (Nat×Nat)) (B : Nat×Nat → Nat) (z init : Nat) :
    ((es.foldl (fun w e=> w ||| 2^(B e)) init).testBit z = true) ↔
      init.testBit z=true ∨ ∃ e∈es, B e=z := by
  induction es generalizing init with
  | nil => simp
  | cons p es ih =>
    rw [List.foldl_cons,ih]
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,List.mem_cons,
      exists_eq_or_imp]
    tauto

theorem right_pos_inv (t k i : Nat) : rightOK t k (rightPos t k i) ∧ unRight t k (rightPos t k i)=i := by
  by_cases h : i < t
  · simp [rightOK,rightPos,unRight,h]
  · have h1 : ¬ i+k < t := by omega
    simp [rightOK,rightPos,unRight,h,h1]; omega

theorem right_inv_pos (t k i : Nat) (h : rightOK t k i) : rightPos t k (unRight t k i)=i := by
  rcases h with h | h
  · simp [rightPos,unRight,h]
  · have h1 : ¬ i < t := by omega
    have h2 : ¬ i-k < t := by omega
    simp [rightPos,unRight,h1,h2]; omega

theorem rightPos_lt {t k i j : ℕ} (h : i < j) : rightPos t k i < rightPos t k j := by
  unfold rightPos; split <;> split <;> omega

theorem codeLit (r p q : Pattern) (hlo : noLow r.colors.length q.mask) (z : Nat) :
    (jointCode r p q).testBit z = true ↔ r.mask.testBit z=true ∨ p.mask.testBit z=true ∨
    ∃ i j : Nat, i < r.colors.length+q.colors.length ∧ j < i ∧ q.mask.testBit (bitIndex i j) = true ∧
        bitIndex (rightPos r.colors.length p.colors.length i) (rightPos r.colors.length p.colors.length j) = z := by
  let t:=r.colors.length; let k:=p.colors.length; let l:=q.colors.length
  let es:= (edgePairs (t+l)).filter fun e=>q.mask.testBit (bitIndex e.1 e.2)
  let B:=fun e : Nat×Nat => bitIndex (e.1+k) (rightPos t k e.2)
  change ((es.foldl (fun w e=>w ||| 2^(B e)) (r.mask ||| p.mask)).testBit z=true) ↔ _
  rw [orEdges_bit,Nat.testBit_or,Bool.or_eq_true]
  have hb (i j : Nat) (hi:i < t+l) (hj:j < i) (h:q.mask.testBit (bitIndex i j)=true) :
      rightPos t k i=i+k := by
    have hn : ¬i < t := by
      intro h1; have h2 := hlo ⟨_,bitIndex_less h1 (hj.trans h1) hj.ne'⟩
      change q.mask.testBit (bitIndex i j)=false at h2
      rw [h] at h2; contradiction
    simp [rightPos,hn]
  constructor
  · rintro (ha|⟨⟨i,j⟩,hmem,hbidx⟩)
    · tauto
    · obtain ⟨hp0,he⟩ := List.mem_filter.mp hmem
      obtain ⟨hi,hj⟩ := (ePair_mem ..).mp hp0
      refine Or.inr (Or.inr ⟨i,j,hi,hj,he,?_⟩)
      change bitIndex (rightPos t k i) (rightPos t k j) = z
      rw [hb i j hi hj he]; exact hbidx
  · rintro (ha | hp0 | ⟨i,j,hi,hj,he,hbidx⟩)
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr hp0)
    · refine Or.inr ⟨⟨i,j⟩, List.mem_filter.mpr ⟨(ePair_mem ..).mpr ⟨hi,hj⟩,he⟩,?_⟩
      change bitIndex (i+k) (rightPos t k j)=z
      rw [←hb i j hi hj he]; exact hbidx

theorem small_test {t m i j : Nat} (hs : m < 2^nbits t) (h : m.testBit (bitIndex i j)=true) :
    i < t ∧ j < t := by
  have hh (z) (hz:nbits t ≤ z) : m.testBit z = false := Nat.testBit_lt_two_pow
    (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) hz))
  constructor
  · by_contra! h'; rw [hh _ (bitIndex_ge_left h')] at h; contradiction
  · by_contra! h'; rw [hh _ (bitIndex_ge_right h')] at h; contradiction

theorem codeEdges (r p q : Pattern)
    (hs : r.mask <2^nbits r.colors.length) (hp : p.mask <2^nbits (r.colors.length+p.colors.length))
    (hlo : noLow r.colors.length q.mask) :
    joinEdges r.colors.length p.colors.length q.colors.length r.mask p.mask q.mask (jointCode r p q) := by
  let t:=r.colors.length; let k:=p.colors.length; let l:=q.colors.length
  intro i j
  let a:=i.val; let b:=j.val
  change reqN (t+k+l) _ a b ↔ reqN t _ a b ∨ reqN (t+k) _ a b ∨
    (rightOK t k a ∧ rightOK t k b ∧ reqN (t+l) _ (unRight t k a) (unRight t k b))
  have hi : a < t+k+l := i.isLt; have hj : b < t+k+l := j.isLt
  constructor
  · rintro ⟨_,_,hne,hb⟩
    rcases (codeLit r p q hlo _).mp hb with ha | hb | ⟨u,v,hu,hv,hed,eq⟩
    · have h:=small_test hs ha; exact Or.inl ⟨h.1,h.2,hne,ha⟩
    · have h:=small_test hp hb; exact Or.inr (Or.inl ⟨h.1,h.2,hne,hb⟩)
    · have huv : rightPos t k u ≠ rightPos t k v := (rightPos_lt (t:=t) (k:=k) hv).ne'
      have hpc:=bitIndex_pair huv hne eq
      have hu0:=right_pos_inv t k u; have hv0:=right_pos_inv t k v
      refine Or.inr (Or.inr ?_)
      rcases hpc with ⟨e0,e1⟩|⟨e0,e1⟩
      · rw [←e0,←e1,hu0.2,hv0.2]
        exact ⟨hu0.1,hv0.1,hu,hv.trans hu,hv.ne',hed⟩
      · rw [←e0,←e1,hu0.2,hv0.2]
        exact ⟨hv0.1,hu0.1,hv.trans hu,hu,hv.ne,by simpa only [bitIndex_symm v u] using hed⟩
  · rintro (⟨_,_,hn,hb⟩|⟨_,_,hn,hb⟩|⟨ha,hb,hu,hv,hn,hed⟩)
    · exact ⟨hi,hj,hn,(codeLit r p q hlo _).mpr (Or.inl hb)⟩
    · exact ⟨hi,hj,hn,(codeLit r p q hlo _).mpr (Or.inr (Or.inl hb))⟩
    · refine ⟨hi,hj,fun he=>hn (congrArg (unRight t k) he), (codeLit r p q hlo _).mpr (Or.inr (Or.inr ?_))⟩
      have ra:=right_inv_pos t k a ha; have rb:=right_inv_pos t k b hb
      rcases Nat.lt_or_gt_of_ne hn with h | h
      · exact ⟨unRight t k b,unRight t k a,hv,h,by simpa only [bitIndex_symm (unRight t k b) (unRight t k a)] using hed,by rw [ra,rb,bitIndex_symm]⟩
      · exact ⟨unRight t k a,unRight t k b,hu,h,hed,by rw [ra,rb]⟩

end Sparse128

namespace Sparse128

end Sparse128

namespace Sparse128

theorem upperBit {m z K : Nat} (h : m<2^K) (hb : m.testBit z=true) : z<K := by
  by_contra! h'; have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) h'))
  rw [hb] at hf; contradiction

theorem weakSquare (r p q : Pattern) (m : Nat) (hr : r.mask < 2 ^ nbits r.colors.length)
    (hm : m < 2 ^ nbits r.colors.length) (hpl : noLow r.colors.length p.mask)
    (hql : noLow r.colors.length q.mask) (hph : p.mask <2^nbits (r.colors.length+p.colors.length)) :
    goodJoint r p q m = true ∧ (jointFlag r p q).mask < 2^nbits (jointFlag r p q).colors.length ∧
        m < 2^nbits (jointFlag r p q).colors.length := by
  let t:=r.colors.length; let k:=p.colors.length; let l:=q.colors.length
  have hn : (jointFlag r p q).colors.length=t+k+l := by simp [jointFlag,append,t,k,l,Nat.add_assoc]
  have htk : nbits t ≤ nbits (t+k+l) := nbits_mono (by omega)
  have heq (z : Nat) (hz : z < nbits t) : (jointCode r p q).testBit z = r.mask.testBit z := by
    apply Bool.eq_iff_iff.mpr
    rw [codeLit r p q hql z]
    constructor
    · rintro (ha|hb|⟨i,j,hi,hj,hed,eq⟩)
      · exact ha
      · have hh:=hpl ⟨z,hz⟩; change p.mask.testBit z=false at hh; rw [hb] at hh; contradiction
      · have hnot : ¬ i<t := by
          intro h; have hh:=hql ⟨_,bitIndex_less h (hj.trans h) hj.ne'⟩
          change q.mask.testBit (bitIndex i j) = false at hh; rw [hed] at hh; contradiction
        have hge : t ≤ rightPos t k i := by simp [rightPos,hnot]; omega
        have ht := bitIndex_ge_left (j:=rightPos t k j) hge
        change bitIndex (rightPos t k i) (rightPos t k j) = z at eq
        omega
    · exact Or.inl
  have hf : forbBits (jointFlag r p q) m = forbBits r m := by
    change forbBits ⟨r.colors++(p.colors++q.colors),jointCode r p q⟩ m=_
    rw [forb_extend r.colors _ _ m hm]
    unfold forbBits
    apply List.filter_congr; intro z hz
    rw [heq z (List.mem_range.mp hz)]
  refine ⟨?_,?_,?_⟩
  · simp only [goodJoint,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact ⟨codeEdges r p q hr hph hql,hf⟩
  · rw [hn]; change jointCode r p q < 2^nbits (t+k+l)
    by_cases h0 : jointCode r p q=0
    · rw [h0]; positivity
    apply (Nat.log2_lt h0).mp
    let z:=(jointCode r p q).log2
    have hh := Nat.testBit_log2 h0
    rcases (codeLit r p q hql z).mp hh with ha|hb|⟨i,j,hi,hj,_,eq⟩
    · exact (upperBit hr ha).trans_le htk
    · exact (upperBit hph hb).trans_le (nbits_mono (by dsimp only [t,k]; omega))
    · have hbig (y : Nat) (hy : y<t+l) : rightPos t k y<t+k+l := by unfold rightPos; split <;> omega
      change z<nbits (t+k+l)
      rw [← eq]
      exact bitIndex_less (hbig i hi) (hbig j (hj.trans hi)) (rightPos_lt (t:=t) (k:=k) hj).ne'
  · rw [hn]; exact hm.trans_le (Nat.pow_le_pow_right (by decide) htk)

def linearSq : Row → Bool
  | .square r f o =>
    let t:=r.colors.length
    (match o with | none => true | some (i,j) => decide (i<t ∧ j<t)) &&
    decide (r.mask <2^nbits t ∧ colorMask r.colors <2^nbits t) &&
    f.all (fun p=>decide (noLow t p.1.mask ∧ p.1.mask <2^nbits (t+p.1.colors.length)))
  | _ => true

theorem linearSq_sound (r : Row) (h : linearSq r=true) : guardedSq r=true := by
  cases r <;> try rfl
  case square r f o =>
    simp only [linearSq,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    obtain ⟨⟨hf,hr,hm⟩,hp⟩:=h
    apply Bool.and_eq_true_iff.mpr ⟨hf,List.all_eq_true.mpr ?_⟩
    intro p hp0; apply List.all_eq_true.mpr; intro q hq0
    have hh:=weakSquare r p.1 q.1 _ hr hm (hp _ hp0).1 (hp _ hq0).1 (hp _ hp0).2
    exact Bool.and_eq_true_iff.mpr ⟨hh.1, decide_eq_true hh.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem completeSq : (Data.cert.all fun j => linearSq j.2) = true := by decide +kernel

theorem squareGuardAt (i : ℕ) (h : i < Data.cert.size) : guardedSq (Data.cert[i]).2=true := by
  apply linearSq_sound
  exact Array.all_eq_true.mp completeSq i h

end Sparse128

namespace Sparse128

set_option maxRecDepth 10000 in
theorem h2_numeric_profile (numeric : NumericSound Data.cert.toList)
    (Gp : ∀ i : ℕ, i < 408 → guardedProf (Data.cert[i]!).2 = true) :
    OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1.H2 := by
  apply h2_from_numeric numeric _ Gp
  intro i hi
  have hh : i < Data.cert.size := (show Data.cert.size = 408 by decide +kernel) ▸ hi
  simpa only [getElem!_pos Data.cert i hh] using squareGuardAt i hh

end Sparse128

namespace Sparse128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf10 : guardedProf (Data.cert[10]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock0 : ((List.range 24).all fun j => guardedProf (Data.cert[0+j]!).2) = true := by 
  apply List.all_eq_true.mpr; intro j hj; have h := List.mem_range.mp hj
  interval_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact newProf10
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock1 : ((List.range 24).all fun j => guardedProf (Data.cert[24+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock2 : ((List.range 24).all fun j => guardedProf (Data.cert[48+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock3 : ((List.range 24).all fun j => guardedProf (Data.cert[72+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock4 : ((List.range 24).all fun j => guardedProf (Data.cert[96+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock5 : ((List.range 24).all fun j => guardedProf (Data.cert[120+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock6 : ((List.range 24).all fun j => guardedProf (Data.cert[144+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock7 : ((List.range 24).all fun j => guardedProf (Data.cert[168+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock8 : ((List.range 24).all fun j => guardedProf (Data.cert[192+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock9 : ((List.range 24).all fun j => guardedProf (Data.cert[216+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf254 : guardedProf (Data.cert[254]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf255 : guardedProf (Data.cert[255]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf256 : guardedProf (Data.cert[256]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf257 : guardedProf (Data.cert[257]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf258 : guardedProf (Data.cert[258]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf259 : guardedProf (Data.cert[259]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf260 : guardedProf (Data.cert[260]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf261 : guardedProf (Data.cert[261]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf262 : guardedProf (Data.cert[262]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf263 : guardedProf (Data.cert[263]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock10 : ((List.range 24).all fun j => guardedProf (Data.cert[240+j]!).2) = true := by 
  apply List.all_eq_true.mpr; intro j hj; have h := List.mem_range.mp hj
  interval_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact newProf254
  · exact newProf255
  · exact newProf256
  · exact newProf257
  · exact newProf258
  · exact newProf259
  · exact newProf260
  · exact newProf261
  · exact newProf262
  · exact newProf263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf264 : guardedProf (Data.cert[264]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf265 : guardedProf (Data.cert[265]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf266 : guardedProf (Data.cert[266]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf267 : guardedProf (Data.cert[267]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf268 : guardedProf (Data.cert[268]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf269 : guardedProf (Data.cert[269]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf270 : guardedProf (Data.cert[270]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf271 : guardedProf (Data.cert[271]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf272 : guardedProf (Data.cert[272]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf273 : guardedProf (Data.cert[273]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf274 : guardedProf (Data.cert[274]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf275 : guardedProf (Data.cert[275]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock11 : ((List.range 24).all fun j => guardedProf (Data.cert[264+j]!).2) = true := by 
  apply List.all_eq_true.mpr; intro j hj; have h := List.mem_range.mp hj
  interval_cases j
  · exact newProf264
  · exact newProf265
  · exact newProf266
  · exact newProf267
  · exact newProf268
  · exact newProf269
  · exact newProf270
  · exact newProf271
  · exact newProf272
  · exact newProf273
  · exact newProf274
  · exact newProf275
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock12 : ((List.range 24).all fun j => guardedProf (Data.cert[288+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock13 : ((List.range 24).all fun j => guardedProf (Data.cert[312+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf342 : guardedProf (Data.cert[342]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf343 : guardedProf (Data.cert[343]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf344 : guardedProf (Data.cert[344]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf345 : guardedProf (Data.cert[345]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock14 : ((List.range 24).all fun j => guardedProf (Data.cert[336+j]!).2) = true := by 
  apply List.all_eq_true.mpr; intro j hj; have h := List.mem_range.mp hj
  interval_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact newProf342
  · exact newProf343
  · exact newProf344
  · exact newProf345
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock15 : ((List.range 24).all fun j => guardedProf (Data.cert[360+j]!).2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf394 : guardedProf (Data.cert[394]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf395 : guardedProf (Data.cert[395]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newProf396 : guardedProf (Data.cert[396]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock16 : ((List.range 24).all fun j => guardedProf (Data.cert[384+j]!).2) = true := by 
  apply List.all_eq_true.mpr; intro j hj; have h := List.mem_range.mp hj
  interval_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact newProf394
  · exact newProf395
  · exact newProf396
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
end Sparse128

namespace Sparse128
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem profData_valid (i : Nat) (hi:i<408) : guardedProf (Data.cert[i]!).2=true := by
  have h : ∀ k : Fin 17, ((List.range 24).all fun j => guardedProf (Data.cert[24*k.val+j]!).2)=true := by
    intro k; fin_cases k
    · exact pblock0
    · exact pblock1
    · exact pblock2
    · exact pblock3
    · exact pblock4
    · exact pblock5
    · exact pblock6
    · exact pblock7
    · exact pblock8
    · exact pblock9
    · exact pblock10
    · exact pblock11
    · exact pblock12
    · exact pblock13
    · exact pblock14
    · exact pblock15
    · exact pblock16
  let k : Fin 17 := ⟨i/24,by omega⟩
  have hh := List.all_eq_true.mp (h k) (i%24) (List.mem_range.mpr (by omega))
  have idx : 24*k.val+i%24=i := by dsimp [k]; omega
  simpa only [idx] using hh
end Sparse128

namespace Sparse128.Radix
open Sparse128

def PacketProof := {p : ℕ×ℕ // PieceSound p.1 p.2}

def Covers (l : List PacketProof) := ∀ g : Fin 32, ∀s : Fin 23,
  (filteredBlock g.val s.val).isEmpty=true ∨ (g.val,s.val)∈l.map Subtype.val

theorem exact_H2_of_cover (l : List PacketProof) (h : Covers l) :
    OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1.H2 := by
  apply h2_numeric_profile _ profData_valid
  apply numeric_of_pieces
  intro g hg s hs
  rcases h ⟨g,hg⟩ ⟨s,hs⟩ with hv | hm
  · exact vacuous_piece g s hg hs hv
  · obtain ⟨⟨⟨i,j⟩,hp⟩,_,he⟩:=List.mem_map.mp hm
    change (i,j)=(g,s) at he
    cases he
    exact @hp

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

def lowPart (m : ℕ) (e : Lin ℕ) := e.filter (fun p => p.1 < m)
def highPart (m : ℕ) (e : Lin ℕ) := e.filterMap (fun p => if p.1 < m then none else some (p.1-m,p.2))

theorem code_cut (b : ℤ) (e : Lin ℕ) (m : ℕ) :
    code b e = code b (lowPart m e) + b^m * code b (highPart m e) := by
 induction e with
 | nil => simp [code,lowPart,highPart]
 | cons p t ih =>
   rcases p with ⟨i,k⟩
   by_cases h : i < m
   · simp [code,lowPart,highPart,h,ih,add_assoc]
   · have hpow : b^i = b^m*b^(i-m) := by rw [←pow_add,Nat.add_sub_of_le (by omega : m≤ i)]
     simp [code,lowPart,highPart,h] at ih ⊢
     rw [ih,hpow]; ring

theorem mass_cut (e : Lin ℕ) (m : ℕ) :
    mass (lowPart m e) + mass (highPart m e) = mass e := by
 induction e with
 | nil => simp [mass,lowPart,highPart]
 | cons p t ih =>
   obtain ⟨i,k⟩:=p
   by_cases h : i < m <;> simp [mass,lowPart,highPart,h] at ih ⊢ <;> omega

theorem mass_ge_zero (e : Lin ℕ) : 0 ≤ mass e := by
 induction e with
 | nil => rfl
 | cons p ps ih => exact add_nonneg (abs_nonneg _) ih

theorem lowSmall (e : Lin ℕ) (m : ℕ) : ∀p∈lowPart m e, p.1 < m := by
 intro p hp; exact of_decide_eq_true (List.mem_filter.mp hp).2

theorem highSmall (e : Lin ℕ) (m : ℕ) (h : ∀p∈e, p.1 < m+m) :
    ∀p∈highPart m e, p.1 < m := by
 intro u hu
 obtain ⟨p,hp,he⟩:=List.mem_filterMap.mp hu
 split at he
 · contradiction
 · have he':(p.1-m,p.2)=u := Option.some.inj he
   subst u
   have hh:=h p hp; dsimp only; omega

theorem calc_cut (Y : ℕ→ℚ) (e : Lin ℕ) (m off : ℕ) :
    linVal (fun j=>Y (off+j)) e = linVal (fun j=>Y (off+j)) (lowPart m e) +
      linVal (fun j=>Y ((off+m)+j)) (highPart m e) := by
 induction e with
 | nil => simp [lowPart,highPart]
 | cons p t ih =>
   rcases p with ⟨i,k⟩
   by_cases h:i < m
   · simp [lowPart,highPart,h] at ih ⊢; rw [ih]; ring
   · have : off+m+(i-m)=off+i := by omega
     simp [lowPart,highPart,h,this] at ih ⊢; rw [ih]; ring

theorem abs_code_bound (e : Lin ℕ) (m : ℕ)
    (h : ∀p∈e, p.1 ≤ m) : |code radixBase e| ≤ mass e*radixBase^m := by
 induction e with
 | nil => simp [code,mass]
 | cons p t ih =>
   rcases p with ⟨i,k⟩
   have hh:=h (i,k) (by simp)
   have hp : (0:ℤ) ≤ radixBase^i := pow_nonneg (by decide) _
   have he : radixBase^i ≤ radixBase^m := pow_le_pow_right₀ (by decide) hh
   have hh':=ih (fun u hu => h u (by simp [hu]))
   rw [code,mass,add_mul]
   refine (abs_add_le ..).trans (add_le_add ?_ hh')
   rw [abs_mul,abs_of_nonneg hp]
   exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

def highCode (z : ℤ) (m : ℕ) : ℤ := (z+((1:ℤ) <<< (64*m-1))) >>> (64*m)
def lowCode (z : ℤ) (m : ℕ) : ℤ := z - (highCode z m <<< (64*m))

set_option maxHeartbeats 800000 in
theorem calc_codes (e : Lin ℕ) (r : ℕ) (h : mass e < radixHalf) :
    highCode (code radixBase e) (r+1) = code radixBase (highPart (r+1) e) ∧
    lowCode (code radixBase e) (r+1) = code radixBase (lowPart (r+1) e) := by
 let m:=r+1
 have hc:=code_cut radixBase e m
 have hm:=mass_cut e m
 have hh:=mass_ge_zero (highPart m e)
 have hbound:=abs_code_bound (lowPart m e) r (fun p hp=>Nat.le_of_lt_succ (lowSmall _ _ _ hp))
 have hr : 0 < radixBase^r := pow_pos (by decide) _
 have hlim : |code radixBase (lowPart m e)| < radixHalf*radixBase^r :=
   hbound.trans_lt (mul_lt_mul_of_pos_right (by omega) hr)
 have hpow : (2:ℤ)^(64*m)=radixBase^m := by simp [radixBase,radixWidth,pow_mul]
 have hpow' : (2:ℤ)^(64*m-1)=radixHalf*radixBase^r := by
   have : 64*m-1=63+64*r := by dsimp [m]; omega
   rw [this,pow_add,pow_mul]; rfl
 have hbase : radixBase^m = 2*(radixHalf*radixBase^r) := by
   change radixBase^(r+1) = 2*(radixHalf*radixBase^r)
   rw [pow_succ',←mul_assoc]; exact congrArg (· * radixBase^r) (by decide : radixBase=2*radixHalf)
 have hp : 0 < radixBase^m := pow_pos (by decide) _
 have hq : highCode (code radixBase e) m = code radixBase (highPart m e) := by
   rw [highCode,Int.shiftRight_eq_div_pow,Int.shiftLeft_eq,one_mul]
   change (code radixBase e+(2:ℤ)^(64*m-1))/(2:ℤ)^(64*m)=_
   rw [hpow,hpow',hc]
   rw [show code radixBase (lowPart m e) + radixBase^m * code radixBase (highPart m e) +
      radixHalf*radixBase^r =
      code radixBase (lowPart m e)+radixHalf*radixBase^r + radixBase^m * code radixBase (highPart m e) by ring]
   rw [Int.add_mul_ediv_left _ _ hp.ne',Int.ediv_eq_zero_of_lt,zero_add]
   · have:=neg_le_abs (code radixBase (lowPart m e)); omega
   · rw [hbase]; have:=le_abs_self (code radixBase (lowPart m e)); omega
 exact ⟨hq,by change code radixBase e - (highCode (code radixBase e) m <<< (64*m)) = _
              rw [hq,Int.shiftLeft_eq,hpow,hc]; ring⟩

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

def binEval (f : ℕ → ℤ → ℤ) (off : ℕ) (z : ℤ) : ℕ → ℤ
 | 0 => if z=0 then 0 else f off z
 | n+1 => if z=0 then 0 else
    let m:=2^n
    let hi:=highCode z m
    let lo:=z-(hi <<< (64*m))
    binEval f off lo n + binEval f (off+m) hi n

lemma unpack0 (off n : ℕ) : unpack radixHalf off 0 n = [] := by
 induction n generalizing off with
 | zero => rfl
 | succ n ih =>
   have hn : next radixHalf 0 = 0 := by decide
   have hd : digit radixHalf 0 = 0 := by decide
   simpa only [unpack,hd,hn,reduceIte] using ih (off+1)

lemma val_of_zero (Y : ℕ→ℚ) (e : Lin ℕ) (n off : ℕ) (H : mass e < radixHalf)
    (Hb : ∀p∈e, p.1<n) (hz : code radixBase e=0) :
    linVal (fun j => Y (off+j)) e = 0 := by
  have hh:=unpack_val radixHalf Y e n off H Hb
  rw [←show radixBase=2*radixHalf by decide,hz,unpack0] at hh
  simpa using hh.symm

lemma binEval_val (Y : ℕ→ℤ) (f : ℕ→ℤ→ℤ) (hf : ∀ i k, f i k=k*Y i)
    (e : Lin ℕ) (off n : ℕ) (H : mass e < radixHalf)
    (Hb : ∀p∈e, p.1<2^n) :
     (binEval f off (code radixBase e) n:ℚ) = linVal (fun j => (Y (off+j):ℚ)) e := by
 induction n generalizing e off with
 | zero =>
   by_cases hz : code radixBase e=0
   · rw [binEval,if_pos hz,Int.cast_zero]; exact (val_of_zero (fun j => (Y j:ℚ)) e 1 off H (by simpa using Hb) hz).symm
   · rw [binEval,if_neg hz,hf,Int.cast_mul]
     have haux : ∀ (ll : Lin ℕ), (∀ p∈ll,p.1<1) →
        (code radixBase ll:ℚ) * Y off = linVal (fun j => (Y (off+j):ℚ)) ll := by
       intro ll hb
       induction ll with
       | nil => simp [code]
       | cons p t iht =>
         obtain ⟨i,k⟩:=p
         have hi := hb (i,k) (by simp); dsimp only at hi; have := Nat.lt_one_iff.mp hi; subst i
         simp only [code,pow_zero,mul_one,Int.cast_add,linVal_cons,Nat.add_zero,add_mul]
         rw [iht (fun p hp=>hb p (by simp [hp]))]
     exact haux e (by simpa using Hb)
 | succ n ih =>
   by_cases hz : code radixBase e=0
   · rw [binEval,if_pos hz,Int.cast_zero]; exact (val_of_zero (fun j => (Y j:ℚ)) e _ off H Hb hz).symm
   · let m:=2^n
     have hm : 0 < m := Nat.two_pow_pos _
     obtain ⟨d,hd⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
     have hd' : m=d+1 := hd
     have hc := calc_codes e d H
     rw [←hd'] at hc
     rw [binEval,if_neg hz]
     change ((binEval f off (lowCode (code radixBase e) m) n +
        binEval f (off+m) (highCode (code radixBase e) m) n:ℤ):ℚ) = _
     rw [hc.1,hc.2,Int.cast_add]
     have hh:=mass_cut e m; have hl:=mass_ge_zero (lowPart m e); have hr:=mass_ge_zero (highPart m e)
     have hlow : mass (lowPart m e) < radixHalf := by omega
     have hhigh : mass (highPart m e) < radixHalf := by omega
     rw [ih (lowPart m e) off hlow (lowSmall _ _),ih (highPart m e) (off+m) hhigh
         (highSmall _ _ (by simpa [m,pow_succ,Nat.mul_two] using Hb))]
     exact (calc_cut (fun j => (Y j:ℚ)) e m off).symm

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

def quotientUp (N : ℤ) (D : ℕ) : ℤ := -((-N) / (D:ℤ))

theorem quotientUp_eq (N : ℤ) (D : ℕ) : quotientUp N D = ⌈(N:ℚ)/(D:ℚ)⌉ :=
  (Rat.ceil_intCast_div_natCast N D).symm

theorem num_eq (q : ℚ) : (q.num:ℚ) = q*(q.den:ℚ) :=
  by exact (div_eq_iff (by exact_mod_cast q.den_nz : (q.den:ℚ)≠0)).mp q.num_div_den

def productRound (M a : ℤ) (d : ℕ) (u v : ℚ) :=
  quotientUp (M*a*u.num*v.num) (d*u.den*v.den)

theorem productRound_eq (M a : ℤ) (d : ℕ) (u v : ℚ) :
    productRound M a d u v = ⌈(M:ℚ)*((a:ℚ)/(d:ℚ)*u*v)⌉ := by
  rw [productRound,quotientUp_eq]; congr 1
  push_cast
  rw [num_eq u,num_eq v]
  by_cases hd : d=0
  · simp [hd]
  · have H0 : (d:ℚ)≠0 := by exact_mod_cast hd
    have H1 : (u.den:ℚ)≠0 := by exact_mod_cast u.den_nz
    have H2 : (v.den:ℚ)≠0 := by exact_mod_cast v.den_nz
    field_simp

def profileCoeff (u v R : ℚ) : ℚ :=
  -4*(4/25)*u*v + ((1/4)-(4/25))/R*(2*u-1-R)*(2*v-1-R)

def profileRound (M : ℤ) (u v R : ℚ) :=
  if R.num>0 then
    let A:=2*u.num*R.den - (u.den:ℤ)*(R.den+R.num)
    let B:=2*v.num*R.den - (v.den:ℤ)*(R.den+R.num)
    quotientUp (M*(-64*u.num*v.num*R.num*R.den + 9*A*B))
      (100*u.den*v.den*R.num.toNat*R.den)
  else ⌈(M:ℚ)*profileCoeff u v R⌉

theorem profileRound_eq (M : ℤ) (u v R : ℚ) :
    profileRound M u v R = ⌈(M:ℚ)*profileCoeff u v R⌉ := by
  unfold profileRound
  split
  · rename_i h
    dsimp only
    rw [quotientUp_eq]; congr 1
    have hr : ((R.num.toNat:ℕ):ℚ) = (R.num:ℚ) := by
      exact_mod_cast (Int.toNat_of_nonneg (le_of_lt h))
    have Rn : (R.num:ℚ)≠0 := by exact_mod_cast (ne_of_gt h)
    have Ud : (u.den:ℚ)≠0 := by exact_mod_cast u.den_nz
    have Vd : (v.den:ℚ)≠0 := by exact_mod_cast v.den_nz
    have Rd : (R.den:ℚ)≠0 := by exact_mod_cast R.den_nz
    have Rp : R ≠ 0 := by
      intro hr0; rw [num_eq R,hr0,zero_mul] at Rn; contradiction
    simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_neg,
      Nat.cast_mul,Nat.cast_ofNat,Int.cast_natCast,Int.cast_ofNat,hr,num_eq u,num_eq v,num_eq R]
    unfold profileCoeff; field_simp; ring
  · rfl

def weighted (p : Pattern) (mask : ℕ) (k : ℤ) : State×ℤ :=
  (⟨p.colors,p.mask,forbBits p mask⟩,k)

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

def standardEmit (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (ts : List Term) : List α :=
  ts.map fun t => mk t.required t.absent ⌈(M:ℚ)*t.coeff⌉

def profEmit (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (tab : List Probe) (R : ℚ) :
    List α :=
  let t:=r.colors.length
  tab.flatMap fun u => tab.flatMap fun v =>
    let k:=r.mask ||| (u.bits * 2^(t*(t-1)/2)) ||| (v.bits * 2^((t+1)*t/2))
    let p:=append r [u.col,v.col] k
    let mask:=dropBit (colorMask p.colors) (bitIndex (t+1) t)
    [mk p mask (profileRound M u.val v.val R)] ++
      (if u.col=v.col then [] else [mk {p with mask:= k ||| edgeBit (t+1) t} mask
        (productRound M 4 1 u.val v.val)])

theorem profEmit_eq (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (tab : List Probe) (R : ℚ) :
    profEmit mk M r tab R = standardEmit mk M (profileTerms r tab R) := by
  unfold profEmit standardEmit profileTerms
  simp only [List.map_flatMap]
  apply congrArg (fun f => tab.flatMap f); funext u
  apply congrArg (fun f => tab.flatMap f); funext v
  by_cases h : u.col = v.col <;> simp [h,profileRound_eq,productRound_eq,atom,profileCoeff]

def sqUnionEmit (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (mask i j : ℕ) (u v : ℚ) :
    List α :=
  let n:=r.colors.length
  let k:=productRound M (-1) 1 u v
  let k':=productRound M 1 1 u v
  [mk r mask (productRound M 3 2 u v)] ++ colors3.flatMap fun c =>
    [mk (append r [c] (r.mask ||| edgeBit n i)) mask k,
     mk (append r [c] (r.mask ||| edgeBit n j)) mask k,
     mk (append r [c] (r.mask ||| edgeBit n i ||| edgeBit n j)) mask k']

theorem sqUnionEmit_eq (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (mask i j : ℕ) (u v : ℚ) :
    sqUnionEmit mk M r mask i j u v = standardEmit mk M (scaleTerms (u*v) (uterms r mask i j)) := by
  simp [sqUnionEmit,standardEmit,scaleTerms,uterms,productRound_eq,colors3,atom,mul_assoc,mul_comm,mul_left_comm]

def sqEmit (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (flags : List (Pattern × ℚ))
    (factor : Option (ℕ × ℕ)) : List α :=
  let t:=r.colors.length
  let mask:=colorMask r.colors
  flags.flatMap fun (p,z) => flags.flatMap fun (q,w) =>
    let extras:=p.colors.length
    let code:=((edgePairs (t+q.colors.length)).filter fun (i,j) => q.mask.testBit (bitIndex i j)).foldl
      (fun a (i,j) => a ||| edgeBit (i+extras) (if j<t then j else j+extras)) (r.mask ||| p.mask)
    let joint:=append r (p.colors++q.colors) code
    match factor with
    | none => [mk joint mask (productRound M 1 1 z w)]
    | some (i,j) => sqUnionEmit mk M joint mask i j z w

theorem sqEmit_eq (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (flags : List (Pattern × ℚ))
    (factor : Option (ℕ × ℕ)) :
    sqEmit mk M r flags factor = standardEmit mk M (sqTerms r flags factor) := by
  unfold sqEmit sqTerms standardEmit
  simp only [List.map_flatMap]
  apply congrArg (fun f => flags.flatMap f); funext pr; rcases pr with ⟨p,z⟩
  apply congrArg (fun f => flags.flatMap f); funext qw; rcases qw with ⟨q,w⟩
  cases factor with
  | none => simp [productRound_eq,atom]
  | some ij => rcases ij with ⟨i,j⟩; apply sqUnionEmit_eq

def fastEmit (mk : Pattern → ℕ → ℤ → α) (M : ℤ) : Row → List α
  | .square r f u => sqEmit mk M r f u
  | .profile r p T => profEmit mk M r p T
  | row => standardEmit mk M (terms row)

theorem fastEmit_eq (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Row) :
    fastEmit mk M r = standardEmit mk M (terms r) := by
  cases r <;> first | rfl | apply sqEmit_eq | apply profEmit_eq

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128
def relocWords : Array ℕ := #[
  0x0,
  0x0,
  0x200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000,
  0x0,
  0x0,
  0x800000020000000800000020000000800000020000000800000020000000800000020000000800000020000000800000020000000800000020000,
  0x0,
  0x0,
  0x4000000100000004000000100000004000000100000004000000100000004000000100000004000000100000004000000100000004000000100000,
  0x0,
  0x200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000,
  0xe00180028004000600080008000000e00180028004000600080008000000e00180028004000600080008000000e00180028004000600080008000,
  0x0,
  0x400000010000000400000010000000400000010000000400000010000000400000010000000400000010000000400000010000000400000010000,
  0x5400a00110020001400200010000005400a00110020001400200010000005400a00110020001400200010000005400a00110020001400200010000,
  0x0,
  0x1000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000,
  0x49009001040200009001000040000049009001040200009001000040000049009001040200009001000040000049009001040200009001000040000,
  0x0,
  0xc00100010000000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000,
  0x7c00f001d0038006c00d00190030005c00b00150028004c00900110020003c007000d0018002c00500090010001c00300050008000c00100010000,
  0x0,
  0x3000400040000003000400040000003000400040000003000400040000003000400040000003000400040000003000400040000003000400040000,
  0x5b00b4016402c005300a40144028004b00940124024004300840104020001b0034006400c001300240044008000b001400240040003000400040000,
  0x0,
  0x18002000200000018002000200000018002000200000018002000200000018002000200000018002000200000018002000200000018002000200000,
  0x998132026204c00918122024204800898112022204400818102020204000198032006200c00118022004200800098012002200400018002000200000,
  0x0,
  0x7000c00140020003000400040000007000c00140020003000400040000007000c00140020003000400040000007000c00140020003000400040000,
  0x1f003c007400e001b0034006400c0017002c005400a001300240044008000f001c0034006000b001400240040007000c00140020003000400040000,
  0x0,
  0x38006000a00100018002000200000038006000a00100018002000200000038006000a00100018002000200000038006000a00100018002000200000,
  0x1b8036006a00d00198032006200c00138026004a009001180220042008000b8016002a00500098012002200400038006000a00100018002000200000,
  0x0,
  0x38006000a00100018002000200000038006000a00100018002000200000038006000a00100018002000200000038006000a001000180020002000000,
  0x0,
  0x0,
  0x7800e001a0030005800a001200200038006000a0010001800200020000007800e001a0030005800a001200200038006000a00100018002000200000,
  0xf801e003a007000d801a0032006000b8016002a0050009801200220040007800e001a0030005800a001200200038006000a00100018002000200000,
  0x0,
  0x7800e001a0030005800a001200200038006000a0010001800200020000007800e001a0030005800a001200200038006000a001000180020002000000,
  0x0,
  0x0,
  0x0,
  0x0
]
end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

def relLong (t a n g : ℕ) :=
  ((edgePairs (t+n)).filter (fun (i,j) => g.testBit (bitIndex i j))).foldl
    (fun k (i,j) => k ||| edgeBit (i+a) (if j<t then j else j+a)) 0

def relocVal (t a n b : ℕ) :=
  packedEntry relocWords (32*((3*t+a)*3+n)+b) 15

def fitsRel (t a n : ℕ) : Prop := t<5 ∧ a<3 ∧ n<3 ∧ t+a+n≤ 6
instance (t a n : ℕ) : Decidable (fitsRel t a n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def rCheck (t : ℕ) : Prop := ∀ a : Fin 3, ∀ n : Fin 3, ∀ b : Fin 32,
    fitsRel t a n → relocVal t a n b = relLong t a n (b.val <<< (t*(t-1)/2))
instance (t : ℕ) : Decidable (rCheck t) := inferInstanceAs (Decidable (∀ a : Fin 3,
   ∀ n : Fin 3, ∀ b : Fin 32, fitsRel t a n → _ = relLong t a n (b.val <<< (t*(t-1)/2))))

theorem allRel (t : Fin 5) : rCheck t := by fin_cases t <;> decide +kernel

def relFast (t a n g : ℕ) :=
  let base:=t*(t-1)/2
  let b:=g >>> base
  if fitsRel t a n ∧ b<32 ∧ (b <<< base)=g then relocVal t a n b else relLong t a n g

theorem relFast_eq (t a n g : ℕ) : relFast t a n g = relLong t a n g := by
  unfold relFast; dsimp only
  split
  · rename_i h; obtain ⟨hc,hm,he⟩ := h
    have H:=allRel ⟨t,hc.1⟩ ⟨a,hc.2.1⟩ ⟨n,hc.2.2.1⟩ ⟨_,hm⟩ hc
    exact H.trans (congrArg (relLong t a n) he)
  · rfl

theorem or_fold (xs : List α) (f : α → ℕ) (g : ℕ) :
    xs.foldl (fun a i => a ||| f i) g = g ||| xs.foldl (fun a i => a ||| f i) 0 := by
  induction xs generalizing g with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,Nat.zero_or]
    rw [ih (g ||| f x),ih (f x),Nat.or_assoc]

theorem joint_eq (t a n g r : ℕ) :
    ((edgePairs (t+n)).filter (fun (i,j) => g.testBit (bitIndex i j))).foldl
      (fun z (i,j) => z ||| edgeBit (i+a) (if j<t then j else j+a)) r = r ||| relFast t a n g := by
  rw [relFast_eq,relLong]; exact or_fold _ (fun (i,j) => edgeBit (i+a) (if j<t then j else j+a)) _

end Sparse128.Radix

namespace Sparse128

def maskByWord (c : List (Fin 3)) := (2^(c.length*(c.length-1)/2)-1) ^^^ (colorTemplate (colorWord c) >>> 98)
def wordMaskAgrees (v : ℕ) := if usedWord.testBit v then
  maskByWord (unWord 6 v) == colorMask (unWord 6 v) else true
def wordMaskValid := ∀ w : Fin 1093, wordMaskAgrees w = true
def cachedMask (c : List (Fin 3)) :=
 let w:=colorWord c
 if c.length≤ 6 ∧ w<1093 ∧ usedWord.testBit w=true then maskByWord c else colorMask c

lemma cachedMask_eq (h : wordMaskValid) (c : List (Fin 3)) : cachedMask c = colorMask c := by
  unfold cachedMask; dsimp only
  split
  · rename_i hready
    obtain ⟨hn,hw,hu⟩:=hready
    have hh:=h ⟨_,hw⟩
    simpa [wordMaskAgrees,hu,unWord_ok _ _ hn] using hh
  · rfl
def tileGoodMask (i : ℕ) := (List.range 16).all (fun j => wordMaskAgrees (16*i+j))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allWordMasks : wordMaskValid := by
 intro w
 let a := w.val / 16
 have ha : a≤ 68 := by dsimp [a]; omega
 have h : tileGoodMask a = true := by interval_cases a <;> decide +kernel
 have hh := List.all_eq_true.mp h (w.val%16) (List.mem_range.mpr (by omega))
 have he : 16*a + w.val%16 = w.val := by dsimp [a]; omega
 simpa [he] using hh

end Sparse128

namespace Sparse128.Radix
open Sparse128
def profEmit2 (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (tab : List Probe) (R : ℚ) :
    List α :=
  let t:=r.colors.length
  tab.flatMap fun u => tab.flatMap fun v =>
    let k:=r.mask ||| (u.bits * 2^(t*(t-1)/2)) ||| (v.bits * 2^((t+1)*t/2))
    let p:=append r [u.col,v.col] k
    let mask:=dropBit (cachedMask p.colors) (bitIndex (t+1) t)
    [mk p mask (profileRound M u.val v.val R)] ++
      (if u.col=v.col then [] else [mk {p with mask:= k ||| edgeBit (t+1) t} mask
        (productRound M 4 1 u.val v.val)])

def sqEmit2 (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (flags : List (Pattern × ℚ))
    (factor : Option (ℕ × ℕ)) : List α :=
  let t:=r.colors.length
  let mask:=cachedMask r.colors
  flags.flatMap fun (p,z) => flags.flatMap fun (q,w) =>
    let extras:=p.colors.length
    let code:=(r.mask ||| p.mask) ||| relFast t extras q.colors.length q.mask
    let joint:=append r (p.colors++q.colors) code
    match factor with
    | none => [mk joint mask (productRound M 1 1 z w)]
    | some (i,j) => sqUnionEmit mk M joint mask i j z w

def fastEmit2 (mk : Pattern → ℕ → ℤ → α) (M : ℤ) : Row → List α
  | .square r f u   => sqEmit2 mk M r f u
  | .profile r p T => profEmit2 mk M r p T
  | row => standardEmit mk M (terms row)

theorem fastEmit2_eq (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Row) :
    fastEmit2 mk M r = fastEmit mk M r := by
  cases r <;> try rfl
  case profile r tab T => simp only [fastEmit2,fastEmit,profEmit,profEmit2,cachedMask_eq allWordMasks]
  case square r flags factor =>
    change sqEmit2 mk M r flags factor = sqEmit mk M r flags factor
    unfold sqEmit2 sqEmit
    apply congrArg (fun f => flags.flatMap f); funext pr; rcases pr with ⟨p,z⟩
    apply congrArg (fun f => flags.flatMap f); funext qw; rcases qw with ⟨q,w⟩
    cases factor with
    | none => simp only [joint_eq,cachedMask_eq allWordMasks]
    | some ij => rcases ij with ⟨i,j⟩; simp only [joint_eq,cachedMask_eq allWordMasks]

end Sparse128.Radix

namespace Sparse128

def denseShape (i : ℕ) : ℕ := ((List.range 23).reverse.find? fun s =>
    field (packedEntry shapeTemplates s 74) 13 13 ≤ i).getD 0

def directAt (_sid i : ℕ) : Option ℕ :=
  let k:=packedEntry canonSelectors i 9
  if k=511 then none else some (packedEntry directTargets k 13)

def directCanon (i : ℕ) : Option ℕ := directAt 0 i

def hopWorks (i : ℕ) := ∀ {V : Type} [Fintype V] (w : V→ℚ) (c : V→Fin 3) (adj : V→V→Prop),
  (∀u v, adj u v→c u≠c v) → (∀u v z, adj u v→adj u z→adj v z→False) →
  X w c adj (decodeDense i) = (directCanon i).elim 0 (fun k=>X w c adj (decodeDense k))
def directValid := ∀ i : Fin 7997, hopWorks i.val

theorem X_directCanon_of_check {V : Type} [Fintype V] (w : V → ℚ) (color : V → Fin 3)
    (adj : V → V → Prop) (hproper : ∀ u v, adj u v → color u ≠ color v)
    (htri : ∀ u v z, adj u v → adj u z → adj v z → False)
    (i : ℕ) (hc : hopWorks i) :
    X w color adj (decodeDense i) = (directCanon i).elim 0 (fun j => X w color adj (decodeDense j)) := hc w color adj hproper htri

end Sparse128

namespace Sparse128

def directStart (s : ℕ) := field (packedEntry shapeTemplates s 74) 13 13
def directSlots (s : ℕ) := 2^(field (packedEntry shapeTemplates s 74) 9 4)
def directLayout (s : ℕ) : Bool :=
  decide (denseShape (directStart s)=s ∧ directStart s + directSlots s ≤ 7997) &&
  (List.range 23).all (fun k => decide (directStart k ≤ directStart s ∨
    directStart s + directSlots s ≤ directStart k))

set_option maxHeartbeats 0 in
theorem layout_checked : (List.range 23).all directLayout = true := by decide +kernel

theorem find_same_pred (l : List α) (f g : α → Bool)
    (h : ∀ i∈l, f i = g i) : l.find? f = l.find? g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.find?_cons,h i (by simp)]
    rw [ih (fun a ha => h a (by simp [ha]))]

theorem directRange {sid j : ℕ} (hs : sid<23) (hj : j<directSlots sid) :
    directStart sid + j < 7997 ∧ denseShape (directStart sid+j)=sid := by
  have H := List.all_eq_true.mp layout_checked sid (List.mem_range.mpr hs)
  simp only [directLayout, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at H
  refine ⟨by omega, ?_⟩
  have EqF := find_same_pred ((List.range 23).reverse) (fun k => decide (directStart k ≤ directStart sid+j))
    (fun k => decide (directStart k ≤ directStart sid)) (by
      intro k hk
      have hh := H.2 k (List.mem_reverse.mp hk)
      apply decide_eq_decide.mpr
      omega)
  calc denseShape (directStart sid+j) = denseShape (directStart sid) :=
         congrArg (fun x : Option ℕ => x.getD 0) EqF
       _ = sid := H.1.1

end Sparse128

namespace Sparse128.Radix
open Sparse128

def startId (sid : ℕ) := field (shapeCode sid) 13 13

theorem spread_scatter (g n gather : ℕ) :
    spreadMask g n gather = scatter (fun i => field gather (4*i) 4) g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (List.range (n+1)).foldl _ 0 = _
    rw [List.range_succ,List.foldl_append]
    change (if g.testBit n then (spreadMask g n gather) ||| (1 <<< field gather (4*n) 4)
      else spreadMask g n gather) = _
    rw [ih,scatter]
    by_cases h : g.testBit n <;> simp [h,Nat.shiftLeft_eq]

theorem decode_at (sid j : ℕ) (H : denseShape (startId sid+j)=sid) :
    decodeDense (startId sid+j) = shapePattern sid j := by
  change (let s:=denseShape (startId sid+j); let w:=shapeCode s
          ; ⟨colorList w,spreadMask (startId sid+j-startId s) (field w 9 4) (w >>> 26)⟩ : Pattern) = _
  rw [H]
  simp [shapePattern,spread_scatter,nDigits]; rfl

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

abbrev Tile := ℕ × List ℕ

def factor (t : Tile) : ℤ := shiftProd 1 t.2 <<< (64*t.1)

end Sparse128.Radix

namespace Sparse128
open Radix

def emitRecord (s : ℕ) (p : Pattern) (a : ℕ) (z : ℤ) : Option Record :=
 if shapeIndex p.colors=s then some (rawRecord s ⟨0,p,a⟩ z) else none
def fastRecords (C : List (ℤ × Row)) (s : ℕ) : List Record :=
 (C.flatMap fun p=>fastEmit (emitRecord s) (10*p.1) p.2).filterMap id

lemma rawRecord_irrel_coef (s : ℕ) (p : Pattern) (a : ℕ) (z : ℤ) (k : ℚ) :
 rawRecord s ⟨0,p,a⟩ z = rawRecord s ⟨k,p,a⟩ z := by
   have hs : termState ⟨0,p,a⟩ = termState ⟨k,p,a⟩ := rfl
   have hm : absentMask ⟨0,p,a⟩ = absentMask ⟨k,p,a⟩ := rfl
   by_cases hh : z=0 ∨ redundant (termState ⟨0,p,a⟩)=true
   · have hh' : z=0 ∨ redundant (termState ⟨k,p,a⟩)=true := hs ▸ hh
     simp only [rawRecord,if_pos hh,if_pos hh']
   · have hh' : ¬(z=0 ∨ redundant (termState ⟨k,p,a⟩)=true) := hs ▸ hh
     by_cases hpos : readyTerm ⟨0,p,a⟩ s
     · have hpos' : readyTerm ⟨k,p,a⟩ s := hpos
       simp only [rawRecord,if_neg hh,if_neg hh',if_pos hpos,if_pos hpos',hm]
     · have hpos' : ¬readyTerm ⟨k,p,a⟩ s := hpos
       simp only [rawRecord,if_neg hh,if_neg hh',if_neg hpos,if_neg hpos']

lemma fastRecords_eq (C : List (ℤ × Row)) (s : ℕ) : fastRecords C s = rawRecords C s := by
   simp only [fastRecords,rawRecords,sourceFor,sourceAtoms,List.filter_flatMap,List.map_flatMap,
     List.filterMap_flatMap,fastEmit_eq,standardEmit]
   apply congrArg (fun f => C.flatMap f)
   funext p
   generalize terms p.2 = ts
   induction ts with
   | nil => rfl
   | cons t ts ih =>
     cases t with
     | mk coeff req a =>
       by_cases h : shapeIndex req.colors=s
       · simpa only [List.map_cons,List.filter_cons,List.filterMap_cons,emitRecord,h,reduceIte,
            beq_self_eq_true,id_eq,Option.elim_some,rawRecord_irrel_coef s req a _ coeff] using congrArg (List.cons
                (rawRecord s ⟨coeff,req,a⟩ ⌈(10*p.1:ℤ)*coeff⌉)) ih
       · simpa [List.filter_cons,emitRecord,h] using ih
end Sparse128

namespace Sparse128.Radix
open Sparse128

def rec2 (C : List (ℤ × Row)) (s : ℕ) : List Record :=
 (C.flatMap fun p=>fastEmit2 (emitRecord s) (10*p.1) p.2).filterMap id

theorem rec2_eq (C : List (ℤ × Row)) (s : ℕ) : rec2 C s = rawRecords C s := by
  simp only [rec2,fastEmit2_eq,←fastRecords_eq,fastRecords]

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

def routed (f : ℕ → Option ℕ) (e : Lin ℕ) := e.filterMap (fun p => (f p.1).map (fun i=>(i,p.2)))

theorem mass_routed (f : ℕ→Option ℕ) (e : Lin ℕ) : mass (routed f e) ≤ mass e := by
 induction e with
 | nil => simp [routed,mass]
 | cons p t ih =>
   obtain ⟨i,k⟩:=p
   have hh:=abs_nonneg k
   cases he:f i <;> simp [routed,he,mass] at ih ⊢ <;> omega

theorem val_routed (Y : ℕ→ℚ) (f : ℕ→Option ℕ) (e : Lin ℕ) :
   linVal Y (routed f e) = linVal (fun j=>(f j).elim 0 Y) e := by
 induction e with
 | nil => rfl
 | cons p t ih =>
   obtain ⟨i,k⟩:=p
   cases he:f i <;> simp [routed,he,ih] at *

theorem code_as_val (e : Lin ℕ) :
    (code radixBase e:ℚ) = linVal (fun j=>(radixBase^j:ℤ)) e := by
 induction e with
 | nil => rfl
 | cons p t ih =>
    obtain ⟨i,k⟩:=p
    simp [code,ih]

lemma val_eq_of_code_eq (Y : ℕ→ℚ) {e t : Lin ℕ} (he : mass e<radixHalf)
    (ht : mass t<radixHalf) (h : code radixBase e=code radixBase t) : linVal Y e=linVal Y t := by
 let n:=1+(e++t).foldr (fun p v=>max p.1 v) 0
 have hm (r : Lin ℕ) : ∀u∈r, u.1 ≤ r.foldr (fun p v=>max p.1 v) 0 := by
   induction r with
   | nil => simp
   | cons p ps ih =>
      intro u hu; rcases List.mem_cons.mp hu with rfl|hh
      · exact le_max_left ..
      · exact (ih u hh).trans (le_max_right ..)
 have hb : ∀u∈e++t,u.1<n := by intro u hu; have:=hm _ u hu; dsimp [n]; omega
 have h1:=unpack_val radixHalf Y e n 0 he (fun p hp=>hb p (by simp [hp]))
 have h2:=unpack_val radixHalf Y t n 0 ht (fun p hp=>hb p (by simp [hp]))
 rw [←show radixBase=2*radixHalf by decide] at h1 h2
 rw [h] at h1
 simpa only [Nat.zero_add] using h1.symm.trans h2

def targetVal (f : ℕ→Option ℕ) (j : ℕ) : ℤ := (f j).elim 0 (fun i => radixBase^i)
def putDigit (f : ℕ→Option ℕ) (j : ℕ) (z : ℤ) := match f j with
 | none => (0:ℤ)
 | some i => z <<< (64*i)

theorem putDigit_eq (f : ℕ→Option ℕ) (j : ℕ) (k : ℤ) :
    putDigit f j k=k*targetVal f j := by
 cases h : f j <;> simp [putDigit,targetVal,h,Int.shiftLeft_eq,radixBase,radixWidth,pow_mul]

def getIdx (a : FinalTerm) := match a with | .indexed j => some j | .spill _ => none
def outList (e : Lin FinalTerm) := e.filterMap (fun p=>(getIdx p.1).map (fun j=>(j,p.2)))
def allIdx (e : Lin FinalTerm) := e.all (fun p=>(getIdx p.1).isSome)
def outZ (e : Lin FinalTerm) := (e.map (fun p => match p.1 with
 | .indexed j => p.2 <<< (64*j)
 | .spill _ => 0)).sum

theorem val_out (X : Pattern→ℚ) (e : Lin FinalTerm) (h : allIdx e = true) :
     linVal (fun j=>X (decodeDense j)) (outList e)=linVal (finalVal X) e := by
 induction e with
 | nil => rfl
 | cons p t ih =>
   obtain ⟨p,k⟩:=p; cases p with
   | indexed i =>
       have ht : allIdx t=true := by simpa only [allIdx,List.all_cons,getIdx,Option.isSome_some,Bool.true_and] using h
       simp only [outList,List.filterMap_cons,getIdx,Option.map_some,linVal_cons,finalVal]
       exact congrArg (((k:ℚ)*X (decodeDense i))+ ·) (ih ht)
   | spill s => simp [allIdx,getIdx] at h

theorem code_out (e : Lin FinalTerm) : outZ e = code radixBase (outList e) := by
 induction e with
 | nil => rfl
 | cons p t ih =>
    obtain ⟨p,k⟩:=p
    cases p <;> simp [outZ,code,getIdx,outList,Int.shiftLeft_eq,radixBase,radixWidth,pow_mul] at ih ⊢ <;>
      exact ih

theorem binEval_routed (f : ℕ→Option ℕ) (e : Lin ℕ) (n : ℕ) (he : mass e<radixHalf)
   (hb : ∀ p∈e,p.1<2^n) :
     binEval (putDigit f) 0 (code radixBase e) n = code radixBase (routed f e) := by
 have hh:=binEval_val (targetVal f) (putDigit f) (putDigit_eq f) e 0 n he hb
 have hq : (binEval (putDigit f) 0 (code radixBase e) n:ℚ)=(code radixBase (routed f e):ℚ) := by
   rw [code_as_val,val_routed]
   have hy (j : ℕ) : ((targetVal f (0+j)):ℚ) = (f j).elim 0 (fun k => ((radixBase^k:ℤ):ℚ)) := by
     cases h:f j <;> simp [targetVal,h]
   simpa only [hy] using hh
 exact_mod_cast hq

end Sparse128.Radix

namespace Sparse128
def hopWords : Array Nat := #[
  0x1212111111220000001200110000000011000008121112001300000000000000,
  0x1212112311220000131200110000080908120909112208000812001100000022,
  0x1200000000002212121123112200001312001100000000211222001100000022,
  0x1200110000112222221111112211221122111111110012121200001212000000,
  0x1308000800132313132323232313131313132313130022121211111122000000,
  0x80a08000a0a11230a0a11230a0a11110a0a11110800081308000800080008,
  0x92312231223332323333323332333232323332323080a0800080a0811080a08,
  0x9122212120b0b0b0b0b0b0b0b22222222333322220909090912121212090909,
  0x90813081313332323232323331313132313231313090909090b0b0b0b090909,
  0x9080a08000a0a0b0b0a0a0b0b0a0a23330a0a23230809080908130823080908,
  0x21111111230000121200000013002112220011000008090809080a080b080908,
  0x4323331333122212331223232322312222223122330011003300231313112111,
  0x2109091123080008120800081300211222001100000033233313231313212131,
  0xa09091333080a080a082308230a0a0a0a223122330809083308090813090911,
  0x2111111123000012120000001300211222001100000809080a0809081309090a,
  0x4323331333122212331223232322312222223122330011003300231313112111,
  0x11000000003122421333233300211222001100000033233313231313212131,
  0x1111112600121212000012120000001200000016002212121124112200001412,
  0x1424141500221212111111360000002600261616112222221111112211221122,
  0xc0c112508000814080008000800081408000815142414142424242414141414,
  0x24342425080c0800080c0811080c0800080c08260c0c11240c0c11240c0c1111,
  0x343422350a0a0a0a121212120a0a0a0a24122425243424243434243424342424,
  0x143525250a0a0a0a0e0e0e0e0a0a0a0a122212360e0e0e0e0e0e0e0e22222222,
  0xc0c2425080a080a08140824080a080a08140815143424242424244514141435,
  0x13131326080a080a080c080e080a080a080c08000c0c0e0e0c0c0e0e0c0c2434,
  0x1636161600121226000012360000152616261626132323231313232313131323,
  0x1626252500121226002626360016162616261616003312262336124600001626,
  0xc0c162608000800080008260800082508260826000024240000000000003535,
  0x34122535080c0800080c0826080c0816080c08260c0c00000c0c00260c0c1616,
  0x123626360a0a0a0a121212360a0a0a0a12361536121212261212123634124535,
  0x353525250a0a0a0a0e0e0e0e0a0a0a0a123626360e0e0e0e0e0e0e0e12122626,
  0xc0c2626080a080a08000846080a080a08360815001245450000454535353535,
  0x23232336080a080a080c080e080a080a080c08260c0c0e0e0c0c0e0e0c0c0036,
  0x2626163611222336112611361313263626262626233333332323233323332333,
  0x2635163511222236112626361136162626261626112222361125113611221126,
  0xc0c163608110811082608260811081608260836113411341145114511111111,
  0x44352245080c0811080c0826080c0816080c08360c0c11110c0c11350c0c1116,
  0x222526460a0a0a0a223622360a0a0a0a22362646222222364455224522222226,
  0x453525350a0a0a0a0e0e0e0e0a0a0a0a223626460e0e0e0e0e0e0e0e22222226,
  0xc0c2625080a080a08110846080a080a08360836115522554545454511551135,
  0x13362626080a080a080c080e080a080a080c08360c0c0e0e0c0c0e0e0c0c1136,
  0x3636263613232336133636461326263626362626133323232323234613131336,
  0x1636262600362626262626361616162616261616233333462336364623462636,
  0xc0c163608000836082608260816083608260826243424242626264616161636,
  0x26362636080c0836080c0826080c0816080c08260c0c11460c0c26460c0c1616,
  0x363626460a0a0a0a123626360a0a0a0a26362636343626264436264634362636,
  0x263525250a0a0a0a0e0e0e0e0a0a0a0a263626360e0e0e0e0e0e0e0e22362626,
  0xc0c2636080a080a08000846080a080a08360826002212361135114500002535,
  0x24342425080a080a080c080e080a080a080c08260c0c0e0e0c0c0e0e0c0c1136,
  0x3625262513131414131313131313252526361515243424243434343424242424,
  0x1635251514241414363636562626264626463636232423242335233523232323,
  0xc0c262508140814081408350814083508360815142414142435244514142535,
  0x25352515080c0814080c0835080c0825080c08260c0c24240c0c24450c0c2445,
  0x352515250a0a0a0a141414350a0a0a0a25251515144434452435245514142545,
  0x253525150a0a0a0a0e0e0e0e0a0a0a0a142515150e0e0e0e0e0e0e0e24242425,
  0xc0c1525080a080a08140835080a080a08250815142414352435354514252535,
  0x9130925080a080a080c080e080a080a080c08150c0c0e0e0c0c0e0e0c0c2445,
  0x936094609130913091309360913093509360936091309240913091309130924,
  0x946092509130946093609360926094609360936092309230936093609230926,
  0x90c092608260835082608260816082508360815092409240924094509240945,
  0x9350935080c0816080c0826080c0825080c0826090c0916090c0945090c0925,
  0x9350915090a090a09250956090a090a09360915093409450934094509340935,
  0x9350925090a090a090e090e090a090a09360926090e090e090e090e09000925,
  0x90c0915080a080a08250835080a080a08360815092409450935094509350935,
  0xd0d2335080a080a080c080e080a080a080c0815090c090e090c090e090c0925,
  0xd0d26460d0d13130d0d13360d0d26260d0d26360d0d23340d0d23340d0d2323,
  0xd0d36350d0d23560d0d36560d0d26260d0d26460d0d23230d0d23450d0d2326,
  0xc0c2625080d0826080d0835080d0835080d08360d0d34340d0d34550d0d3455,
  0xd0d2545080c0826080c0835080c0816080c08360c0c16450c0c26350c0c1616,
  0xd0d26250a0a0a0a0d0d11350a0a0a0a0d0d25250d0d44550d0d44450d0d4435,
  0xd0d25350a0a0a0a0d0d0e0e0a0a0a0a0d0d26360d0d0e0e0d0d0e0e0d0d1546,
  0xc0c2625080a080a080d0835080a080a080d08250d0d34550d0d45450d0d2535,
  0x90d0936080a080a080c080e080a080a080c08250c0c0e0e0c0c0e0e0c0c1545,
  0x90d0946090d0913090d0936090d0926090d0936090d0913090d0923090d0913,
  0x90d0936090d0946090d0936090d0926090d0936090d0923090d0936090d0926,
  0x90c0946080d0826080d0836080d0835080d0836090d0924090d0945090d0935,
  0x90d0935080c0816080c0826080c0816080c0826090c0936090c0945090c0926,
  0x90d0956090a090a090d0956090a090a090d0946090d0934090d0945090d0935,
  0x90d0925090a090a090d090e090a090a090d0926090d090e090d090e090d0946,
  0x90c0935080a080a080d0845080a080a080d0825090d0924090d0945090d0935,
  0x34443435080a080a080c080e080a080a080c0826090c090e090c090e090c0935,
  0x3425153524232436242324462424352524241525344434344444344434443434,
  0x3545352524463636344636562446364624463646333333463445333533333336,
  0xc0c153508240835082408350824082508250825243424353445244524243535,
  0x24352525080c0824080c0835080c0825080c08250c0c34450c0c34350c0c3425,
  0x343535350a0a0a0a242424460a0a0a0a24252525243424263445244524343535,
  0x253525250a0a0a0a0e0e0e0e0a0a0a0a242515360e0e0e0e0e0e0e0e34343436,
  0xc0c3535080a080a08240835080a080a08250825243424353445354524453535,
  0x34233435080a080a080c080e080a080a080c08250c0c0e0e0c0c0e0e0c0c3425,
  0x334636560b0b0b0b232323460b0b0b0b234625460b0b0b0b232323230b0b0b0b,
  0x353525250b0b0b0b234636460b0b0b0b364636460b0b0b0b334633460b0b0b0b,
  0xc0c1525080b080b08350846080b080b084608250b0b0b0b242424450b0b0b0b,
  0x34353535080b080b080c0846080b080b080c08360b0b0b0b0c0c12450b0b0b0b,
  0x263515360a0a0a0a253626460a0a0a0a252515250b0b0b0b343434560b0b0b0b,
  0x353525350a0a0a0a0e0e0e0e0a0a0a0a263615360b0b0b0b0e0e0e0e0b0b0b0b,
  0xc0c1525080a080a08350846080a080a082508250b0b0b0b344545450b0b0b0b,
  0x44443345080a080a080c080e080a080a080c08250b0b0b0b0c0c0e0e0b0b0b0b,
  0x333536560f0f0f0f0f0f0f0f23233636234636460f0f0f0f0f0f0f0f33333333,
  0x453525350f0f0f0f0f0f0f0f33463636464636560f0f0f0f0f0f0f0f33333336,
  0xc0c3635080f080f080f080f08130835082508250f0f0f0f0f0f0f0f34343435,
  0x44454545080c080f080c080f080c0836080c08460c0c0f0f0c0c0f0f0c0c2536,
  0x352526350a0a0a0a0f0f0f0f0a0a0a0a362525460f0f0f0f0f0f0f0f44444446,
  0x453525450a0a0a0a0e0e0e0e0a0a0a0a362526460e0e0e0e0e0e0e0e26362636,
  0xc0c3535080a080a080f080f080a080a082508350f0f0f0f0f0f0f0f44553535,
  0x23332346080a080a080c080e080a080a080c08350c0c0e0e0c0c0e0e0c0c2536,
  0x334636560b0b0b0b0f0f0f0f0b0b0b0b234636460b0b0b0b0f0f0f0f0b0b0b0b,
  0x243525250b0b0b0b0f0f0f0f0b0b0b0b364636460b0b0b0b0f0f0f0f0b0b0b0b,
  0xc0c3646080b080b080f080f080b080b084608360b0b0b0b0f0f0f0f0b0b0b0b,
  0x34352546080b080b080c080f080b080b080c08360b0b0b0b0c0c0f0f0b0b0b0b,
  0x463536560a0a0a0a0f0f0f0f0a0a0a0a364625460b0b0b0b0f0f0f0f0b0b0b0b,
  0x263525350a0a0a0a0e0e0e0e0a0a0a0a263626360b0b0b0b0e0e0e0e0b0b0b0b,
  0xc0c2545080a080a080f080f080a080a083508350b0b0b0b0f0f0f0f0b0b0b0b,
  0x24453535080a080a080c080e080a080a080c08360b0b0b0b0c0c0e0e0b0b0b0b,
  0x3525152513233535131335352525252525251515244434343434345524242445,
  0x3545352513332446232523351313152536251515234533453535353523451525,
  0xc0c152508140835082508350825082508250815243424453445455524353545,
  0x35453535080c0814080c0835080c0825080c08150c0c24450c0c35350c0c1525,
  0x352515350a0a0a0a243535350a0a0a0a25251525344434454455455534554545,
  0x253525150a0a0a0a0e0e0e0e0a0a0a0a242515250e0e0e0e0e0e0e0e34452525,
  0xc0c1525080a080a08250835080a080a08250815144535353535354525252535,
  0x9240925080a080a080c080e080a080a080c08150c0c0e0e0c0c0e0e0c0c1525,
  0x9460946090b090b09130956090b090b09460925090b090b09240934090b090b,
  0x9350925090b090b09130956090b090b09460936090b090b09230956090b090b,
  0x90c0935080b080b08350845080b080b08460825090b090b09240945090b090b,
  0x9350935080b080b080c0835080b080b080c0815090b090b090c0945090b090b,
  0x9350945090a090a09450956090a090a09350935090b090b09340945090b090b,
  0x9350925090a090a090e090e090a090a09250925090b090b090e090e090b090b,
  0x90c0915080a080a08250835080a080a08250815090b090b09350945090b090b,
  0xd0d3435080a080a080c080e080a080a080c0815090b090b090c090e090b090b,
  0xd0d36350d0d0f0f0d0d0f0f0d0d13460d0d36360d0d0f0f0d0d0f0f0d0d3444,
  0xd0d25350d0d0f0f0d0d0f0f0d0d15460d0d36460d0d0f0f0d0d0f0f0d0d2346,
  0xc0c3635080d080f080d080f080d0835080d08250d0d0f0f0d0d0f0f0d0d3455,
  0xd0d4545080c080f080c080f080c0825080c08250c0c0f0f0c0c0f0f0c0c2555,
  0xd0d45450a0a0a0a0d0d0f0f0a0a0a0a0d0d25350d0d0f0f0d0d0f0f0d0d4435,
  0xd0d25350a0a0a0a0d0d0e0e0a0a0a0a0d0d15350d0d0e0e0d0d0e0e0d0d3546,
  0xc0c3525080a080a080d080f080a080a080d08250d0d0f0f0d0d0f0f0d0d2535,
  0x90d0913080a080a080c080e080a080a080c08250c0c0e0e0c0c0e0e0c0c1545,
  0x90d0946090b090b090d090f090b090b090d0936090b090b090d090f090b090b,
  0x90d0925090b090b090d090f090b090b090d0936090b090b090d090f090b090b,
  0x90c0935080b080b080d080f080b080b080d0825090b090b090d090f090b090b,
  0x90d0935080b080b080c080f080b080b080c0836090b090b090c090f090b090b,
  0x90d0945090a090a090d090f090a090a090d0935090b090b090d090f090b090b,
  0x90d0925090a090a090d090e090a090a090d0946090b090b090d090e090b090b,
  0x90c0935080a080a080d080f080a080a080d0825090b090b090d090f090b090b,
  0x110000080a080a080c080e080a080a080c0815090b090b090c090e090b090b,
  0x2231223300110033002313131121112111111123000012120000001300211222,
  0x332333132313132121314323331333122212331223232322312222,
  0x1212232300000023001313130000000000001313000012120000001300001212,
  0x1111111100132323131313130000232313131313121212231213232312121212,
  0x2133233311111133112323231121112111111123111111111123112311211121,
  0x11000011332333232323232121213323332333113311332323232321212121,
  0x1323131300110000002313131111111111111123000000000000001300110000,
  0x2231222200231313132313131111112323231323000000131323131300110000,
  0x2231223322433333224333333131314331313143222222332222223322312222,
  0x1212121222433333334333333131314331433343222222332243333322312222,
  0x2222223312122333122323231222233312122323121212121212122312221222,
  0x2121212112332333232323232222333322332333122212331212232322222222,
  0x3131314321332143213333332121212121212133213331432133213321213131,
  0x11000021334343333333332121314321332133314331433133434331313131,
  0x2231223300110033002313131121112111111123000012120000001300211222,
  0x11000000332333132313132121314323331333122212331223232322312222,
  0x2231222200110000001100001121112111111111000012120000000000211222,
  0x800080000211222001100002121313121212121122212221212121222312222,
  0x812081208000800080008000800080008000800080008120800080008000812,
  0xa0a111108000812080008000800081208000800081208120812081208120812,
  0xa0a21210a0a11110a0a11110a0a11210a0a11110a0a11110a0a11110a0a1121,
  0x80a08000a0a11210a0a11110a0a21210a0a21210a0a11210a0a11110a0a2121,
  0x80a0800080a0800080a0800080a0811080a0811080a0800080a0800080a0800,
  0x22312222080a0800080a0800080a0811080a0811080a0800080a0800080a0800,
  0x223122220c0c0c0c223122220c0c0c0c313131310c0c0c0c222222220c0c0c0c,
  0x81208120c0c0c0c223122220c0c0c0c313131310c0c0c0c222222220c0c0c0c,
  0x8220822080c080c08120812080c080c08120812080c080c08120812080c080c,
  0xa0a2121080c080c08120812080c080c08220822080c080c08120812080c080c,
  0xa0a31310a0a0c0c0a0a21210a0a0c0c0a0a21210a0a0c0c0a0a21210a0a0c0c,
  0x80a08000a0a0c0c0a0a21210a0a0c0c0a0a21210a0a0c0c0a0a31310a0a0c0c,
  0x80a0822080a080c080a0800080a080c080a0811080a080c080a0800080a080c,
  0x13231313080a080c080a0800080a080c080a0821080a080c080a0812080a080c,
  0x1333233313332333132313132333234323231323133323331323131313332333,
  0x1313131313332333132313133333334323331333234323331323232333433333,
  0x1313232309090909090909091313232313131313090909090909090913132323,
  0x2323232309090909090909091313232313131313090909090909090923232323,
  0x233323330b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b233323332323232323332333,
  0x132313130b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b233323332323232333333333,
  0x1323131309090909090909090b0b0b0b0b0b0b0b090909090909090913231313,
  0x3343333309090909090909090b0b0b0b0b0b0b0b090909090909090913231313,
  0xd0d0d0d33433333334333334343334343433343334333333343333333433333,
  0x232323230d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d,
  0xd0d0d0d09090909090909092333233323232323090909090909090923332333,
  0x3333333309090909090909090d0d0d0d0d0d0d0d09090909090909090d0d0d0d,
  0xd0d0d0d0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b333343433333333333334343,
  0x132313130b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0d0d0d0d0d0d0d0d0d0d0d0d,
  0xd0d0d0d09090909090909090b0b0b0b0b0b0b0b090909090909090913332333,
  0x11000009090909090909090b0b0b0b0b0b0b0b09090909090909090d0d0d0d,
  0x2231223300110033002313131121112111111123000012120000001300211222,
  0x800080000332333132313132121314323331333122212331223232322312222,
  0x812082308090809080908090800080008000813080908090809080908000812,
  0xa0a111108090809080908090800082308130813080908090809080908120812,
  0xa0a23330a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a11110a0a11230a0a1121,
  0x80a08000a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a11330a0a23230a0a2121,
  0x80a08130809080908090809080a080b080a080b0809080908090809080a0800,
  0x223122220809080908090809080a080b080a080b0809080908090809080a0800,
  0xd0d0d0d0c0c0c0c224333330c0c0c0c313131430c0c0c0c222222330c0c0c0c,
  0x81208120c0c0c0c0d0d0d0d0c0c0c0c0d0d0d0d0c0c0c0c0d0d0d0d0c0c0c0c,
  0x80d080d0809080908090809080c080c081208230809080908090809080c080c,
  0xa0a21210809080908090809080c080c080d080d0809080908090809080c080c,
  0xa0a0d0d0a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a0c0c0a0a21330a0a0c0c,
  0x80a08000a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a0c0c0a0a0d0d0a0a0c0c,
  0x80a080d0809080908090809080a080b080a080b0809080908090809080a080c,
  0x1100000809080908090809080a080b080a080b0809080908090809080a080c,
  0x2231223300110033002313131121112111251123000012120000151300211222,
  0x1414252400332333132313132121314323331333122212331223232322312235,
  0x1212353300001523152525230024000015452523000025251515153514142424,
  0x2435243400132323131313230000234313331323121225352513353312342555,
  0x2145234311251133253535331135113525252545111114112535353324342434,
  0x1434242411332333232323332135214535452343113311532323233321354465,
  0x2553435315251515154535232435244435454543141425342535353314241444,
  0x3444344400231343253323231155116335452333000045532533352334544444,
  0x2245355522433333224333433145315534553153222235452422454334443445,
  0x2434343422433333334333433145455531553353223535452243454322453535,
  0x3454555312123543354345332444246334343343242435453524454324342444,
  0x3444244412333543233333332265455522533343253525552525453334454555,
  0x4465446324452453455533433445345545553453141434532443243334344454,
  0x2434242421454353334323433535456535552343315555653143435344555565,
  0x4454445314342453354333332444344434343443142434342424243314443444,
  0x11000000433343233323233455546343533353244445533443434334544444,
  0x1111112400002222131323230000121200000014003122421333233300211222,
  0x2231223400110000132313440011003400241414113111312333233311211121,
  0x2434143412222232121222541222123412242424224132422241324222312222,
  0x3343334400211254004434440034243414241414213131412131216421213144,
  0x3444244423333242233323442323324423343434335142523343333333514252,
  0x1444345413332364134434441334243424342424334143513333435433412454,
  0x2444144422422254325444542444344414243434425142425261526442544454,
  0x11000000443454244434441434243414241414313151644454446434443454,
  0x909112408000822081308230800081208000814003122421333233300211222,
  0x2231223408090800080908440809083408090814090911310909233309091121,
  0x9091434080a080a08120854080a080a082408240a0a0a0a224132420a0a0a0a,
  0x334333440809080a080908440809080a0809081409090a0a0909216409090a0a,
  0x9092444080b080b080b080b08230844083408340b0b0b0b0b0b0b0b33514252,
  0x144434540809080b0809080b080908340809082409090b0b09090b0b09092454,
  0x9091444080a080a080b080b080a080a082408340a0a0a0a0b0b0b0b0a0a0a0a,
  0x1100000809080a0809080b0809080a0809081409090a0a09090b0b09090a0a,
  0x1111112400002222131323230000121200000014003122421333233300211222,
  0x2231223400110000132313440011003400241414113111312333233311211121,
  0x2434143412222232121222541222123412242424224132422241324222312222,
  0x3343334400211254004434440034243414241414213131412131216421213144,
  0x3444244423333242233323442323324423343434335142523343333333514252,
  0x1444345413332364134434441334243424342424334143513333435433412454,
  0x2444144422422254325444542444344414243434425142425261526442544454,
  0x11000000443454244434441434243414241414313151644454446434443454,
  0x413262235343631444345424443444003122421333233300211222
]
def hopShapes : Array Nat := #[
  0x1caf00e4700723443118018aad8935102b220150f00a66c0533061d95406c900363c01a1a00d8a202840014180090a20182000408002000000000000
]
def genWords : Array Nat := #[
  0x4408d200000000000008811a24000000008c4110236400000000189022046900000000032014408d12000000420a86881222000000114c48110234800000029a100a204689000006210543480911000000c8a62408811a400000194d080510234480002a3b1890224469a0000675410324408d900000ec8a46028811a2400000000000110036400000000000022006900000000000004400d120000000002408801a40000000000805100344800000001890224069a0000000010324400d900000000046028801a240000001040c9200364000000021180a20068900000000000044001200000000000008800224000000000005100044800000000100a400090000000000012450011400000000024089002240000000000011000048000000000002240009,
  0x445911000000000000088b1b20000000000001116348000000000000222c689000000034210445911000000008462088b1b2000000010c481116348000000021900a22c689000032107654445ad100000cea8462088b1b200001d590c48111634800003b229900a22c689000832107654485ad100010cea8462088b1b200021d590c48111634800043b229900a22c68900085274163044d8ec6000a870ec42088b5a200021d884150d1164440003c3229890222c6900008675342014458d121350ec420a8688b22202a5e1914c481116348054c33a9a100a22c689b732a61098544859610632a41096f4c8ab1ab262e951d8c48113634d3b2a5d4c1908222d688ab98675410324458d917512ec8a460288b1a2400000000000110244400000000000022046c8,
  0x222d688
]
def triWords : Array Nat := #[
  0x188b18a258848ac222360520b1182569242c250559448b0120d62822b215119602a8831446412b012918501a8028c40192340a5190498c05446418a22129180518800d344055a000e88
]
end Sparse128

namespace Sparse128
open Radix

-- One lookup table per local orbit generator. The proof checks the full input-to-output map.
def hopWidth (idx : ℕ) := field 0x55558888999999999bbbcccccc0000444666777888000334445500233301 (4*idx) 4
def hopNibbles : Array ℕ := #[
0x1000001000001000001000001000001000001000001000,
0x0,
0x7006003002005004001000007006003002005004001000,
0x7003005001006002004000007003005001006002004000,
0x7005006004003001002000007005006004003001002000,
0x3001002000003001002000003001002000003001002000,
0x0,
0x0,
0x1000001000001000001000001000001000001000001000000f00d00e00c00700500600400b00900a008003001002000,
0x1000001000001000001000001000001000001000001000000f00b00700300e00a00600200d00900500100c008004000,
0xf00d00e00c00700500600400b00900a008003001002000,
0xf00b00700300e00a00600200d00900500100c008004000,
0xf00e00b00a00d00c009008007006003002005004001000,
0x7005006004003001002000007005006004003001002000,
0x7006003002005004001000007006003002005004001000,
0x0,
0x0,
0x0,
0xf00d00e00c00b00900a008007005006004003001002000000f00d00e00c00700500600400b00900a008003001002000,
0xf00e00d00c00700600500400b00a009008003002001000000f00b00700300e00a00600200d00900500100c008004000,
0xf00b00700300e00a00600200d00900500100c008004000000f00e00b00a00d00c009008007006003002005004001000,
0x68060048040028020008000068060048040028020008000017015016014013011012010007005006004003001002000,
0x7005006004003001002000007005006004003001002000000f00e00b00a00d00c009008007006003002005004001000,
0x46044042040006004002000046044042040006004002000039031029021019011009001038030028020018010008000,
0x28020008000028020008000028020008000028020008000017015016014013011012010007005006004003001002000,
0x3001002000003001002000003001002000003001002000000f00e00b00a00d00c009008007006003002005004001000,
0x6004002000006004002000006004002000006004002000039031029021019011009001038030028020018010008000,
0xf00d00e00c00b00900a008007005006004003001002000,
0xf00e00b00a00d00c009008007006003002005004001000,
0xf00e00d00c00700600500400b00a009008003002001000,
0x0,
0x0,
0x0,
0x0,
0xf00d00e00c00b00900a008007005006004003001002000000f00d00e00c00b00900a008007005006004003001002000000f00d00e00c00700500600400b00900a008003001002000,
0xf00e00d00c00700600500400b00a009008003002001000000f00e00d00c00700600500400b00a009008003002001000000f00b00700300e00a00600200d00900500100c008004000,
0xf00e00d00c00b00a0090080070060050040030020010000f00e00d00c00b00a0090080070060050040030020010000000f00e00d00c00b00a009008007006005004003002001000,
0xf00b00700300e00a00600200d00900500100c008004000000f00b00700300e00a00600200d00900500100c008004000000f00e00b00a00d00c009008007006003002005004001000,
0x22a20a02a00a228208028008222202022002220200020000115105015005114104014004111101011001110100010000cc0c808c0880c40c008408004c04800c0080440400040000,
0x88c88888488080c80880480008c08808408000c008004000443442441440403402401400043042041040003002001000330320310300230220210200130120110100030020010000,
0x7006005004003002001000007006005004003002001000000e80e00c80c00680600480400a80a0088080028020008000017015016014013011012010007005006004003001002000,
0x68060048040028020008000068060048040028020008000017015016014013011012010007005006004003001002000000f00e00b00a00d00c009008007006003002005004001000,
0x7006003002005004001000007006003002005004001000000c60c40c20c0086084082080046044042040006004002000039031029021019011009001038030028020018010008000,
0x1000001000001000001000001000001000001000001000000e80e00c80c00680600480400a80a0088080028020008000017015016014013011012010007005006004003001002000,
0x8000008000008000008000008000008000008000008000017015016014013011012010007005006004003001002000000f00e00b00a00d00c009008007006003002005004001000,
0x1000001000001000001000001000001000001000001000000c60c40c20c0086084082080046044042040006004002000039031029021019011009001038030028020018010008000,
0x20000020000020000020000020000020000020000020000198118098018190110090010188108088008180100080000047046045044043042041040007006005004003002001000,
0x1000001000001000001000001000001000001000001000000b40a40340240b00a003002009408401400409008001000004b04a04304200b00a003002049048041040009008001000,
0x1000001000001000001000001000001000001000001000000f00d00e00c00b00900a008007005006004003001002000000f00d00e00c00b00900a008007005006004003001002000,
0x1000001000001000001000001000001000001000001000000f00e00b00a00d00c009008007006003002005004001000000f00e00b00a00d00c009008007006003002005004001000,
0x1000001000001000001000001000001000001000001000000f00e00d00c00700600500400b00a009008003002001000000f00e00d00c00700600500400b00a009008003002001000,
0x10000010000010000010000010000010000010000010000000f00e00d00c00b00a0090080070060050040030020010000f00e00d00c00b00a0090080070060050040030020010000,
0xf00d00e00c00b00900a008007005006004003001002000000f00d00e00c00b00900a008007005006004003001002000,
0xf00e00b00a00d00c009008007006003002005004001000000f00e00b00a00d00c009008007006003002005004001000,
0xf00e00d00c00700600500400b00a009008003002001000000f00e00d00c00700600500400b00a009008003002001000,
0xf00e00d00c00b00a0090080070060050040030020010000f00e00d00c00b00a0090080070060050040030020010000,
0x1000001000001000001000001000001000001000001000000f00d00e00c00b00900a008007005006004003001002000,
0x1000001000001000001000001000001000001000001000000f00e00b00a00d00c009008007006003002005004001000,
0x1000001000001000001000001000001000001000001000000f00e00d00c00700600500400b00a009008003002001000,
0x8000008000008000008000008000008000008000008000017016015014013012011010007006005004003002001000,
0x0,
0x0,
0x0,
0x0,
0x0
]
def hopBit (idx k : ℕ) := field (packedEntry genWords idx 75 >>> 27) (4*k) 4
def hopNib (idx part digit : ℕ) :=
  field (hopNibbles[idx]?.getD 0) (12*(16*part+digit)) 12
def hopPermute (idx j : ℕ) :=
  hopNib idx 0 (j%16) ||| hopNib idx 1 ((j>>>4)%16) ||| hopNib idx 2 ((j>>>8)%16)

def hopGoodNib (idx : ℕ) : Bool :=
  (List.range 3).all fun part => (List.range 16).all fun digit =>
    decide (hopNib idx part digit =
      scatter (hopBit idx) (digit <<< (4*part)) (hopWidth idx))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hopNibs_verified : (List.range 65).all hopGoodNib = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem hopSplit : (List.range 4096).all (fun (j : ℕ) =>
    decide (((j%16) <<< 0 ||| (((j>>>4)%16) <<< 4) ||| (((j>>>8)%16) <<< 8)) = j)) = true := by
  decide +kernel

theorem hopPermute_eq {idx j : ℕ} (hi : idx<65) (hj : j<4096) :
    hopPermute idx j = scatter (hopBit idx) j (hopWidth idx) := by
  have hh := List.all_eq_true.mp hopNibs_verified idx (List.mem_range.mpr hi)
  have he (k d : ℕ) (hk:k<3) (hd:d<16) :
      hopNib idx k d = scatter (hopBit idx) (d <<< (4*k)) (hopWidth idx) :=
    of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (show (List.range 3).all _ = true from hh) k (List.mem_range.mpr hk))
      d (List.mem_range.mpr hd))
  have hs := of_decide_eq_true (List.all_eq_true.mp hopSplit j (List.mem_range.mpr hj))
  unfold hopPermute
  rw [he 0 _ (by decide) (Nat.mod_lt _ (by decide)),he 1 _ (by decide) (Nat.mod_lt _ (by decide)),
      he 2 _ (by decide) (Nat.mod_lt _ (by decide)),← scatter_or,← scatter_or]
  exact congrArg (fun z => scatter (hopBit idx) z (hopWidth idx)) hs

end Sparse128

namespace Sparse128
open Radix

def hopShapeWord (s : ℕ) := packedEntry hopShapes s 21
def ngHop (s : ℕ) := field (hopShapeWord s) 7 3
def ntHop (s : ℕ) := field (hopShapeWord s) 17 4
def hopIdx (s a : ℕ) := field (hopShapeWord s) 0 7+a
def hopGen (s a : ℕ) := packedEntry genWords (hopIdx s a) 75
def hopTri (s a : ℕ) := packedEntry triWords (field (hopShapeWord s) 10 7+a) 21
def hopDigit (s a i : ℕ) := hopBit (hopIdx s a) i
def nextHop (s a j : ℕ) := scatter (hopDigit s a) j (nDigits s)
def fastNextHop (s a j : ℕ) :=
  if hopIdx s a<65 ∧ j<4096 ∧ hopWidth (hopIdx s a)=nDigits s then hopPermute (hopIdx s a) j
  else nextHop s a j
theorem fastNextHop_eq (s a j : ℕ) : fastNextHop s a j=nextHop s a j := by
  unfold fastNextHop
  split
  · rename_i h; rw [hopPermute_eq h.1 h.2.1,h.2.2]; rfl
  · rfl
def hopCode (s j : ℕ) := packedEntry hopWords (startId s+j) 8
def hopDepth (s j : ℕ) := hopCode s j >>> 4
def hopCl (s : ℕ) := colorList (shapeCode s)
def hopEquiv (s a : ℕ) := decodeSwaps (hopCl s).length (field (hopGen s a) 0 18)
def hopSigma (s a : ℕ) := decodeSwaps 3 (field (hopGen s a) 18 9)

def genHopPass (s a : ℕ) : Bool :=
  let e:=hopEquiv s a
  decide ((∀ i, (hopCl s).get i = hopSigma s a ((hopCl s).get (e i))) ∧
    (∀ k : Fin (nDigits s), hopDigit s a k.val < nDigits s) ∧
    (∀ i j : Fin (hopCl s).length, i≠j → ∀ k : Fin (nDigits s),
      position s k.val = bitIndex i.val j.val ↔
      position s (hopDigit s a k.val) = bitIndex (e i).val (e j).val))

def triHopPass (s a : ℕ) : Bool :=
  let v:=hopTri s a
  triPass (shapePattern s (v >>> 9)) (field v 0 3) (field v 3 3) (field v 6 3)

def hopGeometry (s : ℕ) :=
  (List.range (ngHop s)).all (genHopPass s) && (List.range (ntHop s)).all (triHopPass s)

def hopCheck (s j : ℕ) : Bool :=
  let tag:=hopCode s j % 16
  let tgt:=directAt s (startId s+j)
  if tag=0 then decide (tgt=some (startId s+j)) else
  if tag<8 then
    let j':=fastNextHop s (tag-1) j
    decide (tag-1<ngHop s ∧ j'<directSlots s ∧ hopDepth s j' < hopDepth s j ∧
        tgt=directAt s (startId s+j')) else
    let a:=tag-8
    let m:=hopTri s a >>> 9
    decide (a<ntHop s ∧ j &&& m = m ∧ tgt=none)

def hopValid := ∀ s<23, hopGeometry s=true ∧ ∀ j<directSlots s, hopCheck s j=true

theorem hop_scatter_comp (p f : ℕ→ℕ) (j r : ℕ) (h : ∀ i<r, f i<r) :
    scatter p (scatter f j r) r = scatter (fun i=>p (f i)) j r := by
  apply Nat.eq_of_testBit_eq; intro k; apply Bool.eq_iff_iff.mpr
  rw [test_scatter,test_scatter]
  constructor
  · rintro ⟨i,hi,hu,hv⟩
    obtain ⟨l,hl,he,hb⟩:= (test_scatter j r i).mp hv
    exact ⟨l,hl,by simpa only [he] using hu,hb⟩
  · rintro ⟨l,hl,he,hb⟩
    exact ⟨f l,h l hl,he,(test_scatter j r (f l)).mpr ⟨l,hl,rfl,hb⟩⟩

theorem X_hopGen {V : Type} [Fintype V] (w : V→ℚ) (cl : V→Fin 3) (adj : V→V→Prop)
    (s a j : ℕ) (hg : genHopPass s a=true) :
    X w cl adj (shapePattern s j) = X w cl adj (shapePattern s (nextHop s a j)) := by
  obtain ⟨hc,hd,he⟩ := of_decide_eq_true hg
  have E : ∀ k<nDigits s, bitAgree (hopEquiv s a) (position s k) (position s (hopDigit s a k)) := by
    intro k hk i l hne
    exact he i l hne ⟨k,hk⟩
  change X w cl adj ⟨hopCl s,scatter (position s) j (nDigits s)⟩ =
    X w cl adj ⟨hopCl s,scatter (position s) (scatter (hopDigit s a) j (nDigits s)) (nDigits s)⟩
  rw [hop_scatter_comp _ _ _ _ (fun i hi=>hd ⟨i,hi⟩)]
  exact isoIE w cl adj (hopEquiv s a) (hopSigma s a) hc (scatter_agree _ _ _ _ _ E) (List.Forall₂.nil)

theorem hop_up_bit (s j m k : ℕ) (h : j &&& m = m)
    (hb : (shapePattern s m).mask.testBit k=true) :
    (shapePattern s j).mask.testBit k=true := by
  change (scatter (position s) j (nDigits s)).testBit k=true
  obtain ⟨a,ha,he,hv⟩:= (test_scatter m (nDigits s) k).mp hb
  apply (test_scatter j (nDigits s) k).mpr
  refine ⟨a,ha,he,?_⟩
  have hh:=congrArg (fun z : ℕ=>z.testBit a) h
  simpa only [Nat.testBit_and,hv,Bool.and_true] using hh

theorem tri_hop_up (s a j : ℕ) (hg : triHopPass s a=true)
    (h : j &&& (hopTri s a >>> 9) = (hopTri s a >>> 9)) :
    triPass (shapePattern s j) (field (hopTri s a) 0 3) (field (hopTri s a) 3 3)
      (field (hopTri s a) 6 3)=true := by
  obtain ⟨hi,hj,hk,hij,hik,hjk,ha,hb,hc⟩:= of_decide_eq_true hg
  apply decide_eq_true
  exact ⟨hi,hj,hk,hij,hik,hjk,hop_up_bit _ _ _ _ h ha,hop_up_bit _ _ _ _ h hb,
    hop_up_bit _ _ _ _ h hc⟩

theorem X_hop_valid {V : Type} [Fintype V] (w : V→ℚ) (cl : V→Fin 3) (adj : V→V→Prop)
    (ht : ∀ u v z, adj u v→adj u z→adj v z→False)
    (v : hopValid) (s j : ℕ) (hs : s<23) (hj : j<directSlots s) :
    X w cl adj (shapePattern s j) =
      (directAt s (startId s+j)).elim 0 (fun i=>X w cl adj (decodeDense i)) := by
  obtain ⟨Hgeo,Hchecks⟩:=v s hs
  simp only [hopGeometry,Bool.and_eq_true] at Hgeo
  obtain ⟨hgens,htris⟩:=Hgeo
  suffices H : ∀ z j, hopDepth s j=z → j<directSlots s →
      X w cl adj (shapePattern s j) = (directAt s (startId s+j)).elim 0
        (fun i=>X w cl adj (decodeDense i)) from H _ _ rfl hj
  intro z; induction z using Nat.strong_induction_on with
  | h z ih =>
    intro j hdepth hj
    have hc:=Hchecks j hj
    unfold hopCheck at hc; dsimp only at hc
    split at hc
    · have h0:=of_decide_eq_true hc
      rw [h0]; change _ = X w cl adj (decodeDense (startId s+j))
      rw [decode_at s j (directRange hs hj).2]
    · split at hc
      · obtain ⟨ha,hb,hl,htg⟩ := of_decide_eq_true hc
        rw [htg,←ih _ (show _<z by omega) _ rfl hb, fastNextHop_eq]
        exact X_hopGen w cl adj _ _ _ (List.all_eq_true.mp hgens _ (List.mem_range.mpr ha))
      · obtain ⟨ha,hb,htg⟩:= of_decide_eq_true hc
        rw [htg]
        exact X_zero_triangle w cl adj ht (tri_hop_up _ _ _ (List.all_eq_true.mp htris _ (List.mem_range.mpr ha)) hb)
end Sparse128

namespace Sparse128
open Radix
def hopTile (s t : ℕ) := (List.range (min 128 (directSlots s-128*t))).all fun k => hopCheck s (128*t+k)
theorem fromHopTiles {s N : ℕ} (hm:directSlots s≤128*N) (ht:∀t : Fin N, hopTile s t.val=true)
    (j : ℕ) (hj:j<directSlots s) : hopCheck s j=true := by
  let t : Fin N := ⟨j/128,by omega⟩
  have H := List.all_eq_true.mp (ht t) (j%128) (List.mem_range.mpr (by dsimp only [t]; omega))
  have E : 128*t.val+j%128=j := by dsimp [t]; omega
  simpa only [E] using H
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH0 : hopGeometry 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH0_0 : hopTile 0 0=true := by decide +kernel
theorem allHops0 : hopGeometry 0=true ∧ ∀ j<directSlots 0, hopCheck 0 j=true := by
  refine ⟨geoH0,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH1 : hopGeometry 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH1_0 : hopTile 1 0=true := by decide +kernel
theorem allHops1 : hopGeometry 1=true ∧ ∀ j<directSlots 1, hopCheck 1 j=true := by
  refine ⟨geoH1,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH1_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH2 : hopGeometry 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH2_0 : hopTile 2 0=true := by decide +kernel
theorem allHops2 : hopGeometry 2=true ∧ ∀ j<directSlots 2, hopCheck 2 j=true := by
  refine ⟨geoH2,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH3 : hopGeometry 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH3_0 : hopTile 3 0=true := by decide +kernel
theorem allHops3 : hopGeometry 3=true ∧ ∀ j<directSlots 3, hopCheck 3 j=true := by
  refine ⟨geoH3,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH4 : hopGeometry 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH4_0 : hopTile 4 0=true := by decide +kernel
theorem allHops4 : hopGeometry 4=true ∧ ∀ j<directSlots 4, hopCheck 4 j=true := by
  refine ⟨geoH4,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH5 : hopGeometry 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH5_0 : hopTile 5 0=true := by decide +kernel
theorem allHops5 : hopGeometry 5=true ∧ ∀ j<directSlots 5, hopCheck 5 j=true := by
  refine ⟨geoH5,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH6 : hopGeometry 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH6_0 : hopTile 6 0=true := by decide +kernel
theorem allHops6 : hopGeometry 6=true ∧ ∀ j<directSlots 6, hopCheck 6 j=true := by
  refine ⟨geoH6,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH7 : hopGeometry 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH7_0 : hopTile 7 0=true := by decide +kernel
theorem allHops7 : hopGeometry 7=true ∧ ∀ j<directSlots 7, hopCheck 7 j=true := by
  refine ⟨geoH7,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH8 : hopGeometry 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH8_0 : hopTile 8 0=true := by decide +kernel
theorem allHops8 : hopGeometry 8=true ∧ ∀ j<directSlots 8, hopCheck 8 j=true := by
  refine ⟨geoH8,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH9 : hopGeometry 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH9_0 : hopTile 9 0=true := by decide +kernel
theorem allHops9 : hopGeometry 9=true ∧ ∀ j<directSlots 9, hopCheck 9 j=true := by
  refine ⟨geoH9,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH9_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH10 : hopGeometry 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH10_0 : hopTile 10 0=true := by decide +kernel
theorem allHops10 : hopGeometry 10=true ∧ ∀ j<directSlots 10, hopCheck 10 j=true := by
  refine ⟨geoH10,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH10_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH11 : hopGeometry 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH11_0 : hopTile 11 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH11_1 : hopTile 11 1=true := by decide +kernel
theorem allHops11 : hopGeometry 11=true ∧ ∀ j<directSlots 11, hopCheck 11 j=true := by
  refine ⟨geoH11,fromHopTiles (N:=2) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH11_0
  · exact tileH11_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH12 : hopGeometry 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH12_0 : hopTile 12 0=true := by decide +kernel
theorem allHops12 : hopGeometry 12=true ∧ ∀ j<directSlots 12, hopCheck 12 j=true := by
  refine ⟨geoH12,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH12_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH13 : hopGeometry 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH13_0 : hopTile 13 0=true := by decide +kernel
theorem allHops13 : hopGeometry 13=true ∧ ∀ j<directSlots 13, hopCheck 13 j=true := by
  refine ⟨geoH13,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH13_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH14 : hopGeometry 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH14_0 : hopTile 14 0=true := by decide +kernel
theorem allHops14 : hopGeometry 14=true ∧ ∀ j<directSlots 14, hopCheck 14 j=true := by
  refine ⟨geoH14,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH14_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH15 : hopGeometry 15=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH15_0 : hopTile 15 0=true := by decide +kernel
theorem allHops15 : hopGeometry 15=true ∧ ∀ j<directSlots 15, hopCheck 15 j=true := by
  refine ⟨geoH15,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH15_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH16 : hopGeometry 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_0 : hopTile 16 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_1 : hopTile 16 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_2 : hopTile 16 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_3 : hopTile 16 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_4 : hopTile 16 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_5 : hopTile 16 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_6 : hopTile 16 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_7 : hopTile 16 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_8 : hopTile 16 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_9 : hopTile 16 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_10 : hopTile 16 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_11 : hopTile 16 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_12 : hopTile 16 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_13 : hopTile 16 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_14 : hopTile 16 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_15 : hopTile 16 15=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_16 : hopTile 16 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_17 : hopTile 16 17=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_18 : hopTile 16 18=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_19 : hopTile 16 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_20 : hopTile 16 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_21 : hopTile 16 21=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_22 : hopTile 16 22=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_23 : hopTile 16 23=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_24 : hopTile 16 24=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_25 : hopTile 16 25=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_26 : hopTile 16 26=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_27 : hopTile 16 27=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_28 : hopTile 16 28=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_29 : hopTile 16 29=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_30 : hopTile 16 30=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH16_31 : hopTile 16 31=true := by decide +kernel
theorem allHops16 : hopGeometry 16=true ∧ ∀ j<directSlots 16, hopCheck 16 j=true := by
  refine ⟨geoH16,fromHopTiles (N:=32) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH16_0
  · exact tileH16_1
  · exact tileH16_2
  · exact tileH16_3
  · exact tileH16_4
  · exact tileH16_5
  · exact tileH16_6
  · exact tileH16_7
  · exact tileH16_8
  · exact tileH16_9
  · exact tileH16_10
  · exact tileH16_11
  · exact tileH16_12
  · exact tileH16_13
  · exact tileH16_14
  · exact tileH16_15
  · exact tileH16_16
  · exact tileH16_17
  · exact tileH16_18
  · exact tileH16_19
  · exact tileH16_20
  · exact tileH16_21
  · exact tileH16_22
  · exact tileH16_23
  · exact tileH16_24
  · exact tileH16_25
  · exact tileH16_26
  · exact tileH16_27
  · exact tileH16_28
  · exact tileH16_29
  · exact tileH16_30
  · exact tileH16_31
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH17 : hopGeometry 17=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_0 : hopTile 17 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_1 : hopTile 17 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_2 : hopTile 17 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_3 : hopTile 17 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_4 : hopTile 17 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_5 : hopTile 17 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_6 : hopTile 17 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_7 : hopTile 17 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_8 : hopTile 17 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_9 : hopTile 17 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_10 : hopTile 17 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_11 : hopTile 17 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_12 : hopTile 17 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_13 : hopTile 17 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_14 : hopTile 17 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH17_15 : hopTile 17 15=true := by decide +kernel
theorem allHops17 : hopGeometry 17=true ∧ ∀ j<directSlots 17, hopCheck 17 j=true := by
  refine ⟨geoH17,fromHopTiles (N:=16) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH17_0
  · exact tileH17_1
  · exact tileH17_2
  · exact tileH17_3
  · exact tileH17_4
  · exact tileH17_5
  · exact tileH17_6
  · exact tileH17_7
  · exact tileH17_8
  · exact tileH17_9
  · exact tileH17_10
  · exact tileH17_11
  · exact tileH17_12
  · exact tileH17_13
  · exact tileH17_14
  · exact tileH17_15
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH18 : hopGeometry 18=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH18_0 : hopTile 18 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH18_1 : hopTile 18 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH18_2 : hopTile 18 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH18_3 : hopTile 18 3=true := by decide +kernel
theorem allHops18 : hopGeometry 18=true ∧ ∀ j<directSlots 18, hopCheck 18 j=true := by
  refine ⟨geoH18,fromHopTiles (N:=4) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH18_0
  · exact tileH18_1
  · exact tileH18_2
  · exact tileH18_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH19 : hopGeometry 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH19_0 : hopTile 19 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH19_1 : hopTile 19 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH19_2 : hopTile 19 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH19_3 : hopTile 19 3=true := by decide +kernel
theorem allHops19 : hopGeometry 19=true ∧ ∀ j<directSlots 19, hopCheck 19 j=true := by
  refine ⟨geoH19,fromHopTiles (N:=4) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH19_0
  · exact tileH19_1
  · exact tileH19_2
  · exact tileH19_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH20 : hopGeometry 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH20_0 : hopTile 20 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH20_1 : hopTile 20 1=true := by decide +kernel
theorem allHops20 : hopGeometry 20=true ∧ ∀ j<directSlots 20, hopCheck 20 j=true := by
  refine ⟨geoH20,fromHopTiles (N:=2) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH20_0
  · exact tileH20_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH21 : hopGeometry 21=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH21_0 : hopTile 21 0=true := by decide +kernel
theorem allHops21 : hopGeometry 21=true ∧ ∀ j<directSlots 21, hopCheck 21 j=true := by
  refine ⟨geoH21,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH21_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geoH22 : hopGeometry 22=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tileH22_0 : hopTile 22 0=true := by decide +kernel
theorem allHops22 : hopGeometry 22=true ∧ ∀ j<directSlots 22, hopCheck 22 j=true := by
  refine ⟨geoH22,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH22_0
theorem verifiedHop : hopValid := by
  have H : ∀ s : Fin 23, hopGeometry s.val=true ∧ ∀ j<directSlots s.val, hopCheck s.val j=true := by
    intro s; fin_cases s
    · exact allHops0
    · exact allHops1
    · exact allHops2
    · exact allHops3
    · exact allHops4
    · exact allHops5
    · exact allHops6
    · exact allHops7
    · exact allHops8
    · exact allHops9
    · exact allHops10
    · exact allHops11
    · exact allHops12
    · exact allHops13
    · exact allHops14
    · exact allHops15
    · exact allHops16
    · exact allHops17
    · exact allHops18
    · exact allHops19
    · exact allHops20
    · exact allHops21
    · exact allHops22
  exact fun s hs=>H ⟨s,hs⟩
theorem hopCover (i : Fin 7997) : ∃ s j : ℕ, s<23 ∧ j<directSlots s ∧ i.val=startId s+j := by
  have n:=i.isLt
  by_cases h0 : i.val < 1
  · refine ⟨0,i.val-0,by decide,?_,?_⟩ <;> first | change i.val-0<1; omega | change i.val=0+(i.val-0); omega
  by_cases h1 : i.val < 2
  · refine ⟨1,i.val-1,by decide,?_,?_⟩ <;> first | change i.val-1<1; omega | change i.val=1+(i.val-1); omega
  by_cases h2 : i.val < 4
  · refine ⟨2,i.val-2,by decide,?_,?_⟩ <;> first | change i.val-2<2; omega | change i.val=2+(i.val-2); omega
  by_cases h3 : i.val < 5
  · refine ⟨3,i.val-4,by decide,?_,?_⟩ <;> first | change i.val-4<1; omega | change i.val=4+(i.val-4); omega
  by_cases h4 : i.val < 13
  · refine ⟨4,i.val-5,by decide,?_,?_⟩ <;> first | change i.val-5<8; omega | change i.val=5+(i.val-5); omega
  by_cases h5 : i.val < 17
  · refine ⟨5,i.val-13,by decide,?_,?_⟩ <;> first | change i.val-13<4; omega | change i.val=13+(i.val-13); omega
  by_cases h6 : i.val < 18
  · refine ⟨6,i.val-17,by decide,?_,?_⟩ <;> first | change i.val-17<1; omega | change i.val=17+(i.val-17); omega
  by_cases h7 : i.val < 50
  · refine ⟨7,i.val-18,by decide,?_,?_⟩ <;> first | change i.val-18<32; omega | change i.val=18+(i.val-18); omega
  by_cases h8 : i.val < 66
  · refine ⟨8,i.val-50,by decide,?_,?_⟩ <;> first | change i.val-50<16; omega | change i.val=50+(i.val-50); omega
  by_cases h9 : i.val < 74
  · refine ⟨9,i.val-66,by decide,?_,?_⟩ <;> first | change i.val-66<8; omega | change i.val=66+(i.val-66); omega
  by_cases h10 : i.val < 75
  · refine ⟨10,i.val-74,by decide,?_,?_⟩ <;> first | change i.val-74<1; omega | change i.val=74+(i.val-74); omega
  by_cases h11 : i.val < 331
  · refine ⟨11,i.val-75,by decide,?_,?_⟩ <;> first | change i.val-75<256; omega | change i.val=75+(i.val-75); omega
  by_cases h12 : i.val < 459
  · refine ⟨12,i.val-331,by decide,?_,?_⟩ <;> first | change i.val-331<128; omega | change i.val=331+(i.val-331); omega
  by_cases h13 : i.val < 523
  · refine ⟨13,i.val-459,by decide,?_,?_⟩ <;> first | change i.val-459<64; omega | change i.val=459+(i.val-459); omega
  by_cases h14 : i.val < 539
  · refine ⟨14,i.val-523,by decide,?_,?_⟩ <;> first | change i.val-523<16; omega | change i.val=523+(i.val-523); omega
  by_cases h15 : i.val < 540
  · refine ⟨15,i.val-539,by decide,?_,?_⟩ <;> first | change i.val-539<1; omega | change i.val=539+(i.val-539); omega
  by_cases h16 : i.val < 4636
  · refine ⟨16,i.val-540,by decide,?_,?_⟩ <;> first | change i.val-540<4096; omega | change i.val=540+(i.val-540); omega
  by_cases h17 : i.val < 6684
  · refine ⟨17,i.val-4636,by decide,?_,?_⟩ <;> first | change i.val-4636<2048; omega | change i.val=4636+(i.val-4636); omega
  by_cases h18 : i.val < 7196
  · refine ⟨18,i.val-6684,by decide,?_,?_⟩ <;> first | change i.val-6684<512; omega | change i.val=6684+(i.val-6684); omega
  by_cases h19 : i.val < 7708
  · refine ⟨19,i.val-7196,by decide,?_,?_⟩ <;> first | change i.val-7196<512; omega | change i.val=7196+(i.val-7196); omega
  by_cases h20 : i.val < 7964
  · refine ⟨20,i.val-7708,by decide,?_,?_⟩ <;> first | change i.val-7708<256; omega | change i.val=7708+(i.val-7708); omega
  by_cases h21 : i.val < 7996
  · refine ⟨21,i.val-7964,by decide,?_,?_⟩ <;> first | change i.val-7964<32; omega | change i.val=7964+(i.val-7964); omega
  refine ⟨22,i.val-7996,by decide,?_,?_⟩ <;> first | change i.val-7996<1; omega | change i.val=7996+(i.val-7996); omega
def hopSemanticValid := ∀ {V : Type} [Fintype V] (w : V→ℚ) (c : V→Fin 3) (adj : V→V→Prop),
  (∀u v, adj u v→c u≠c v) → (∀u v z, adj u v→adj u z→adj v z→False) →
  ∀ i:Fin 7997, X w c adj (decodeDense i.val) = (directCanon i.val).elim 0 (fun k=>X w c adj (decodeDense k))

theorem verifiedHopSemantic : hopSemanticValid := by
  intro V _ w c adj _hp ht i
  obtain ⟨s,j,hs,hj,he⟩:=hopCover i
  have hd : denseShape (startId s+j)=s := (directRange hs hj).2
  have hk : directCanon (startId s+j)=directAt s (startId s+j) := by
    rfl
  rw [he,decode_at s j hd,hk]
  exact X_hop_valid w c adj ht verifiedHop s j hs hj
theorem verifiedDirect : directValid := by
  intro i V _ w c adj hp ht
  exact verifiedHopSemantic w c adj hp ht i

end Sparse128

namespace Sparse128.Radix
open Sparse128

def directFn (s i : ℕ) := directAt s (startId s+i)
def routeOk (g s : ℕ) :=
 let rs:=rec2 (filteredBlock g s) s
 let out:=blockE g s
 rs.all good && decide (foldBound rs < radixHalf) && allIdx out &&
   decide (mass (outList out) < radixHalf) &&
   decide (binEval (putDigit (directFn s)) 0 (foldCode rs) (nDigits s) = outZ out)

theorem directFn_val {V : Type} [Fintype V] (w : V→ℚ) (c : V→Fin 3) (adj : V→V→Prop)
    (hp : ∀u v, adj u v → c u≠c v) (ht : ∀u v t, adj u v→adj u t→adj v t→False)
    (s j : ℕ) (hs : s<23) (hj : j<2^nDigits s) :
    X w c adj (shapePattern s j) = (directFn s j).elim 0 (fun i=>X w c adj (decodeDense i)) := by
  obtain ⟨hb,hh⟩:=directRange hs (show j<directSlots s from hj)
  have he:=X_directCanon_of_check w c adj hp ht (startId s+j) (verifiedDirect ⟨_,hb⟩)
  change denseShape (startId s+j)=s at hh
  have hf : directCanon (startId s+j)=directFn s j := rfl
  simpa only [hf,decode_at _ _ hh] using he

theorem routeOk_sound (g s : ℕ) (hg : g<32) (hs : s<23) (hok : routeOk g s=true) :
    PieceSound g s := by
 intro V _ w c adj hp ht
 simp only [routeOk,rec2_eq,Bool.and_eq_true,decide_eq_true_eq] at hok
 obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,he⟩:=hok
 let rs:=rawRecords (filteredBlock g s) s
 let e:=rs.flatMap recordGhost
 have hm : mass e < radixHalf := by change mass (rs.flatMap _) < _; simpa only [foldBound_eq] using h1
 have hc : code radixBase (routed (directFn s) e) = code radixBase (outList (blockE g s)) := by
   rw [←code_out,←he,foldCode_eq,binEval_routed _ _ _ hm (raw_all_bound _ _)]
 have hsem := val_eq_of_code_eq (fun j => X w c adj (decodeDense j))
      ((mass_routed _ _).trans_lt hm) h3 hc
 rw [←val_out _ _ h2,←hsem,val_routed,←filteredInputs g s hg,←raw_all_val w c adj hp _ s h0]
 unfold linVal
 apply congrArg List.sum
 apply List.map_congr_left
 intro p hp'
 exact congrArg (((p.2:ℚ)* ·)) (directFn_val w c adj hp ht s p.1 hs (raw_all_bound _ _ p hp')).symm

end Sparse128.Radix

namespace Sparse128.Radix
open Sparse128

def mFn (s j : ℕ) : Option ℕ :=
  let k := packedEntry canonSelectors (startId s+j) 9
  if k=511 then none else some k

def mKey (i : ℕ) := packedEntry canonSelectors i 9
def mDict (j : ℕ) := packedEntry directTargets j 13
def mCheck (e : Lin ℕ) := e.all (fun p=>decide (mDict (mKey p.1)=p.1))
def mOut (e : Lin ℕ) := e.map (fun p=>(mKey p.1,p.2))
def mZ (e : Lin ℕ) : ℤ := (e.map (fun p : ℕ × ℤ => Int.shiftLeft p.2 (64*mKey p.1))).sum

theorem mFact (s j : ℕ) : (mFn s j).map mDict = directFn s j := by
  simp only [mFn,directFn,directAt]
  split <;> rfl

theorem mOut_val (Y : ℕ→ℚ) (e : Lin ℕ) (he : mCheck e=true) :
    linVal (fun i=>Y (mDict i)) (mOut e)=linVal Y e := by
 induction e with
 | nil => rfl
 | cons p t ih =>
   obtain ⟨h,h'⟩ := (show mDict (mKey p.1)=p.1 ∧ mCheck t=true by
      simpa only [mCheck,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] using he)
   simp only [mOut,List.map_cons,linVal_cons,h] at ih ⊢
   rw [ih h']

theorem mOut_mass (e : Lin ℕ) : mass (mOut e)=mass e := by
 induction e with
 | nil => rfl
 | cons p t ih => simp only [mOut,List.map_cons,mass] at ih ⊢; rw [ih]

theorem mOut_code (e : Lin ℕ) : mZ e=code radixBase (mOut e) := by
 induction e with
 | nil => rfl
 | cons p t ih =>
   simp only [mOut,mZ,List.map_cons,List.sum_cons,code] at ih ⊢
   rw [ih]
   apply congrArg (· + _)
   change (p.2 <<< (64*mKey p.1 : ℕ) : ℤ) = _
   rw [Int.shiftLeft_eq,radixBase,radixWidth,pow_mul]

def mRouteOk (g s : ℕ) :=
 let rs:=rec2 (filteredBlock g s) s
 let out:=blockE g s
 let e:=outList out
 rs.all good && decide (foldBound rs<radixHalf) && allIdx out &&
   decide (mass e<radixHalf) && mCheck e &&
   decide (binEval (putDigit (mFn s)) 0 (foldCode rs) (nDigits s)=mZ e)

theorem mRouteOk_sound (g s : ℕ) (hg : g<32) (hs : s<23) (hok : mRouteOk g s=true) :
    PieceSound g s := by
 intro V _ w c adj hp ht
 simp only [mRouteOk,rec2_eq,Bool.and_eq_true,decide_eq_true_eq] at hok
 obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,hk⟩,he⟩:=hok
 let rs:=rawRecords (filteredBlock g s) s
 let t:=rs.flatMap recordGhost
 have hm : mass t < radixHalf := by change mass (rs.flatMap _) < _; simpa only [foldBound_eq] using h1
 have hmo : mass (mOut (outList (blockE g s)))<radixHalf := (mOut_mass _).trans_lt h3
 have hc : code radixBase (routed (mFn s) t) = code radixBase (mOut (outList (blockE g s))) := by
   rw [←mOut_code,←he,foldCode_eq,binEval_routed _ _ _ hm (raw_all_bound _ _)]
 let Y := fun j=> X w c adj (decodeDense j)
 have hsem := val_eq_of_code_eq (fun j=>Y (mDict j)) ((mass_routed _ _).trans_lt hm) hmo hc
 rw [←val_out _ _ h2,←mOut_val Y _ hk,←hsem,val_routed,←filteredInputs g s hg,←raw_all_val w c adj hp _ s h0]
 unfold linVal
 apply congrArg List.sum
 apply List.map_congr_left
 intro p hp'
 apply congrArg (((p.2:ℚ)* ·))
 have hd:=directFn_val w c adj hp ht s p.1 hs (raw_all_bound _ _ p hp')
 rw [←mFact] at hd
 cases hh:mFn s p.1 <;> simpa only [hh,Option.map_none,Option.map_some,Option.elim_none,Option.elim_some] using hd.symm

end Sparse128.Radix

namespace Sparse128
open Radix

end Sparse128

namespace Sparse128.Radix
open Sparse128
end Sparse128.Radix

/- # Exact graph certificate assembly for the existing H2 statement

Each packet is independently derived from the typed rows and compared in the Lean kernel against its signed endpoint. The 12-by-23 cover accounts for every row and every feasible colour multiplicity; empty blocks use the structurally proved zero relation. -/
namespace Sparse128.Radix
open Sparse128

def routePiece (g s : ℕ) (h : g<32 ∧ s<23) (c : mRouteOk g s=true) : PacketProof :=
 ⟨(g,s),mRouteOk_sound g s h.1 h.2 c⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece0 := routePiece 0 0 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece1 := routePiece 0 1 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece2 := routePiece 0 2 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece3 := routePiece 0 3 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece4 := routePiece 0 4 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece5 := routePiece 0 5 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece6 := routePiece 0 6 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece7 := routePiece 0 7 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece8 := routePiece 0 8 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece9 := routePiece 0 9 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece10 := routePiece 0 11 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece11 := routePiece 0 12 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece12 := routePiece 0 13 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece13 := routePiece 1 7 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece14 := routePiece 1 8 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece15 := routePiece 1 9 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece16 := routePiece 1 11 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece17 := routePiece 1 12 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece18 := routePiece 1 13 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece19 := routePiece 1 14 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece20 := routePiece 1 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece21 := routePiece 1 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece22 := routePiece 2 2 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece23 := routePiece 2 7 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece24 := routePiece 2 11 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece25 := routePiece 2 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece26 := routePiece 2 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece27 := routePiece 3 11 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece28 := routePiece 3 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece29 := routePiece 3 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece30 := routePiece 4 5 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece31 := routePiece 4 7 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece32 := routePiece 4 8 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece33 := routePiece 4 9 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece34 := routePiece 4 11 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece35 := routePiece 4 12 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece36 := routePiece 4 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece37 := routePiece 4 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece38 := routePiece 4 18 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece39 := routePiece 5 3 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece40 := routePiece 5 7 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece41 := routePiece 5 8 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece42 := routePiece 5 9 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece43 := routePiece 5 11 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece44 := routePiece 5 12 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece45 := routePiece 5 13 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece46 := routePiece 5 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece47 := routePiece 5 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece48 := routePiece 5 18 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece49 := routePiece 5 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece50 := routePiece 6 2 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece51 := routePiece 6 4 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece52 := routePiece 6 7 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece53 := routePiece 6 11 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece54 := routePiece 6 12 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece55 := routePiece 6 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece56 := routePiece 6 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece57 := routePiece 6 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece58 := routePiece 7 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece59 := routePiece 7 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece60 := routePiece 7 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece61 := routePiece 8 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece62 := routePiece 8 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece63 := routePiece 8 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece64 := routePiece 9 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece65 := routePiece 9 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece66 := routePiece 9 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece67 := routePiece 10 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece68 := routePiece 10 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece69 := routePiece 10 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece70 := routePiece 11 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece71 := routePiece 11 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece72 := routePiece 11 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece73 := routePiece 12 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece74 := routePiece 12 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece75 := routePiece 12 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece76 := routePiece 13 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece77 := routePiece 13 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece78 := routePiece 13 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece79 := routePiece 14 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece80 := routePiece 14 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece81 := routePiece 14 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece82 := routePiece 15 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece83 := routePiece 15 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece84 := routePiece 15 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece85 := routePiece 16 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece86 := routePiece 16 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece87 := routePiece 16 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece88 := routePiece 17 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece89 := routePiece 17 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece90 := routePiece 17 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece91 := routePiece 18 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece92 := routePiece 18 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece93 := routePiece 18 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece94 := routePiece 19 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece95 := routePiece 19 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece96 := routePiece 19 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece97 := routePiece 20 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece98 := routePiece 20 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece99 := routePiece 20 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece100 := routePiece 21 11 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece101 := routePiece 21 12 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece102 := routePiece 21 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece103 := routePiece 21 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece104 := routePiece 21 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece105 := routePiece 22 4 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece106 := routePiece 22 7 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece107 := routePiece 22 11 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece108 := routePiece 22 12 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece109 := routePiece 22 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece110 := routePiece 22 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece111 := routePiece 22 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece112 := routePiece 23 2 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece113 := routePiece 23 4 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece114 := routePiece 23 7 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece115 := routePiece 23 8 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece116 := routePiece 23 11 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece117 := routePiece 23 12 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece118 := routePiece 23 13 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece119 := routePiece 23 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece120 := routePiece 23 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece121 := routePiece 23 18 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece122 := routePiece 23 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece123 := routePiece 23 20 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece124 := routePiece 24 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece125 := routePiece 24 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece126 := routePiece 24 18 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece127 := routePiece 24 20 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece128 := routePiece 25 11 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece129 := routePiece 25 13 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece130 := routePiece 25 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece131 := routePiece 25 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece132 := routePiece 25 18 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece133 := routePiece 25 20 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece134 := routePiece 26 5 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece135 := routePiece 26 7 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece136 := routePiece 26 8 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece137 := routePiece 26 9 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece138 := routePiece 26 11 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece139 := routePiece 26 12 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece140 := routePiece 26 13 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece141 := routePiece 26 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece142 := routePiece 26 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece143 := routePiece 26 18 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece144 := routePiece 26 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece145 := routePiece 26 20 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece146 := routePiece 27 3 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece147 := routePiece 27 5 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece148 := routePiece 27 6 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece149 := routePiece 27 7 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece150 := routePiece 27 8 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece151 := routePiece 27 9 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece152 := routePiece 27 10 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece153 := routePiece 27 11 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece154 := routePiece 27 12 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece155 := routePiece 27 13 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece156 := routePiece 27 14 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece157 := routePiece 27 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece158 := routePiece 27 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece159 := routePiece 27 18 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece160 := routePiece 27 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece161 := routePiece 27 20 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece162 := routePiece 27 21 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece163 := routePiece 28 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece164 := routePiece 28 18 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece165 := routePiece 28 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece166 := routePiece 28 20 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece167 := routePiece 28 21 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece168 := routePiece 29 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece169 := routePiece 29 18 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece170 := routePiece 29 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece171 := routePiece 29 20 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece172 := routePiece 29 21 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece173 := routePiece 30 5 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece174 := routePiece 30 7 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece175 := routePiece 30 8 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece176 := routePiece 30 9 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece177 := routePiece 30 11 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece178 := routePiece 30 12 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece179 := routePiece 30 13 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece180 := routePiece 30 14 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece181 := routePiece 30 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece182 := routePiece 30 18 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece183 := routePiece 30 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece184 := routePiece 30 20 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece185 := routePiece 30 21 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece186 := routePiece 31 5 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece187 := routePiece 31 7 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece188 := routePiece 31 8 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece189 := routePiece 31 9 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece190 := routePiece 31 11 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece191 := routePiece 31 12 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece192 := routePiece 31 13 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece193 := routePiece 31 14 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece194 := routePiece 31 16 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece195 := routePiece 31 17 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece196 := routePiece 31 18 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece197 := routePiece 31 19 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece198 := routePiece 31 20 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piece199 := routePiece 31 21 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def allPieces : List PacketProof := [
piece0,
piece1,
piece2,
piece3,
piece4,
piece5,
piece6,
piece7,
piece8,
piece9,
piece10,
piece11,
piece12,
piece13,
piece14,
piece15,
piece16,
piece17,
piece18,
piece19,
piece20,
piece21,
piece22,
piece23,
piece24,
piece25,
piece26,
piece27,
piece28,
piece29,
piece30,
piece31,
piece32,
piece33,
piece34,
piece35,
piece36,
piece37,
piece38,
piece39,
piece40,
piece41,
piece42,
piece43,
piece44,
piece45,
piece46,
piece47,
piece48,
piece49,
piece50,
piece51,
piece52,
piece53,
piece54,
piece55,
piece56,
piece57,
piece58,
piece59,
piece60,
piece61,
piece62,
piece63,
piece64,
piece65,
piece66,
piece67,
piece68,
piece69,
piece70,
piece71,
piece72,
piece73,
piece74,
piece75,
piece76,
piece77,
piece78,
piece79,
piece80,
piece81,
piece82,
piece83,
piece84,
piece85,
piece86,
piece87,
piece88,
piece89,
piece90,
piece91,
piece92,
piece93,
piece94,
piece95,
piece96,
piece97,
piece98,
piece99,
piece100,
piece101,
piece102,
piece103,
piece104,
piece105,
piece106,
piece107,
piece108,
piece109,
piece110,
piece111,
piece112,
piece113,
piece114,
piece115,
piece116,
piece117,
piece118,
piece119,
piece120,
piece121,
piece122,
piece123,
piece124,
piece125,
piece126,
piece127,
piece128,
piece129,
piece130,
piece131,
piece132,
piece133,
piece134,
piece135,
piece136,
piece137,
piece138,
piece139,
piece140,
piece141,
piece142,
piece143,
piece144,
piece145,
piece146,
piece147,
piece148,
piece149,
piece150,
piece151,
piece152,
piece153,
piece154,
piece155,
piece156,
piece157,
piece158,
piece159,
piece160,
piece161,
piece162,
piece163,
piece164,
piece165,
piece166,
piece167,
piece168,
piece169,
piece170,
piece171,
piece172,
piece173,
piece174,
piece175,
piece176,
piece177,
piece178,
piece179,
piece180,
piece181,
piece182,
piece183,
piece184,
piece185,
piece186,
piece187,
piece188,
piece189,
piece190,
piece191,
piece192,
piece193,
piece194,
piece195,
piece196,
piece197,
piece198,
piece199]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pieces_cover : Covers allPieces := by
  intro g; fin_cases g <;> decide +kernel
end Sparse128.Radix

/-- The noncovering-pair H2 case of the Erdős sparse-half reduction. -/
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1.H2 :=
  Sparse128.Radix.exact_H2_of_cover _ Sparse128.Radix.pieces_cover
