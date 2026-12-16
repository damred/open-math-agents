import OMAStatements.S_mo_356663

/-!
Chen's converse fails. The strategy using a Schur space with AP but without BAP
was pointed out by Logic61 in Left to Solve note 1221614, citing Figiel, Johnson
and Pełczyński, Some approximation properties of Banach spaces and Banach lattices.
We construct such a space directly. A deterministic signed Walsh system
gives a trace obstruction of Enflo/Davie type, which we impose on finite blocks
with one common layer. No existence theorem for a pathological space is assumed.
-/
-- Credit: @damred
-- uses note #1221614

namespace ChenWitness

noncomputable section

/- The 16 Walsh characters and 34 row masks. The two tiny integer
   computations here are checked by the kernel. Different masks disagree
   in 1 to 4 places, so two columns of differently masked matrices have
   normalised correlation at most 7/8 in absolute value. -/
section

open Finset Filter
open scoped Topology

def av {A : Type} [Fintype A] (f : A → ℝ) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a, f a

section
variable {A B : Type} [Fintype A] [Fintype B]

lemma av_congr {f g : A → ℝ} (eq : ∀ i, f i = g i) : av f = av g :=
  congrArg av (funext eq)

lemma av_const [Nonempty A] (x : ℝ) : av (fun _ : A => x) = x := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [av, hn]

lemma av_bound [Nonempty A] {f : A → ℝ} {M : ℝ} (h : ∀ a, |f a| ≤ M) :
    |av f| ≤ M := by
  calc
    _ = (Fintype.card A : ℝ)⁻¹ * |∑ a, f a| := by
      simp only [av, abs_mul, abs_of_nonneg (show 0 ≤ (Fintype.card A : ℝ)⁻¹ by positivity)]
    _ ≤ av (fun _ : A => M) := mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => h i))) (by positivity)
    _ = _ := av_const _

lemma av_mul (f : A → ℝ) (x : ℝ) : av (fun a => f a * x) = av f * x := by
  simp only [av, ← sum_mul, mul_assoc]

lemma av_mul' (f : A → ℝ) (x : ℝ) : av (fun a => x * f a) = x * av f := by
  simp only [av, ← mul_sum]; ring

lemma av_sub (f g : A → ℝ) : av (fun a => f a - g a) = av f - av g := by
  simp only [av,sum_sub_distrib,mul_sub]

lemma av_swap (f : A → B → ℝ) :
    av (fun a => av (f a)) = av (fun b => av (fun a => f a b)) := by
  simp only [av, ← mul_sum]
  rw [sum_comm]
  ring

lemma av_prod (f : A × B → ℝ) :
    av f = av (fun a => av (fun b => f (a,b))) := by
  simp only [av, Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type, ← mul_sum]
  rw [mul_inv];ring

lemma av_prod_mul (f : A → ℝ) (g : B → ℝ) :
    av (fun x : A × B => f x.1 * g x.2) = av f * av g := by
  rw [av_prod]; simp only [av_mul', av_mul]

end

abbrev D := Fin 16
abbrev Tag := Option D × Bool

def signI (b : Bool) : ℤ := if b then -1 else 1

def chiI (i x : D) : ℤ :=
  let v := i.val &&& x.val
  signI (v.testBit 0 ^^ v.testBit 1 ^^ v.testBit 2 ^^ v.testBit 3)

def base (i x : D) : ℝ := chiI i x

lemma signI_abs (b) : |(signI b : ℝ)| = 1 := by cases b <;> norm_num [signI]

lemma base_abs (i x) : |base i x| = 1 := signI_abs _

lemma base_comm (i x : D) : base i x = base x i := by
  unfold base chiI
  rw [Nat.and_comm]

set_option maxHeartbeats 800000 in
lemma orthD (i j : D) :
    av (fun x => base i x * base j x) = if i = j then 1 else 0 := by
  have h : ∀ i j : D, ∑ x, chiI i x * chiI j x = if i = j then (16 : ℤ) else 0 := by
    decide +kernel
  have h' := congrArg (Int.cast : ℤ → ℝ) (h i j)
  simp only [Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_ofNat, Int.cast_zero] at h'
  rw [av]
  unfold base
  rw [h']
  simp [D]

def maskB (t : Tag) (i : D) : Bool :=
  ((match t.1 with
    | some j => i == j
    | none => (i == 1 || i == 2)) ^^ (t.2 && i == 0))

def mask (t : Tag) (i : D) : ℝ := signI (maskB t i)

lemma mask_abs (t i) : |mask t i| = 1 := signI_abs _

def signed (t : Tag) (i x : D) : ℝ := mask t i * base i x

lemma signed_abs (t i x) : |signed t i x| = 1 := by
  rw [signed, abs_mul, mask_abs, base_abs, one_mul]

lemma av_signed (t s : Tag) (i j : D) :
    av (fun x => signed t i x * signed s j x) =
      if i = j then mask t i * mask s j else 0 := by
  calc
    _ = av (fun x => (mask t i * mask s j) * (base i x * base j x)) := by
      apply av_congr; intro x; unfold signed;ring
    _ = _ := by rw [av_mul',orthD]; split <;> simp

set_option maxHeartbeats 800000 in
lemma disagreement : ∀ t s : Tag, t ≠ s →
    let a := (univ.filter fun i => maskB t i ≠ maskB s i).card
    0 < a ∧ a ≤ 4 := by
  decide +kernel

lemma signed_mix (t s : Tag) (x y : D) (hne : t ≠ s) :
    |av (fun i => signed t i x * signed s i y)| ≤ 7/8 := by
  let A := univ.filter (fun i => maskB t i ≠ maskB s i)
  have hc : 0 < A.card ∧ A.card ≤ 4 := disagreement t s hne
  let z := fun i : D => base x i * base y i
  have he : av (fun i => signed t i x * signed s i y) =
      av z - (1/8) * ∑ i ∈ A, z i := by
    have hm (i : D) : signed t i x * signed s i y =
        z i - (if maskB t i ≠ maskB s i then 2 * z i else 0) := by
      unfold signed mask z
      rw [base_comm i x,base_comm i y]
      cases maskB t i <;> cases maskB s i <;> norm_num [signI] <;> ring
    simp only [av, hm, sum_sub_distrib, ← sum_filter, ← mul_sum, A, D, Fintype.card_fin]
    norm_num
    ring
  rw [he]
  change |av (fun i => base x i * base y i) - _| ≤ _
  rw [orthD]
  by_cases e : x = y
  · subst y
    have haz (i) : z i = 1 := by
      have := congrArg (· ^ 2) (base_abs x i)
      simpa [sq_abs, pow_two,z] using this
    simp [haz]
    have hl : (1:ℝ) ≤ A.card := by exact_mod_cast hc.1
    have hu : (A.card:ℝ) ≤ 4 := by exact_mod_cast hc.2
    rw [abs_le]
    constructor <;> linarith
  · have hb : |∑ i ∈ A, z i| ≤ 4 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa [z,abs_mul,base_abs] using (show (A.card : ℝ) ≤ 4 by exact_mod_cast hc.2)
    rw [if_neg e,zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/8)]
    linarith

lemma signed_same (t : Tag) (x y : D) :
    av (fun i => signed t i x * signed t i y) = if x=y then 1 else 0 := by
  rw [← orthD x y]
  apply av_congr
  intro i
  have hm : mask t i * mask t i = 1 := by
    have := congrArg (· ^ 2) (mask_abs t i)
    simpa [sq_abs,pow_two] using this
  rw [signed,signed,base_comm i x, base_comm i y, mul_mul_mul_comm,hm,one_mul]

end

/- Tensor the masked matrices n times, using the same tag on every
   factor. This turns the uniform gap into exponential decay. -/
section
open Finset Filter
open scoped Topology

def I : ℕ → Type
  | 0 => Unit
  | n+1 => I n × D

instance iF : ∀ n : ℕ, Fintype (I n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := iF n; inferInstanceAs (Fintype (I n × D))

instance iN : ∀ n : ℕ, Nonempty (I n)
  | 0 => ⟨()⟩
  | n+1 => (iN n).elim fun i => ⟨(i,0)⟩

def M : (n : ℕ) → Tag → I n → I n → ℝ
  | 0, _, _, _ => 1
  | n+1, t, i, x =>
    let i' : I n × D := i
    let x' : I n × D := x
    M n t i'.1 x'.1 * signed t i'.2 x'.2

lemma M_succ (n) (t) (i x : I n) (j y : D) :
    M (n+1) t (i,j) (x,y) = M n t i x * signed t j y := rfl

lemma abs_M (n t) (i x : I n) : |M n t i x| = 1 := by
  induction n with
  | zero => rw [M,abs_one]
  | succ n ih =>
    change I n × D at i x
    obtain ⟨i,j⟩ := i
    obtain ⟨x,y⟩ := x
    rw [M_succ,abs_mul,ih,signed_abs,one_mul]

lemma av_Mrow (n t s) (i j : I n) (hne : i ≠ j) :
    av (fun x => M n t i x * M n s j x) = 0 := by
  induction n with
  | zero => exact (hne (Subsingleton.elim (α := Unit) i j)).elim
  | succ n ih =>
    change I n × D at i j
    obtain ⟨i,k⟩ := i
    obtain ⟨j,l⟩ := j
    change av (fun x : I n × D => M (n+1) t (i,k) (x.1,x.2) * M (n+1) s (j,l) (x.1,x.2)) = 0
    simp only [M_succ]
    simp_rw [mul_mul_mul_comm (M n t i _) (signed t k _) (M n s j _) (signed s l _)]
    rw [av_prod]; simp only [av_mul',av_mul]
    rw [ av_signed]
    by_cases h : i = j
    · have h' : k ≠ l := fun e => hne (Prod.ext h e)
      rw [if_neg h',mul_zero]
    · rw [ih _ _ h,zero_mul]

open scoped Classical
lemma av_Mcol (n t) (x y : I n) :
    av (fun i => M n t i x * M n t i y) = if x=y then 1 else 0 := by
  classical
  induction n with
  | zero =>
    have e : x = y := Subsingleton.elim (α := Unit) x y
    rw [if_pos e]
    simp only [M,one_mul,av_const]
  | succ n ih =>
    change I n × D at x y
    obtain ⟨x,k⟩ := x
    obtain ⟨y,l⟩ := y
    change av (fun i : I n × D => M (n+1) t (i.1,i.2) (x,k) * M (n+1) t (i.1,i.2) (y,l)) = _
    simp only [M_succ]
    simp_rw [mul_mul_mul_comm (M n t _ x) (signed t _ k) (M n t _ y) (signed t _ l)]
    rw [av_prod]; simp only [av_mul',av_mul]
    have e : ((x,k) : I (n+1)) = (y,l) ↔ x=y ∧ k=l := by
      exact ⟨fun h => Prod.mk.inj h, fun h => Prod.ext h.1 h.2⟩
    rw [signed_same, ih]
    split_ifs <;> norm_num
    all_goals tauto

lemma av_Mmix (n t s) (x y : I n) (hne : t ≠ s) :
    |av (fun i => M n t i x * M n s i y)| ≤ (7/8:ℝ)^n := by
  induction n with
  | zero => simp only [M,one_mul,av_const,abs_one,pow_zero,le_refl]
  | succ n ih =>
    change I n × D at x y
    obtain ⟨x,k⟩ := x
    obtain ⟨y,l⟩ := y
    change |av (fun i : I n × D => M (n+1) t (i.1,i.2) (x,k) * M (n+1) s (i.1,i.2) (y,l))| ≤ _
    simp only [M_succ]
    simp_rw [mul_mul_mul_comm (M n t _ x) (signed t _ k) (M n s _ y) (signed s _ l)]
    rw [av_prod]; simp only [av_mul',av_mul]
    rw [abs_mul,pow_succ]
    exact mul_le_mul (ih _ _) (signed_mix _ _ _ _ hne) (abs_nonneg _) (by positivity)

end

/- Col n carries simultaneous orthogonal copies of the rows of
   levels n and n+1. The extra Boolean both switches a mask bit in
   each copy and contributes an overall sign to the second copy. -/
section
open Finset Filter
open scoped Topology Classical

abbrev Col (n : ℕ) := I n × D × Bool

def L (n : ℕ) (i : I n) (x : Col n) : ℝ := M n (some x.2.1, x.2.2) i x.1

def R (n : ℕ) (i : I (n+1)) (x : Col n) : ℝ :=
  let j : I n × D := i
  M n (none, x.2.2) j.1 x.1 * (base j.2 x.2.1 * (signI x.2.2 : ℝ))

lemma L_abs (n i x) : |L n i x| = 1 := abs_M _ _ _ _

lemma R_abs (n i x) : |R n i x| = 1 := by
  simp only [R,abs_mul,abs_M,base_abs,signI_abs,one_mul]

lemma av_col (n : ℕ) (f : Col n → ℝ) :
    av f = av (fun k : D × Bool => av (fun x : I n => f (x,k))) := by
  rw [av_prod, av_swap (fun x (k : D × Bool) => f (x,k))]

lemma orthL (n) (i j : I n) :
    av (fun x => L n i x * L n j x) = if i=j then 1 else 0 := by
  by_cases e : i = j
  · subst j
    rw [if_pos rfl]
    have h (x) : L n i x * L n i x = 1 := by
      rw [← sq,←sq_abs,L_abs,one_pow]
    simp only [h,av_const]
  · rw [if_neg e,av_col]
    simp only [L,av_Mrow n _ _ i j e,av_const]

lemma orthR (n) (i j : I (n+1)) :
    av (fun x => R n i x * R n j x) = if i=j then 1 else 0 := by
  change I n × D at i j
  obtain ⟨i,k⟩ := i
  obtain ⟨j,l⟩ := j
  have he : (((i,k) : I (n+1)) = (j,l)) ↔ i=j ∧ k=l := by exact ⟨fun h => Prod.mk.inj h, fun h => Prod.ext h.1 h.2⟩
  rw [av_col]
  simp only [R]
  simp_rw [mul_mul_mul_comm (M n _ i _) (_ * _) (M n _ j _) (_ * _), av_mul]
  by_cases e : i = j
  · subst j
    have H (t x) : M n t i x * M n t i x = 1 := by
      rw [← sq,←sq_abs,abs_M,one_pow]
    have G (a b : ℝ) (v) : a * (signI v : ℝ) * (b * signI v) = a*b := by
      cases v <;> norm_num [signI]
    simp only [H,av_const,one_mul,G]
    rw [av_prod]
    simp only [av_const,orthD]
    split_ifs <;> first | rfl | exfalso; tauto
  · simp only [av_Mrow n _ _ i j e, zero_mul,av_const]
    split <;> first | rfl | exfalso; tauto

lemma sense (n) (i x : I n) (k : D) :
    M n (some k,true) i x * M n (none,true) i x =
    M n (some k,false) i x * M n (none,false) i x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change I n × D at i x
    obtain ⟨i,j⟩ := i
    obtain ⟨x,y⟩ := x
    simp only [M_succ]
    rw [mul_mul_mul_comm,ih]
    conv_rhs => rw [mul_mul_mul_comm]
    congr 1
    unfold signed mask maskB
    by_cases h : j=0
    · subst j;cases e : (0 : D)==k <;> norm_num [e,signI]
    · simp [show (j == 0) = false by simpa using h]

lemma orthLR (n) (i : I n) (j : I (n+1)) :
    av (fun x => L n i x * R n j x) = 0 := by
  change I n × D at j
  obtain ⟨j,l⟩ := j
  by_cases e : i = j
  · subst j
    rw [av_prod]
    have h (x : I n) (k : D) : av (fun v => L n i (x,k,v) * R n (i,l) (x,k,v)) = 0 := by
      unfold L R
      simp only [av,Fintype.sum_bool,signI, if_false,if_true, Bool.false_eq_true, Int.cast_neg,
        Int.cast_one]
      linear_combination ((Fintype.card Bool:ℝ)⁻¹*(base l k)* -1) * (sense n i x k)
    simp_rw [av_prod (fun p : D × Bool => L n i (_, p) * R n (i,l) (_, p))]
    simp only [h,av_const]
  · rw [av_col]
    simp only [L,R,←mul_assoc]
    simp_rw [mul_assoc (M n _ i _ * M n _ j _) _ _,av_mul,av_Mrow n _ _ i j e, zero_mul,
      av_const]

end

/- The two column Gram matrices agree up to O((7/8)^n), and the
   cross terms between consecutive levels are small as well. -/
section
open Finset Filter
open scoped Topology Classical

def r0 : ℝ := 7/8

lemma r0pos : 0 < r0 := by norm_num [r0]

lemma r0lt : r0 < 1 := by norm_num [r0]

lemma gramR (n : ℕ) (x y : Col n) :
    av (fun i => R n i x * R n i y) =
      av (fun i => M n (none,x.2.2) i x.1 * M n (none,y.2.2) i y.1) *
      ((if x.2.1=y.2.1 then (1:ℝ) else 0) * (signI x.2.2 * (signI y.2.2 : ℝ))) := by
  change av (fun i : I n × D => R n i x * R n i y) = _
  simp only [R]
  simp_rw [mul_mul_mul_comm (M n _ _ x.1) _ (M n _ _ y.1) _,
    mul_mul_mul_comm (base _ _) _ (base _ _) _,base_comm _ x.2.1,base_comm _ y.2.1]
  rw [av_prod];simp only [av_mul',av_mul,orthD]

lemma gramL (n : ℕ) (x y : Col n) :
    |av (fun i => L n i x * L n i y) - av (fun i => R n i x * R n i y)| ≤ 2*r0^n := by
  have hn := pow_pos r0pos n
  rw [gramR]
  by_cases e : x.2=y.2
  · simp only [L,e, av_Mcol]
    have hs : (signI y.2.2 : ℝ) * signI y.2.2 = 1 := by cases y.2.2 <;> norm_num [signI]
    simp [hs]
    positivity
  · have el : (some x.2.1, x.2.2) ≠ (some y.2.1, y.2.2) := by
      intro h; exact e (Prod.ext (Option.some.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    refine (abs_sub _ _).trans ?_
    rw [two_mul]
    refine add_le_add (av_Mmix n _ _ x.1 y.1 el) ?_
    by_cases h : x.2.1=y.2.1
    · have h' : ((none, x.2.2) : Tag) ≠ (none, y.2.2) := fun h'' => e (Prod.ext h (Prod.mk.inj h'').2)
      rw [if_pos h,one_mul,abs_mul,abs_mul (signI _ : ℝ), signI_abs,signI_abs,one_mul,mul_one]
      exact av_Mmix _ _ _ _ _ h'
    · simpa only [if_neg h,zero_mul,mul_zero,abs_zero] using hn.le

lemma gramRL (n : ℕ) (x : Col n) (y : Col (n+1)) :
    |av (fun i => R n i x * L (n+1) i y)| ≤ r0^n := by
  let z : I n × D := y.1
  change |av (fun i : I n × D => R n i x * M (n+1) (some y.2.1, y.2.2) (i.1,i.2) (z.1,z.2))| ≤ _
  simp only [R,M_succ]
  simp_rw [mul_mul_mul_comm (M n _ _ x.1) _ (M n _ _ z.1) _]
  rw [av_prod]; simp only [av_mul', av_mul]
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_ |>.trans
    (av_Mmix _ _ _ _ _ (by simp))
  apply av_bound
  intro i
  simp only [abs_mul,signI_abs,base_abs,signed_abs,one_mul,le_refl]

end

/- Each row lives on at most two consecutive levels in a supremum
   norm space. Reading a coefficient at either level gives the same
   answer, initially on rows and then on their closed linear span Z. -/
section
open Finset Filter
open scoped Topology Classical ENNReal

abbrev Coord := Σ n : ℕ, Col n
abbrev E := lp (fun _ : Coord => ℝ) ∞

def rowVal (n : ℕ) (i : I n) (k : ℕ) (x : Col k) : ℝ :=
  if h : n=k then L k (h ▸ i) x
  else if h : n=k+1 then R k (h ▸ i) x else 0

def row (n : ℕ) (i : I n) : E :=
  ⟨fun p : Coord => rowVal n i p.1 p.2, memℓp_infty ⟨1,by
    rintro _ ⟨⟨k,x⟩,rfl⟩
    change ‖rowVal n i k x‖ ≤ 1
    rw [Real.norm_eq_abs]
    unfold rowVal
    split
    · exact (L_abs _ _ _).le
    · split
      · exact (R_abs _ _ _).le
      · norm_num⟩⟩

lemma row_at (n i k x) : row n i ⟨k,x⟩ = rowVal n i k x := rfl
lemma rL (n i x) : row n i ⟨n,x⟩ = L n i x := by simp [row_at,rowVal]
lemma rR (n i x) : row (n+1) i ⟨n,x⟩ = R n i x := by simp [row_at,rowVal]
lemma rZ {n k : ℕ} (i : I n) (x : Col k) (h : n ≠ k) (h' : n ≠ k+1) :
    row n i ⟨k,x⟩ = 0 := by simp [row_at,rowVal,h,h']

lemma norm_row (n i) : ‖row n i‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one ?_
  rintro ⟨k,x⟩
  rw [row_at,Real.norm_eq_abs]
  unfold rowVal;split
  · exact (L_abs _ _ _).le
  · split
    · exact (R_abs _ _ _).le
    · norm_num

def readAt (n : ℕ) (u : Col n → ℝ) (hu : ∀ x, |u x| = 1) : StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun f : E => av (fun x => u x * f ⟨n,x⟩)
      map_add' := by
        intro f g
        simp only [lp.coeFn_add,Pi.add_apply, mul_add,av,sum_add_distrib]
      map_smul' := by
        intro c f
        simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
        rw [← av_mul']
        apply av_congr
        intro x; ring } 1 (by
        intro f
        change ‖av (fun x => u x * f ⟨n,x⟩)‖ ≤ _
        rw [Real.norm_eq_abs,one_mul]
        apply av_bound
        intro x
        rw [abs_mul,hu,one_mul,← Real.norm_eq_abs]
        exact lp.norm_apply_le_norm (by simp) _ _)

def readL (n i) := readAt n (L n i) (L_abs n i)
def readR (n i) := readAt n (R n i) (R_abs n i)
lemma readL_eq (n i f) : readL n i f = av (fun x => L n i x * f ⟨n,x⟩) := rfl
lemma readR_eq (n i f) : readR n i f = av (fun x => R n i x * f ⟨n,x⟩) := rfl

lemma readL_L (n) (i j : I n) : readL n i (row n j) = if i=j then 1 else 0 := by
  simp only [readL_eq,rL,orthL]

lemma read_swap (n i k j) : readL (n+1) i (row k j) = readR n i (row k j) := by
  rw [readL_eq,readR_eq]
  by_cases e : k=n+1
  · subst k
    simp only [rL,rR,orthL,orthR]
  by_cases h : k=n
  · subst k
    rw [av_congr (fun x => mul_comm (R n i x) (row n j ⟨n,x⟩))]
    simp only [rZ _ _ e (show n ≠ n + 1 + 1 by omega),mul_zero,av_const,rL,orthLR]
  by_cases g : k=n+1+1
  · subst k
    simp only [rR,orthLR,rZ _ _ h e, mul_zero,av_const]
  simp only [rZ _ _ h e, rZ _ _ e g,mul_zero,av_const]

end

/- All elements of Z vanish at infinity, uniformly on compacta. -/
section
open Finset Filter
open scoped Topology Classical ENNReal

def Rows : Set E := {x | ∃ n i, x = row n i}

def Z : Submodule ℝ E := (Submodule.span ℝ Rows).topologicalClosure

instance zComplete : CompleteSpace Z :=
  (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe

def u (n : ℕ) (i : I n) : Z :=
  ⟨row n i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n,i,rfl⟩)⟩

lemma u_small (n i) : ‖u n i‖ ≤ 1 := norm_row n i

lemma z_eq (f : Z) (n i) : readL (n+1) i f.val = readR n i f.val := by
  let G := readL (n+1) i - readR n i
  have hh : Submodule.span ℝ Rows ≤ G.ker := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨k,j,rfl⟩
    exact show G (row k j) = 0 by simpa [G] using sub_eq_zero.mpr (read_swap n i k j)
  have := Submodule.topologicalClosure_minimal _ hh G.isClosed_ker f.property
  exact sub_eq_zero.mp this

lemma eventual_rows_zero {v : E} (hv : v ∈ Submodule.span ℝ Rows) :
    ∀ᶠ n in atTop, ∀ x : Col n, v ⟨n,x⟩ = 0 := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k,j,rfl⟩ := hu
    filter_upwards [eventually_gt_atTop k] with n hn
    exact fun x => rZ _ x (by omega) (by omega)
  | zero => exact Eventually.of_forall fun _ _ => rfl
  | add v w _ _ ev ew =>
    filter_upwards [ev,ew] with n hn hm
    intro x; simp [hn x, hm x]
  | smul a v _ ev =>
    filter_upwards [ev] with n hn
    intro x; simp [hn x]

lemma vanish (f : Z) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x : Col n, |f.val ⟨n,x⟩| < δ := by
  obtain ⟨g,hg,h⟩ := Metric.mem_closure_iff.mp
    (show f.val ∈ closure (↑(Submodule.span ℝ Rows) : Set E) from f.property) δ hd
  filter_upwards [eventual_rows_zero hg] with n hn
  intro x
  have b := lp.norm_apply_le_norm (by simp : (∞:ℝ≥0∞) ≠ 0) (f.val - g) ⟨n,x⟩
  rw [dist_eq_norm] at h
  simpa only [lp.coeFn_sub,Pi.sub_apply,hn x, sub_zero,Real.norm_eq_abs] using b.trans_lt h

lemma vanish_uniform (K : Set Z) (hk : IsCompact K) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ f ∈ K, ∀ x : Col n, |f.val ⟨n,x⟩| < δ := by
  obtain ⟨D, -,fin, cov⟩ := Metric.finite_approx_of_totallyBounded hk.totallyBounded (δ/2) (by positivity)
  have he := (eventually_all_finset fin.toFinset).mpr (fun f _ => vanish f (δ/2) (by positivity))
  filter_upwards [he] with n hn
  intro f hf x
  obtain ⟨g,hg'⟩ := Set.mem_iUnion.mp (cov hf)
  obtain ⟨hg,fg⟩ := Set.mem_iUnion.mp hg'
  have hu := Metric.mem_ball.mp fg
  rw [dist_eq_norm] at hu
  have h := (lp.norm_apply_le_norm (by simp : (∞:ℝ≥0∞) ≠ 0) (f.val-g.val) ⟨n,x⟩).trans_lt hu
  rw [lp.coeFn_sub,Pi.sub_apply,Real.norm_eq_abs] at h
  have hh := hn g (fin.mem_toFinset.mpr hg) x
  rw [abs_lt] at hh h ⊢
  constructor <;> linarith

end

/- A normalised trace can be computed with either family of
   coefficient functionals. Reindex its first difference by columns:
   each input vector in the resulting average has exponentially small
   norm by the Gram estimates. -/
section
open Finset Filter
open scoped Topology Classical ENNReal

def mix {A : Type} [Fintype A] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : A → ℝ) (v : A → X) : X :=
  (Fintype.card A : ℝ)⁻¹ • ∑ i, c i • v i

lemma map_mix {A : Type} [Fintype A] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (c : A → ℝ) (v : A → X) :
    T (mix c v) = mix c (fun i => T (v i)) := by
  simp only [mix,map_smul,map_sum]

lemma coord_mix {A : Type} [Fintype A] (c : A → ℝ) (v : A → Z) (p : Coord) :
    (mix c v).val p = av (fun i => c i * (v i).val p) := by
  simp only [mix, av, Submodule.coe_smul_of_tower, Submodule.coe_sum,
    lp.coeFn_sum,lp.coeFn_smul,Pi.smul_apply, Finset.sum_apply,smul_eq_mul]

lemma coord_sub (a b : Z) (p : Coord) :
    (a-b).val p = a.val p - b.val p := rfl

def delta (n : ℕ) (x : Col n) (v : I n → Z) (w : I (n+1) → Z) : Z :=
  mix (fun i => L n i x) v - mix (fun j => R n j x) w

lemma coord_delta (n x k y) :
    (delta n x (u n) (u (n+1))).val ⟨k,y⟩ =
      av (fun i => L n i x * row n i ⟨k,y⟩) -
      av (fun i => R n i x * row (n+1) i ⟨k,y⟩) := by
  rw [delta,coord_sub,coord_mix,coord_mix]; rfl

def loss (n : ℕ) : ℝ := 4 * r0^n

lemma loss_pos (n : ℕ) : 0 < loss n := mul_pos (by norm_num) (pow_pos r0pos _)

lemma small_delta (n x) : ‖delta n x (u n) (u (n+1))‖ ≤ loss n := by
  change ‖(delta n x (u n) (u (n+1))).val‖ ≤ _
  refine lp.norm_le_of_forall_le (loss_pos n).le ?_
  rintro ⟨k,y⟩
  rw [coord_delta,Real.norm_eq_abs]
  by_cases e : k=n
  · subst k
    simp only [rL,rR]
    exact (gramL n x y).trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_pos r0pos _).le)
  by_cases h : k=n+1
  · subst k
    simp only [rZ _ _ (by omega : n ≠ n+1) (by omega : n ≠ n+1+1), mul_zero,av_const,
      rL,zero_sub,abs_neg]
    exact (gramRL n x y).trans (le_mul_of_one_le_left (pow_pos r0pos _).le (by norm_num : (1:ℝ) ≤ 4))
  by_cases g : n=k+1
  · subst n
    simp only [rR,rZ _ _ (by omega : k+1+1 ≠ k) (by omega : k+1+1 ≠ k+1),
      mul_zero,av_const,sub_zero]
    rw [av_congr (fun i => mul_comm (L (k+1) i x) (R k i y))]
    refine (gramRL k y x).trans ?_
    unfold loss
    rw [pow_succ]
    have := pow_pos r0pos k
    unfold r0 at *
    linarith
  simp only [rZ _ _ (Ne.symm e) g,rZ _ _ (Ne.symm h) (by omega : n+1 ≠ k+1),
    mul_zero,av_const,sub_zero, abs_zero]
  exact (loss_pos _).le

def beta (n) (v : I n → Z) := av (fun i => readL n i (v i).val)

lemma beta_step (n) (v : I n → Z) (w : I (n+1) → Z) :
    beta n v - beta (n+1) w =
      av (fun x => (delta n x v w).val ⟨n,x⟩) := by
  unfold beta
  simp_rw [z_eq (w _) n _,readL_eq,readR_eq]
  rw [av_swap, av_swap (fun i x => R n i x * (w i).val ⟨n,x⟩), ← av_sub]
  apply av_congr
  intro x
  rw [delta,coord_sub,coord_mix,coord_mix]

lemma beta_identity (n) : beta n (u n) = 1 := by
  unfold beta u
  simp [readL_L,av_const]

lemma read_small (n i) (f : E) : |readL n i f| ≤ ‖f‖ := by
  rw [readL_eq]
  apply av_bound
  intro x
  rw [abs_mul,L_abs,one_mul,←Real.norm_eq_abs]
  exact lp.norm_apply_le_norm (by simp) _ _

lemma beta_head (n) (v : I n → Z) (h : ∀ i, ‖v i - u n i‖ ≤ 1/4) :
    3/4 ≤ beta n v := by
  have ha : |beta n v - beta n (u n)| ≤ 1/4 := by
    unfold beta
    rw [← av_sub]
    apply av_bound
    intro i
    rw [← map_sub]
    exact (read_small _ _ _).trans (h i)
  rw [beta_identity,abs_le] at ha
  linarith

lemma beta_limit (K : Set Z) (hk : IsCompact K) : ∀ᶠ n in atTop,
    ∀ v : I n → Z, (∀ i, v i ∈ K) → beta n v ≤ 1/4 := by
  filter_upwards [vanish_uniform K hk (1/4) (by norm_num)] with n hn
  intro v hv
  refine (le_abs_self _).trans (av_bound ?_)
  intro i
  rw [readL_eq]
  apply av_bound
  intro x
  rw [abs_mul,L_abs,one_mul]
  exact (hn _ (hv i) x).le

end

/- The obstruction is local in the domain: on each finite stage
   boundedness there suffices. A common compact set in the codomain
   would force the late trace near zero; the summable difference bound
   keeps it close to the initial trace, near one. -/
section
open Finset Filter
open scoped Topology Classical ENNReal

def layer (n : ℕ) : Submodule ℝ Z := Submodule.span ℝ (Set.range (u n))

instance layerFin (n) : FiniteDimensional ℝ (layer n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

def stage (j : ℕ) : Submodule ℝ Z :=
  Submodule.span ℝ (⋃ n ∈ range (j+1), Set.range (u n))

instance stageFin (j) : FiniteDimensional ℝ (stage j) :=
  FiniteDimensional.span_of_finite ℝ
    ((range (j+1)).finite_toSet.biUnion (fun _ _ => Set.finite_range _))

lemma mem_layer (n i) : u n i ∈ layer n := Submodule.subset_span (Set.mem_range_self i)

lemma layer_le_stage {n j} (h : n ≤ j) : layer n ≤ stage j :=
  Submodule.span_mono (Set.subset_iUnion₂_of_subset n (mem_range.mpr (by omega)) Set.Subset.rfl)

lemma mem_stage {n j} (h : n ≤ j) (i) : u n i ∈ stage j :=
  layer_le_stage h (mem_layer n i)

lemma mix_mem (A : Type) [Fintype A] (c : A → ℝ) (v : A → Z) (j)
    (h : ∀ i, v i ∈ stage j) : mix c v ∈ stage j :=
  (stage j).smul_mem _ (Submodule.sum_mem _ (fun i _ => (stage j).smul_mem _ (h i)))

lemma delta_mem {n j} (h : n < j) (x) : delta n x (u n) (u (n+1)) ∈ stage j :=
  (stage j).sub_mem (mix_mem _ _ _ _ (mem_stage h.le)) (mix_mem _ _ _ _ (mem_stage h))

def tr (T : Z →L[ℝ] Z) (n) := beta n (fun i => T (u n i))

lemma tr_mono {B : ℝ} (hb : 1 ≤ B) {j n : ℕ} (hj : n < j) (T : Z →L[ℝ] Z)
    (h : ∀ f ∈ stage j, ‖T f‖ ≤ B * ‖f‖) :
    tr T n - 32*B*r0^n ≤ tr T (n+1) - 32*B*r0^(n+1) := by
  have hd : tr T n - tr T (n+1) ≤ B * loss n := by
    unfold tr
    rw [beta_step]
    refine (le_abs_self _).trans (av_bound ?_)
    intro x
    have e : delta n x (fun i => T (u n i)) (fun i => T (u (n+1) i)) =
        T (delta n x (u n) (u (n+1))) := by simp only [delta,map_sub,map_mix]
    rw [e,← Real.norm_eq_abs]
    refine (lp.norm_apply_le_norm (by simp) _ _).trans ?_
    exact (h _ (delta_mem hj x)).trans
      (mul_le_mul_of_nonneg_left (small_delta n x) (by linarith))
  rw [pow_succ]
  unfold loss r0 at *
  linarith

lemma obstruction (B : ℝ) (hb : 1 ≤ B) :
    ∃ m, ∀ K : Set Z, IsCompact K →
      ¬ ∀ j ≥ m, ∃ T : Z →L[ℝ] Z, (∀ f ∈ stage j, ‖T f‖ ≤ B * ‖f‖) ∧
        (∀ i, ‖T (u m i) - u m i‖ ≤ 1/4) ∧ (∀ i, T (u j i) ∈ K) := by
  have hv := (tendsto_pow_atTop_nhds_zero_of_lt_one r0pos.le r0lt).const_mul (32*B)
  obtain ⟨m, hm⟩ := (hv.eventually (gt_mem_nhds (show (32:ℝ)*B*0 < 1/2 by norm_num))).exists
  refine ⟨m,?_⟩
  intro K hk ha
  obtain ⟨j,hj,hK⟩ := ((eventually_ge_atTop m).and (beta_limit K hk)).exists
  obtain ⟨T,ht,h0,h1⟩ := ha j hj
  have htop : tr T j ≤ 1/4 := hK _ h1
  have hlow : 3/4 ≤ tr T m := beta_head _ _ h0
  have hmj (n : ℕ) (hn : m ≤ n) (hn' : n ≤ j) :
      tr T m - 32*B*r0^m ≤ tr T n - 32*B*r0^n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      exact (ih (by omega)).trans (tr_mono hb hn' T ht)
  have he : 0 ≤ 32*B*r0^j :=
    mul_nonneg (by linarith) (pow_pos r0pos j).le
  linarith [hmj j hj le_rfl]

end

/- General facts about countable ℓ¹ sums. -/
section
open Finset Filter
open scoped Topology Classical ENNReal

section

variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)]

lemma lsummable (x : lp V 1) : Summable (fun i => ‖x i‖) := by
  simpa using x.2.summable

lemma lnorm (x : lp V 1) : (∑' i, ‖x i‖) = ‖x‖ := by
  simpa using (lp.norm_eq_tsum_rpow (by norm_num : 0 < (1:ℝ≥0∞).toReal) x).symm

lemma lsum (x : lp V 1) :
    Tendsto (fun n => ∑ i ∈ range n, ‖x i‖) atTop (𝓝 ‖x‖) := by
  rw [← lnorm x]
  exact (lsummable x).hasSum.tendsto_sum_nat

section
variable [∀ i, NormedSpace ℝ (V i)] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma sumOpSumm (f : ∀ i, V i →L[ℝ] Y) (hf : ∀ i (x : V i), ‖f i x‖ ≤ ‖x‖)
    (x : lp V 1) : Summable (fun i => ‖f i (x i)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => hf _ _) (lsummable x)

variable [CompleteSpace Y]

def sumOp (f : ∀ i, V i →L[ℝ] Y) (hf : ∀ i (x : V i), ‖f i x‖ ≤ ‖x‖) :
    lp V 1 →L[ℝ] Y :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' i, f i (x i)
      map_add' := by
        intro x y
        simp only [lp.coeFn_add,Pi.add_apply,map_add]
        exact ((sumOpSumm f hf x).of_norm).tsum_add ((sumOpSumm f hf y).of_norm)
      map_smul' := by
        intro c x
        simp only [lp.coeFn_smul,Pi.smul_apply,map_smul,RingHom.id_apply]
        exact Summable.tsum_const_smul _ ((sumOpSumm f hf x).of_norm) }
    1 (by
      intro x
      change ‖∑' i, f i (x i)‖ ≤ 1 * ‖x‖
      rw [one_mul,← lnorm x]
      exact (norm_tsum_le_tsum_norm (sumOpSumm f hf x)).trans
        ((sumOpSumm f hf x).tsum_le_tsum (fun _ => hf _ _) (lsummable x)))

lemma sumOp_eq (f : ∀ i, V i →L[ℝ] Y) (hf : ∀ i (x : V i), ‖f i x‖ ≤ ‖x‖) (x : lp V 1) :
    sumOp f hf x = ∑' i, f i (x i) := rfl

lemma sumOp_single (f : ∀ i, V i →L[ℝ] Y) (hf : ∀ i (x : V i), ‖f i x‖ ≤ ‖x‖)
    (i : ℕ) (v : V i) : sumOp f hf (lp.single 1 i v) = f i v := by
  rw [sumOp_eq, tsum_eq_single i]
  · simp
  · intro j h
    simp [lp.single_apply,h]

end

lemma norm_cut (x : lp V 1) (s : Finset ℕ) :
    ‖x - ∑ i ∈ s, lp.single 1 i (x i)‖ = ‖x‖ - ∑ i ∈ s, ‖x i‖ := by
  simpa using lp.norm_compl_sum_single (by norm_num : 0 < (1:ℝ≥0∞).toReal) x s

lemma coord_norm (x : lp V 1) (i) : ‖x i‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by simp) _ _

end

end

/- A weak null sequence, null in norm on each coordinate, is norm
   null. Otherwise choose disjoint intervals carrying most of successive
   terms and combine their norming functionals. -/
section
open Finset Filter
open scoped Topology Classical ENNReal

variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)]

lemma side_block (x : ℕ → lp V 1) (hx : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) (b : ℕ) :
    ∃ n e, b ≤ n ∧ b < e ∧ ‖x n‖ - ∑ i ∈ Ico b e, ‖x n i‖ < ε := by
  have ht : Tendsto (fun n => ∑ i ∈ range b, ‖x n i‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range b) (fun i _ => (hx i).norm)
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop b).and (ht.eventually
    (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity)))).exists
  obtain ⟨e,he',hh⟩ := ((eventually_gt_atTop b).and ((lsum (x n)).eventually
    (lt_mem_nhds (show ‖x n‖ - ε/2 < ‖x n‖ by linarith)))).exists
  refine ⟨n,e,hn,he',?_⟩
  have hf := sum_range_add_sum_Ico (fun i => ‖x n i‖) he'.le
  linarith

variable [∀ i, NormedSpace ℝ (V i)]

lemma gliding (x : ℕ → lp V 1) (hx : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 0))
    (hw : ∀ φ : StrongDual ℝ (lp V 1), Tendsto (fun n => φ (x n)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) (far : ∀ n, ε ≤ ‖x n‖) : False := by
  choose N D' hN hD hsmall using side_block x hx (show 0 < ε/4 by positivity)
  let d : ℕ → ℕ := Nat.rec 0 (fun _ m => D' m)
  have succ (n) : d (n+1) = D' (d n) := rfl
  have strict : StrictMono d := strictMono_nat_of_lt_succ fun n => hD (d n)
  let s := fun n => Ico (d n) (d (n+1))
  have earlier {i n m} (hn : i ∈ s n) (hm : i ∈ s m) (lt : n < m) : False := by
    have := strict.monotone (show n+1 ≤ m from lt)
    have h := mem_Ico.mp hn
    have h' := mem_Ico.mp hm
    omega
  choose g hgn hgv using fun (i : ℕ) (u : V i) => exists_dual_vector'' ℝ u
  let v (i : ℕ) : V i := if h : ∃ n, i ∈ s n then x (N (d h.choose)) i else 0
  have vi {i n} (hi : i ∈ s n) : v i = x (N (d n)) i := by
    have h : ∃ m, i ∈ s m := ⟨n,hi⟩
    have hj : h.choose = n := by
      exact le_antisymm (le_of_not_gt (earlier hi h.choose_spec))
        (le_of_not_gt (earlier h.choose_spec hi))
    simp [v,h,hj]
  let f (i : ℕ) := g i (v i)
  have hf (i) (z : V i) : ‖f i z‖ ≤ ‖z‖ :=
    ((f i).le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) (hgn _ _))
  let φ := sumOp f hf
  have pbound (z : lp V 1) : |φ z| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    change ‖∑' i, f i (z i)‖ ≤ ‖z‖
    rw [← lnorm z]
    exact (norm_tsum_le_tsum_norm (sumOpSumm f hf z)).trans
      ((sumOpSumm f hf z).tsum_le_tsum (fun _ => hf _ _) (lsummable z))
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((hw φ).eventually
    (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity)))
  let z := x (N (d m))
  let w : lp V 1 := ∑ i ∈ s m, lp.single 1 i (z i)
  have pe : φ w = ∑ i ∈ s m, ‖z i‖ := by
    unfold w
    rw [map_sum]
    refine sum_congr rfl ?_
    intro i hi
    rw [sumOp_single]
    unfold f
    rw [vi hi]
    exact hgv _ _
  have near : ‖z‖ - ∑ i ∈ s m, ‖z i‖ < ε/4 := hsmall (d m)
  have houter : ‖z-w‖ = ‖z‖ - ∑ i ∈ s m, ‖z i‖ := norm_cut z (s m)
  have pp := (abs_le.mp (pbound (z-w))).1
  rw [map_sub,pe] at pp
  have small : φ z < ε/2 := hm _ ((strict.id_le m).trans (hN _))
  have zz : ε ≤ ‖z‖ := far _
  linarith

end

/- On a compact parameter space, norm continuity of the coordinates
   upgrades weak continuity to norm continuity. We use sequences in the
   countable product, not sequential compactness of the parameter space. -/
section
open Finset Filter
open scoped Topology Classical ENNReal

universe u v
def WeakFam {K : Type v} [TopologicalSpace K] {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (f : K → X) : Prop :=
  ∀ φ : StrongDual ℝ X, Continuous fun k => φ (f k)

lemma WeakFam.map {X Y K : Type*} [TopologicalSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : K → X} (hf : WeakFam f) (S : X →L[ℝ] Y) : WeakFam (fun k => S (f k)) :=
  fun φ => hf (φ.comp S)

variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {K : Type v} [TopologicalSpace K] [CompactSpace K] {f : K → lp V 1}

lemma seq_weak (hf : WeakFam f) (hc : ∀ i, Continuous fun k => f k i)
    (t : ℕ → K) (z : K) (h : ∀ i, Tendsto (fun n => f (t n) i) atTop (𝓝 (f z i)))
    (φ : StrongDual ℝ (lp V 1)) :
    Tendsto (fun n => φ (f (t n) - f z)) atTop (𝓝 0) := by
  let g : K → ∀ i, V i := fun k i => f k i
  have cg : Continuous g := continuous_pi hc
  have hlim : Tendsto (fun n => g (t n)) atTop (𝓝 (g z)) := tendsto_pi_nhds.mpr h
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let B : Set K := {k | ε ≤ ‖φ (f k) - φ (f z)‖}
  have closed : IsClosed B := isClosed_le continuous_const ((hf φ).sub continuous_const).norm
  have cb := (closed.isCompact.image cg).isClosed
  have gz : g z ∉ g '' B := by
    rintro ⟨k,hk,e⟩
    have e' : f k = f z := lp.ext e
    change ε ≤ ‖φ (f k) - φ (f z)‖ at hk
    simp [e',hε.not_ge] at hk
  filter_upwards [hlim.eventually (cb.isOpen_compl.mem_nhds gz)] with n hn
  rw [dist_zero_right,map_sub]
  exact lt_of_not_ge (fun bad => hn ⟨t n,bad,rfl⟩)

lemma seq_cont (hf : WeakFam f) (hc : ∀ i, Continuous fun k => f k i) : Continuous f := by
  refine continuous_iff_continuousAt.mpr ?_
  intro z
  change Tendsto f (𝓝 z) (𝓝 (f z))
  rw [Metric.tendsto_nhds]
  intro ε he
  by_contra hb
  have work (n : ℕ) : ∃ t : K, ε ≤ dist (f t) (f z) ∧
      ∀ i ∈ range n, dist (f t i) (f z i) < 1 / (n+1 : ℝ) := by
    have H : ∀ᶠ t in 𝓝 z, ∀ i ∈ range n,
        dist (f t i) (f z i) < 1 / (n+1 : ℝ) :=
      (eventually_all_finset _).mpr (fun i _ =>
        Metric.tendsto_nhds.mp (hc i).continuousAt _ (by positivity))
    by_contra! h
    exact hb (H.mono (fun t ht => lt_of_not_ge (fun bad => by
      obtain ⟨i,hi,e⟩ := h t bad
      exact (ht i hi).not_ge e)))
  choose t ht hc' using work
  have lim (i : ℕ) : Tendsto (fun n => f (t n) i) atTop (𝓝 (f z i)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro d hd
    filter_upwards [eventually_gt_atTop i, tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hd)] with n hn hn'
    exact (hc' n i (mem_range.mpr hn)).trans hn'
  exact gliding (fun n => f (t n) - f z)
    (fun i => by simpa using (lim i).sub_const (f z i))
    (seq_weak hf hc t z lim) he (fun n => by simpa only [dist_eq_norm] using ht n)

end

/- Package the two positive properties we need: weakly continuous
   compact families are norm continuous and admit uniform finite-rank
   approximation. We keep the factorisation through a small type. -/
section
open Finset Filter
open scoped Topology Classical ENNReal

universe uX uY uK

def Nice (X : Type uX) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (K : Type uK) [TopologicalSpace K] [CompactSpace K] (f : K → X),
    WeakFam f → Continuous f ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (A : Type) (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A)
        (_ : FiniteDimensional ℝ A) (U : X →L[ℝ] A) (V : A →L[ℝ] X),
        ∀ k, ‖V (U (f k)) - f k‖ ≤ ε

lemma nice_fin (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    Nice.{0,uK} X := by
  intro K _ _ f hf
  let e := (Module.finBasis ℝ X).equivFunL
  have H : Continuous (fun x => e (f x)) := by
    refine continuous_pi ?_
    intro i
    exact hf ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  refine ⟨?_,fun ε h => ⟨X, inferInstance,inferInstance,inferInstance,
    ContinuousLinearMap.id ℝ X, ContinuousLinearMap.id ℝ X, fun k => by simpa using h.le⟩⟩
  simpa [Function.comp_def] using e.symm.continuous.comp H

lemma nice_equiv {X : Type uX} {Y : Type uY}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) (hy : Nice.{uY,uK} Y) : Nice.{uX,uK} X := by
  intro K _ _ f hf
  obtain ⟨hc,ha⟩ := hy K (fun k => e (f k)) (hf.map e.toContinuousLinearMap)
  constructor
  · simpa [Function.comp_def] using e.symm.continuous.comp hc
  intro ε he
  let C := ‖e.symm.toContinuousLinearMap‖ + 1
  have hp : 0 < C := by unfold C; positivity
  obtain ⟨A,hg,hs,hf',U,V,h⟩ := ha (ε / C) (by positivity)
  refine ⟨A,hg,hs,hf',U.comp e.toContinuousLinearMap,
    e.symm.toContinuousLinearMap.comp V,?_⟩
  intro k
  let w := V (U (e (f k))) - e (f k)
  have heq : e.symm.toContinuousLinearMap w = e.symm (V (U (e (f k)))) - f k := by
    simp [w]
  change ‖e.symm (V (U (e (f k)))) - f k‖ ≤ ε
  rw [← heq]
  refine (e.symm.toContinuousLinearMap.le_opNorm _).trans ?_
  have hC : ‖e.symm.toContinuousLinearMap‖ ≤ C := by unfold C; linarith
  exact (mul_le_mul hC (h k) (norm_nonneg w) hp.le).trans (by rw [mul_div_cancel₀ _ hp.ne'])

lemma nice_prod {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX : Nice.{0,uK} X) (hY : Nice.{0,uK} Y) : Nice.{0,uK} (X × Y) := by
  intro K _ _ f hf
  obtain ⟨c1,a1⟩ := hX K (fun k => (f k).1) (hf.map (ContinuousLinearMap.fst ℝ X Y))
  obtain ⟨c2,a2⟩ := hY K (fun k => (f k).2) (hf.map (ContinuousLinearMap.snd ℝ X Y))
  refine ⟨c1.prodMk c2,?_⟩
  intro ε hε
  obtain ⟨A,ag,aS,af,U,V,h⟩ := a1 ε hε
  obtain ⟨B,bg,bs,bf,U',V',h'⟩ := a2 ε hε
  refine ⟨A × B,inferInstance,inferInstance,inferInstance,
    U.prodMap U',V.prodMap V', ?_⟩
  intro k
  exact max_le (h k) (h' k)

end

/- Both properties pass to countable ℓ¹ sums. The approximations
   only need to work on finitely many coordinates, by compactness;
   their norms need not be uniformly bounded. -/
section
open Finset Filter
open scoped Topology Classical ENNReal

universe uK

variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)]

lemma cut_triangle (x y : lp V 1) (s : Finset ℕ) :
    ‖x - ∑ i ∈ s, lp.single 1 i (x i)‖ ≤
      ‖x-y‖ + ‖y - ∑ i ∈ s, lp.single 1 i (y i)‖ := by
  let C (z : lp V 1) := z - ∑ i ∈ s, lp.single 1 i (z i)
  have he : C x = C (x-y) + C y := by
    unfold C
    simp only [lp.coeFn_sub,Pi.sub_apply,lp.single_sub, sum_sub_distrib]
    abel
  have hc : ‖C (x-y)‖ ≤ ‖x-y‖ := by
    unfold C
    rw [norm_cut]
    exact sub_le_self _ (sum_nonneg (fun _ _ => norm_nonneg _))
  change ‖C x‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add_left hc _)

lemma uniform_cut (A : Set (lp V 1)) (h : IsCompact A) (δ : ℝ) (hd : 0 < δ) :
    ∃ s : Finset ℕ, ∀ x ∈ A, ‖x - ∑ i ∈ s, lp.single 1 i (x i)‖ ≤ δ := by
  obtain ⟨D, -,fin, cov⟩ :=
    Metric.finite_approx_of_totallyBounded h.totallyBounded (δ/2) (by positivity)
  have hb : ∀ᶠ s in atTop, ∀ y ∈ fin.toFinset, ‖y-∑ i ∈ s, lp.single 1 i (y i)‖ < δ/2 := by
    apply (eventually_all_finset _).mpr
    intro y _
    have ht : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, lp.single 1 i (y i)) atTop (𝓝 y) :=
      lp.hasSum_single (by norm_num : (1:ℝ≥0∞) ≠ ⊤) y
    filter_upwards [Metric.tendsto_nhds.mp ht _ (by positivity : 0 < δ/2)] with s h
    rw [dist_eq_norm,norm_sub_rev] at h
    exact h
  obtain ⟨s,hs⟩ := hb.exists
  refine ⟨s,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (cov hx)
  obtain ⟨hD,hy'⟩ := Set.mem_iUnion.mp hy
  have hxy := Metric.mem_ball.mp hy'
  rw [dist_eq_norm] at hxy
  exact (cut_triangle x y s).trans (by linarith [hs y (fin.mem_toFinset.mpr hD)])

variable [∀ i, NormedSpace ℝ (V i)]

lemma nice_l1 (h : ∀ i, Nice.{0,uK} (V i)) : Nice.{0,uK} (lp V 1) := by
  intro K _ _ f hf
  have hn := fun i => h i K (fun k => f k i) (hf.map (lp.evalCLM ℝ V 1 i))
  have hc := seq_cont hf (fun i => (hn i).1)
  refine ⟨hc,?_⟩
  intro ε he
  obtain ⟨s,hs⟩ := uniform_cut _ (isCompact_range hc) (ε/2) (by positivity)
  let δ := ε/2/((s.card:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  choose A ag aS af U W fit using fun i => (hn i).2 δ hd
  let P := ∀ i : s, A i.val
  let input : lp V 1 →L[ℝ] P :=
    ContinuousLinearMap.pi (fun i : s => (U i).comp (lp.evalCLM ℝ V 1 i))
  let output : P →L[ℝ] lp V 1 :=
    ∑ i : s, (lp.singleContinuousLinearMap ℝ V 1 i).comp
      ((W i).comp (ContinuousLinearMap.proj i))
  refine ⟨P,inferInstance,inferInstance,inferInstance,input,output,?_⟩
  intro k
  let z := f k
  let q : lp V 1 := ∑ i ∈ s, lp.single 1 i (z i)
  have hq : ‖q - z‖ ≤ ε/2 := by rw [norm_sub_rev]; exact hs _ (Set.mem_range_self k)
  have hsum : output (input z) = ∑ i ∈ s, lp.single 1 i (W i (U i (z i))) := by
    rw [← s.sum_attach]
    simp only [output,_root_.sum_apply]
    rfl
  have hfit : ‖output (input z) - q‖ ≤ (s.card:ℝ)*δ := by
    rw [hsum]
    unfold q
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    rw [← lp.single_sub,lp.norm_single (by norm_num)]
    exact fit i k
  have hb : (s.card : ℝ) * δ ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_right (by linarith : (s.card:ℝ) ≤ s.card+1) hd.le).trans ?_
    unfold δ
    rw [mul_div_cancel₀ _ (by positivity)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ q _).trans (by linarith)

end

/- Write q for the quotient of Z by its nth layer. Our nth block is
     {(x,v) : q(x) = ∑ vⱼ},  v ∈ ⨁₁ q(stage j).
   This is a closed subspace of a max product. Projecting x onto the
   nth layer gives an isomorphism with that layer times the ℓ¹ sum.
   We need no uniform control of the isomorphism constants. -/
section
open Finset Filter
open scoped Topology Classical ENNReal

instance closedLayer (n : ℕ) : IsClosed (layer n : Set Z) :=
  (layer n).closed_of_finiteDimensional

def Q (n : ℕ) := ↥Z ⧸ layer n

instance qNg (n : ℕ) : NormedAddCommGroup (Q n) := by unfold Q; infer_instance
instance qSpace (n : ℕ) : NormedSpace ℝ (Q n) := inferInstanceAs (NormedSpace ℝ (↥Z ⧸ layer n))
instance qCp (n : ℕ) : CompleteSpace (Q n) := inferInstanceAs (CompleteSpace (↥Z ⧸ layer n))

def proj (n : ℕ) : Z →L[ℝ] Q n := (layer n).mkQL

lemma proj_zero (n) (x : Z) : proj n x = 0 ↔ x ∈ layer n :=
  Submodule.Quotient.mk_eq_zero (layer n)

lemma proj_bound (n) (x : Z) : ‖proj n x‖ ≤ ‖x‖ :=
  Submodule.Quotient.norm_mk_le (layer n) x

def partSpace (n j : ℕ) : Submodule ℝ (Q n) := (stage j).map (proj n).toLinearMap

instance partFin (n j) : FiniteDimensional ℝ (partSpace n j) :=
  Module.Finite.map _ _

instance partComplete (n j) : CompleteSpace (partSpace n j) :=
  FiniteDimensional.complete ℝ _

abbrev Parts (n : ℕ) (j : ℕ) := ↥(partSpace n j)
abbrev Family (n : ℕ) := lp (Parts n) 1

def addParts (n : ℕ) : Family n →L[ℝ] Q n :=
  sumOp (fun j => (partSpace n j).subtypeL) (fun _ _ => le_rfl)

def defect (n : ℕ) : (↥Z × Family n) →L[ℝ] Q n :=
  (proj n).comp (ContinuousLinearMap.fst ℝ _ _) -
    (addParts n).comp (ContinuousLinearMap.snd ℝ _ _)

def block (n : ℕ) : Submodule ℝ (↥Z × Family n) := (defect n).ker

abbrev Block (n : ℕ) := ↥(block n)

instance blockComplete (n) : CompleteSpace (Block n) :=
  (defect n).isClosed_ker.isComplete.completeSpace_coe

lemma block_spec (n) (x : Z) (y : Family n) :
    (x,y) ∈ block n ↔ proj n x = addParts n y := by
  change proj n x - addParts n y = (0 : Q n) ↔ _
  exact sub_eq_zero

universe uK

lemma of_product_equiv {X A B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace X] [CompleteSpace A] [CompleteSpace B]
    (f : X →L[ℝ] (A × B)) (hin : f.toLinearMap.ker = ⊥) (hs : f.toLinearMap.range = ⊤)
    (h1 : Nice.{0,uK} A) (h2 : Nice.{0,uK} B) : Nice.{0,uK} X :=
  nice_equiv (ContinuousLinearEquiv.ofBijective f hin hs) (nice_prod h1 h2)

instance layerCp (n) : CompleteSpace (layer n) := FiniteDimensional.complete ℝ _

set_option maxHeartbeats 700000 in
lemma block_nice (n) : Nice.{0,uK} (Block n) := by
  obtain ⟨P,hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (layer n)
  let A : Block n →L[ℝ] (↥(layer n) × Family n) :=
    (P.prodMap (ContinuousLinearMap.id ℝ _)).comp (block n).subtypeL
  have inj : A.toLinearMap.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr ?_
    rintro ⟨⟨x,y⟩,h⟩ eq
    change (P x,y) = (0,0) at eq
    have e := (Prod.mk.inj eq).2
    subst y
    have b := (block_spec n x 0).mp h
    rw [map_zero,proj_zero] at b
    have e' : (⟨x,b⟩ : layer n) = 0 := (hP ⟨x,b⟩).symm.trans (Prod.mk.inj eq).1
    have hx : x = 0 := congrArg Subtype.val e'
    exact Subtype.ext (Prod.ext hx rfl)
  have sur : A.toLinearMap.range = ⊤ := by
    refine LinearMap.range_eq_top.mpr ?_
    rintro ⟨x,y⟩
    obtain ⟨v,hv⟩ := (layer n).mkQ_surjective (addParts n y)
    change proj n v = addParts n y at hv
    let d := x - P v
    have h : (v+d.val,y) ∈ block n := by
      rw [block_spec, map_add,(proj_zero _ _).mpr d.property,add_zero,hv]
    refine ⟨⟨(v + d.val,y),h⟩,?_⟩
    change (P (v+d.val),y) = (x,y)
    rw [map_add,hP]; congr 1; unfold d; rw [add_comm,sub_add_cancel]
  exact of_product_equiv (X:=Block n) (A:=↥(layer n)) (B:=↥(Family n))
    A inj sur (nice_fin (layer n)) (nice_l1 (V:=Parts n) (fun j => nice_fin (Parts n j)))

end

/- The jth finite stage embeds contractively by x ↦ (x, δⱼ q(x)).
   The first projection recovers x; vectors in the nth layer have
   identical lifts for all j ≥ n. Take the ℓ¹ sum of all the blocks. -/
section
open Finset Filter
open scoped Topology Classical ENNReal

def tailMap (n j : ℕ) : stage j →L[ℝ] partSpace n j :=
  ((proj n).comp (stage j).subtypeL).codRestrict (partSpace n j)
    (fun z => ⟨z.val,z.property,rfl⟩)

def includeStage (n j : ℕ) : stage j →L[ℝ] Block n :=
  ((stage j).subtypeL.prod
    ((lp.singleContinuousLinearMap ℝ (Parts n) 1 j).comp (tailMap n j))).codRestrict
      (block n) (by
        intro z
        change ((z : Z), lp.single (E:=Parts n) 1 j (tailMap n j z)) ∈ block n
        rw [block_spec]
        exact (sumOp_single (V:=Parts n) (fun k => (partSpace n k).subtypeL)
          (fun _ _ => le_rfl) j (tailMap n j z)).symm)

def common (n : ℕ) (x : layer n) : Block n :=
  ⟨(x.val,0),(block_spec n x.val 0).mpr (by rw [map_zero]; exact (proj_zero n _).mpr x.property)⟩

lemma common_eq (n j) (x : layer n) (h : x.val ∈ stage j) :
    includeStage n j ⟨x.val,h⟩ = common n x := by
  apply Subtype.ext
  change (x.val,lp.single (E:=Parts n) 1 j (tailMap n j ⟨x.val,h⟩)) = (x.val,0)
  have e : tailMap n j ⟨x.val,h⟩ = 0 := Subtype.ext ((proj_zero n _).mpr x.property)
  rw [e,lp.single_zero]

lemma include_norm (n j) (x : stage j) : ‖includeStage n j x‖ ≤ ‖x‖ := by
  change max ‖x.val‖ ‖lp.single (E:=Parts n) 1 j (tailMap n j x)‖ ≤ ‖x‖
  rw [lp.norm_single (by norm_num)]
  exact max_le le_rfl (proj_bound n _)

abbrev Counter := lp Block 1

def plant (n j : ℕ) : stage j →L[ℝ] Counter :=
  (lp.singleContinuousLinearMap ℝ Block 1 n).comp (includeStage n j)

def front (n : ℕ) : Counter →L[ℝ] Z :=
  ((ContinuousLinearMap.fst ℝ (↥Z) (Family n)).comp (block n).subtypeL).comp
    (lp.evalCLM ℝ Block 1 n)

lemma plant_bound (n j) (x : stage j) : ‖plant n j x‖ ≤ ‖x‖ := by
  change ‖lp.single (E:=Block) 1 n (includeStage n j x)‖ ≤ _
  rw [lp.norm_single (by norm_num)]
  exact include_norm n j x

lemma front_bound (n) (x : Counter) : ‖front n x‖ ≤ ‖x‖ :=
  (norm_fst_le (x n).val).trans (coord_norm x n)

lemma front_plant (n j) (x : stage j) : front n (plant n j x) = x.val := by
  change (lp.single (E:=Block) 1 n (includeStage n j x) n).val.1 = x.val
  rw [lp.single_apply,Pi.single_eq_same]
  rfl

def seed (n) (i : I n) : Counter :=
  lp.single (E:=Block) 1 n (common n ⟨u n i,mem_layer n i⟩)

lemma plant_fixed (n j) (i : I n) (h : u n i ∈ stage j) :
    plant n j ⟨u n i,h⟩ = seed n i := by
  change lp.single (E:=Block) 1 n (includeStage n j ⟨u n i,h⟩) = _
  rw [common_eq n j ⟨u n i,mem_layer n i⟩ h]
  rfl

end

/- If this sum had BAP, choose one finite-rank map approximating
   the common lifts for the critical n. Its bounded output lies in
   a common compact set; restricting to each stage contradicts the
   local trace obstruction. -/
section
open Finset Filter
open scoped Topology Classical ENNReal

def BoundedAP (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ K : Set X, IsCompact K → ∀ ε > (0 : ℝ),
      ∃ S : X →L[ℝ] X, FiniteDimensional ℝ S.toLinearMap.range ∧
        ‖S‖ ≤ B ∧ ∀ x ∈ K, ‖S x - x‖ < ε

lemma outputs {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : X →L[ℝ] X) (p : X →L[ℝ] Z) (fin : FiniteDimensional ℝ S.toLinearMap.range)
    (B : ℝ) : ∃ K : Set Z, IsCompact K ∧ ∀ x, ‖S x‖ ≤ B → p (S x) ∈ K := by
  let A := S.toLinearMap.range
  let R : A →L[ℝ] Z := p.comp A.subtypeL
  let : ProperSpace A := FiniteDimensional.proper_real A
  refine ⟨_,(isCompact_closedBall (0 : A) B).image R.continuous,?_⟩
  intro x hx
  refine ⟨⟨S x,⟨x,rfl⟩⟩, ?_, rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hx

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 80000 in
lemma not_bounded : ¬ BoundedAP Counter := by
  rintro ⟨B,hb,hbap⟩
  obtain ⟨n,hno⟩ := obstruction B hb
  obtain ⟨S,hfin,hS,he⟩ := hbap _ (Set.finite_range (seed n)).isCompact (1/4) (by norm_num)
  obtain ⟨K,hK,hs⟩ := outputs S (front n) hfin B
  refine hno K hK ?_
  intro j hj
  obtain ⟨P,hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (stage j)
  let T := (front n).comp (S.comp ((plant n j).comp P))
  have eval (x : Z) (hx : x ∈ stage j) :
      T x = front n (S (plant n j ⟨x,hx⟩)) := by
    have e : P x = ⟨x,hx⟩ := hP ⟨x,hx⟩
    simp only [T,ContinuousLinearMap.comp_apply, e]
  have bd (x : stage j) : ‖S (plant n j x)‖ ≤ B * ‖x‖ :=
    (S.le_opNorm _).trans (mul_le_mul hS (plant_bound n j x) (norm_nonneg _) (by linarith))
  refine ⟨T,?_,?_,?_⟩
  · intro x hx
    rw [eval x hx]
    exact (front_bound _ _).trans (bd _)
  · intro i
    have h := (he _ (Set.mem_range_self i)).le
    rw [← plant_fixed n j i (mem_stage hj i)] at h
    rw [eval _ (mem_stage hj i)]
    have h' := (front_bound n _).trans h
    rw [map_sub,front_plant] at h'
    exact h'
  · intro i
    let x := (⟨u j i,mem_stage le_rfl i⟩ : stage j)
    rw [eval _ (mem_stage le_rfl i)]
    exact hs _ ((bd x).trans (mul_le_of_le_one_right (by linarith) (u_small j i)))

end

/- Transport across isometries, for universe polymorphism. -/
section
open scoped Classical

universe uX uY uK

lemma bap_transfer {X : Type uX} {Y : Type uY}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) (h : BoundedAP X) : BoundedAP Y := by
  obtain ⟨B,hb,hS⟩ := h
  refine ⟨B,hb,?_⟩
  intro K hK ε he
  obtain ⟨S,fin,bnd,app⟩ := hS _ (hK.image e.symm.continuous) _ he
  let a := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let b := e.toContinuousLinearEquiv.toContinuousLinearMap
  let T := b.comp (S.comp a)
  refine ⟨T,?_,?_,?_⟩
  · have H : T.toLinearMap.range ≤ S.toLinearMap.range.map b.toLinearMap := by
      rintro _ ⟨x,rfl⟩
      exact ⟨_,⟨a x,rfl⟩,rfl⟩
    exact Submodule.finiteDimensional_of_le H
  · refine T.opNorm_le_bound (by linarith) ?_
    intro x
    change ‖e (S (e.symm x))‖ ≤ _
    rw [e.norm_map]
    exact (S.le_opNorm _).trans (by rw [e.symm.norm_map];gcongr)
  · intro x hx
    have g := app _ (Set.mem_image_of_mem e.symm hx)
    rw [← e.norm_map (S _ - _),map_sub,e.apply_symm_apply] at g
    exact g

lemma counter_nice : Nice.{0,uK} Counter := nice_l1 (V:=Block) block_nice

end

/- Apply the positive properties to the image of the weak-star
   compact dual ball, then transpose the approximating maps. -/
section
open OMA.S_mo_356663
open scoped Classical

universe uX uY

/-- Apply finite-rank maps to the weakly compact adjoint image.
    In this example the whole noncompactness term can be omitted. -/
lemma norm_approx {X : Type uX} {Y : Type uY}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hn : Nice.{uX,uY} X) (T : StrongDual ℝ X →L[ℝ] Y) (hT : WeakStarToWeak T)
    (ε : ℝ) (he : 0 < ε) :
    ∃ S : StrongDual ℝ X →L[ℝ] Y, WeakStarToWeak S ∧
        FiniteDimensional ℝ S.toLinearMap.range ∧ ‖T-S‖ ≤ ε := by
  choose f hf using hT
  let K := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) 1
  let : CompactSpace K := isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall _ _)
  let g : K → X := fun k => f (WeakDual.toStrongDual k.val)
  have hg : WeakFam g := by
    intro x'
    have h : (fun k : K => x' (g k)) = fun k : K => k.val (T x') :=
      funext (fun k => (hf (WeakDual.toStrongDual k.val) x').symm)
    rw [h]
    exact (WeakDual.eval_continuous (T x')).comp continuous_subtype_val
  obtain ⟨A,ag,as',af,U,V,fit⟩ := (hn K g hg).2 ε he
  let a : StrongDual ℝ X →L[ℝ] StrongDual ℝ A := V.precomp ℝ
  let b : StrongDual ℝ A →L[ℝ] StrongDual ℝ X := U.precomp ℝ
  let S := (T.comp b).comp a
  have adj (φ : StrongDual ℝ Y) (x' : StrongDual ℝ X) :
      φ (S x') = x' (V (U (f φ))) := hf φ (b (a x'))
  refine ⟨S,fun φ => ⟨_,adj φ⟩,?_,?_⟩
  · exact Submodule.finiteDimensional_of_le
      (LinearMap.range_comp_le_range a.toLinearMap (T.comp b).toLinearMap)
  refine (T-S).opNorm_le_bound he.le ?_
  intro x'
  obtain ⟨φ,hφ,hp⟩ := exists_dual_vector'' ℝ ((T-S) x')
  have hk : StrongDual.toWeakDual φ ∈ K := by
    change φ ∈ Metric.closedBall 0 1
    rwa [Metric.mem_closedBall,dist_zero_right]
  have h : ‖V (U (f φ)) - f φ‖ ≤ ε := fit ⟨_,hk⟩
  have hp' : ‖(T-S) x'‖ = x' (f φ - V (U (f φ))) := by
    change φ (T x'-S x') = ‖(T-S) x'‖ at hp
    rw [map_sub, hf, adj, ← map_sub] at hp
    exact hp.symm
  rw [hp',mul_comm]
  exact (le_abs_self _).trans ((x'.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev];exact h) (norm_nonneg _)))

end

/- A real Banach example suffices to refute the universal claim. -/
section
open OMA.S_mo_356663

universe uX uY

lemma via_lift {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hN : Nice.{0,max uX uY} X) (hB : ¬BoundedAP X) : ¬ (type_of% @OMA.S_mo_356663.main.{uX,uY}) := by
  intro h
  let e : ULift.{uX} X ≃ₗᵢ[ℝ] X := LinearIsometryEquiv.ulift ℝ X
  have hn : Nice.{uX,max uX uY} (ULift.{uX} X) :=
    nice_equiv e.toContinuousLinearEquiv hN
  apply hB
  refine bap_transfer (X:=ULift.{uX} X) (Y:=X) e ?_
  refine h ℝ (ULift.{uX} X) ?_
  refine ⟨1,zero_lt_one,?_⟩
  intro Y _ _ _ T hT r hr ε he
  obtain ⟨S,hS,fin,app⟩ := norm_approx hn T hT ε he
  obtain ⟨D,hD⟩ := hr
  obtain ⟨c,_,hc⟩ := hD 0 (by simp)
  have hr' : 0 ≤ r := by refine le_trans ?_ hc; positivity
  exact ⟨S,hS,fin,app.trans (by linarith)⟩

lemma false_main : ¬ (type_of% @OMA.S_mo_356663.main.{uX,uY}) :=
  via_lift.{uX,uY} (X:=↥Counter) counter_nice not_bounded

end

end
end ChenWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356663.main) := by
  exact ChenWitness.false_main
