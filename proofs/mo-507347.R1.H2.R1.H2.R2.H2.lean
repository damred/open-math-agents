import OMAReductions.R_mo_507347_R1_H2_R1_H2_R2
import Mathlib
section
open Set Finset Complex Real
noncomputable section
namespace Wick
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def L (r : ι → ℝ) (z : ℂ) : ℂ := ∑ i, Complex.log (z - r i)
def dL (r : ι → ℝ) (z : ℂ) : ℂ := ∑ i, (z - r i)⁻¹
theorem slit (r : ℝ) (z : ℂ) (h : 0 < z.im) : z-r ∈ Complex.slitPlane := by
  right;simpa using h.ne'
theorem Ld (r : ι → ℝ) (z : ℂ) (h : 0 < z.im) : HasDerivAt (L r) (dL r z) z := by
  apply HasDerivAt.fun_sum;intro i _
  simpa [Function.comp_def] using (Complex.hasDerivAt_log (slit (r i) z h)).comp z ((hasDerivAt_id z).sub_const (r i : ℂ))
open Filter Topology
def U := {z : ℂ | 0 < z.im}
def P (r : ι → ℝ) (z : ℂ) := ∏ i, (z-r i)
end Wick
end
end
section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def wind (r : ι → ℝ) (z : ℂ) := Complex.exp (L r z / (Fintype.card ι))
end Wick
end
end
section
open Complex Real Set MeasureTheory Metric Filter Topology
open scoped Interval
noncomputable section
namespace Wick
def bankSet := {z : ℂ | 0<z.re ∧ 0≤z.im}
def bankOpen := {z : ℂ | 0<z.re ∧ 0<z.im}
def horiz (f : ℂ → ℂ) (x y h : ℝ) := ∫ t:ℝ in x..y, f (t+h*I)
def vert (f : ℂ → ℂ) (x l u : ℝ) := I * ∫ t:ℝ in l..u, f (x+t*I)
theorem bank_rect {f : ℂ → ℂ} (fc : ContinuousOn f bankSet) (fd : DifferentiableOn ℂ f bankOpen)
    {x y h : ℝ} (xp : 0<x) (yp : 0<y) (hp : 0≤h) :
    horiz f x y 0 - horiz f x y h + vert f y 0 h - vert f x 0 h=0 := by
  let z : ℂ := x
  let w : ℂ := y+h*I
  have zw : z.re=x ∧ z.im=0 ∧ w.re=y ∧ w.im=h := by simp [z,w]
  have c := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w
  simp only [zw.1,zw.2.1,zw.2.2.1,zw.2.2.2,min_eq_left hp,max_eq_right hp] at c
  apply c
  · apply fc.mono;rintro t ⟨hr,hi⟩;exact ⟨(lt_min xp yp).trans_le hr.1,(by simpa [hp] using hi.1)⟩
  · apply fd.mono;rintro t ⟨hr,hi⟩;exact ⟨(lt_min xp yp).trans hr.1,hi.1⟩
end Wick
end
end
section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def closedU := {z : ℂ | 0≤z.im}
theorem upper_cpow {p : ℝ} (hp : 0<p) : ContinuousOn (fun z:ℂ => z^(p:ℂ)) closedU := by
  intro z hz
  by_cases h : 0≤z.re ∨ z.im ≠ 0
  · exact (Complex.continuousAt_cpow_const_of_re_pos h (by simpa using hp)).continuousWithinAt
  push Not at h
  have zn : z≠0 := by intro e;subst z;simp at h
  have hc := ((Complex.continuousWithinAt_log_of_re_neg_of_im_zero h.1 h.2).mul_const (p:ℂ)).cexp
  apply hc.congr_of_eventuallyEq ?_ (Complex.cpow_def_of_ne_zero zn _)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds zn)] with w hw
  exact Complex.cpow_def_of_ne_zero hw _
def windB (r : ι → ℝ) (z : ℂ) := ∏ i, (z-r i) ^ ((((Fintype.card ι):ℝ)⁻¹:ℝ):ℂ)
theorem windB_cont (r : ι → ℝ) : ContinuousOn (windB r) closedU := by
  apply continuousOn_finsetProd;intro i _
  refine (upper_cpow (by positivity : 0<((Fintype.card ι):ℝ)⁻¹)).comp ((continuous_id.sub continuous_const).continuousOn) ?_
  intro z hz;simpa [closedU] using hz
theorem windB_eq (r : ι → ℝ) (z : ℂ) (hz : z∈U) : windB r z=wind r z := by
  rw [wind,windB,L,div_eq_mul_inv,Finset.sum_mul,Complex.exp_sum]
  apply Finset.prod_congr rfl;intro i _
  simpa using Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (slit (r i) z hz)) (((Fintype.card ι):ℂ)⁻¹)
theorem windB_diff (r : ι → ℝ) : DifferentiableOn ℂ (windB r) U := by
  intro z hz
  apply DifferentiableWithinAt.congr ?_ (fun x h => windB_eq r x h) (windB_eq r z hz)
  exact (((Ld r z hz).div_const ((Fintype.card ι):ℂ)).cexp).differentiableAt.differentiableWithinAt
theorem windB_le (r : ι → ℝ) (z : ℂ) : ‖windB r z‖≤ ‖z‖+∑ i, |r i| := by
  let M:=‖z‖+∑ i, |r i|
  have mp : 0≤M := by dsimp [M];positivity
  have kn : ((Fintype.card ι):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have dd (i : ι) : ‖z-(r i:ℂ)‖≤M := (norm_sub_le _ _).trans (add_le_add_right
    (by simpa [Complex.norm_real,Real.norm_eq_abs] using (Finset.single_le_sum (fun j _ => abs_nonneg (r j)) (Finset.mem_univ i))) _)
  rw [windB,norm_prod];simp_rw [Complex.norm_cpow_real]
  calc ∏ i, ‖z-(r i:ℂ)‖^((Fintype.card ι):ℝ)⁻¹ ≤ ∏ _:ι,M^((Fintype.card ι):ℝ)⁻¹ := Finset.prod_le_prod
         (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) fun i _ => Real.rpow_le_rpow (norm_nonneg _) (dd i) (by positivity)
       _ = M := by simp only [Finset.prod_const,Finset.card_univ,← Real.rpow_mul_natCast mp,inv_mul_cancel₀ kn,Real.rpow_one]
def rho (z : ℂ) := Complex.exp (-z)*((π:ℂ)/z)^((1/2:ℝ):ℂ)
theorem rho_diff (z : ℂ) (h : 0<z.re) : DifferentiableAt ℂ rho z := by
  have zn : z≠0 := by intro e;subst z;simp at h
  have p : (π:ℂ)/z∈slitPlane := by
    left;rw [Complex.div_re];simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,add_zero];
    exact div_pos (mul_pos Real.pi_pos h) (Complex.normSq_pos.mpr zn)
  exact (differentiableAt_id.neg.cexp).mul (((differentiableAt_const (π:ℂ)).div differentiableAt_id zn).cpow_const p)
theorem rho_bound {c : ℝ} (cp : 0<c) (z : ℂ) (zc : c≤z.re) :
    ‖rho z‖ ≤ Real.exp (-z.re)*Real.sqrt (π/c) := by
  have hn : c≤‖z‖ := zc.trans (Complex.re_le_norm _)
  rw [rho,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.norm_cpow_real,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Real.sqrt_eq_rpow]
  gcongr
def integrand (r : ι → ℝ) (b : ℂ) (z : ℂ) := Complex.exp (b*windB r z)*rho z
theorem integrand_cont (r : ι → ℝ) (b : ℂ) : ContinuousOn (integrand r b) bankSet :=
  (continuousOn_const.mul ((windB_cont r).mono (fun _ h => h.2))).cexp.mul (fun z hz => (rho_diff z hz.1).continuousAt.continuousWithinAt)
theorem integrand_diff (r : ι → ℝ) (b : ℂ) : DifferentiableOn ℂ (integrand r b) bankOpen :=
  ((differentiableOn_const b).mul ((windB_diff r).mono (fun _ h => h.2))).cexp.mul (fun z hz => (rho_diff z hz.1).differentiableWithinAt)
end Wick
end
end
section
open Real MeasureTheory Set Topology Filter
noncomputable section
namespace Wick
def K (n : ℕ) (x t : ℝ) := Real.exp (x^2*t^2/2)*(1-t^2)^(n+1)/(1+t^2)^(n+2)
def J (n j : ℕ) (x : ℝ) := ∫ t : ℝ in 0..1,t^(2*j)*K n x t
def q (n : ℕ) (x : ℝ) := (n:ℝ)+1+1/2-x^2/4
def S (n : ℕ) (x : ℝ) := J n 0 x
def S1 (n : ℕ) (x : ℝ) := x*J n 1 x
def S2 (n : ℕ) (x : ℝ) := J n 1 x+x^2*J n 2 x
def invsq (n : ℕ) (x : ℝ) := q n x*(S n x)^2+S n x*S2 n x/2-(S1 n x)^2/4
def W0 (n : ℕ) := Real.sqrt (invsq n 0)
def vel (n : ℕ) (x : ℝ) := W0 n/S n x
def phase (n : ℕ) (x : ℝ) := ∫ t : ℝ in 0..x,vel n t
def weight (n : ℕ) (α β x : ℝ) := (S n x)^α*Real.exp (β*x^2)
open Polynomial
def P0 (d : ℕ) : ℝ[X] := (hermite d).map (Int.castRingHom ℝ)
theorem P_rec (d : ℕ) : P0 (d+1)=X*P0 d-derivative (P0 d) := by
  simp [P0,hermite_succ,Polynomial.map_mul,Polynomial.map_sub,derivative_map]
theorem P_der (d : ℕ) : derivative (P0 (d+1)) = ((d:ℝ[X])+1)*P0 d := by
  induction d with
  | zero => simp [P0,hermite_zero]
  | succ d ih =>
    rw [P_rec (d+1),derivative_sub,derivative_mul,derivative_X,one_mul,ih]
    simp only [derivative_mul,derivative_add,derivative_natCast,derivative_one,add_zero,zero_mul,zero_add]
    rw [P_rec d];push_cast;ring
end Wick
end
end
section
open Set Filter Topology Real Polynomial Finset
noncomputable section
namespace Wick
theorem rolle_tail_count (s t : Finset ℝ) (f g : ℝ → ℝ)
    (sf : ∀ a∈s,f a=0) (tg : ∀ b,g b = 0 → b∈t)
    (d : ∀ x,HasDerivAt f (g x) x) (lo : Tendsto f atBot (𝓝 0))
    (hi : Tendsto f atTop (𝓝 0)) : s.card+1 ≤ t.card := by
  classical
  let b := π/2
  let u := s.image arctan
  let S := insert (-b) (insert b u)
  have bp : 0<b := Real.pi_div_two_pos
  have bound {a : ℝ} (ha : a∈S) : -b≤a ∧ a≤b := by
    rcases Finset.mem_insert.mp ha with rfl|hc
    · exact ⟨le_rfl,by linarith⟩
    rcases Finset.mem_insert.mp hc with rfl|hu
    · exact ⟨by linarith,le_rfl⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩
  have inter {a : ℝ} (h : a∈u) : -b<a ∧ a<b := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩
  have lim {a : ℝ} (h : a∈u) : ContinuousAt (f ∘ Real.tan) a ∧ (f ∘ Real.tan) a=0 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    constructor
    · apply (d _).continuousAt.comp
      exact (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩).ne').continuousAt
    · simpa [Function.comp_def] using sf x hx
  have N : S.card ≤ (t.image arctan).card+1 := by
    apply Finset.card_le_of_interleaved
    intro a ha c hc ac _
    have hbnd := bound ha
    have cbnd := bound hc
    have la : Tendsto (f ∘ Real.tan) (𝓝[>] a) (𝓝 0) := by
      rcases Finset.mem_insert.mp ha with rfl|h'
      · exact lo.comp Real.tendsto_tan_neg_pi_div_two
      rcases Finset.mem_insert.mp h' with rfl|au
      · linarith
      · rw [← (lim au).2];exact (lim au).1.continuousWithinAt
    have lc : Tendsto (f ∘ Real.tan) (𝓝[<] c) (𝓝 0) := by
      rcases Finset.mem_insert.mp hc with rfl|h'
      · linarith
      rcases Finset.mem_insert.mp h' with rfl|au
      · exact hi.comp Real.tendsto_tan_pi_div_two
      · rw [← (lim au).2];exact (lim au).1.continuousWithinAt
    have dd (x : ℝ) (hx:x∈Ioo a c) : HasDerivAt (f ∘ Real.tan) (g (Real.tan x)*(1/(Real.cos x)^2)) x := by
      exact (d _).comp _ (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo ⟨hbnd.1.trans_lt hx.1,hx.2.trans_le cbnd.2⟩).ne')
    obtain ⟨y,hay,hy⟩ := exists_hasDerivAt_eq_zero' ac la lc dd
    have yb : y∈Ioo (-b) b := ⟨hbnd.1.trans_lt hay.1,hay.2.trans_le cbnd.2⟩
    have cg := (Real.cos_pos_of_mem_Ioo yb).ne'
    have h0 := (mul_eq_zero.mp hy).resolve_right (one_div_ne_zero (pow_ne_zero 2 cg))
    exact ⟨y,Finset.mem_image.mpr ⟨_,tg _ h0,Real.arctan_tan yb.1 yb.2⟩,hay⟩
  have ub : b∉u := fun h => (lt_irrefl b) (inter h).2
  have ua : -b∉insert b u := by
    intro h;rcases Finset.mem_insert.mp h with e|e
    · linarith
    · exact (lt_irrefl (-b)) (inter e).1
  simp only [S,Finset.card_insert_of_notMem ua,Finset.card_insert_of_notMem ub,u,Finset.card_image_of_injective _ Real.arctan_injective] at N
  omega
theorem Gauss_poly_top (p : ℝ[X]) : Tendsto (fun x : ℝ => p.eval x * Real.exp (-(1/2:ℝ)*x^2)) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add,add_mul,add_zero] using hp.add hq
  | monomial n a =>
    have E : Tendsto (fun x : ℝ => Real.exp (-(1/2:ℝ)*x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ)<0))
    have g := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b:=1/2) (by norm_num) (n:ℝ)).tendsto_zero_of_tendsto E
    simpa [eval_monomial,Real.rpow_natCast,mul_assoc] using g.const_mul a
theorem Gauss_poly_bot (p : ℝ[X]) : Tendsto (fun x : ℝ => p.eval x * Real.exp (-(1/2:ℝ)*x^2)) atBot (𝓝 0) := by
  simpa [Function.comp_def,eval_comp,eval_neg] using (Gauss_poly_top (p.comp (-X))).comp tendsto_neg_atBot_atTop
def gaussianPoly (n : ℕ) (x : ℝ) := (P0 n).eval x * Real.exp (-(1/2:ℝ)*x^2)
theorem gaussianPoly_d (n : ℕ) (x : ℝ) : HasDerivAt (gaussianPoly n) (-gaussianPoly (n+1) x) x := by
  have e := ((hasDerivAt_pow 2 x).const_mul (-(1/2:ℝ))).exp
  apply ((Polynomial.hasDerivAt (P0 n) x).mul e).congr_deriv
  simp only [gaussianPoly,P_rec,eval_sub,eval_mul,eval_X,Nat.cast_ofNat,Nat.reduceSub];ring
theorem Pmonic (n : ℕ) : (P0 n).Monic := (hermite_monic n).map _
theorem Pdegree (n : ℕ) : (P0 n).natDegree=n := by
  rw [P0,(hermite_monic n).natDegree_map,natDegree_hermite]
theorem hermite_roots_count (n : ℕ) : (P0 n).roots.toFinset.card=n := by
  classical
  apply le_antisymm
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq (Pdegree n))
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have t := rolle_tail_count (P0 n).roots.toFinset (P0 (n+1)).roots.toFinset (gaussianPoly n) (fun t => -gaussianPoly (n+1) t)
      (fun a ha => by rw [gaussianPoly,(Polynomial.mem_roots (Pmonic n).ne_zero).mp (Multiset.mem_toFinset.mp ha),zero_mul])
      (fun b hb => by
        rw [Multiset.mem_toFinset,Polynomial.mem_roots (Pmonic _).ne_zero]
        exact (mul_eq_zero.mp (neg_eq_zero.mp hb)).resolve_right (Real.exp_ne_zero _))
      (gaussianPoly_d n) (Gauss_poly_bot _) (Gauss_poly_top _)
    omega
theorem hermite_prod_roots (n : ℕ) : P0 n = ∏ x ∈ (P0 n).roots.toFinset,(X-C x) := by
  classical
  have hs := hermite_roots_count n
  have hc : (P0 n).roots.card = (P0 n).natDegree := by
    have h := Multiset.toFinset_card_le (P0 n).roots
    have H := Polynomial.card_roots' (P0 n)
    rw [Pdegree,hs] at *;omega
  have nd : (P0 n).roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (hs.trans ((Pdegree n).symm.trans hc.symm))
  have h := (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Pmonic n) hc).symm
  simpa only [Finset.prod_eq_multiset_prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr nd] using h
theorem parity (n : ℕ) (x : ℝ) : (P0 n).eval (-x)=(-1:ℝ)^n*(P0 n).eval x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [P0]
    | 1 => simp [P0]
    | n+2 =>
      rw [P_rec (n+1),P_der n]
      simp only [eval_sub,eval_mul,eval_X,eval_add,eval_natCast,eval_one]
      rw [ih (n+1) (by omega),ih n (by omega)];ring
theorem hermite_even (k : ℕ) (x : ℝ) : (P0 (2*k)).eval (-x)=(P0 (2*k)).eval x := by
  rw [parity,pow_mul];norm_num
theorem hermite_nonzero_zero (k : ℕ) : (P0 (2*k)).eval 0 ≠ 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,P0,Polynomial.coeff_map]
  have e := Polynomial.coeff_hermite_explicit k 0
  simp only [add_zero,Nat.choose_zero_right,Nat.cast_one,mul_one] at e
  rw [e];simp only [map_mul, map_pow,map_neg,map_one,map_natCast]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne')
def pr (k : ℕ) := (P0 (2*k)).roots.toFinset.filter (fun x => 0<x)
theorem pr_mem (k : ℕ) (x : ℝ) : x∈pr k ↔ x∈(P0 (2*k)).roots.toFinset ∧ 0<x := Finset.mem_filter
theorem pr_disjoint (k : ℕ) : Disjoint (pr k) ((pr k).image Neg.neg) := by
  rw [Finset.disjoint_left];intro x hx hy
  obtain ⟨y,hp,e⟩ := Finset.mem_image.mp hy
  have a := (pr_mem k x).mp hx; have b := (pr_mem k y).mp hp
  linarith only [a.2,b.2,e]
theorem pr_union (k : ℕ) : (P0 (2*k)).roots.toFinset=pr k ∪ (pr k).image Neg.neg := by
  ext x
  have negroot (z : ℝ) : -z∈(P0 (2*k)).roots.toFinset ↔ z∈(P0 (2*k)).roots.toFinset := by
    simp only [Multiset.mem_toFinset,Polynomial.mem_roots (Pmonic _).ne_zero,Polynomial.IsRoot,hermite_even]
  constructor
  · intro hx
    rcases lt_trichotomy x 0 with h|rfl|h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-x,(pr_mem k _).mpr ⟨(negroot x).mpr hx,neg_pos.mpr h⟩,neg_neg x⟩)
    · exact False.elim (hermite_nonzero_zero k ((Polynomial.mem_roots (Pmonic _).ne_zero).mp (Multiset.mem_toFinset.mp hx)))
    · exact Finset.mem_union_left _ ((pr_mem k _).mpr ⟨hx,h⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with h|h
    · exact ((pr_mem k x).mp h).1
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact (negroot _).mpr ((pr_mem k _).mp hy).1
theorem pr_card (k : ℕ) : (pr k).card=k := by
  have h := hermite_roots_count (2*k)
  rw [pr_union,Finset.card_union_of_disjoint (pr_disjoint k),Finset.card_image_of_injective _ neg_injective] at h
  omega
def posroot (k : ℕ) : Fin k ↪o ℝ := (pr k).orderEmbOfFin (pr_card k)
theorem posroot_pos {k : ℕ} (i : Fin k) : 0<posroot k i := ((pr_mem k _).mp ((pr k).orderEmbOfFin_mem _ i)).2
def gammaRoot (k : ℕ) (i : Fin k) := (posroot k i)^2/2
theorem gammaRoot_pos {k : ℕ} (i : Fin k) : 0<gammaRoot k i := by dsimp [gammaRoot];have := posroot_pos i;positivity
theorem gammaRoot_inc (k : ℕ) : StrictMono (gammaRoot k) := by
  intro i j ij
  have h := (posroot k).strictMono ij
  have p := posroot_pos i;have q := posroot_pos j
  dsimp [gammaRoot];nlinarith only [mul_pos (sub_pos.mpr h) (add_pos p q)]
theorem pairprod (k : ℕ) (x : ℝ) : (P0 (2*k)).eval x = ∏ z∈pr k,(x^2-z^2) := by
  classical
  calc (P0 (2*k)).eval x = ∏ z∈(P0 (2*k)).roots.toFinset,(x-z) := by
         conv_lhs => rw [hermite_prod_roots]
         simp [Polynomial.eval_prod]
       _ = _ := by
         rw [pr_union,Finset.prod_union (pr_disjoint k),Finset.prod_image (fun a _ b _ h => neg_injective h),← Finset.prod_mul_distrib]
         apply Finset.prod_congr rfl;intro z _;ring
theorem gammaProd (k : ℕ) (x : ℝ) :
    (P0 (2*k)).eval x / 2^k = ∏ i:Fin k,(x^2/2-gammaRoot k i) := by
  classical
  let rew := (pr k).orderIsoOfFin (pr_card k)
  rw [pairprod,← Finset.prod_coe_sort (pr k) (fun z => x^2-z^2),← Equiv.prod_comp (rew.toEquiv) (fun z : pr k => x^2-(z:ℝ)^2)]
  change (∏ i:Fin k,(x^2-(posroot k i)^2))/2^k = _
  rw [show (2:ℝ)^k=∏ _:Fin k,(2:ℝ) by simp,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl;intro i _;dsimp [gammaRoot];ring
end Wick
end
end

section
open Real Polynomial Set Filter Topology
noncomputable section
namespace Wick
def beforeLast (m : ℕ) := posroot (m+2) ⟨m,by omega⟩
def lastRoot (m : ℕ) := posroot (m+2) (Fin.last (m+1))
theorem boundPair (m : ℕ) : 0 < beforeLast m ∧ beforeLast m < lastRoot m := by
  constructor
  · exact posroot_pos _
  · exact (posroot _).strictMono (show (⟨m,by omega⟩:Fin (m+2))<Fin.last (m+1) from Nat.lt_succ_self _)
end Wick
end
end
section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def cis (α : ℝ) := Complex.exp ((α:ℂ)*I)
theorem cis_add (x y : ℝ) : cis (x+y)=cis x*cis y := by simp [cis,add_mul,Complex.exp_add]
theorem cis_re (x : ℝ) : (cis x).re=Real.cos x := by simp [cis,Complex.exp_re]
theorem cis_norm (x : ℝ) : ‖cis x‖=1 := by simp [cis,Complex.norm_exp]
def ampP (r : ι → ℝ) (x : ℝ) := (∏ i, |x-r i|)^(((Fintype.card ι):ℝ)⁻¹)
def above (r : ι → ℝ) (x : ℝ) := (Finset.univ.filter (fun i => x<r i)).card
def shellPhase (r : ι → ℝ) (x : ℝ) := (above r x:ℝ)*π/(Fintype.card ι)
theorem factor_cis (v p : ℝ) : (v:ℂ)^(p:ℂ)=(|v|^p:ℝ)*cis ((if v<0 then π else 0)*p) := by
  rw [Complex.cpow_ofReal,Complex.norm_real,Real.norm_eq_abs]
  by_cases h : v<0
  · rw [if_pos h,Complex.arg_ofReal_of_neg h];simp [cis,Complex.exp_mul_I]
  · rw [if_neg h,Complex.arg_ofReal_of_nonneg (le_of_not_gt h)];simp [cis]
theorem windB_real (r : ι → ℝ) (x : ℝ) : windB r (x:ℂ)=(ampP r x:ℂ)*cis (shellPhase r x) := by
  classical
  let p:ℝ:=((Fintype.card ι):ℝ)⁻¹
  have h (i : ι) : ((x:ℂ)-(r i:ℂ))^(p:ℂ) = (|x-r i|^p:ℝ)*cis ((if x<r i then π else 0)*p) := by
    simpa [sub_neg] using factor_cis (x-r i) p
  change (∏ i, ((x:ℂ)-(r i:ℂ))^(p:ℂ))=_
  simp_rw [h];rw [Finset.prod_mul_distrib]
  congr 1
  · unfold ampP;rw [← Real.finsetProd_rpow Finset.univ (fun i => |x-r i|) (fun i _ => abs_nonneg _)];push_cast;rfl
  · have sumangle : (∑ i, (if x<r i then π else 0)*p)=shellPhase r x := by
      rw [←Finset.sum_mul,← Finset.sum_filter];simp [shellPhase,above,p,div_eq_mul_inv]
    rw [←sumangle,cis,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
    rfl
theorem windB_real_pow (r : ι → ℝ) (x : ℝ) : windB r (x:ℂ)^(Fintype.card ι)=P r (x:ℂ) := by
  rw [windB,←Finset.prod_pow,P];apply Finset.prod_congr rfl;intro i _
  rw [← Complex.cpow_mul_nat];simp [Fintype.card_ne_zero]
theorem ampP_cont (r : ι → ℝ) : Continuous (ampP r) := by
  apply Continuous.rpow_const (by fun_prop)
  intro x;right;positivity
end Wick
end
end
section
open Real Complex MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wick
def hsq (x : ℝ) := x^2/2
def pdf (x : ℝ) := (Real.sqrt (2*π))⁻¹*Real.exp (-x^2/2)
def gammaPDF (h : ℝ) := Real.exp (-h)/Real.sqrt (π*h)
theorem hsq_deriv (x : ℝ) : HasDerivAt hsq x x := by
  apply ((hasDerivAt_pow 2 x).div_const 2).congr_deriv;norm_num
theorem hsq_image : hsq '' Set.Ioi 0=Set.Ioi 0 := by
  ext h;constructor
  · rintro ⟨x,hx,rfl⟩;change 0<x at hx;change 0<x^2/2;positivity
  · intro hh;change 0<h at hh;refine ⟨Real.sqrt (2*h),Real.sqrt_pos.mpr (mul_pos two_pos hh),?_⟩
    dsimp [hsq];rw [Real.sq_sqrt (mul_nonneg two_pos.le (le_of_lt hh))];ring
theorem hsq_inj : Set.InjOn hsq (Set.Ioi 0) := by
  intro x hx y hy e;dsimp [hsq] at e
  change 0<x at hx;change 0<y at hy
  exact (sq_eq_sq₀ hx.le hy.le).mp (by linarith)
theorem density_jacobian {x : ℝ} (xp : 0<x) : x*gammaPDF (hsq x)=2*pdf x := by
  dsimp [gammaPDF,hsq,pdf]
  have s : Real.sqrt (π*(x^2/2))=x*Real.sqrt (2*π)/2 := by
    have := Real.sq_sqrt (mul_nonneg Real.pi_pos.le (div_nonneg (sq_nonneg x) two_pos.le))
    have r := Real.sq_sqrt (mul_nonneg two_pos.le Real.pi_pos.le)
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith only [this,congrArg (fun u : ℝ => x^2*u/4) r]
  rw [s];field_simp [xp.ne',(Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne']
theorem square_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hi : Integrable (fun x => pdf x • f (hsq x))) :
    (∫ x, f (hsq x) ∂(gaussianReal 0 1)) = ∫ h : ℝ in Set.Ioi 0,gammaPDF h • f h := by
  have p (x : ℝ) : gaussianPDFReal 0 1 x = pdf x := by simp [pdf,gaussianPDFReal,div_eq_mul_inv]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal)≠0)];simp_rw [p]
  let g := fun x => pdf x • f (hsq x)
  have ev (x : ℝ) : g (-x)=g x := by simp [g,pdf,hsq]
  have left : (∫ x : ℝ in Set.Iic 0,g x) = ∫ x : ℝ in Set.Ioi 0,g x := by
    have h := integral_comp_neg_Ioi (0:ℝ) g
    simp only [neg_zero,ev] at h;exact h.symm
  have jac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (hsq_deriv x).hasDerivWithinAt) hsq_inj (fun h => gammaPDF h • f h)
  rw [hsq_image] at jac
  change (∫ x : ℝ,g x)=_
  rw [← integral_add_compl measurableSet_Ioi hi,compl_Ioi,left,jac]
  rw [← two_smul ℝ,← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro t ht
  dsimp [g];rw [abs_of_pos ht,smul_smul,smul_smul,density_jacobian ht]
def gammaP (k : ℕ) (h : ℝ) := ∏ i : Fin k, (h - gammaRoot k i)
end Wick
end
end
section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
def gLeft (m : ℕ) := (beforeLast m)^2/2
def gRight (m : ℕ) := (lastRoot m)^2/2
theorem gLeft_pos (m : ℕ) : 0<gLeft m := by dsimp [gLeft];have h:=(boundPair m).1;positivity
theorem gmax (m : ℕ) (i : Fin (m+2)) : gammaRoot (m+2) i ≤ gRight m := (gammaRoot_inc _).monotone (Fin.le_last i)
theorem gcount (m : ℕ) {h : ℝ} (mem : h∈Set.Ioo (gLeft m) (gRight m)) :
    above (gammaRoot (m+2)) h=1 := by
  classical
  have q : Finset.univ.filter (fun i : Fin (m+2) => h<gammaRoot (m+2) i)={Fin.last (m+1)} := by
    ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hh;by_contra ne
      have l : (i:ℕ)≤ m := by by_contra! n;exact ne (Fin.ext (by change i.val=m+1;omega))
      have q := (gammaRoot_inc (m+2)).monotone (show i≤(⟨m,by omega⟩:Fin (m+2)) from l)
      change gammaRoot (m+2) i≤gLeft m at q
      linarith only [hh,q,mem.1]
    · rintro rfl;exact mem.2
  unfold above;rw [q];simp
def modeAngle {k : ℕ} (j : Fin k) := π*(2*(j.val:ℝ)+1)/(k:ℝ)
def mode (r : Fin k → ℝ) (α L h : ℝ) := Complex.exp (cis α*(L:ℂ)*windB r (h:ℂ))
theorem mode_eval {k : ℕ} [NeZero k] (r : Fin k → ℝ) (α L h : ℝ) :
    mode r α L h=Complex.exp ((L*ampP r h:ℝ)*cis (α+(above r h:ℝ)*π/k)) := by
  rw [mode,windB_real,cis_add];simp [shellPhase,Complex.ofReal_mul];ring_nf
end Wick
end
end
section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
theorem arm_lower {k : ℕ} [NeZero k] (j : Fin k) : π/(k:ℝ)≤ modeAngle j := by
  dsimp [modeAngle];gcongr;exact (le_mul_iff_one_le_right Real.pi_pos).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) j.val])
theorem arm_rev {k : ℕ} [NeZero k] (j : Fin k) : modeAngle j.rev=2*π-modeAngle j := by
  have a : j.rev.val+j.val+1=k := by rw [Fin.val_rev];omega
  have e : (j.rev.val:ℝ)+(j.val:ℝ)+1=k := by exact_mod_cast a
  unfold modeAngle
  rw [show 2*(j.rev.val:ℝ)+1=2*k-(2*(j.val:ℝ)+1) by linarith only [e]]
  field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne k): (k:ℝ)≠0)] <;> ring
def positiveArm {k : ℕ} (j : Fin k) : Fin k := if modeAngle j≤π then j else j.rev
theorem positive_le {k : ℕ} [NeZero k] (j : Fin k) : modeAngle (positiveArm j)≤π := by
  unfold positiveArm;split_ifs with h
  · exact h
  · rw [arm_rev];linarith
theorem amp_nonneg {k : ℕ} (r : Fin k → ℝ) (x : ℝ) : 0≤ampP r x := by unfold ampP;positivity
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem gamma_nonneg (x : ℝ) : 0≤gammaPDF x := by unfold gammaPDF;positivity
theorem gamma_cont : ContinuousOn gammaPDF (Set.Ioi 0) := by
  intro x hx
  refine (continuous_neg.rexp.continuousAt.div (Real.continuous_sqrt.continuousAt.comp (continuous_const.mul continuous_id).continuousAt) ?_).continuousWithinAt
  exact (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hx)).ne'
theorem gamma_int : IntegrableOn gammaPDF (Set.Ioi (0:ℝ)) := by
  have b:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=-(1/2:ℝ)) (b:=1) (by norm_num) one_pos one_pos
  apply IntegrableOn.congr_fun (b.const_mul ((Real.sqrt π)⁻¹)) _ measurableSet_Ioi
  intro x hx;change 0<x at hx;unfold gammaPDF;dsimp only
  rw [Real.rpow_neg hx.le,← Real.sqrt_eq_rpow,Real.rpow_one,neg_one_mul,Real.sqrt_mul Real.pi_pos.le];ring
theorem rho_real {x : ℝ} (xp : 0<x) :
    rho (x:ℂ) = ((π*gammaPDF x:ℝ):ℂ) := by
  have q : 0≤π/x := div_nonneg Real.pi_pos.le xp.le
  rw [rho,←Complex.ofReal_neg,←Complex.ofReal_exp,←Complex.ofReal_div,←Complex.ofReal_cpow q,←Real.sqrt_eq_rpow,←Complex.ofReal_mul]
  congr 1;unfold gammaPDF;rw [Real.sqrt_div Real.pi_pos.le,Real.sqrt_mul Real.pi_pos.le]
  field_simp [(Real.sqrt_pos.mpr xp).ne',(Real.sqrt_pos.mpr Real.pi_pos).ne']
  nlinarith only [Real.sq_sqrt Real.pi_pos.le]
def mass (s : Set ℝ) := ∫ x:ℝ in s,gammaPDF x
def massMode {k : ℕ} (r : Fin k→ℝ) (α : ℝ) (s : Set ℝ) (z : ℂ) :=
  ∫ x:ℝ in s,(gammaPDF x:ℂ)*Complex.exp (z*(cis α*windB r (x:ℂ)))
theorem massMode_diff {k : ℕ} [NeZero k] (r : Fin k→ℝ) (α : ℝ) {s : Set ℝ} (hs : MeasurableSet s) {R : ℝ}
    (inc : s⊆Set.Ioc 0 R) : Differentiable ℂ (massMode r α s) := by
  let w:=fun x:ℝ => cis α*windB r (x:ℂ)
  let M:=R+∑ i, |r i|
  have cw : ContinuousOn w s := continuousOn_const.mul ((windB_cont r).comp Complex.continuous_ofReal.continuousOn (fun (x:ℝ) _ => (show 0≤(x:ℂ).im by simp)))
  have cb (x : ℝ) (hx : x∈s) : ‖w x‖≤M := by
    have q:=inc hx
    dsimp [w];rw [norm_mul,cis_norm,one_mul]
    exact (windB_le r _).trans (by simpa [M,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q.1] using add_le_add_left q.2 (∑ i,|r i|))
  have gc := gamma_cont.mono (fun _ h => (inc h).1)
  have gi := gamma_int.mono_set (fun _ h => (inc h).1)
  intro z
  let F:=fun (b:ℂ) (x:ℝ) => (gammaPDF x:ℂ)*Complex.exp (b*w x)
  let D:=fun (b:ℂ) (x:ℝ) => w x*F b x
  let T:=max M 0
  let B:=Real.exp ((‖z‖+1)*T)
  have tp : 0≤T := le_max_right _ _
  have wp (x:ℝ) (hx:x∈s) := (cb x hx).trans (le_max_left M 0)
  have cf(b:ℂ) : ContinuousOn (F b) s :=
    (Complex.continuous_ofReal.continuousOn.comp gc (Set.mapsTo_univ _ _)).mul (continuousOn_const.mul cw).cexp
  have bd (b:ℂ) (hb : ‖b‖≤‖z‖+1) (x:ℝ) (hx:x∈s) : ‖F b x‖≤gammaPDF x*B := by
    dsimp [F,B];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gamma_nonneg _),Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (gamma_nonneg _)
    apply Real.exp_le_exp.mpr
    exact (Complex.re_le_norm _).trans (by rw [norm_mul];exact mul_le_mul hb (wp x hx) (norm_nonneg _) (by positivity))
  have fi : IntegrableOn (F z) s := by
    refine (gi.mul_const B).mono' ((cf z).aestronglyMeasurable hs) ?_
    filter_upwards [ae_restrict_mem hs] with x hx;exact bd z (by linarith) x hx
  have n : {b:ℂ|‖b‖<‖z‖+1}∈𝓝 z := IsOpen.mem_nhds (isOpen_lt continuous_norm continuous_const) (by simp)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (bound:=fun x => T*(gammaPDF x*B)) n
    (Eventually.of_forall (fun b => (cf b).aestronglyMeasurable hs)) fi ((cw.mul (cf z)).aestronglyMeasurable hs) _
    ((gi.mul_const B).const_mul T) (ae_of_all _ (fun x b _ => ?_))).2.differentiableAt
  · filter_upwards [ae_restrict_mem hs] with x hx
    intro b hb;rw [show D b x=w x*F b x from rfl,norm_mul]
    exact mul_le_mul (wp x hx) (bd b (le_of_lt hb) x hx) (norm_nonneg _) tp
  · have d:=(((hasDerivAt_id b).mul_const (w x)).cexp).const_mul (gammaPDF x:ℂ)
    simpa [F,D,mul_comm,mul_left_comm,mul_assoc] using d
end Wick
end
end
section
namespace OMA.P_mo_507347_R1_H1
open MeasureTheory ProbabilityTheory Complex Filter Topology Set
open scoped BigOperators NNReal Real
lemma aeval_int_poly_continuous (p : Polynomial ℤ) :
    Continuous (fun x : ℝ => (Polynomial.aeval x p : ℝ)) := by
  have h : (fun x : ℝ => (Polynomial.aeval x p : ℝ)) =
      fun x => (Polynomial.map (Int.castRingHom ℝ) p).eval x := by
    funext x; simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [h]
  exact (Polynomial.map (Int.castRingHom ℝ) p).continuous
lemma integrable_gaussianReal_iff_mul_pdf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    Integrable f (gaussianReal 0 1) ↔
      Integrable (fun y : ℝ => gaussianPDFReal 0 1 y • f y) volume := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hmeas : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
  have htop : ∀ᵐ x ∂volume, gaussianPDF 0 1 x < ⊤ := ae_of_all _ (fun _ => gaussianPDF_lt_top)
  rw [integrable_withDensity_iff_integrable_smul' hmeas htop]
  simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)]
theorem dGaussPoly(p:Polynomial ℤ):
 Integrable (fun x:ℝ=>(Polynomial.aeval x p:ℝ)) (gaussianReal 0 1):=by
 induction p using Polynomial.induction_on' with
 | add p q ip iq =>
   apply (ip.add iq).congr;filter_upwards with x;exact (map_add (Polynomial.aeval x) p q).symm
 | monomial n a =>
   have idp:MemLp (id:ℝ→ℝ) n (gaussianReal 0 1):=memLp_id_gaussianReal' _ (by simp)
   have ii:Integrable (fun x:ℝ=>x^n) (gaussianReal 0 1):=by
     apply idp.integrable_norm_pow'.mono' ((continuous_id.pow n).aestronglyMeasurable)
     exact ae_of_all _ (fun x=>by simp [norm_pow])
   simp only [Polynomial.aeval_monomial];exact ii.const_mul _
lemma integrable_H_abs_pow(k m:ℕ):
 Integrable (fun x:ℝ=>|OMA.S_mo_507347.H (2*k) x|^m) (gaussianReal 0 1):=by
 have i:=((dGaussPoly ((Polynomial.hermite (2*k))^m)).abs).div_const (Real.sqrt ((2*k).factorial:ℝ)^m)
 simpa only [OMA.S_mo_507347.H,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_pow,map_pow,abs_pow] using i
noncomputable def E_k (k : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, z ^ m / ((k * m).factorial : ℂ)
noncomputable def alpha (k : ℕ) (j : Fin k) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi * (2 * (j.val : ℝ) + 1) / (k : ℝ) : ℝ) : ℂ))
lemma E_k_neg_pow {k : ℕ} (hk : 1 ≤ k) (w : ℂ) :
    E_k k (-(w ^ k)) = ((k : ℂ)⁻¹) * ∑ j : Fin k, Complex.exp (alpha k j * w) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ j : Fin k, Complex.exp (alpha k j * w) =
      ∑' r : ℕ, (alpha k j * w) ^ r / (r.factorial : ℂ) := by
    intro j
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  simp_rw [hexp]
  have hsum : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      Summable (fun r : ℕ => (alpha k j * w) ^ r / (r.factorial : ℂ)) := fun j _ =>
    Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖alpha k j * w‖)
      (fun r => by rw [norm_div, norm_pow, Complex.norm_natCast])
  rw [← Summable.tsum_finsetSum hsum]
  rw [← tsum_mul_left]
  let α₀ : ℂ := Complex.exp (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ))
  let ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ))
  have hαj : ∀ j : Fin k, alpha k j = α₀ * ω ^ j.val := by
    intro j
    dsimp [alpha, α₀, ω]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hα0k : α₀ ^ k = -1 := by
    dsimp [α₀]
    rw [← Complex.exp_nat_mul]
    have harg : (k : ℂ) * (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ)) = Real.pi * Complex.I := by
      push_cast
      field_simp [hk0]
    rw [harg, Complex.exp_pi_mul_I]
  have hωk : ω ^ k = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (k : ℂ) * (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ)) = 2 * Real.pi * Complex.I := by
      push_cast
      field_simp [hk0]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hinner : ∀ r : ℕ, (k : ℂ)⁻¹ * ∑ j : Fin k, (alpha k j * w) ^ r / (r.factorial : ℂ) =
      if k ∣ r then (-1 : ℂ) ^ (r / k) * w ^ r / (r.factorial : ℂ) else 0 := by
    intro r
    have hfactor : ∑ j : Fin k, (alpha k j * w) ^ r / (r.factorial : ℂ) =
        (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * ∑ j ∈ Finset.range k, (ω ^ r) ^ j := by
      calc ∑ j : Fin k, (alpha k j * w) ^ r / (r.factorial : ℂ)
          = ∑ j : Fin k, (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * (ω ^ r) ^ j.val := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hαj j, mul_pow, mul_pow, ← pow_mul, mul_comm j.val r, pow_mul]
            ring
        _ = (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * ∑ j : Fin k, (ω ^ r) ^ j.val := by
            rw [← Finset.mul_sum]
        _ = (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * ∑ j ∈ Finset.range k, (ω ^ r) ^ j := by
            rw [Fin.sum_univ_eq_sum_range]
    rw [hfactor]
    split_ifs with hdvd
    · obtain ⟨m, rfl⟩ := hdvd
      have hωr : ω ^ (k * m) = 1 := by rw [pow_mul, hωk, one_pow]
      have hαr : α₀ ^ (k * m) = (-1 : ℂ) ^ m := by rw [pow_mul, hα0k]
      rw [hωr, hαr, Nat.mul_div_cancel_left m hk]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      field_simp [hk0]
    · have hωne : ω ^ r ≠ 1 := by
        intro h1
        dsimp [ω] at h1
        rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have hEqC : ((r : ℂ) / (k : ℂ)) = (n : ℂ) := by
          have h2 : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
          have : ((r : ℂ) / (k : ℂ)) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
            calc ((r : ℂ) / (k : ℂ)) * (2 * Real.pi * Complex.I)
                = (r : ℂ) * (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ)) := by
                  push_cast; ring
              _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          exact mul_right_cancel₀ h2 this
        have hEqZ : (r : ℤ) = (k : ℤ) * n := by
          have hC : (r : ℂ) = (k : ℂ) * (n : ℂ) := by
            rwa [div_eq_iff hk0, mul_comm] at hEqC
          exact_mod_cast hC
        have hn0 : 0 ≤ n := by nlinarith
        lift n to ℕ using hn0
        exact hdvd ⟨n, by exact_mod_cast hEqZ⟩
      have hgeom : ∑ j ∈ Finset.range k, (ω ^ r) ^ j = 0 := by
        have hmul := geom_sum_mul (ω ^ r) k
        have hpow : (ω ^ r) ^ k = 1 := by rw [← pow_mul, mul_comm r k, pow_mul, hωk, one_pow]
        rw [hpow, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hωne)
      rw [hgeom, mul_zero, mul_zero]
  simp_rw [hinner]
  dsimp [E_k]
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun m => k * m.1) ?_ ?_ ?_
  · intro m₁ m₂ h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hk h)
  · intro r hr
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hr
    obtain ⟨hdvd, hne⟩ := hr
    obtain ⟨m, rfl⟩ := hdvd
    refine ⟨⟨m, ?_⟩, rfl⟩
    simp only [Function.mem_support, ne_eq]
    intro hzero
    apply hne
    rw [Nat.mul_div_cancel_left m hk]
    rw [show (-w ^ k) ^ m = (-1 : ℂ) ^ m * (w ^ k) ^ m by rw [← mul_pow, neg_one_mul],
      ← pow_mul] at hzero
    exact hzero
  · intro m
    rw [if_pos (dvd_mul_right k m.1), Nat.mul_div_cancel_left m.1 hk]
    rw [show (-w ^ k) ^ m.1 = (-1 : ℂ) ^ m.1 * (w ^ k) ^ m.1 by rw [← mul_pow, neg_one_mul],
      pow_mul]
noncomputable def He_C (k : ℕ) (z : ℂ) : ℂ :=
  Polynomial.aeval z (Polynomial.hermite (2 * k))
noncomputable def H_C (k : ℕ) (z : ℂ) : ℂ :=
  He_C k z / (Real.sqrt ((2 * k).factorial : ℝ) : ℂ)
lemma H_C_ofReal (k : ℕ) (x : ℝ) :
    H_C k (x : ℂ) = (OMA.S_mo_507347.H (2 * k) x : ℂ) := by
  simp only [H_C, He_C, OMA.S_mo_507347.H, Complex.ofReal_div]
  congr 1
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp only [zsmul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_pow]
lemma H_C_continuous (k : ℕ) : Continuous (H_C k) := by
  have hdef : H_C k = fun z : ℂ =>
      Polynomial.aeval z (Polynomial.hermite (2 * k)) / (Real.sqrt ((2 * k).factorial : ℝ) : ℂ) := rfl
  rw [hdef]
  have h : Continuous (fun z : ℂ => Polynomial.aeval z (Polynomial.hermite (2 * k))) := by
    have heq : (fun z : ℂ => Polynomial.aeval z (Polynomial.hermite (2 * k))) =
        fun z : ℂ => ∑ j ∈ Finset.range (2 * k + 1),
          (((Polynomial.hermite (2 * k)).coeff j : ℤ) : ℂ) * z ^ j := by
      ext z
      rw [Polynomial.aeval_eq_sum_range'
        (lt_of_le_of_lt (Polynomial.natDegree_hermite (n := 2 * k)).le (Nat.lt_succ_self _))]
      congr 1; ext j
      simp [zsmul_eq_mul]
    rw [heq]
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_pow j))
  exact h.div_const _
noncomputable def R_conv (k : ℕ) : ℝ :=
  Real.sqrt ((2 * k).factorial : ℝ) / (2 : ℝ) ^ k
lemma R_conv_pos (k : ℕ) : 0 < R_conv k := by
  dsimp [R_conv]
  exact div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))) (by positivity)
noncomputable def momentC (k m : ℕ) : ℂ :=
  ((∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ m ∂(gaussianReal 0 1) : ℝ) : ℂ)
noncomputable def A_series (k : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, ((-1 : ℂ) ^ m * momentC k m / ((k * m).factorial : ℂ)) * z ^ m
end OMA.P_mo_507347_R1_H1
end
section
namespace OMA.P_mo_507347_R1_H1
open MeasureTheory ProbabilityTheory Complex Filter Topology Set
open scoped BigOperators NNReal Real
end OMA.P_mo_507347_R1_H1
end
section
open MeasureTheory ProbabilityTheory Real Complex Set Finset Filter Topology
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end

section
open MeasureTheory ProbabilityTheory Real Complex Set Finset Filter Topology
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def fullMode (k : ℕ) (r : Fin k→ℝ) (L x : ℝ) :=
  ((k:ℂ)⁻¹)* ∑ j:Fin k, mode r (modeAngle j) L x
theorem rc_factor (k : ℕ) (x : ℝ) : R_conv k*OMA.S_mo_507347.H (2*k) x=gammaP k (hsq x) := by
  have p : (P0 (2*k)).eval x=Polynomial.aeval x (Polynomial.hermite (2*k)) := by rw [P0,Polynomial.eval_map,Polynomial.aeval_def];rfl
  have q:=gammaProd k x
  change _=∏ i:Fin k,(x^2/2-gammaRoot k i)
  rw [←q,p,R_conv,OMA.S_mo_507347.H]
  field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne']
theorem root_P_real (r : Fin k→ℝ) (h:ℝ) : P r (h:ℂ) = ((∏ i,(h-r i)):ℝ) := by unfold P;push_cast;rfl
theorem E_real_filter {k : ℕ} [NeZero k] (L x : ℝ) :
    E_k k (-((R_conv k*L^k:ℝ):ℂ)*H_C k (x:ℂ))=fullMode k (gammaRoot k) L (hsq x) := by
  let r:=gammaRoot k
  let v:=windB r ((hsq x:ℝ):ℂ)
  have id : -((R_conv k*L^k:ℝ):ℂ)*H_C k (x:ℂ) = -(((L:ℂ)*v)^k) := by
    rw [H_C_ofReal,mul_pow,show v^k=P r (hsq x:ℂ) by simpa [v] using windB_real_pow r (hsq x),root_P_real,←Complex.ofReal_pow]
    norm_cast
    change -(R_conv k*L^k)*OMA.S_mo_507347.H (2*k) x= -(L^k*gammaP k (hsq x))
    rw [←rc_factor];ring
  rw [id,E_k_neg_pow (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))]
  congr 1;apply Finset.sum_congr rfl;intro i _
  have a : alpha k i=cis (modeAngle i) := by unfold alpha cis modeAngle;rw [mul_comm I]
  rw [a];unfold mode;congr 1;dsimp only [v,r];ring
theorem norm_fullMode {k : ℕ} [NeZero k] (r : Fin k→ℝ) {L x : ℝ} (lp:0≤L) (xp:0≤x) :
    ‖fullMode k r L x‖≤Real.exp (L*(x+∑ i,|r i|)) := by
  let B:=Real.exp (L*(x+∑ i,|r i|))
  have ub(i : Fin k) : ‖mode r (modeAngle i) L x‖≤B := by
    rw [mode,Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_mul,cis_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lp]
    apply mul_le_mul_of_nonneg_left _ lp
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg xp] using windB_le r (x:ℂ)
  have ss: ‖∑ i:Fin k,mode r (modeAngle i) L x‖≤k*B :=
    (norm_sum_le ..).trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>ub i))
  rw [fullMode,norm_mul,norm_inv,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left ss (by positivity)).trans_eq (by rw [←mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne k)),one_mul])
theorem fullMode_cont {k : ℕ} [NeZero k] (r:Fin k→ℝ) (L:ℝ) : Continuous (fullMode k r L) := by
  have w : Continuous (fun x:ℝ=>windB r (x:ℂ)) :=
    continuousOn_univ.mp ((windB_cont r).comp Complex.continuous_ofReal.continuousOn (fun x _ => (show 0≤(x:ℂ).im by simp)))
  apply continuous_const.mul;apply continuous_finsetSum;intro i _
  exact (continuous_const.mul w).cexp
theorem small_full_integrable {k : ℕ} [NeZero k] (r:Fin k→ℝ) {L:ℝ} (lp:0≤L) (ls:L≤1/2) :
    Integrable (fun x:ℝ => pdf x • fullMode k r L (hsq x)) := by
  let M:=∑ i, |r i|
  let C:=(Real.sqrt (2*π))⁻¹*Real.exp (L*M)
  have cc : Continuous fun x:ℝ => pdf x • fullMode k r L (hsq x) :=
    (show Continuous pdf by unfold pdf;fun_prop).smul ((fullMode_cont r L).comp (by unfold hsq;fun_prop))
  apply ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)).const_mul C).mono' cc.aestronglyMeasurable
  filter_upwards with x
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by dsimp [pdf];positivity)]
  have sm:=mul_le_mul_of_nonneg_left (norm_fullMode r lp (x:=hsq x) (by dsimp [hsq];positivity)) (show 0≤pdf x by dsimp [pdf];positivity)
  apply sm.trans;dsimp [pdf,hsq,C]
  rw [mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity);apply Real.exp_le_exp.mpr
  dsimp [M];nlinarith only [mul_le_mul_of_nonneg_right ls (sq_nonneg x)]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem mode_cont {k : ℕ} [NeZero k] (r : Fin k→ℝ) (α L : ℝ) : Continuous (mode r α L) := by
  have w : Continuous (fun x:ℝ=>windB r (x:ℂ)) :=
    continuousOn_univ.mp ((windB_cont r).comp Complex.continuous_ofReal.continuousOn (fun x _ => (show 0≤(x:ℂ).im by simp)))
  exact (continuous_const.mul w).cexp
theorem gamma_mode_Ioi {k : ℕ} [NeZero k] (r : Fin k→ℝ) (α : ℝ) {L : ℝ} (lp:0≤L) (lb:L<1) :
    IntegrableOn (fun x:ℝ => (gammaPDF x:ℂ)*mode r α L x) (Set.Ioi 0) := by
  let M:=∑ i, |r i|
  let C:=Real.exp (L*M)/(Real.sqrt π)
  have cp : 0≤C := by unfold C;positivity
  have d:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=-(1/2:ℝ)) (b:=1-L) (by norm_num) one_pos (sub_pos.mpr lb)
  have co : ContinuousOn (fun x:ℝ => (gammaPDF x:ℂ)*mode r α L x) (Set.Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn gamma_cont).mul (mode_cont r α L).continuousOn
  apply (d.const_mul C).mono' (co.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0<x at hx
  have nbd : ‖mode r α L x‖≤Real.exp (L*(x+M)) := by
    rw [mode,Complex.norm_exp];apply Real.exp_le_exp.mpr;apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_mul,cis_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lp]
    exact mul_le_mul_of_nonneg_left (by simpa [M,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] using windB_le r (x:ℂ)) lp
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gamma_nonneg _)]
  apply (mul_le_mul_of_nonneg_left nbd (gamma_nonneg x)).trans_eq
  dsimp only [gammaPDF,C];rw [Real.sqrt_mul Real.pi_pos.le,Real.rpow_neg hx.le,←Real.sqrt_eq_rpow,Real.rpow_one]
  field_simp [(Real.sqrt_pos.mpr hx).ne',(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [←Real.exp_add,←Real.exp_add];congr 1;ring
theorem massMode_int {k : ℕ} [NeZero k] (r : Fin k→ℝ) (α L : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    {R : ℝ} (inc : s⊆Set.Ioc 0 R) :
    IntegrableOn (fun h:ℝ => (gammaPDF h:ℂ)*mode r α L h) s := by
  let B:=Real.exp (|L| *(R+∑ i, |r i|))
  have gs : s⊆Set.Ioi 0 := fun x hx => (inc hx).1
  have co := (Complex.continuous_ofReal.comp_continuousOn (gamma_cont.mono gs)).mul (mode_cont r α L).continuousOn
  apply ((gamma_int.mono_set gs).mul_const B).mono' (co.aestronglyMeasurable hs)
  filter_upwards [ae_restrict_mem hs] with h hh
  change ‖(gammaPDF h:ℂ)*mode r α L h‖≤gammaPDF h*B
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gamma_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (gamma_nonneg _)
  rw [mode,Complex.norm_exp]
  apply Real.exp_le_exp.mpr;apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,cis_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (windB_le r _).trans (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inc hh).1] using add_le_add_left (inc hh).2 (∑ i,|r i|))
theorem massMode_as_integral {k : ℕ} (r : Fin k→ℝ) (α L : ℝ) (s : Set ℝ) :
    massMode r α s (L:ℂ) = ∫ x:ℝ in s, (gammaPDF x:ℂ)*mode r α L x := by
  unfold massMode mode;congr 1;ext x;congr 2;ring
theorem gamma_tail_eq {k : ℕ} [NeZero k] (r : Fin k→ℝ) (α L a : ℝ) (ap:0<a) :
    (∫ x:ℝ in Set.Ioi a,integrand r ((L:ℂ)*cis α) (x:ℂ)) =
      (π:ℂ)*(∫ x:ℝ in Set.Ioi a,(gammaPDF x:ℂ)*mode r α L x) := by
  rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
  dsimp only;rw [integrand,rho_real (ap.trans hx),mode,Complex.ofReal_mul];ring_nf
theorem mode_fold_re {k : ℕ} [NeZero k] (r : Fin k→ℝ) (j : Fin k) (L h : ℝ) (hr : ∀ i,r i≤h) :
    (mode r (modeAngle j) L h).re=(mode r (modeAngle (positiveArm j)) L h).re := by
  have z : above r h=0 := by simp [above,Finset.filter_eq_empty_iff.mpr (fun i _ => not_lt.mpr (hr i))]
  unfold positiveArm
  split_ifs with hj
  · rfl
  · rw [arm_rev,mode_eval,mode_eval,z];simp only [Nat.cast_zero,zero_mul,zero_div,add_zero,Complex.exp_re,Complex.re_ofReal_mul,Complex.im_ofReal_mul,cis_re]
    have im(θ:ℝ) : (cis θ).im=Real.sin θ := by simp [cis,Complex.exp_im]
    simp [im,Real.cos_two_pi_sub,Real.sin_two_pi_sub]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem int_split {a b : ℝ} (ab : a≤b) {f:ℝ→ℂ} (h : IntegrableOn f (Set.Ioi a)) :
    (∫ x:ℝ in Set.Ioi a,f x)=(∫ x:ℝ in Set.Ioc a b,f x)+(∫ x:ℝ in Set.Ioi b,f x) := by
  have e:=setIntegral_union (f:=f) (s:=Set.Ioc a b) (t:=Set.Ioi b) Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (h.mono_set (fun _ hc => hc.1)) (h.mono_set (Set.Ioi_subset_Ioi ab))
  rwa [Set.Ioc_union_Ioi_eq_Ioi ab] at e
theorem normed_full {k : ℕ} [NeZero k] (r : Fin k→ℝ) {L : ℝ} (lp:0≤L) (ls:L<1) :
    (∫ x:ℝ in Set.Ioi 0,gammaPDF x • fullMode k r L x) =
      (k:ℂ)⁻¹*∑ j:Fin k, ∫ x:ℝ in Set.Ioi 0,(gammaPDF x:ℂ)*mode r (modeAngle j) L x := by
  rw [←integral_finsetSum Finset.univ (fun j _=>gamma_mode_Ioi r (modeAngle j) lp ls),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro x _
  simp only [fullMode,Complex.real_smul,←Finset.mul_sum];ring
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem re_analytic_real {f:ℂ→ℂ} {x:ℝ} (h:AnalyticAt ℂ f (x:ℂ)) :
    AnalyticAt ℝ (fun x:ℝ => (f (x:ℂ)).re) x :=
  (Complex.reCLM.analyticAt _).comp (h.restrictScalars.comp (Complex.ofRealCLM.analyticAt _))
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory Polynomial
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set Finset
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set Filter Topology
noncomputable section
namespace Wick
def coord (n : ℕ) := Function.invFun (phase n)
def Wphase (n : ℕ) (p s : ℝ) := weight n (p/2+1) ((p-2)/4) (coord n |s|)
def window (k j : ℕ) (p t : ℝ) := |Real.cos t|^p * Wphase (2*k-1) p (t+j*π)
def lobe (k j : ℕ) (p : ℝ) := ∫ t : ℝ in -(π/2)..π/2,window k j p t
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end

section
open Complex Real Filter Set Topology MeasureTheory ProbabilityTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem int_gamma_cont {f:ℝ→ℝ} (fc:Continuous f) {a b:ℝ} (a0:0≤a) :
    IntegrableOn (fun x=>gammaPDF x*f x) (Ioc a b) := by
  obtain ⟨C,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc a b) fc.continuousOn
  have gs:Ioc a b⊆Ioi 0:=fun x hx=>a0.trans_lt hx.1
  apply ((gamma_int.mono_set gs).mul_const C).mono' (((gamma_cont.mono gs).mul fc.continuousOn).aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (gamma_nonneg x)]
  exact mul_le_mul_of_nonneg_left (hC x ⟨hx.1.le,hx.2⟩) (gamma_nonneg _)
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem normal_moment (k n:ℕ):
    R_conv k^n*(momentC k n).re=∫ x:ℝ in Set.Ioi 0,gammaPDF x*(gammaP k x)^n := by
  let g:=fun x:ℝ=>(OMA.S_mo_507347.H (2*k) x)^n
  have gi:Integrable g (gaussianReal 0 1):=by
    have co : Continuous g:=((aeval_int_poly_continuous _).div_const _).pow n
    exact (integrable_H_abs_pow k n).mono' co.aestronglyMeasurable
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_pow])
  have fe(x:ℝ):(gammaP k (hsq x))^n=R_conv k^n*g x:=by rw [←rc_factor,mul_pow]
  let f:=fun h:ℝ=>(gammaP k h)^n
  have hi:Integrable (fun x=>f (hsq x)) (gaussianReal 0 1):=by
    exact (gi.const_mul (R_conv k^n)).congr (ae_of_all _ fun x=>(fe x).symm)
  have hi':= (integrable_gaussianReal_iff_mul_pdf _).mp hi
  have pe(x:ℝ):pdf x=gaussianPDFReal 0 1 x:=by simp [pdf,gaussianPDFReal,div_eq_mul_inv]
  have eq:=square_law f (by simpa only [pe] using hi')
  change (∫ x:ℝ,(gammaP k (hsq x))^n ∂gaussianReal 0 1)=_ at eq
  simp_rw [fe] at eq;rw [integral_const_mul] at eq
  exact eq
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory Polynomial
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem tail_fold_at {k : ℕ} [NeZero k] (r : Fin k→ℝ) (W:ℂ→ℂ) {a R L : ℝ}
    (ap : 0<a) (ar : a≤R) (mx : ∀ i,r i ≤ R) (lp:0<L) (ls:L<1) (j : Fin k)
    (rot : (∫ x:ℝ in Set.Ioi a,integrand r ((L:ℂ)*cis (modeAngle (positiveArm j))) (x:ℂ)) =
      W ((L:ℂ)*cis (modeAngle (positiveArm j)))) :
    (∫ x:ℝ in Set.Ioi R,(gammaPDF x:ℂ)*mode r (modeAngle j) L x).re =
       (W ((L:ℂ)*cis (modeAngle (positiveArm j)))/(π:ℂ)-massMode r (modeAngle (positiveArm j)) (Set.Ioc a R) (L:ℂ)).re := by
  let g:=fun (i:Fin k) (x:ℝ) => (gammaPDF x:ℂ)*mode r (modeAngle i) L x
  let p:=positiveArm j
  have it(i:Fin k) (a':ℝ) (pa:0≤a') : IntegrableOn (g i) (Set.Ioi a') :=
    (gamma_mode_Ioi r (modeAngle i) lp.le ls).mono_set (Set.Ioi_subset_Ioi pa)
  have eq : (∫ x:ℝ in Set.Ioi R,g j x).re=(∫ x:ℝ in Set.Ioi R,g p x).re := by
    have rp:0≤R:=ap.le.trans ar
    change RCLike.re (∫ x:ℝ in Set.Ioi R,g j x)=RCLike.re (∫ x:ℝ in Set.Ioi R,g p x)
    rw [←integral_re (it j R rp),←integral_re (it p R rp)]
    apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
    change ((gammaPDF x:ℂ)*_).re=((gammaPDF x:ℂ)*_).re
    rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul,mode_fold_re r j L x (fun i=>(mx i).trans (le_of_lt hx))]
  change (∫ x in Set.Ioi R,g j x).re=_
  rw [eq]
  apply congrArg Complex.re
  have ss:=int_split ar (it p a ap.le)
  rw [gamma_tail_eq r _ L a ap] at rot
  rw [massMode_as_integral,←rot]
  change (∫ x in Set.Ioi R,g p x)=(π:ℂ)*(∫ x in Set.Ioi a,g p x)/(π:ℂ)-(∫ x in Set.Ioc a R,g p x)
  rw [mul_div_cancel_left₀ _ (show (π:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero),ss]
  abel
end Wick
end
end
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
def hcut(k j:ℕ):ℝ:=if h:0<j ∧ j≤k then gammaRoot k ⟨j-1,by omega⟩ else 0
theorem hcut_zero(k:ℕ):hcut k 0=0:=by simp [hcut]
theorem hcut_succ {k j:ℕ}(hj:j<k):hcut k (j+1)=gammaRoot k ⟨j,hj⟩:=by simp [hcut,hj]
theorem poly_lobe_sign {k j:ℕ}(jk:j<k){x:ℝ}(hx:x∈Set.Ioc (hcut k j) (hcut k (j+1))):
    gammaP k x=(-1:ℝ)^(k-j)*|gammaP k x|:=by
  let j':Fin k:=⟨j,jk⟩
  have lo(i:Fin k)(ih:i.val<j):gammaRoot k i≤x:=by
    cases j with
    | zero=>omega
    | succ q=>
      have cut:gammaRoot k ⟨q,by omega⟩≤x:=by simpa only [hcut_succ (by omega:q<k)] using hx.1.le
      exact ((gammaRoot_inc k).monotone (show i≤(⟨q,by omega⟩:Fin k) by change i.val≤q;omega)).trans cut
  have hi(i:Fin k)(ih:j≤ i.val):x≤gammaRoot k i:=(by simpa only [hcut_succ jk] using hx.2 : x≤gammaRoot k j').trans
    ((gammaRoot_inc k).monotone ih)
  have eq(i:Fin k):x-gammaRoot k i=(if i<j' then (1:ℝ) else -1)*|x-gammaRoot k i|:=by
    split_ifs with h
    · rw [one_mul,abs_of_nonneg (sub_nonneg.mpr (lo i h))]
    · rw [abs_of_nonpos (sub_nonpos.mpr (hi i (le_of_not_gt h)))];ring
  have ss:(Finset.univ.filter (fun i:Fin k=>¬i<j'))=Finset.Ici j':=by ext i;simp
  have sg:(∏ i:Fin k,(if i<j' then (1:ℝ) else -1))=(-1:ℝ)^(k-j):=by
    rw [Finset.prod_ite,ss];simp [Fin.card_Ici,j']
  unfold gammaP
  calc (∏ i:Fin k,(x-gammaRoot k i))=∏ i:Fin k,((if i<j' then (1:ℝ) else -1)*|x-gammaRoot k i|):=Finset.prod_congr rfl (fun i _=>eq i)
       _ = _:=by rw [Finset.prod_mul_distrib,sg,Finset.abs_prod]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Finset Polynomial Set
noncomputable section
namespace Wick
def rootCenter(k:ℕ):ℝ:=(k:ℝ)-1/2
theorem hermite_subleading {k:ℕ}(hk:0< k):(P0 (2*k)).coeff (2*(k-1))= -(k:ℝ)*(2*k-1):=by
  have n:2*1+(2*(k-1))=2*k:=by omega
  have m:2*(k-1)=2*k-2:=by omega
  have e:=Polynomial.coeff_hermite_explicit 1 (2*(k-1))
  rw [n,m,Nat.choose_symm (by omega : 2≤2*k),Nat.choose_two_right] at e
  have d:(2*k)*(2*k-1)/2=k*(2*k-1):=by rw [Nat.mul_assoc];omega
  rw [d] at e
  unfold P0;rw [Polynomial.coeff_map,Int.coe_castRingHom]
  rw [m,e];norm_num;push_cast [Nat.cast_sub (by omega : 1≤2*k)];ring <;> simp
theorem root_sum {k:ℕ}(hk:0< k):∑ i:Fin k,gammaRoot k i=(k:ℝ)*rootCenter k:=by
  classical
  let p:ℝ[X]:=∏ i:Fin k,(X-C ((posroot k i)^2))
  have eq:P0 (2*k)=Polynomial.expand ℝ 2 p:=by
    apply Polynomial.funext;intro x
    have e:=pairprod k x
    let rew := (pr k).orderIsoOfFin (pr_card k)
    rw [←Finset.prod_coe_sort (pr k) (fun z=>x^2-z^2),←Equiv.prod_comp (rew.toEquiv) (fun z:pr k=>x^2-(z:ℝ)^2)] at e
    change (P0 (2*k)).eval x=∏ i:Fin k,(x^2-(posroot k i)^2) at e
    rw [e];simp [p,map_prod,Polynomial.eval_prod]
  have sub:=hermite_subleading hk
  rw [eq,Polynomial.coeff_expand_mul' (by decide:0<2)] at sub
  have cf:=Polynomial.prod_X_sub_C_coeff_card_pred (Finset.univ:Finset (Fin k)) (fun i=>(posroot k i)^2) (by simpa using hk)
  simp only [Finset.card_univ,Fintype.card_fin] at cf
  change p.coeff (k-1)=_ at cf
  rw [cf] at sub
  simp only [gammaRoot,←Finset.sum_div];unfold rootCenter;linarith only [sub]
end Wick
end
end
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem outer_wind {m:ℕ}{x:ℝ}(hx:gRight m≤ x):windB (gammaRoot (m+2)) (x:ℂ)=(ampP (gammaRoot (m+2)) x:ℂ):=by
  have a:above (gammaRoot (m+2)) x=0:=by simp [above,Finset.filter_eq_empty_iff.mpr (fun i _=> not_lt.mpr ((gmax m i).trans hx))]
  rw [windB_real];simp [shellPhase,a,cis]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick.Sector
variable {m:ℕ}
set_option maxHeartbeats 650000 in
theorem uniform_E_real (L h:ℝ) : ((m+3:ℕ):ℝ)⁻¹*(∑ j:Fin (m+3:ℕ),(mode (gammaRoot (m+3:ℕ)) (modeAngle j) L h).re)=
    ∑' n:ℕ,(L^(m+3:ℕ)*(-gammaP (m+3:ℕ) h))^n/(((m+3:ℕ)*n).factorial:ℝ) := by
  let r:=gammaRoot (m+3:ℕ)
  let w:=windB r (h:ℂ)
  have eq:(E_k (m+3:ℕ) ((L^(m+3:ℕ)*(-gammaP (m+3:ℕ) h):ℝ):ℂ))=fullMode (m+3:ℕ) r L h:=by
    have rw4:w^(m+3:ℕ)=((gammaP (m+3:ℕ) h:ℝ):ℂ):=by rw [show w^(m+3:ℕ)=P r (h:ℂ) from by simpa only [w,Fintype.card_fin] using windB_real_pow r h,root_P_real];rfl
    have z:((L^(m+3:ℕ)*(-gammaP (m+3:ℕ) h):ℝ):ℂ)= -(((L:ℂ)*w)^(m+3:ℕ)):=by rw [mul_pow,rw4];push_cast;ring
    rw [z,E_k_neg_pow (by omega:1≤ (m+3:ℕ))]
    congr 1;apply Finset.sum_congr rfl;intro i _
    have a:alpha (m+3:ℕ) i=cis (modeAngle i):=by unfold alpha cis modeAngle;rw [mul_comm I]
    rw [a];unfold mode;congr 1;dsimp only [r,w];ring
  have zz:E_k (m+3:ℕ) ((L^(m+3:ℕ)*(-gammaP (m+3:ℕ) h):ℝ):ℂ)=((∑' n:ℕ,(L^(m+3:ℕ)*(-gammaP (m+3:ℕ) h))^n/(((m+3:ℕ)*n).factorial:ℝ):ℝ):ℂ):=by
    rw [E_k,Complex.ofReal_tsum];congr 1;ext n;push_cast;rfl
  have e:=congrArg Complex.re (zz.symm.trans eq)
  rw [Complex.ofReal_re] at e
  have g:(↑((m+3:ℕ):ℕ):ℂ)⁻¹=((((m+3:ℕ):ℝ)⁻¹:ℝ):ℂ):=by simp
  simpa only [fullMode,g,Complex.re_ofReal_mul,Complex.re_sum,r] using e.symm
end Wick.Sector
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick.Sector
variable {m:ℕ}
end Wick.Sector
end
end
section
open Polynomial Real Set Filter Topology
noncomputable section
namespace Wick
end Wick
end
end
end
section
open Complex Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
end Wick
end
end

section
section
open Complex Real Finset Set
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem modeAngle_le_pi_iff {k:ℕ}[NeZero k](j:Fin k):modeAngle j≤π ↔ 2*j.val+1≤ k:=by
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  rw [modeAngle,div_le_iff₀ kp,mul_le_mul_iff_right₀ Real.pi_pos]
  exact_mod_cast Iff.rfl
set_option maxHeartbeats 650000 in
theorem arm_diff_telescope {k:ℕ}[NeZero k](f:ℕ→ℝ)(fs:∀ i:Fin k,f (k-i.val)=f i.val):
  (∑ j:Fin k,f (j.val+1))-(∑ j:Fin k,f ((positiveArm j).val+1))=f 0-f (k/2):=by
  rw [←Finset.sum_sub_distrib]
  let g:=fun j:Fin k=> f (j.val+1)-f ((positiveArm j).val+1)
  change (∑ j:Fin k,g j)=_
  let e:=Fin.revPerm (n:=k)
  rw [←Equiv.sum_comp e g]
  have id(i:Fin k):g (e i)=(if i.val< k/2 then f i.val-f (i.val+1) else 0):=by
    change f (i.rev.val+1)-f ((positiveArm i.rev).val+1)=_
    by_cases less:i.val< k/2
    · rw [if_pos less,positiveArm,if_neg (fun h=> by have p:2*i.rev.val+1≤ k:=(modeAngle_le_pi_iff _).mp h;rw [Fin.val_rev] at p;omega),Fin.rev_rev]
      have ix:i.rev.val+1=k-i.val:=by rw [Fin.val_rev];omega
      rw [ix,fs]
    · rw [if_neg less,positiveArm,if_pos ((modeAngle_le_pi_iff _).mpr (by rw [Fin.val_rev];omega)),sub_self]
  simp_rw [id]
  rw [Fin.sum_univ_eq_sum_range (f:=fun i:ℕ=>if i< k/2 then f i-f (i+1) else 0)]
  have eq:(∑ i∈Finset.range k,if i< k/2 then f i-f (i+1) else 0)=∑ i∈Finset.range (k/2),(f i-f (i+1)):=by
    rw [←Finset.sum_filter];congr 1;ext i;simp;omega
  rw [eq,Finset.sum_range_sub']
set_option maxHeartbeats 650000 in
theorem real_fold_fun (X θ:ℝ):
  (Complex.exp ((X:ℂ)*cis (2*π-θ))).re=(Complex.exp ((X:ℂ)*cis θ)).re:=by
  have im(t:ℝ):(cis t).im=Real.sin t:=by simp [cis,Complex.exp_im]
  simp [Complex.exp_re,Complex.re_ofReal_mul,Complex.im_ofReal_mul,cis_re,im,Real.cos_two_pi_sub,Real.sin_two_pi_sub]
set_option maxHeartbeats 650000 in
def foldedValue(k:ℕ)(X:ℝ)(n:ℕ):ℝ:=(Complex.exp ((X:ℂ)*cis (2*π*(n:ℝ)/k))).re
set_option maxHeartbeats 650000 in
theorem last_fold_diff {k:ℕ}[NeZero k](r:Fin k→ℝ)(L h:ℝ)(last:above r h=1):
  ((∑ j:Fin k,(mode r (modeAngle j) L h).re)-
   (∑ j:Fin k,(mode r (modeAngle (positiveArm j)) L h).re))=
   Real.exp (L*ampP r h)-foldedValue k (L*ampP r h) (k/2):=by
  let X:=L*ampP r h
  let f:=foldedValue k X
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have fs(i:Fin k):f (k-i.val)=f i.val:=by
    dsimp [f,foldedValue];rw [Nat.cast_sub i.isLt.le]
    rw [show 2*π*((k:ℝ)-i.val)/k=2*π-2*π*(i.val:ℝ)/k by field_simp [kp.ne'] <;> ring,real_fold_fun]
  have val(j:Fin k):(mode r (modeAngle j) L h).re=f (j.val+1):=by
    rw [mode_eval,last];dsimp only [f,foldedValue,X]
    have eq:modeAngle j+(1:ℕ)*π/k=2*π*((j.val+1:ℕ):ℝ)/k:=by unfold modeAngle;push_cast;ring
    rw [eq]
  simp_rw [val]
  rw [arm_diff_telescope f fs]
  congr 1;simp [f,foldedValue,X,cis,←Complex.ofReal_mul,←Complex.ofReal_exp]
end Wick
end
end
end
section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
def vAvg {k:ℕ}(v:Fin k→ℝ):ℝ:=∑ i:Fin k,(k:ℝ)⁻¹*v i
theorem vWeights(k:ℕ)[NeZero k]:(∑ _:Fin k,(k:ℝ)⁻¹)=1:=by
  have kp:(k:ℝ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne k)
  simp [kp]
theorem vGeom {k:ℕ}[NeZero k](f:Fin k→ℝ)(fp:∀ i,0≤f i):
    (∏ i:Fin k,(f i)^(k:ℝ)⁻¹)≤vAvg f:=
  Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _=>(k:ℝ)⁻¹) f (fun _ _=>by positivity) (vWeights k) (fun i _=>fp i)
theorem wind_arg_form {k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im):
   (windB r z).im=‖windB r z‖*Real.sin (vAvg (fun i=>(z-(r i:ℂ)).arg)) ∧
   (windB r z).re=‖windB r z‖*Real.cos (vAvg (fun i=>(z-(r i:ℂ)).arg)):=by
  rw [windB_eq r z zp,wind,Complex.exp_im,Complex.exp_re,Complex.norm_exp]
  have eq:(L r z/(Fintype.card (Fin k):ℂ)).im=vAvg (fun i=>(z-(r i:ℂ)).arg):=by
    rw [Fintype.card_fin,show (k:ℂ)=((k:ℝ):ℂ) by simp,Complex.div_ofReal_im]
    unfold L vAvg;simp only [Complex.im_sum,Complex.log_im,←Finset.mul_sum];ring
  rw [eq];exact ⟨rfl,rfl⟩
theorem wind_im_ge {k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im):
   z.im≤(windB r z).im:=by
  let w:=(k:ℝ)⁻¹
  let p:=fun i:Fin k=>z-(r i:ℂ)
  let θ:=fun i:Fin k=>(p i).arg
  have hi(i:Fin k):(p i).im=z.im:=by simp [p]
  have mem(i:Fin k):θ i∈Set.Icc 0 π:=⟨Complex.arg_nonneg_iff.mpr ((hi i).symm ▸ zp.le),Complex.arg_le_pi _⟩
  have sn(i:Fin k):0≤Real.sin (θ i):=Real.sin_nonneg_of_mem_Icc (mem i)
  have j:=strictConcaveOn_sin_Icc.concaveOn.le_map_sum (t:=Finset.univ) (w:=fun _:Fin k=>w) (fun _ _=>by dsimp [w];positivity) (vWeights k) (fun i _=> mem i)
  simp only [smul_eq_mul] at j
  have g:= (vGeom (fun i=>Real.sin (θ i)) sn).trans j
  have kn:(k:ℝ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne k)
  have key:‖windB r z‖*(∏ i:Fin k,(Real.sin (θ i))^w)=z.im:=by
    rw [windB,norm_prod];simp_rw [Complex.norm_cpow_real];rw [←Finset.prod_mul_distrib]
    have eq(i:Fin k):‖z-(r i:ℂ)‖^(Fintype.card (Fin k):ℝ)⁻¹*Real.sin (θ i)^w=z.im^w:=by
      rw [Fintype.card_fin,←Real.mul_rpow (norm_nonneg _) (sn i),show ‖z-(r i:ℂ)‖*Real.sin (θ i)=z.im from (Complex.norm_mul_sin_arg (p i)).trans (hi i)]
    simp_rw [eq];rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.rpow_mul_natCast zp.le]
    dsimp [w];rw [inv_mul_cancel₀ kn,Real.rpow_one]
  rw [(wind_arg_form r zp).1,←key]
  exact mul_le_mul_of_nonneg_left g (norm_nonneg _)
theorem wind_norm_sq_avg {k:ℕ}[NeZero k](r:Fin k→ℝ)(z:ℂ):
   ‖windB r z‖^2≤vAvg (fun i=>(z.re-r i)^2+z.im^2):=by
  let p:=fun i:Fin k=>z-(r i:ℂ)
  have g:=vGeom (fun i=>(‖p i‖)^2) (fun i=> sq_nonneg _)
  have eq(i:Fin k):‖p i‖^2=(z.re-r i)^2+z.im^2:=by rw [Complex.sq_norm,Complex.normSq_apply];simp only [p,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero];ring
  calc ‖windB r z‖^2=(∏ i:Fin k,(‖p i‖^2)^(k:ℝ)⁻¹):=by
         rw [windB,norm_prod,←Finset.prod_pow];apply Finset.prod_congr rfl;intro i _
         rw [Complex.norm_cpow_real,Fintype.card_fin,←Real.rpow_mul_natCast (norm_nonneg _),←Real.rpow_natCast_mul (norm_nonneg _)];congr 1;ring
       _≤ _:=by simpa only [eq] using g
end Wick
end
end
section
section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem vAvg_mono {k:ℕ}{f g:Fin k→ℝ}(h:∀i,f i≤g i):vAvg f≤vAvg g:=
  Finset.sum_le_sum (fun i _=> mul_le_mul_of_nonneg_left (h i) (by positivity))
set_option maxHeartbeats 650000 in
theorem vAvg_const(k:ℕ)[NeZero k](c:ℝ):vAvg (fun _:Fin k=>c)=c:=by unfold vAvg;rw [←Finset.sum_mul,vWeights,one_mul]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem arg_cot {z:ℂ}(hp:0<z.im):π/2-z.arg=Real.arctan (z.re/z.im):=by
  have nz:z≠0:=by rintro rfl;simp at hp
  have al:0<z.arg:=lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hp.le) (by intro h;have w:=Complex.norm_mul_sin_arg z;rw [←h,Real.sin_zero,mul_zero] at w;linarith)
  have ah:z.arg<π:=Complex.arg_lt_pi_iff.mpr (Or.inr hp.ne')
  rw [←Real.arctan_tan (x:=π/2-z.arg) (by linarith) (by linarith),Real.tan_pi_div_two_sub,Real.tan_eq_sin_div_cos,Complex.sin_arg,Complex.cos_arg nz,inv_div]
  congr 1;field_simp [hp.ne',(norm_ne_zero_iff.mpr nz)]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem herm_growth (d:ℕ){x:ℝ}(xp:0<x)(xd:4*(d:ℝ)≤x^2):
  0<(P0 d).eval x ∧ x/2*(P0 d).eval x≤(P0 (d+1)).eval x:=by
  induction d with
  | zero=>norm_num [P0,Polynomial.hermite_zero,Polynomial.hermite_one];linarith
  | succ d ih=>
    have l:4*(d:ℝ)≤x^2:=by push_cast at xd;linarith
    obtain ⟨dp,last⟩:=ih l
    have pos:= (mul_pos (by positivity:0<x/2) dp).trans_le last
    have recu: (P0 ((d+1)+1)).eval x=x*(P0 (d+1)).eval x-((d:ℝ)+1)*(P0 d).eval x:=by rw [P_rec (d+1),P_der d];simp
    refine ⟨pos,?_⟩;rw [recu]
    push_cast at xd
    nlinarith only [mul_le_mul_of_nonneg_left last (by positivity:0≤x/2),mul_le_mul_of_nonneg_right xd dp.le]
set_option maxHeartbeats 650000 in
theorem gammaRoot_lt_four(k:ℕ)(i:Fin k):gammaRoot k i<4*(k:ℝ):=by
  let x:=posroot k i
  have xp:0<x:=posroot_pos i
  have e:(P0 (2*k)).eval x=0:=Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp (((pr_mem k x).mp ((pr k).orderEmbOfFin_mem _ i)).1))
  by_contra! bad
  have sq:4*((2*k:ℕ):ℝ)≤x^2:=by change 4*(k:ℝ)≤x^2/2 at bad;push_cast;linarith only [bad]
  exact (herm_growth (2*k) xp sq).1.ne' e
end Wick
end
end
end
section
open Complex Real MeasureTheory ProbabilityTheory Set Finset Filter Topology
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def dGQ:ℕ→ℚ
 | 0=>1
 | n+1=>((n:ℚ)+1/2)*dGQ n
theorem dGammaQ(n:ℕ):Real.Gamma ((n:ℝ)+1/2)=Real.sqrt π*(dGQ n:ℝ):=by
 induction n with
 | zero=>simp only [Nat.cast_zero,zero_add,dGQ,Rat.cast_one,mul_one];exact Real.Gamma_one_half_eq
 | succ n h=>
   rw [Nat.cast_succ,show (n:ℝ)+1+1/2=(n+1/2)+1 by ring,Real.Gamma_add_one (by positivity),h]
   simp only [dGQ,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat];ring
theorem dGammaMO(n:ℕ):
 IntegrableOn (fun x:ℝ=>gammaPDF x*x^n) (Ioi 0) ∧ (∫x:ℝ in Ioi 0,gammaPDF x*x^n)=(dGQ n:ℝ):=by
 let s:ℝ:=(n:ℝ)+1/2
 have sp:0<s:=by dsimp only [s];positivity
 have pp:0<Real.sqrt π:=Real.sqrt_pos.mpr Real.pi_pos
 let f:=fun x:ℝ=>Real.exp (-x)*x^(s-1)
 have e(x:ℝ)(hx:x∈Ioi (0:ℝ)):f x/Real.sqrt π=gammaPDF x*x^n:=by
  have pos:0<x:=hx
  rw [gammaPDF,Real.sqrt_mul Real.pi_pos.le,Real.sqrt_eq_rpow]
  dsimp only [f]
  rw [show s-1=(n:ℝ)-(1/2:ℝ) by dsimp only [s];ring,Real.rpow_sub pos,Real.rpow_natCast,Real.sqrt_eq_rpow x]
  ring
 have inte:IntegrableOn f (Ioi 0):=Real.GammaIntegral_convergent sp
 have eq:(∫x:ℝ in Ioi 0,gammaPDF x*x^n)=∫x:ℝ in Ioi 0,f x/Real.sqrt π:=setIntegral_congr_fun measurableSet_Ioi (fun x hx=>(e x hx).symm)
 refine ⟨(inte.div_const _).congr (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;exact e x hx),?_⟩
 rw [eq,integral_div,show (∫x:ℝ in Ioi 0,f x)=Real.Gamma s from (Real.Gamma_eq_integral sp).symm,dGammaQ]
 field_simp [pp.ne']
theorem dGQFactor(n:ℕ):(dGQ n:ℝ)≤(n.factorial:ℝ):=by
 induction n with
 | zero=>norm_num [dGQ]
 | succ n ih=>
   rw [dGQ,Nat.factorial_succ,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Nat.cast_mul,Nat.cast_succ]
   exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
theorem dShiftedGamma(C:ℝ)(cn:0≤C)(n:ℕ):
 IntegrableOn (fun h:ℝ=>gammaPDF h*(C+h)^n) (Ioi 0) ∧
 (∫h:ℝ in Ioi 0,gammaPDF h*(C+h)^n)≤(n.factorial:ℝ)*Real.exp C:=by
 let t:=fun (i:ℕ)(h:ℝ)=>((C^i)*(n.choose i:ℝ))*(gammaPDF h*h^(n-i))
 have e(h:ℝ):gammaPDF h*(C+h)^n=∑i∈range (n+1),t i h:=by
  rw [add_pow,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
  dsimp only [t];ring
 have it(i:ℕ):IntegrableOn (t i) (Ioi 0):=(dGammaMO _).1.const_mul _
 have eq:(∫h:ℝ in Ioi 0,gammaPDF h*(C+h)^n)=∑i∈range (n+1),(C^i*(n.choose i:ℝ))*(dGQ (n-i):ℝ):=by
  simp_rw [e];rw [integral_finset_sum _ (fun i _=>it i)]
  apply Finset.sum_congr rfl;intro i _;rw [show (∫h:ℝ in Ioi 0,t i h)=_ from integral_const_mul _ _,(dGammaMO _).2]
 refine ⟨?_,?_⟩
 · simp_rw [e];exact integrable_finset_sum _ (fun i _=>it i)
 rw [eq]
 apply le_trans _ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg cn (n+1)) (Nat.cast_nonneg n.factorial))
 rw [Finset.mul_sum];apply Finset.sum_le_sum;intro i hi
 have cap:=dGQFactor (n-i)
 have ci:0≤C^i*(n.choose i:ℝ):=mul_nonneg (pow_nonneg cn _) (Nat.cast_nonneg _)
 have nu:i≤n:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
 have b:(n.choose i:ℝ)*(i.factorial:ℝ)*((n-i).factorial:ℝ)=(n.factorial:ℝ):=by exact_mod_cast Nat.choose_mul_factorial_mul_factorial nu
 apply (mul_le_mul_of_nonneg_left cap ci).trans_eq
 rw [←b];field_simp [(show 0<(i.factorial:ℝ) by positivity).ne'] <;>ring
theorem dCoarseMomentBound(k n:ℕ):
 ∫x:ℝ,|OMA.S_mo_507347.H (2*k) x|^n ∂(gaussianReal 0 1) ≤
 (Real.exp (4*(k:ℝ))*((k*n).factorial:ℝ))/(R_conv k)^n:=by
 let C:ℝ:=4*(k:ℝ);let r:=gammaRoot k;let f:=fun h:ℝ=>|gammaP k h|^n
 have cn:0≤C:=by dsimp [C];positivity
 have cap(h:ℝ)(hp:0≤h):|gammaP k h|^n≤(C+h)^(k*n):=by
  have box(i:Fin k):|h-r i|≤C+h:=by
   have p:=gammaRoot_pos i;have u:=gammaRoot_lt_four k i
   change |h-gammaRoot k i|≤4*(k:ℝ)+h
   apply abs_le.mpr;constructor <;>linarith only [hp,p,u,cn]
  have b:|gammaP k h|≤(C+h)^k:=by
   rw [gammaP,Finset.abs_prod]
   apply le_trans (Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun j _=>box j)) _
   simp
  rw [pow_mul];exact pow_le_pow_left₀ (abs_nonneg _) b n
 have ef(x:ℝ):f (hsq x)=R_conv k^n*|OMA.S_mo_507347.H (2*k) x|^n:=by
  dsimp only [f];rw [←rc_factor,abs_mul,abs_of_pos (R_conv_pos k),mul_pow]
 have it:=integrable_H_abs_pow k n
 have fi:Integrable (fun x:ℝ=>f (hsq x)) (gaussianReal 0 1):=(it.const_mul _).congr (ae_of_all _ fun x=>(ef x).symm)
 have pdf_eq(x:ℝ):pdf x=gaussianPDFReal 0 1 x:=by simp [pdf,gaussianPDFReal,div_eq_mul_inv]
 have law:=square_law f (by simpa only [pdf_eq] using (integrable_gaussianReal_iff_mul_pdf _).mp fi)
 change (∫x:ℝ,f (hsq x) ∂(gaussianReal 0 1))=∫h:ℝ in Ioi 0,gammaPDF h*f h at law
 simp_rw [ef] at law
 rw [integral_const_mul] at law
 have co:Continuous f:=by dsimp [f,gammaP];fun_prop
 have dom:=dShiftedGamma C cn (k*n)
 have hf:IntegrableOn (fun h:ℝ=>gammaPDF h*f h) (Ioi 0):=dom.1.mono' ((gamma_cont.mul co.continuousOn).aestronglyMeasurable measurableSet_Ioi) (by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hp
  rw [Real.norm_of_nonneg (mul_nonneg (gamma_nonneg _) (pow_nonneg (abs_nonneg _) _))]
  exact mul_le_mul_of_nonneg_left (cap h hp.le) (gamma_nonneg _))
 apply (le_div_iff₀ (pow_pos (R_conv_pos k) n)).mpr
 rw [mul_comm,law]
 exact (setIntegral_mono_on hf dom.1 measurableSet_Ioi (fun h hp=>mul_le_mul_of_nonneg_left (cap h hp.le) (gamma_nonneg _))).trans (dom.2.trans_eq (mul_comm _ _))
lemma dAGammaIntegral {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t < R_conv k / 2) :
    A_series k (t : ℂ) =
      ∫ x : ℝ, E_k k (-(t : ℂ) * H_C k (x : ℂ)) ∂(gaussianReal 0 1) := by
  have htR : t < R_conv k := by linarith [R_conv_pos k]
  let f : ℕ → ℝ → ℂ := fun m x =>
    (-(t : ℂ) * H_C k (x : ℂ)) ^ m / ((k * m).factorial : ℂ)
  have hmeas : ∀ m, AEStronglyMeasurable (f m) (gaussianReal 0 1) := fun m => by
    have hcont : Continuous (f m) := by
      dsimp [f]
      refine ((continuous_const.mul ((H_C_continuous k).comp Complex.continuous_ofReal)).pow m).div_const _
    exact hcont.aestronglyMeasurable
  have hnorm_f : ∀ m x, ‖f m x‖ = t ^ m / ((k * m).factorial : ℝ) * |OMA.S_mo_507347.H (2 * k) x| ^ m := by
    intro m x
    dsimp [f]
    rw [H_C_ofReal, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ht0, Real.norm_eq_abs, mul_pow, Complex.norm_natCast]
    ring
  have hint_norm : ∀ m, Integrable (fun x => ‖f m x‖) (gaussianReal 0 1) := fun m => by
    simp_rw [hnorm_f]
    exact (integrable_H_abs_pow k m).const_mul _
  have hlint_le : ∀ m, ∫⁻ x, ‖f m x‖ₑ ∂(gaussianReal 0 1) ≤ ENNReal.ofReal (Real.exp (4*(k:ℝ))*(t / R_conv k) ^ m) := by
    intro m
    have hfm_int : Integrable (f m) (gaussianReal 0 1) :=
      (hint_norm m).mono' (hmeas m) (Filter.Eventually.of_forall (fun _ => le_rfl))
    have h1 : ∫⁻ x, ‖f m x‖ₑ ∂(gaussianReal 0 1) = ENNReal.ofReal (∫ x, ‖f m x‖ ∂(gaussianReal 0 1)) :=
      (ofReal_integral_norm_eq_lintegral_enorm hfm_int).symm
    rw [h1]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [hnorm_f]
    rw [integral_const_mul]
    have hmb := dCoarseMomentBound k m
    have hfact_pos : (0 : ℝ) < ((k * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc t ^ m / ((k * m).factorial : ℝ) * ∫ x, |OMA.S_mo_507347.H (2 * k) x| ^ m ∂(gaussianReal 0 1)
        ≤ t ^ m / ((k * m).factorial : ℝ) *
            ((Real.exp (4*(k:ℝ))*((k*m).factorial:ℝ))/(R_conv k)^m) := by
          exact mul_le_mul_of_nonneg_left hmb (by positivity)
      _ = Real.exp (4*(k:ℝ))*(t/R_conv k)^m:=by
          rw [div_pow];field_simp [hfact_pos.ne',(R_conv_pos k).ne'] <;>ring
  have htsum_ne_top : ∑' m : ℕ, ∫⁻ x, ‖f m x‖ₑ ∂(gaussianReal 0 1) ≠ ⊤ := by
    have hq_nonneg : 0 ≤ t / R_conv k := div_nonneg ht0 (R_conv_pos k).le
    have hq_lt : t / R_conv k < 1 := (div_lt_one (R_conv_pos k)).mpr htR
    have hsum_q : Summable (fun m : ℕ => Real.exp (4*(k:ℝ))*(t / R_conv k) ^ m) :=
      (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left _
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' m : ℕ, Real.exp (4*(k:ℝ))*(t / R_conv k) ^ m))
      ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (Real.exp_pos _).le (pow_nonneg hq_nonneg m)) hsum_q]
    exact ENNReal.tsum_le_tsum hlint_le
  have hswap := MeasureTheory.integral_tsum hmeas htsum_ne_top
  have hEk : ∀ x : ℝ, E_k k (-(t : ℂ) * H_C k (x : ℂ)) = ∑' m : ℕ, f m x := fun _ => rfl
  simp_rw [hEk]
  rw [hswap]
  dsimp [A_series]
  congr 1; ext m
  have hfm : (fun x : ℝ => f m x) = fun x : ℝ =>
      ((-1 : ℂ) ^ m * (t : ℂ) ^ m / ((k * m).factorial : ℂ)) *
        (((OMA.S_mo_507347.H (2 * k) x) ^ m : ℝ) : ℂ) := by
    ext x
    dsimp [f]
    rw [H_C_ofReal]
    push_cast
    rw [show (-(t : ℂ) * (OMA.S_mo_507347.H (2 * k) x : ℂ)) ^ m =
        (-1 : ℂ) ^ m * (t : ℂ) ^ m * (OMA.S_mo_507347.H (2 * k) x : ℂ) ^ m by
      rw [← mul_pow, ← mul_pow]; congr 1; ring]
    ring
  have hHm_int : Integrable (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ m) (gaussianReal 0 1) := by
    have hcont : Continuous (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ m) :=
      ((aeval_int_poly_continuous _).div_const _).pow m
    refine (integrable_H_abs_pow k m).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs, abs_pow]))
  have hofReal : ∫ x : ℝ, (((OMA.S_mo_507347.H (2 * k) x) ^ m : ℝ) : ℂ) ∂(gaussianReal 0 1) =
      momentC k m := Complex.ofRealCLM.integral_comp_comm hHm_int
  rw [hfm, integral_const_mul, hofReal]
  ring
theorem project_series_small {k:ℕ} (hk:3≤k) {L:ℝ} (lp:0<L) (ls:L<1/2) :
    A_series k ((R_conv k*L^k:ℝ):ℂ)=∫ h:ℝ in Set.Ioi 0,gammaPDF h • fullMode k (gammaRoot k) L h := by
  letI : NeZero k:=⟨by omega⟩
  have lpow:L^k≤L:=by simpa using pow_le_pow_of_le_one lp.le (show L≤1 by linarith) (show 1≤k by omega)
  have rp:=R_conv_pos k
  have tl:R_conv k*L^k<R_conv k/2 := by nlinarith only [mul_lt_mul_of_pos_left (lpow.trans_lt ls) rp]
  rw [dAGammaIntegral (by positivity) tl]
  simp_rw [E_real_filter L];exact square_law _ (small_full_integrable _ lp.le ls.le)
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem rect_rotate {f:ℂ→ℂ}(fc:ContinuousOn f bankSet)(fd:DifferentiableOn ℂ f bankOpen)
   {a C p q:ℝ}(ap:0<a)(cp:0≤C)(pp:0<p)(qp:0<q)
   (bound:∀ x y:ℝ,a≤x→0≤y→ ‖f ((x:ℂ)+(y:ℂ)*I)‖≤C*Real.exp ((-p)*x+(-q)*y)):
   (∫ x:ℝ in Set.Ioi a, f (x:ℂ))=I*(∫ y:ℝ in Set.Ioi 0,f ((a:ℂ)+(y:ℂ)*I)):=by
  let Z:=fun x y:ℝ=>(x:ℂ)+(y:ℂ)*I
  let B:=fun t:ℝ=>f (t:ℂ)
  let V:=fun t:ℝ=>f (Z a t)
  have bx(x y:ℝ)(hx:a≤x)(hy:0≤y):‖f (Z x y)‖≤C*Real.exp ((-p)*x):=
    (bound x y hx hy).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr qp.le) hy])) cp)
  have byy(x y:ℝ)(hx:a≤x)(hy:0≤y):‖f (Z x y)‖≤C*Real.exp ((-q)*y):=
    (bound x y hx hy).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pp.le) (ap.le.trans hx)])) cp)
  have bc:ContinuousOn B (Set.Ioi a):=fc.comp Complex.continuous_ofReal.continuousOn (fun x hx=>⟨ap.trans hx,le_rfl⟩)
  have vc:ContinuousOn V (Set.Ioi 0):=fc.comp (show Continuous (Z a) by unfold Z;fun_prop).continuousOn (fun y hy=>by simpa [bankSet,Z] using And.intro ap hy.le)
  have bi:IntegrableOn B (Set.Ioi a):=by
    apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr pp) a).const_mul C).mono' (bc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;simpa [Z,B] using bx x 0 hx.le le_rfl
  have vi:IntegrableOn V (Set.Ioi 0):=by
    apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr qp) 0).const_mul C).mono' (vc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy;exact byy a y le_rfl hy.le
  let X:=fun n:ℕ=>a+n
  have npos(n:ℕ):0≤(n:ℝ):=by positivity
  have ax(n:ℕ):a≤X n:=by dsimp [X];linarith only [npos n]
  have xn:Tendsto X atTop atTop:=tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have bottom:Tendsto (fun n:ℕ=>horiz f a (X n) 0) atTop (𝓝 (∫ x:ℝ in Set.Ioi a,B x)):=by
    simpa [horiz,B] using intervalIntegral_tendsto_integral_Ioi a bi xn
  have left:Tendsto (fun n:ℕ=>vert f a 0 (n:ℝ)) atTop (𝓝 (I*(∫ y:ℝ in Set.Ioi 0,V y))):=
    (intervalIntegral_tendsto_integral_Ioi 0 vi tendsto_natCast_atTop_atTop).const_mul I
  have dec(c:ℝ)(cp':0<c):Tendsto (fun n:ℕ=>C*Real.exp ((-c)*(n:ℝ))*(n:ℝ)) atTop (𝓝 0):=by
    have h:=((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c cp').comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
    simpa only [Function.comp_def,Real.rpow_one,mul_zero,mul_assoc,mul_left_comm,mul_comm] using h
  have top:Tendsto (fun n:ℕ=>horiz f a (X n) (n:ℝ)) atTop (𝓝 0):=by
    apply squeeze_zero_norm (a:=fun n:ℕ=>C*Real.exp ((-q)*(n:ℝ))*(n:ℝ)) _ (dec q qp)
    intro n
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=X n) (C:=C*Real.exp ((-q)*(n:ℝ))) (f:=fun x:ℝ=>f (Z x (n:ℝ))) (fun x hx=>by rw [Set.uIoc_of_le (ax n)] at hx;exact byy x n hx.1.le (npos n))
    simpa only [horiz,Z,X,add_sub_cancel_left,abs_of_nonneg (npos n)] using h
  have right:Tendsto (fun n:ℕ=>vert f (X n) 0 (n:ℝ)) atTop (𝓝 0):=by
    apply squeeze_zero_norm (a:=fun n:ℕ=>C*Real.exp ((-p)*(n:ℝ))*(n:ℝ)) _ (dec p pp)
    intro n
    rw [vert,norm_mul,Complex.norm_I,one_mul]
    have xle:(n:ℝ)≤X n:=by dsimp [X];linarith only [ap]
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(n:ℝ)) (C:=C*Real.exp ((-p)*(n:ℝ))) (f:=fun y:ℝ=>f (Z (X n) y)) (fun y hy=>by
      rw [Set.uIoc_of_le (npos n)] at hy
      exact (bx (X n) y (ax n) hy.1.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left xle (neg_nonpos.mpr pp.le))) cp))
    simpa only [Z,sub_zero,abs_of_nonneg (npos n)] using h
  have eq(n:ℕ):horiz f a (X n) 0-horiz f a (X n) (n:ℝ)+vert f (X n) 0 (n:ℝ)-vert f a 0 (n:ℝ)=0:=
    bank_rect fc fd ap (ap.trans_le (ax n)) (npos n)
  have e:=tendsto_nhds_unique (((bottom.sub top).add right).sub left) (tendsto_const_nhds.congr (fun n=>(eq n).symm))
  simpa only [sub_zero,add_zero,sub_eq_zero] using e
end Wick
end
end
section
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem movingLaplace_analytic (v w:ℝ→ℂ) (vc:ContinuousOn v (Set.Ioi 0)) (wc:ContinuousOn w (Set.Ioi 0))
   {C M l a:ℝ}(c0:0≤C)(m0:0≤M)(ap:0<a)(vb:∀ t:ℝ,0<t → ‖v t*Complex.exp ((l:ℂ)*w t)‖≤C*Real.exp (-a*t))
   (wb:∀ t:ℝ,0<t → ‖w t‖≤M+2*t):
   AnalyticAt ℂ (fun z:ℂ=>∫ t:ℝ in Set.Ioi 0,v t*Complex.exp (z*w t)) (l:ℂ):=by
  let U:=Metric.ball (l:ℂ) (a/4)
  let f:=fun (z:ℂ)(t:ℝ)=>v t*Complex.exp (z*w t)
  let df:=fun (z:ℂ)(t:ℝ)=>w t*f z t
  let K:=C*Real.exp ((a/4*M))
  let b:=fun t:ℝ=>K*Real.exp (-(a/2)*t)
  have kp:0≤K:=mul_nonneg c0 (Real.exp_pos _).le
  have bi:IntegrableOn b (Set.Ioi 0):=(integrableOn_exp_mul_Ioi (by linarith:-(a/2)<0) 0).const_mul K
  have xi:IntegrableOn (fun t:ℝ=>t*Real.exp (-(a/2)*t)) (Set.Ioi 0):=by
    have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1) (b:=a/2) (by norm_num) one_pos (by positivity)
    simpa using h
  have wi:IntegrableOn (fun t:ℝ=>(M+2*t)*b t) (Set.Ioi 0):=by
    apply ((bi.const_mul M).add (xi.const_mul (2*K))).congr
    exact ae_of_all _ (fun t=>by dsimp [b];ring)
  have fc(z:ℂ):ContinuousOn (f z) (Set.Ioi 0):=vc.mul (continuousOn_const.mul wc).cexp
  have bound(z:ℂ)(zu:z∈U)(t:ℝ)(tp:0<t):‖f z t‖≤b t:=by
    have dz:‖z-(l:ℂ)‖<a/4:=by simpa [U,Metric.mem_ball,dist_eq_norm] using zu
    have diff: ((z-(l:ℂ))*w t).re ≤ a/4*(M+2*t):=(Complex.re_le_norm _).trans (by rw [norm_mul];exact mul_le_mul dz.le (wb t tp) (norm_nonneg _) (by positivity))
    have eq:f z t=(v t*Complex.exp ((l:ℂ)*w t))*Complex.exp ((z-(l:ℂ))*w t):=by
      dsimp only [f];rw [mul_assoc,←Complex.exp_add];congr 2;ring
    rw [eq,norm_mul,Complex.norm_exp]
    calc _ ≤ (C*Real.exp (-a*t))*Real.exp (a/4*(M+2*t)):=mul_le_mul (vb t tp) (Real.exp_le_exp.mpr diff) (Real.exp_pos _).le (mul_nonneg c0 (Real.exp_pos _).le)
         _=b t:=by dsimp [b,K];rw [mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add];congr 2;ring
  have D:DifferentiableOn ℂ (fun z:ℂ=>∫ t:ℝ in Set.Ioi 0,f z t) U:=by
    intro z zu
    have fi:IntegrableOn (f z) (Set.Ioi 0):=bi.mono' ((fc z).aestronglyMeasurable measurableSet_Ioi) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact bound z zu t ht)
    apply DifferentiableAt.differentiableWithinAt
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=df) (bound:=fun t=>(M+2*t)*b t) (Metric.isOpen_ball.mem_nhds zu)
      (Eventually.of_forall fun z=>(fc z).aestronglyMeasurable measurableSet_Ioi) fi ((wc.mul (fc z)).aestronglyMeasurable measurableSet_Ioi) _ wi
      (ae_of_all _ fun t z _=>?_)).2.differentiableAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;intro x hx
      dsimp only [df];rw [norm_mul];exact mul_le_mul (wb t ht) (bound x hx t ht) (norm_nonneg _) (by linarith only [m0,show 0<t from ht])
    · simpa [f,df,mul_left_comm,mul_comm,mul_assoc] using (((hasDerivAt_id z).mul_const (w t)).cexp).const_mul (v t)
  exact D.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem movingLaplace_on {T:ℝ} (T0:0≤T) (v w:ℝ→ℂ) (vc:ContinuousOn v (Set.Ioi T)) (wc:ContinuousOn w (Set.Ioi T))
   {C M l a:ℝ}(c0:0≤C)(m0:0≤M)(ap:0<a)(vb:∀ t:ℝ,T<t → ‖v t*Complex.exp ((l:ℂ)*w t)‖≤C*Real.exp (-a*t))
   (wb:∀ t:ℝ,T<t → ‖w t‖≤M+2*t):
   AnalyticAt ℂ (fun z:ℂ=>∫ t:ℝ in Set.Ioi T,v t*Complex.exp (z*w t)) (l:ℂ):=by
  let U:=Metric.ball (l:ℂ) (a/4)
  let f:=fun (z:ℂ)(t:ℝ)=>v t*Complex.exp (z*w t)
  let df:=fun (z:ℂ)(t:ℝ)=>w t*f z t
  let K:=C*Real.exp ((a/4*M))
  let b:=fun t:ℝ=>K*Real.exp (-(a/2)*t)
  have kp:0≤K:=mul_nonneg c0 (Real.exp_pos _).le
  have bi:IntegrableOn b (Set.Ioi T):=(integrableOn_exp_mul_Ioi (by linarith:-(a/2)<0) T).const_mul K
  have xi:IntegrableOn (fun t:ℝ=>t*Real.exp (-(a/2)*t)) (Set.Ioi T):=by
    have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1) (b:=a/2) (by norm_num) one_pos (by positivity)
    exact (show IntegrableOn (fun t:ℝ=>t*Real.exp (-(a/2)*t)) (Set.Ioi 0) by simpa using h).mono_set (Set.Ioi_subset_Ioi T0)
  have wi:IntegrableOn (fun t:ℝ=>(M+2*t)*b t) (Set.Ioi T):=by
    apply ((bi.const_mul M).add (xi.const_mul (2*K))).congr
    exact ae_of_all _ (fun t=>by dsimp [b];ring)
  have fc(z:ℂ):ContinuousOn (f z) (Set.Ioi T):=vc.mul (continuousOn_const.mul wc).cexp
  have bound(z:ℂ)(zu:z∈U)(t:ℝ)(tp:T<t):‖f z t‖≤b t:=by
    have dz:‖z-(l:ℂ)‖<a/4:=by simpa [U,Metric.mem_ball,dist_eq_norm] using zu
    have diff: ((z-(l:ℂ))*w t).re ≤ a/4*(M+2*t):=(Complex.re_le_norm _).trans (by rw [norm_mul];exact mul_le_mul dz.le (wb t tp) (norm_nonneg _) (by positivity))
    have eq:f z t=(v t*Complex.exp ((l:ℂ)*w t))*Complex.exp ((z-(l:ℂ))*w t):=by
      dsimp only [f];rw [mul_assoc,←Complex.exp_add];congr 2;ring
    rw [eq,norm_mul,Complex.norm_exp]
    calc _ ≤ (C*Real.exp (-a*t))*Real.exp (a/4*(M+2*t)):=mul_le_mul (vb t tp) (Real.exp_le_exp.mpr diff) (Real.exp_pos _).le (mul_nonneg c0 (Real.exp_pos _).le)
         _=b t:=by dsimp [b,K];rw [mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add];congr 2;ring
  have D:DifferentiableOn ℂ (fun z:ℂ=>∫ t:ℝ in Set.Ioi T,f z t) U:=by
    intro z zu
    have fi:IntegrableOn (f z) (Set.Ioi T):=bi.mono' ((fc z).aestronglyMeasurable measurableSet_Ioi) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact bound z zu t ht)
    apply DifferentiableAt.differentiableWithinAt
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=df) (bound:=fun t=>(M+2*t)*b t) (Metric.isOpen_ball.mem_nhds zu)
      (Eventually.of_forall fun z=>(fc z).aestronglyMeasurable measurableSet_Ioi) fi ((wc.mul (fc z)).aestronglyMeasurable measurableSet_Ioi) _ wi
      (ae_of_all _ fun t z _=>?_)).2.differentiableAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;intro x hx
      dsimp only [df];rw [norm_mul];exact mul_le_mul (wb t ht) (bound x hx t ht) (norm_nonneg _) (by linarith only [m0,show 0<t from T0.trans_lt ht])
    · simpa [f,df,mul_left_comm,mul_comm,mul_assoc] using (((hasDerivAt_id z).mul_const (w t)).cexp).const_mul (v t)
  exact D.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
end Wick
end
end
end

section
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem positive_real_wind(k:ℕ)[NeZero k]{h:ℝ}(hh:2*(k:ℝ)≤h):
   0≤(windB (gammaRoot k) (h:ℂ)).re:=by
  classical
  let r:=gammaRoot k
  let s:=Finset.univ.filter (fun i:Fin k=>h<r i)
  have kn:0<k:=Nat.pos_of_ne_zero (NeZero.ne k)
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr kn
  have ub:(∑ i∈s,r i)≤∑ i:Fin k,r i:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>(gammaRoot_pos i).le)
  have low:=Finset.sum_le_sum (s:=s) (fun i hi=>hh.trans ((Finset.mem_filter.mp hi).2.le))
  simp only [Finset.sum_const,nsmul_eq_mul] at low
  have all:∑ i:Fin k,r i=(k:ℝ)*((k:ℝ)-1/2):=root_sum kn
  have count:2*(s.card:ℝ)≤(k:ℝ):=by
    apply le_of_mul_le_mul_left (a:=(k:ℝ)) _ kp
    linarith only [low,ub,all,kp]
  have ph:shellPhase r h≤π/2:=by
    rw [shellPhase,Fintype.card_fin];apply (div_le_iff₀ kp).mpr
    change (s.card:ℝ)*π≤π/2*(k:ℝ)
    linarith only [mul_le_mul_of_nonneg_right count Real.pi_pos.le]
  have po:0≤ shellPhase r h:=by unfold shellPhase;positivity
  rw [windB_real,Complex.re_ofReal_mul,cis_re]
  exact mul_nonneg (by unfold ampP;positivity) (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [po,Real.pi_pos],ph⟩)
set_option maxHeartbeats 650000 in
def rWingC(k:ℕ)(z:ℂ):ℂ:=∫ t:ℝ in Set.Ioi (2*(k:ℝ)),integrand (gammaRoot k) (z*cis π) (t:ℂ)
set_option maxHeartbeats 650000 in
theorem pi_point(k:ℕ)[NeZero k]{l h:ℝ}(lp:0≤l)(hh:2*(k:ℝ)≤h):
     ‖integrand (gammaRoot k) ((l:ℂ)*cis π) (h:ℂ)‖≤Real.sqrt (π/(2*(k:ℝ)))*Real.exp (-h):=by
  have c:cis π=-1:=by simp [cis,Complex.exp_pi_mul_I]
  have z:=positive_real_wind k hh
  have re:(((l:ℂ)*cis π)*windB (gammaRoot k) (h:ℂ)).re≤0:=by rw [c,mul_neg_one,neg_mul,Complex.neg_re,Complex.re_ofReal_mul];exact neg_nonpos.mpr (mul_nonneg lp z)
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have b:=rho_bound (show 0<2*(k:ℝ) by positivity) (h:ℂ) hh
  rw [integrand,norm_mul,Complex.norm_exp]
  calc _≤1*‖rho (h:ℂ)‖:=mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr re) (norm_nonneg _)
       _≤_:=by rw [one_mul,mul_comm];exact b
set_option maxHeartbeats 650000 in
theorem rWing_analytic(k:ℕ)[NeZero k]{l:ℝ}(lp:0≤l):AnalyticAt ℂ (rWingC k) (l:ℂ):=by
  let a:=2*(k:ℝ)
  let v:=fun t:ℝ=>rho (t:ℂ)
  let w:=fun t:ℝ=>cis π*windB (gammaRoot k) (t:ℂ)
  let M:=∑ i:Fin k,|gammaRoot k i|
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have ap:0<a:=by dsimp [a];positivity
  have vc:ContinuousOn v (Set.Ioi a):=fun t ht=>((rho_diff (t:ℂ) (ap.trans ht)).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have wc:ContinuousOn w (Set.Ioi a):=continuousOn_const.mul ((windB_cont _).comp Complex.continuous_ofReal.continuousOn (fun _ _=>by simp [closedU]))
  have eq(z:ℂ)(t:ℝ):v t*Complex.exp (z*w t)=integrand (gammaRoot k) (z*cis π) (t:ℂ):=by dsimp only [v,w,integrand];rw [mul_assoc z];ring
  have A:=movingLaplace_on ap.le v w vc wc (Real.sqrt_nonneg (π/a)) (show 0≤M by dsimp [M];positivity) (show 0<(1:ℝ) by norm_num) (l:=l)
     (fun t ht=>by rw [eq];simpa only [neg_one_mul] using pi_point k lp ht.le) (fun t ht=>by
       dsimp only [w];rw [norm_mul,cis_norm,one_mul]
       have p:=windB_le (gammaRoot k) (t:ℂ);rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ap.trans ht)] at p
       dsimp only [M];linarith only [p,ap.trans ht])
  change AnalyticAt ℂ (fun z:ℂ=>∫ t:ℝ in Set.Ioi a,integrand (gammaRoot k) (z*cis π) (t:ℂ)) (l:ℂ)
  simpa only [eq] using A
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem arm_dichotomy {k:ℕ}[NeZero k](j:Fin k):
  modeAngle (positiveArm j)=π ∨ 0<Real.sin (modeAngle (positiveArm j)):=by
  rcases (positive_le j).eq_or_lt with h|h
  · exact Or.inl h
  · apply Or.inr;apply Real.sin_pos_of_pos_of_lt_pi _ h
    have h:=arm_lower (positiveArm j)
    have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
    exact (div_pos Real.pi_pos kp).trans_le h
end Wick
end
end
end
section
section
open Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
end Wick
end
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem last_grid_unit(k:ℕ)(kh:2≤k){X:ℝ}(xp:0≤X):|foldedValue k X (k/2)|≤1:=by
  let T:ℝ:=2*π*((k/2:ℕ):ℝ)/k
  have kp:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have left:π/2≤T:=by
    have n:(k:ℝ)≤4*((k/2:ℕ):ℝ):=by exact_mod_cast (show k≤4*(k/2) by omega)
    dsimp only [T];apply (le_div_iff₀ kp).mpr;linarith only [mul_le_mul_of_nonneg_left n Real.pi_pos.le]
  have right:T≤π:=by
    have n:2*((k/2:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast (show 2*(k/2)≤k by omega)
    dsimp only [T];apply (div_le_iff₀ kp).mpr;linarith only [mul_le_mul_of_nonneg_left n Real.pi_pos.le]
  change |(Complex.exp ((X:ℂ)*cis T)).re|≤1
  apply (Complex.abs_re_le_norm _).trans
  rw [Complex.norm_exp,Complex.re_ofReal_mul,cis_re];apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonneg_of_nonpos xp (Real.cos_nonpos_of_pi_div_two_le_of_le left (by linarith only [right,Real.pi_pos]))
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
noncomputable section
namespace Wick
theorem interval_modes_sum {k : ℕ} [NeZero k] (r:Fin k→ℝ) (α:Fin k→ℝ)(L a R : ℝ)(ap:0≤a) :
    (∑ j:Fin k,massMode r (α j) (Set.Ioc a R) (L:ℂ)).re =
      ∫ x:ℝ in Set.Ioc a R,gammaPDF x*∑ j:Fin k,(mode r (α j) L x).re := by
  let s:=Set.Ioc a R
  let f:=fun (j:Fin k) (x:ℝ) => (gammaPDF x:ℂ)*mode r (α j) L x
  have h(j:Fin k):IntegrableOn (f j) s := massMode_int r _ _ measurableSet_Ioc (fun _ h => ⟨ap.trans_lt h.1,h.2⟩)
  simp_rw [massMode_as_integral];rw [←integral_finsetSum Finset.univ (fun j _ => h j)]
  change RCLike.re (∫ x in s,∑ j:Fin k,f j x) = _
  rw [←integral_re (integrable_finsetSum _ (fun j _ => h j))]
  apply setIntegral_congr_fun measurableSet_Ioc;intro x _
  change (∑ j:Fin k,f j x).re=_
  simp [f,Complex.re_sum,Finset.mul_sum]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
def modeBlock {k:ℕ}(r:Fin k→ℝ)(α:Fin k→ℝ)(L a b:ℝ):ℝ:=(∑ j:Fin k,massMode r (α j) (Set.Ioc a b) (L:ℂ)).re
def modeDensity {k:ℕ}(r:Fin k→ℝ)(α:Fin k→ℝ)(L h:ℝ):ℝ:=gammaPDF h*∑ j:Fin k,(mode r (α j) L h).re
theorem modeBlock_int {k:ℕ}[NeZero k](r:Fin k→ℝ)(α:Fin k→ℝ)(L a b:ℝ)(ap:0≤ a):
   IntegrableOn (modeDensity r α L) (Set.Ioc a b):=by
  apply int_gamma_cont _ ap
  apply continuous_finsetSum;intro j hj;exact Complex.continuous_re.comp (mode_cont r (α j) L)
theorem modeBlock_split {k:ℕ}[NeZero k](r:Fin k→ℝ)(α:Fin k→ℝ)(L:ℝ){a b c:ℝ}(ap:0≤ a)(ab:a≤ b)(bc:b≤ c):
  modeBlock r α L a c=modeBlock r α L a b+modeBlock r α L b c:=by
  unfold modeBlock;simp only [interval_modes_sum r α L a c ap,interval_modes_sum r α L a b ap,interval_modes_sum r α L b c (ap.trans ab)]
  change (∫ x:ℝ in Set.Ioc a c,modeDensity r α L x)=(∫ x:ℝ in Set.Ioc a b,modeDensity r α L x)+(∫ x:ℝ in Set.Ioc b c,modeDensity r α L x)
  rw [←Set.Ioc_union_Ioc_eq_Ioc ab bc,setIntegral_union (Set.Ioc_disjoint_Ioi_same.mono_right (fun _ hx=>hx.1)) measurableSet_Ioc (modeBlock_int r α L _ _ ap) (modeBlock_int r α L _ _ (ap.trans ab))]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory Polynomial
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set Finset Filter Polynomial MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
structure dEulerData(k:ℕ) where
 G:ℝ→ℝ
 f:ℝ→ℝ
 analytic:AnalyticOnNhd ℝ G (Ici 0)
 small:∀t:ℝ,0<t→t<R_conv k/2→G t=(A_series k (t:ℂ)).re
 initial:1-2*Real.sqrt (k:ℝ)*Real.exp (-rootCenter k)≤f 1
 slope:∀ y:ℝ,0<y→HasDerivAt (fun x:ℝ=>f x/x) ((2*(k:ℝ)*(G (R_conv k*y)-1)-1)/y^2) y
end Wick
end
end
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real MeasureTheory ProbabilityTheory Set Finset Filter Topology
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open MeasureTheory ProbabilityTheory Real Complex Set Finset Filter Topology
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real MeasureTheory ProbabilityTheory Set Finset Filter Topology
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end

section
open Real Set
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set
namespace Wick
def piQL:ℚ:=3141592/1000000
def piQU:ℚ:=3141593/1000000
theorem arcPi:(piQL:ℝ)≤π ∧ π≤(piQU:ℝ):=by
 constructor
 · norm_num [piQL];linarith only [Real.pi_gt_d6]
 · norm_num [piQU];linarith only [Real.pi_lt_d6]
end Wick
end
section
open Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
def boxTape(b c:ℤ):ℕ→ℤ×ℤ
 | 0=>(1,1)
 | k+1=>let (u,v):=boxTape b c k
        let w:=2*b*v-(2*(k:ℤ)+1)*c*u
        (w,w-(2*(k:ℤ)+2)*c*v)
theorem he_two_term(n:ℕ)(x:ℝ):
 (P0 (n+2)).eval x=x*(P0 (n+1)).eval x-((n:ℝ)+1)*(P0 n).eval x:=by
  rw [P_rec (n+1),P_der n];simp
theorem boxTape_hermite(b c:ℤ)(x:ℝ)(xx:(c:ℝ)*x^2=2*b)(k:ℕ):
 (c:ℝ)^k*(P0 (2*k)).eval x=((boxTape b c k).1:ℝ) ∧
 (c:ℝ)^k*(P0 (2*k+1)).eval x=x*((boxTape b c k).2:ℝ):=by
  induction k with
  | zero=> simp [boxTape,P0,Polynomial.hermite_zero,Polynomial.hermite_one]
  | succ k ih=>
    have e:=he_two_term (2*k) x
    have o:=he_two_term (2*k+1) x
    have even:(c:ℝ)^(k+1)*(P0 (2*k+2)).eval x=
        2*(b:ℝ)*((boxTape b c k).2:ℝ)-(2*(k:ℝ)+1)*(c:ℝ)*((boxTape b c k).1:ℝ):=by
      rw [e];push_cast
      calc _ = (c:ℝ)*x*((c:ℝ)^k*(P0 (2*k+1)).eval x)-
            (2*(k:ℝ)+1)*(c:ℝ)*((c:ℝ)^k*(P0 (2*k)).eval x):=by ring
           _ = _:=by rw [ih.1,ih.2];linear_combination ((boxTape b c k).2:ℝ)*xx
    have odd:(c:ℝ)^(k+1)*(P0 (2*k+1+2)).eval x=x*(2*(b:ℝ)*((boxTape b c k).2:ℝ)
        -(2*(k:ℝ)+1)*(c:ℝ)*((boxTape b c k).1:ℝ)-(2*(k:ℝ)+2)*(c:ℝ)*((boxTape b c k).2:ℝ)):=by
      rw [o];push_cast
      calc _=x*((c:ℝ)^(k+1)*(P0 (2*k+2)).eval x)-(2*(k:ℝ)+2)*(c:ℝ)*((c:ℝ)^k*(P0 (2*k+1)).eval x):=by ring
           _=_:=by rw [even,ih.2];ring
    rw [show 2*(k+1)=2*k+2 by omega,show 2*k+2+1=2*k+1+2 by omega]
    simp only [boxTape];push_cast;exact ⟨even,odd⟩
theorem boxTape_eval(k:ℕ)(b c:ℤ)(bp:0≤b)(cp:0<c):
 (2*(c:ℝ))^k*gammaP k ((b:ℝ)/c)=((boxTape b c k).1:ℝ):=by
  let y:ℝ:=(b:ℝ)/c
  let x:=Real.sqrt (2*y)
  have cr:0<(c:ℝ):=by exact_mod_cast cp
  have yr:0≤y:=div_nonneg (by exact_mod_cast bp) cr.le
  have xx:x^2=2*y:=Real.sq_sqrt (mul_nonneg (by norm_num) yr)
  have eq:(c:ℝ)*x^2=2*b:=by rw [xx];dsimp [y];field_simp [cr.ne']
  have h:=(boxTape_hermite b c x eq k).1
  have gp:=gammaProd k x
  rw [xx,show 2*y/2=y by ring] at gp
  change (P0 (2*k)).eval x/2^k=gammaP k y at gp
  change _*gammaP k y=_
  rw [←gp];calc _=(c:ℝ)^k*(P0 (2*k)).eval x:=by rw [mul_pow];field_simp
                _=_:=h
theorem geometric_root_boxes(k:ℕ)(a b:Fin k→ℝ)(width:∀i,a i≤b i)
    (sep:∀i j,i<j→b i<a j)(sign:∀i,gammaP k (a i)*gammaP k (b i)<0):
    ∀i,gammaRoot k i∈Icc (a i) (b i):=by
  classical
  have co:Continuous (gammaP k):=by unfold gammaP;fun_prop
  have ex(i:Fin k):∃j:Fin k,gammaRoot k j∈Icc (a i) (b i):=by
    have hv:∃x∈Icc (a i) (b i),gammaP k x=0:=by
      rcases mul_neg_iff.mp (sign i) with v|v
      · exact intermediate_value_Icc' (width i) co.continuousOn ⟨v.2.le,v.1.le⟩
      · exact intermediate_value_Icc (width i) co.continuousOn ⟨v.1.le,v.2.le⟩
    obtain ⟨x,hx,e⟩:=hv;unfold gammaP at e
    obtain ⟨j,_,hj⟩:=Finset.prod_eq_zero_iff.mp e
    exact ⟨j,sub_eq_zero.mp hj ▸ hx⟩
  choose J hJ using ex
  have mo:StrictMono J:=by
    intro i j h;apply (gammaRoot_inc k).lt_iff_lt.mp
    exact (hJ i).2.trans_lt ((sep i j h).trans_le (hJ j).1)
  intro i
  have id:J i=i:=le_antisymm (mo.le_id i) (mo.id_le i)
  simpa only [id] using hJ i
end Wick
end
end
section
open Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
def rootTableOK(k:ℕ)(c:ℤ)(A:Fin k→ℤ):Prop:=
  0<c ∧ (∀i,0≤A i ∧ (boxTape (A i) c k).1*(boxTape (A i+1) c k).1<0) ∧
    ∀i j:Fin k,i<j→A i+1<A j
instance rootTableDec(k:ℕ)(c:ℤ)(A:Fin k→ℤ):Decidable (rootTableOK k c A):=by
  unfold rootTableOK;infer_instance
theorem rootTable_sound(k:ℕ)(c:ℤ)(A:Fin k→ℤ)(ok:rootTableOK k c A):
 ∀i,gammaRoot k i∈Icc ((A i:ℝ)/c) (((A i+1:ℤ):ℝ)/c):=by
  have cp:0<(c:ℝ):=by exact_mod_cast ok.1
  apply geometric_root_boxes k
  · intro i;push_cast;exact div_le_div_of_nonneg_right (by linarith) cp.le
  · intro i j h
    exact (div_lt_div_iff_of_pos_right cp).mpr (by exact_mod_cast ok.2.2 i j h)
  · intro i
    have p:=boxTape_eval k (A i) c (ok.2.1 i).1 ok.1
    have q:=boxTape_eval k (A i+1) c (by have h:0≤A i:=(ok.2.1 i).1;omega) ok.1
    have z:((boxTape (A i) c k).1:ℝ)*((boxTape (A i+1) c k).1:ℝ)<0:=by exact_mod_cast (ok.2.1 i).2
    rw [←p,←q] at z
    have mp:0<(2*(c:ℝ))^k*(2*(c:ℝ))^k:=by positivity
    have zz:(2*(c:ℝ))^k*(2*(c:ℝ))^k*(gammaP k ((A i:ℝ)/c)*gammaP k (((A i+1:ℤ):ℝ)/c))<0:=by convert z using 1 <;> ring
    rcases mul_neg_iff.mp zz with h|h
    · exact h.2
    · linarith only [mp,h.1]
end Wick
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
def boxNormLo (l h a b:ℝ):ℝ:=max 0 (max (l-b) (a-h))
def boxNormHi (l h a b:ℝ):ℝ:=max (h-a) (b-l)
theorem norm_in_rectangle {r x l h a b:ℝ}(rr:r∈Icc l h)(xx:x∈Icc a b):
 boxNormLo l h a b≤|x-r| ∧ |x-r|≤boxNormHi l h a b:=by
  have ar:=le_abs_self (x-r)
  have ra:=neg_le_abs (x-r)
  constructor
  · exact max_le (abs_nonneg _) (max_le (by linarith only [rr.1,xx.2,ra]) (by linarith only [rr.2,xx.1,ar]))
  · unfold boxNormHi;apply abs_le.mpr;constructor
    · linarith only [le_max_left (h-a) (b-l),rr.2,xx.1]
    · linarith only [le_max_right (h-a) (b-l),rr.1,xx.2]
end Wick
end
end
end
section
open Real Complex Finset Filter Topology
namespace Wick
def iPowQ(x:ℚ):ℕ→ℚ×ℚ
 | 0=>(1,0)
 | n+1=>let p:=iPowQ x n
       (-p.2*x,p.1*x)
theorem iPowQ_eq(x:ℚ)(n:ℕ):((((x:ℝ):ℂ)*I)^n).re=((iPowQ x n).1:ℝ) ∧
    ((((x:ℝ):ℂ)*I)^n).im=((iPowQ x n).2:ℝ):=by
  induction n with
  | zero=> simp [iPowQ]
  | succ n ih=>
    have z:(((x:ℝ):ℂ)*I).re=0:=by simp [Complex.mul_re]
    have w:(((x:ℝ):ℂ)*I).im=(x:ℝ):=by simp [Complex.mul_im]
    constructor
    · rw [pow_succ,Complex.mul_re,ih.1,ih.2,z,w];simp [iPowQ]
    · rw [pow_succ,Complex.mul_im,ih.1,ih.2,z,w];simp [iPowQ]
def cosTile(n:ℕ)(x:ℚ):ℚ:=∑j∈Finset.range n,(iPowQ x j).1/(j.factorial:ℚ)
def sinTile(n:ℕ)(x:ℚ):ℚ:=∑j∈Finset.range n,(iPowQ x j).2/(j.factorial:ℚ)
theorem quadrant_tile(x:ℚ)(xx:|(x:ℝ)|≤5):
 |Real.sin (x:ℝ)-(sinTile 24 x:ℝ)|≤1/10000 ∧
 |Real.cos (x:ℝ)-(cosTile 24 x:ℝ)|≤1/10000:=by
  let z:ℂ:=((x:ℝ):ℂ)*I
  let P:ℂ:=∑j∈Finset.range 24,z^j/(j.factorial:ℂ)
  have nz:‖z‖=|(x:ℝ)|:=by simp [z,norm_mul,Real.norm_eq_abs]
  have rem:=Complex.exp_bound' (x:=z) (n:=24) (by rw [nz];norm_num;linarith only [xx])
  change ‖Complex.exp z-P‖≤_ at rem
  have er:‖Complex.exp z-P‖≤1/10000:=by
    apply rem.trans
    rw [nz];have pow:=pow_le_pow_left₀ (abs_nonneg (x:ℝ)) xx 24
    norm_num [Nat.factorial] at pow ⊢;linarith only [pow]
  have eq(j:ℕ):z^j/(j.factorial:ℂ)=z^j/((j.factorial:ℝ):ℂ):=by norm_cast
  have pr:P.re=(cosTile 24 x:ℝ):=by
    dsimp only [P,cosTile];rw [Complex.re_sum];push_cast;apply Finset.sum_congr rfl;intro i hi
    rw [eq,Complex.div_ofReal_re,(iPowQ_eq x i).1]
  have pi:P.im=(sinTile 24 x:ℝ):=by
    dsimp only [P,sinTile];rw [Complex.im_sum];push_cast;apply Finset.sum_congr rfl;intro i hi
    rw [eq,Complex.div_ofReal_im,(iPowQ_eq x i).2]
  have ri:=(Complex.abs_im_le_norm (Complex.exp z-P)).trans er
  have rr:=(Complex.abs_re_le_norm (Complex.exp z-P)).trans er
  rw [Complex.sub_im,pi,Complex.exp_im] at ri
  rw [Complex.sub_re,pr,Complex.exp_re] at rr
  simpa [z,Complex.mul_im,Complex.mul_re] using And.intro ri rr
theorem quadrant_cell(x:ℝ)(q:ℚ){ε:ℝ}(qq:|(q:ℝ)|≤5)(xx:|x-q|≤ε):
 |Real.sin x-(sinTile 24 q:ℝ)|≤ε+1/10000 ∧ |Real.cos x-(cosTile 24 q:ℝ)|≤ε+1/10000:=by
  have h:=quadrant_tile q qq
  constructor
  · exact (abs_sub_le _ _ _).trans (add_le_add ((Real.abs_sin_sub_sin_le x q).trans xx) h.1)
  · exact (abs_sub_le _ _ _).trans (add_le_add ((Real.abs_cos_sub_cos_le x q).trans xx) h.2)
end Wick
end
section
open Complex Real Set Finset Filter Topology MeasureTheory Polynomial
noncomputable section
namespace Wick
theorem wind_eq_sq_log {k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im):
 ‖windB r z‖^2=Real.exp (vAvg (fun i=>Real.log ((z.re-r i)^2+z.im^2))):=by
  have pos(i:Fin k):0<‖z-(r i:ℂ)‖:=norm_pos_iff.mpr (by intro e;have v:=congrArg Complex.im e;simp at v;linarith only [zp,v])
  have h(i:Fin k):Real.log ((z.re-r i)^2+z.im^2)=2*Real.log ‖z-(r i:ℂ)‖:=by
    rw [show (z.re-r i)^2+z.im^2=‖z-(r i:ℂ)‖^2 by rw [Complex.sq_norm,Complex.normSq_apply];simp [sq],Real.log_pow];norm_num
  have eq:(L r z/(Fintype.card (Fin k):ℂ)).re=vAvg (fun i=>Real.log ‖z-(r i:ℂ)‖):=by
    rw [Fintype.card_fin,show (k:ℂ)=((k:ℝ):ℂ) by simp,Complex.div_ofReal_re]
    unfold L vAvg;simp only [Complex.re_sum,Complex.log_re,←Finset.mul_sum];ring
  rw [windB_eq r z zp,wind,Complex.norm_exp,←Real.exp_nat_mul,eq];congr 1
  simp_rw [h];unfold vAvg;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;push_cast;ring
end Wick
end
end
section
open Complex Real Set Finset Filter Topology Polynomial MeasureTheory
noncomputable section
namespace Wick
theorem wind_product_square{k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im):
 ‖windB r z‖^(2*k)=∏i:Fin k,((z.re-r i)^2+z.im^2):=by
  let f:=fun i:Fin k=>(z.re-r i)^2+z.im^2
  have fp(i:Fin k):0<f i:=add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos zp)
  have k0:(k:ℝ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne k)
  have a:(k:ℝ)*vAvg (fun i=>Real.log (f i))=∑i:Fin k,Real.log (f i):=by
    unfold vAvg;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;field_simp [k0]
  rw [pow_mul,wind_eq_sq_log r zp,←Real.exp_nat_mul]
  change Real.exp ((k:ℝ)*vAvg (fun i=>Real.log (f i)))=∏i,f i
  rw [a,Real.exp_sum];apply Finset.prod_congr rfl;intro i _;exact Real.exp_log (fp i)
end Wick
end
end
section
open Real Set Finset
noncomputable section
namespace Wick
end Wick
end
open Real Set Finset MeasureTheory
noncomputable section
namespace Wick
end Wick
end
open Real Set Finset
open Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
open Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
end
section
section
open Real Set Filter Topology
section
open Real Set Filter Topology
section
open Real Set Filter Topology Finset
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
section
open Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
structure AxisStamp where
  left:ℚ
  right:ℚ
  lower:ℚ
  upper:ℚ
deriving Repr
def boxLQ(l h a b:ℚ):ℚ:=max 0 (max (l-b) (a-h))
def boxUQ(l h a b:ℚ):ℚ:=max (h-a) (b-l)
def axisOK{k:ℕ}(l h:Fin k→ℚ)(s:AxisStamp):Prop:=
 0≤ s.lower ∧ 0≤ s.upper ∧ s.lower^k≤∏i,boxLQ (l i) (h i) s.left s.right ∧
 (∏i,boxUQ (l i) (h i) s.left s.right)≤ s.upper^k
instance axisDec{k:ℕ}(l h:Fin k→ℚ)(s:AxisStamp):Decidable (axisOK l h s):=by
 unfold axisOK;infer_instance
end Wick
end
end
end
end
end
end
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
def dLastExp(m:ℕ)(a L:ℝ):ℝ:=∫x:ℝ in Ioc a (gRight m),gammaPDF x*Real.exp (L*ampP (gammaRoot (m+2)) x)
theorem dLastGain(m:ℕ){a L:ℝ}(lo:gLeft m≤ a)(lp:0≤ L):
  let k:=m+2
  let r:=gammaRoot k
  let b:=gRight m
  dLastExp m a L-mass (Set.Ioc a b)≤ modeBlock r modeAngle L a b-modeBlock r (fun j=> modeAngle (positiveArm j)) L a b:=by
  let k:=m+2
  let r:=gammaRoot k
  let b:=gRight m
  let ap:0≤ a:=(gLeft_pos m).le.trans lo
  let S:=Set.Ioc a b
  let u:=modeDensity r modeAngle L
  let v:=modeDensity r (fun j=> modeAngle (positiveArm j)) L
  let w:=fun h:ℝ=>gammaPDF h*Real.exp (L*ampP r h)
  have iu:IntegrableOn u S:=modeBlock_int _ _ _ _ _ ap
  have iv:IntegrableOn v S:=modeBlock_int _ _ _ _ _ ap
  have iw:IntegrableOn w S:=int_gamma_cont ((continuous_const.mul (ampP_cont _)).rexp) ap
  have ip:IntegrableOn gammaPDF S:=gamma_int.mono_set (fun _ hh=>ap.trans_lt hh.1)
  have h:∀ᵐ x:ℝ ∂volume.restrict S,w x-gammaPDF x≤ u x-v x:=by
    rw [show volume.restrict S=volume.restrict (Set.Ioo a b) from (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have e:=last_fold_diff r L x (gcount m ⟨lo.trans_lt hx.1,hx.2⟩)
    have f:=last_grid_unit k (by dsimp [k];omega) (mul_nonneg lp (amp_nonneg r x))
    have c:Real.exp (L*ampP r x)-1≤ (∑ j:Fin k,(mode r (modeAngle j) L x).re)-(∑ j:Fin k,(mode r (modeAngle (positiveArm j)) L x).re):=by linarith only [e,f,le_abs_self (foldedValue k (L*ampP r x) (k/2))]
    have p:=mul_le_mul_of_nonneg_left c (gamma_nonneg x)
    dsimp only [u,v,w,modeDensity];linarith only [p]
  have lo:=integral_mono_ae (iw.sub ip) (iu.sub iv) h
  simp only [Pi.sub_apply] at lo
  rw [integral_sub iw ip,integral_sub iu iv] at lo
  dsimp only
  unfold modeBlock
  rw [interval_modes_sum _ _ _ _ _ ap,interval_modes_sum _ _ _ _ _ ap]
  exact lo
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
end Wick
end
section
open Real Set Finset
noncomputable section
namespace Wick
def foldQ{k:ℕ}(i:Fin k):ℚ:=min ((2*(i.val:ℚ)+1)/k) (2-(2*(i.val:ℚ)+1)/k)
theorem folded_angle_q{k:ℕ}[NeZero k](j:Fin k):modeAngle (positiveArm j)=(foldQ j:ℝ)*π:=by
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have p:=Real.pi_pos
  unfold positiveArm foldQ
  let q:ℝ:=(2*(j.val:ℝ)+1)/(k:ℝ)
  have e:modeAngle j=q*π:=by dsimp [modeAngle,q];ring
  have r:modeAngle j.rev=(2-q)*π:=by
    rw [modeAngle];simp only [Fin.val_rev]
    have h:j.val+1≤k:=j.isLt;dsimp [q];push_cast [Nat.cast_sub h];field_simp [kp.ne'] <;> ring
  rw [apply_ite modeAngle];push_cast;change (if modeAngle j≤π then modeAngle j else modeAngle j.rev)=min q (2-q)*π
  rw [e,r];by_cases h:q≤1
  · rw [if_pos (by simpa using mul_le_mul_of_nonneg_right h p.le),min_eq_left (by linarith)]
  · have lt:π<q*π:=by simpa using mul_lt_mul_of_pos_right (lt_of_not_ge h) p
    rw [if_neg (not_le.mpr lt),min_eq_right (by linarith)]
end Wick
end
section
open Complex Real Set Filter Topology Finset MeasureTheory
noncomputable section
namespace Wick
theorem contour_chain {f:ℝ→ℂ}(s B:ℕ→ℝ)(n:ℕ)(asc:Monotone s)
 (it:IntegrableOn f (Ioc (s 0) (s n)))
 (each:∀i<n,‖∫x:ℝ in Ioc (s i) (s (i+1)),f x‖≤B i):
 ‖∫x:ℝ in Ioc (s 0) (s n),f x‖≤∑i∈Finset.range n,B i:=by
 induction n with
 | zero=> simp
 | succ n ih=>
   have aa:s 0≤ s n:=asc (Nat.zero_le _)
   have bb:=asc (Nat.le_succ n)
   have it1:=it.mono_set (show Ioc (s 0) (s n)⊆Ioc (s 0) (s (n+1)) from fun _ h=>⟨h.1,h.2.trans bb⟩)
   have it2:=it.mono_set (show Ioc (s n) (s (n+1))⊆Ioc (s 0) (s (n+1)) from fun _ h=>⟨aa.trans_lt h.1,h.2⟩)
   rw [←Ioc_union_Ioc_eq_Ioc aa bb,setIntegral_union (Ioc_disjoint_Ioi_same.mono_right (fun _ h=>h.1)) measurableSet_Ioc it1 it2,Finset.sum_range_succ]
   exact (norm_add_le _ _).trans (add_le_add (ih it1 (fun i e=>each i (by omega))) (each n (by omega)))
end Wick
end
section
open Complex Real Set Finset MeasureTheory Filter Topology
noncomputable section
namespace Wick
theorem cos_tile_cap(l h q b:ℚ){x:ℝ}(lo:(l:ℝ)≤x)(hi:x≤(h:ℝ))
 (qc:|q|≤5)(cap:1≤b ∨ cosTile 24 q+max (q-l) (h-q)+1/10000≤b):
 Real.cos x≤(b:ℝ):=by
  rcases cap with cap|cap
  · exact (Real.cos_le_one _).trans (by exact_mod_cast cap)
  let d:=max (q-l) (h-q)
  have dl:q-l≤d:=le_max_left _ _;have dr:h-q≤d:=le_max_right _ _
  have xq:|x-(q:ℝ)|≤(d:ℝ):=by
    have a:(q:ℝ)-(l:ℝ)≤d:=by exact_mod_cast dl
    have b:(h:ℝ)-(q:ℝ)≤d:=by exact_mod_cast dr
    exact abs_le.mpr ⟨by linarith only [lo,a],by linarith only [hi,b]⟩
  have z:|(q:ℝ)|≤5:=by exact_mod_cast qc
  have c:(cosTile 24 q:ℝ)+(d:ℝ)+1/10000≤(b:ℝ):=by
    have v:((cosTile 24 q+d+1/10000:ℚ):ℝ)≤(b:ℝ):=Rat.cast_le.mpr cap
    push_cast at v;exact v
  have t:=(abs_le.mp (quadrant_cell x q z xq).2).2
  linarith only [t,c]
end Wick
end
end
end
end
end
end
section
open Real
namespace Wick
def FBand:=ℕ×ℕ
noncomputable def fixedVal(d n:ℕ):ℝ:=(n:ℝ)/(d:ℝ)
def fixedContains(d:ℕ)(B:FBand)(x:ℝ):Prop:=fixedVal d B.1≤x ∧ x≤fixedVal d B.2
def divBand(n d:ℕ):FBand:=(n/d,n/d+1)
theorem divBand_bounds(n d:ℕ)(dp:0<d):
 ((divBand n d).1:ℝ)*(d:ℝ)≤n ∧ (n:ℝ)≤((divBand n d).2:ℝ)*(d:ℝ):=by
  have l:=Nat.div_mul_le_self n d
  have h:n≤(n/d+1)*d:=by
    calc n=n%d+d*(n/d):=(Nat.mod_add_div n d).symm
         _≤d+d*(n/d):=Nat.add_le_add_right (Nat.le_of_lt (Nat.mod_lt n dp)) _
         _=_:=by ring
  constructor <;> dsimp [divBand] <;> exact_mod_cast (by first | exact l | exact h)
def fixedMul(d:ℕ)(a b:FBand):FBand:=((divBand (a.1*b.1) d).1,(divBand (a.2*b.2) d).2)
theorem fixedMul_sound {d:ℕ}(dp:0<d){A B:FBand}{x y:ℝ}(ax:fixedContains d A x)(by':fixedContains d B y):
 fixedContains d (fixedMul d A B) (x*y):=by
  have D:0<(d:ℝ):=Nat.cast_pos.mpr dp
  have vl:(fixedVal d (fixedMul d A B).1)≤fixedVal d A.1*fixedVal d B.1:=by
    have h:=(divBand_bounds (A.1*B.1) d dp).1
    dsimp [fixedVal,fixedMul] at ⊢;push_cast at h
    apply (div_le_iff₀ D).mpr
    calc _≤(A.1:ℝ)*B.1/(d:ℝ):=(le_div_iff₀ D).mpr h
         _=_:=by field_simp
  have vr:fixedVal d A.2*fixedVal d B.2≤fixedVal d (fixedMul d A B).2:=by
    have h:=(divBand_bounds (A.2*B.2) d dp).2
    dsimp [fixedVal,fixedMul] at ⊢;push_cast at h
    apply (le_div_iff₀ D).2
    calc _=(A.2:ℝ)*B.2/(d:ℝ):=by field_simp
         _≤_:=(div_le_iff₀ D).mpr h
  exact ⟨vl.trans (mul_le_mul ax.1 by'.1 (by unfold fixedVal;positivity) ((show 0≤fixedVal d A.1 by unfold fixedVal;positivity).trans ax.1)),
    (mul_le_mul ax.2 by'.2 ((show 0≤fixedVal d B.1 by unfold fixedVal;positivity).trans by'.1) (by unfold fixedVal;positivity)).trans vr⟩
def bitCount:List Bool→ℕ
 | []=>0
 | b::bs=>2*bitCount bs+(if b then 1 else 0)
def fixedPow(d:ℕ)(A:FBand):List Bool→FBand
 | []=>(d,d)
 | b::bs=>let v:=fixedPow d A bs
          let q:=fixedMul d v v
          if b then fixedMul d q A else q
theorem fixedPow_sound {d:ℕ}(dp:0<d){A:FBand}{x:ℝ}(ax:fixedContains d A x)(bs:List Bool):
 fixedContains d (fixedPow d A bs) (x^(bitCount bs)):=by
  induction bs with
  | nil=> simp [fixedContains,fixedVal,fixedPow,bitCount,(Nat.cast_pos.mpr dp:0<(d:ℝ)).ne']
  | cons b bs ih=>
    have sq:=fixedMul_sound dp ih ih
    cases b with
    | false=> simpa [fixedPow,bitCount,two_mul,pow_add] using sq
    | true=> simpa [fixedPow,bitCount,two_mul,pow_add] using fixedMul_sound dp sq ax
theorem bitCount_bits(n:ℕ):bitCount n.bits=n:=by
  induction n using Nat.binaryRec' with
  | zero=>rfl
  | bit b n hb ih=>
    rw [Nat.bits_append_bit n b hb]
    cases b <;> simp [bitCount,ih,Nat.bit]
theorem exp_bits_sound {d:ℕ}(dp:0<d)(A:FBand){t:ℝ}(h:fixedContains d A (Real.exp t))(n:ℕ):
 fixedContains d (fixedPow d A n.bits) (Real.exp ((n:ℝ)*t)):=by
  rw [Real.exp_nat_mul]
  simpa only [bitCount_bits] using fixedPow_sound dp h n.bits
theorem exp_cell_base {t:ℝ}(p:t<1):
 1+t≤Real.exp t ∧ Real.exp t≤1/(1-t):=by
  constructor
  · linarith only [Real.add_one_le_exp t]
  · have z:=Real.add_one_le_exp (-t)
    rw [Real.exp_neg,←one_div] at z
    apply (le_div_iff₀ (sub_pos.mpr p)).mpr
    have s:1-t≤1/Real.exp t:=by linarith only [z]
    simpa only [mul_comm] using (le_div_iff₀ (Real.exp_pos t)).mp s
end Wick
end
section
section
namespace Wick
def sD:ℕ:=13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096
end Wick
end
section
open Real Set Finset
noncomputable section
namespace Wick
end Wick
end
end
end
section
section
open Real Set Finset
noncomputable section
namespace Wick
end Wick
end
section
open Real Set Finset
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
def joins{α:Type*}(l r:α→ℚ)(a b:ℚ):List α→Prop
 | []=>a=b
 | t::m=>l t=a ∧ a≤r t ∧ joins l r (r t) b m
instance joinsDec{α:Type*}(l r:α→ℚ)(a b:ℚ)(M:List α):Decidable (joins l r a b M):=by
  induction M generalizing a with
  | nil=>unfold joins;infer_instance
  | cons t m ih=>letI:=ih (r t);unfold joins;infer_instance
end Wick
end
end
end
end
end
section
open Complex Real Set Finset MeasureTheory
noncomputable section
namespace Wick
theorem dAmpMoment(k n:ℕ)(hk:k≠0)(x:ℝ):ampP (gammaRoot k) x^(k*n)=|gammaP k x|^n:=by
 rw [pow_mul];congr 1
 unfold ampP gammaP
 rw [←Finset.abs_prod,Fintype.card_fin,Real.rpow_inv_natCast_pow (abs_nonneg _) hk]
end Wick
end
end
section
section
open Real Set Finset
namespace Wick
set_option maxRecDepth 30000 in
set_option maxHeartbeats 1600000 in
def cUpperValid(l h center u:ℚ):Prop:=|center|≤5 ∧ (1≤u ∨ cosTile 24 center+max (center-l) (h-center)+1/10000≤u)
end Wick
end
end
section
open Finset
namespace Wick
def qArm(k j:ℕ):ℚ:=(2*(j:ℚ)+1)/k
end Wick
end
section
open Finset Real Set
noncomputable section
namespace Wick
def indexFold(n j:ℕ):ℕ:=min j (n-1-j)
theorem indexFold_q {k:ℕ}[NeZero k](j:Fin k):foldQ j=qArm k (indexFold k j):=by
  have h:=j.isLt
  have kp:0<(k:ℚ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  unfold foldQ qArm indexFold
  have d:((k-1-j.val:ℕ):ℚ)=(k:ℚ)-1-j.val:=by push_cast [Nat.cast_sub (by omega : j.val≤ k-1),Nat.cast_sub (by omega : 1≤ k)];ring
  by_cases t:j.val≤ k-1-j.val
  · rw [min_eq_left t,min_eq_left];field_simp;ring
    field_simp;push_cast;nlinarith only [show (j.val:ℚ)≤((k-1-j.val:ℕ):ℚ) by exact_mod_cast t,d]
  · rw [min_eq_right (le_of_not_ge t),d,min_eq_right];field_simp;ring
    field_simp;push_cast;nlinarith only [show ((k-1-j.val:ℕ):ℚ)≤(j.val:ℚ) by exact_mod_cast (le_of_not_ge t),d]
end Wick
end
end
section
open Real Set Finset
namespace Wick
def fineD:ℕ:=179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216
theorem fineScale_pos:0<fineD:=by decide +kernel
def fineBaseP:FBand:=(fineD*262145/262144,(fineD*262144+262142)/262143)
def fineBaseN:FBand:=(fineD*262143/262144,(fineD*262144+262144)/262145)
def finePowP(n:ℕ):FBand:=fixedPow fineD fineBaseP n.bits
def finePowN(n:ℕ):FBand:=fixedPow fineD fineBaseN n.bits
noncomputable section
theorem fineBaseP_ok:fixedContains fineD fineBaseP (Real.exp (1/262144)):=by
  have c:=exp_cell_base (t:=1/262144) (by norm_num)
  constructor
  · apply le_trans _ c.1;norm_num [fineBaseP,fixedVal,fineD]
  · apply c.2.trans;norm_num [fineBaseP,fixedVal,fineD]
theorem fineBaseN_ok:fixedContains fineD fineBaseN (Real.exp (-1/262144)):=by
  have c:=exp_cell_base (t:=-1/262144) (by norm_num)
  constructor
  · apply le_trans _ c.1;norm_num [fineBaseN,fixedVal,fineD]
  · apply c.2.trans;norm_num [fineBaseN,fixedVal,fineD]
theorem finePowP_ok(n:ℕ):fixedContains fineD (finePowP n) (Real.exp ((n:ℝ)/262144)):=by
  have h:=exp_bits_sound fineScale_pos fineBaseP fineBaseP_ok n
  simpa only [finePowP,mul_one_div] using h
theorem finePowN_ok(n:ℕ):fixedContains fineD (finePowN n) (Real.exp (-((n:ℝ)/262144))):=by
  have h:=exp_bits_sound fineScale_pos fineBaseN fineBaseN_ok n
  rw [finePowN,show -((n:ℝ)/262144)=(n:ℝ)*(-1/262144) by ring];exact h
def fineSigned:ℤ→FBand
 | .ofNat n=> finePowP n
 | .negSucc n=>finePowN (n+1)
def fineUpper(q:ℚ):ℕ:=(fineSigned ⌈262144*q⌉).2
def fineLower(q:ℚ):ℕ:=(fineSigned ⌊262144*q⌋).1
theorem fineSigned_ok(z:ℤ):fixedContains fineD (fineSigned z) (Real.exp ((z:ℝ)/262144)):=by
 cases z with
 | ofNat n=> simpa only [fineSigned,Int.ofNat_eq_natCast,Int.cast_natCast] using finePowP_ok n
 | negSucc n=>
   have e:=finePowN_ok (n+1)
   have eq:((Int.negSucc n:ℤ):ℝ)/262144=-(((n+1:ℕ):ℝ)/262144):=by push_cast;ring
   rw [eq];exact e
theorem fineLower_ok(q:ℚ):fixedVal fineD (fineLower q)≤Real.exp (q:ℝ):=by
  have v:((⌊262144*q⌋:ℤ):ℝ)≤262144*(q:ℝ):=by exact_mod_cast Int.floor_le (262144*q)
  have u:((⌊262144*q⌋:ℤ):ℝ)/262144≤(q:ℝ):=by linarith only [v]
  exact (fineSigned_ok _).1.trans (Real.exp_le_exp.mpr u)
theorem fineUpper_ok(q:ℚ):Real.exp (q:ℝ)≤fixedVal fineD (fineUpper q):=by
  have v:262144*(q:ℝ)≤((⌈262144*q⌉:ℤ):ℝ):=by exact_mod_cast Int.le_ceil (262144*q)
  have u:(q:ℝ)≤((⌈262144*q⌉:ℤ):ℝ)/262144:=by linarith only [v]
  exact (Real.exp_le_exp.mpr u).trans (fineSigned_ok _).2
end
end Wick
open Real Set Finset
namespace Wick
def fineHiVal(q:ℚ):ℚ:=(fineUpper q:ℚ)/(fineD:ℚ)
def fineLoVal(q:ℚ):ℚ:=(fineLower q:ℚ)/(fineD:ℚ)
noncomputable section
theorem fineHi_real(q:ℚ):Real.exp (q:ℝ) ≤ (fineHiVal q:ℝ):=by
 simpa only [fineHiVal,Rat.cast_div,Rat.cast_natCast,fixedVal] using fineUpper_ok q
theorem fineLo_real(q:ℚ):(fineLoVal q:ℝ) ≤ Real.exp (q:ℝ):=by
 simpa only [fineLoVal,Rat.cast_div,Rat.cast_natCast,fixedVal] using fineLower_ok q
end
end Wick
open Real Set Finset Filter Topology
end
section
namespace Wick
def asQ(x:ℤ):ℚ:=(x:ℚ)/262144
def asRoot(x:ℚ)(hi:Bool):ℚ:=
 let z:=Nat.sqrt (x.num.toNat*262144^2/x.den)
 let ok:=if hi && decide ((z:ℚ)^2 < x*262144^2) then z+1 else z
 asQ ok
end Wick
end
section
open Real Set MeasureTheory
noncomputable section
namespace Wick
theorem dPdfLo{v hi:ℚ}(vp:0<v)(hp:0<hi)(h:piQU*v≤hi^2):
 (fineLoVal (-v):ℝ)/hi≤gammaPDF v:=by
 have vr:0<(v:ℝ):=by exact_mod_cast vp
 have hr:0<(hi:ℝ):=by exact_mod_cast hp
 have sq:(π:ℝ)*(v:ℝ)≤(hi:ℝ)^2:=(mul_le_mul_of_nonneg_right arcPi.2 vr.le).trans (by exact_mod_cast h)
 have up:Real.sqrt (π*(v:ℝ))≤(hi:ℝ):=(Real.sqrt_le_iff).mpr ⟨hr.le,sq⟩
 have f:((fineLoVal (-v):ℚ):ℝ)≤Real.exp (-(v:ℝ)):=by simpa using fineLo_real (-v)
 apply (div_le_div_of_nonneg_right f hr.le).trans
 exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr (mul_pos Real.pi_pos vr)) up
theorem dPdfHi{u lo:ℚ}(up:0<u)(lp:0<lo)(h:lo^2≤piQL*u):
 gammaPDF u≤(fineHiVal (-u):ℝ)/lo:=by
 have ur:0<(u:ℝ):=by exact_mod_cast up
 have lr:0<(lo:ℝ):=by exact_mod_cast lp
 have sq:(lo:ℝ)^2≤π*(u:ℝ):=(show (lo:ℝ)^2≤(piQL:ℝ)*(u:ℝ) by exact_mod_cast h).trans (mul_le_mul_of_nonneg_right arcPi.1 ur.le)
 have dn:(lo:ℝ)≤Real.sqrt (π*(u:ℝ)):=(Real.le_sqrt (by positivity) (by positivity)).mpr sq
 have f:Real.exp (-(u:ℝ))≤((fineHiVal (-u):ℚ):ℝ):=by simpa using fineHi_real (-u)
 exact (div_le_div_of_nonneg_left (Real.exp_pos _).le lr dn).trans (div_le_div_of_nonneg_right f lr.le)
end Wick
end
end

section
section
open Complex Real Filter Topology Set
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Finset Filter Topology MeasureTheory ProbabilityTheory Set
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Filter Topology Set Finset
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Finset Real Set OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
end
section
open Real Finset
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Finset
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Finset
noncomputable section
namespace Wick
end Wick
end
end
section
open Finset
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set Finset Filter Topology
noncomputable section
namespace Wick
end Wick
end
end
section
open Real
namespace Wick
end Wick
end
section
open Real Set Finset Filter Topology
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Finset
namespace Wick
end Wick
end

section
open Real Set Finset Filter Topology
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set Finset
noncomputable section
namespace Wick
end Wick
end
end
section
open Real MeasureTheory Set Finset
noncomputable section
namespace Wick
structure dPanel where
 left:ℚ
 right:ℚ
 lower:ℕ×ℕ
 upper:ℕ×ℕ
deriving Repr,Inhabited
end Wick
end
end
section
section
open Complex Real Set Finset MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
end
section
section
open Finset
namespace Wick
end Wick
end
end
section
section
open Real
namespace Wick
end Wick
end
end
section
namespace Wick
end Wick
end
section
open Real Set Finset MeasureTheory
namespace Wick
def dRootL (R:Array ℤ)(j:ℕ):ℚ:=(R.getD j 0:ℚ)/65536
def dRootU (R:Array ℤ)(j:ℕ):ℚ:=((R.getD j 0:ℚ)+1)/65536
def dCheckPanel(k q:ℕ)(R:Array ℤ)(p:dPanel):Prop:=
 let u:=p.left;let v:=p.right
 let h:=asRoot (piQU*v) true;let l:=asRoot (piQL*u) false
 0<u ∧ u≤v ∧ 0<h ∧ piQU*v≤h^2 ∧ 0<l ∧ l^2≤piQL*u ∧
 axisOK (k:=k) (fun i=>dRootL R i) (fun i=>dRootU R i) ⟨u,v,(p.lower.1:ℚ)/q,(p.upper.1:ℚ)/q⟩ ∧
 (p.lower.2:ℚ)/sD≤(v-u)*(fineLoVal (-v)/h) ∧
 (v-u)*(fineHiVal (-u)/l)≤(p.upper.2:ℚ)/sD
instance (k q:ℕ)(R:Array ℤ)(p:dPanel):Decidable (dCheckPanel k q R p):=by unfold dCheckPanel;infer_instance
noncomputable section
end
end Wick
end
section
open Real Set Finset
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set Finset Filter Topology
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set Finset MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
namespace Wick
end Wick
end

section
namespace Wick
end Wick
end
section
open Real Set
noncomputable section
namespace Wick
end Wick
end
end
section
namespace Wick
end Wick
end
section
open Real Set Finset MeasureTheory
noncomputable section
namespace Wick
def dCutOK(u v:ℚ):Prop:=0≤u ∧ u<v ∧ 0<asRoot (piQU*v) true ∧ piQU*v≤(asRoot (piQU*v) true)^2
instance(u v:ℚ):Decidable (dCutOK u v):=by unfold dCutOK;infer_instance
end Wick
end
end
section
open Real Set Finset MeasureTheory
noncomputable section
namespace Wick
def dCutValid(a b:ℚ)(C:List (ℚ×ℚ)):Prop:=
 joins Prod.fst Prod.snd a b C ∧ C.all (fun p=>decide (dCutOK p.1 p.2))=true
instance(a b:ℚ)(C:List (ℚ×ℚ)):Decidable (dCutValid a b C):=by unfold dCutValid;infer_instance
end Wick
end
end
section
open Real Set Finset Polynomial MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set Finset MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set Finset MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
open Finset
namespace Wick
end Wick
end
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set Finset MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set Finset MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
namespace Wick
end Wick
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem denseWindBox(k:ℕ)[NeZero k]{x y:ℝ}(xp:0≤ x)(hy:0≤ y):
   let z:ℂ:=(x:ℂ)+(y:ℂ)*I
   |(windB (gammaRoot k) z).re|≤ x+4*(k:ℝ) ∧ y≤(windB (gammaRoot k) z).im:=by
  let r:=gammaRoot k
  let z:ℂ:=(x:ℂ)+(y:ℂ)*I
  let V:=windB r z
  have zx:z.re=x:=by simp [z]
  have zy:z.im=y:=by simp [z]
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have yi:y≤ V.im:=by
    rcases hy.eq_or_lt with yy|yy
    · have z0:z=(x:ℂ):=by simp [z,←yy]
      change y≤(windB r z).im
      rw [z0,←yy,windB_real,Complex.im_ofReal_mul]
      apply mul_nonneg (show 0≤ ampP r x by unfold ampP;positivity)
      rw [show (cis (shellPhase r x)).im=Real.sin (shellPhase r x) by simp [cis,Complex.exp_im]]
      apply Real.sin_nonneg_of_mem_Icc;rw [shellPhase,Fintype.card_fin];constructor
      · positivity
      · have hh:above r x≤ k:=by simpa [above] using Finset.card_filter_le Finset.univ (fun i:Fin k=>x<r i)
        have h:((above r x:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast hh
        apply (div_le_iff₀ kp).mpr;nlinarith only [mul_le_mul_of_nonneg_right h Real.pi_pos.le]
    · exact zy ▸ wind_im_ge r (show 0<z.im by rw [zy];exact yy)
  have cap(i:Fin k): (x-r i)^2+y^2≤(x+4*(k:ℝ))^2+y^2:=by
    have n:=gammaRoot_lt_four k i;have p:=gammaRoot_pos i
    have lo:0≤4*(k:ℝ)+r i:=by change 0≤4*(k:ℝ)+gammaRoot k i;positivity
    have hi:0≤2*x+4*(k:ℝ)-r i:=by change 0≤2*x+4*(k:ℝ)-gammaRoot k i;linarith only [xp,n]
    nlinarith only [mul_nonneg lo hi]
  have norm:=wind_norm_sq_avg r z
  simp only [zx,zy] at norm
  have b:= (vAvg_mono cap).trans_eq (vAvg_const k ((x+4*(k:ℝ))^2+y^2))
  change ‖V‖^2≤_ at norm
  rw [Complex.sq_norm,Complex.normSq_apply] at norm
  have re:V.re^2≤(x+4*(k:ℝ))^2:=by linarith only [norm,b,(sq_le_sq₀ hy (hy.trans yi)).mpr yi]
  exact ⟨(sq_le_sq₀ (abs_nonneg _) (show 0≤ x+4*(k:ℝ) by positivity)).mp (by simpa only [sq_abs] using re),yi⟩
theorem denseWingInequality(k:ℕ)[NeZero k]{c x y L α:ℝ}(cp:0<c)(hx:c≤ x)(hy:0≤ y)(lp:0≤ L)(sp:0≤ Real.sin α):
   ‖integrand (gammaRoot k) ((L:ℂ)*cis α) ((x:ℂ)+(y:ℂ)*I)‖≤
      (Real.sqrt (π/c)*Real.exp (4*(k:ℝ)*L))*Real.exp (-(1-L)*x+(-(L*Real.sin α))*y):=by
  let z:ℂ:=(x:ℂ)+(y:ℂ)*I
  let V:=windB (gammaRoot k) z
  have h:=denseWindBox k (cp.le.trans hx) hy
  change |V.re|≤ x+4*(k:ℝ) ∧ y≤ V.im at h
  have proj:Real.cos α*V.re≤ x+4*(k:ℝ):=calc
    _≤|Real.cos α| * |V.re|:=(le_abs_self _).trans_eq (abs_mul _ _)
    _≤1*|V.re|:=mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    _≤ x+4*(k:ℝ):=by simpa only [one_mul] using h.1
  have s:=mul_le_mul_of_nonneg_left h.2 sp
  have re:(((L:ℂ)*cis α)*V).re≤ L*(x+4*(k:ℝ))-L*Real.sin α*y:=by
    rw [mul_assoc,Complex.re_ofReal_mul,Complex.mul_re,cis_re,show (cis α).im=Real.sin α by simp [cis,Complex.exp_im]]
    nlinarith only [mul_le_mul_of_nonneg_left proj lp,mul_le_mul_of_nonneg_left s lp]
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have zx:z.re=x:=by simp [z]
  have rho:=rho_bound cp z (zx.symm ▸ hx)
  rw [integrand,norm_mul,Complex.norm_exp]
  apply (mul_le_mul (Real.exp_le_exp.mpr re) rho (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  rw [zx]
  let A:=L*(x+4*(k:ℝ))-L*Real.sin α*y
  let H:= -(1-L)*x+(-(L*Real.sin α))*y
  let T:=4*(k:ℝ)*L
  change Real.exp A*(Real.exp (-x)*Real.sqrt (π/c))=(Real.sqrt (π/c)*Real.exp T)*Real.exp H
  calc Real.exp A*(Real.exp (-x)*Real.sqrt (π/c))=(Real.exp A*Real.exp (-x))*Real.sqrt (π/c):=by ring
       _=Real.exp (A+(-x))*Real.sqrt (π/c):=by rw [Real.exp_add A (-x)]
       _=Real.exp (T+H)*Real.sqrt (π/c):=by rw [show A+(-x)=T+H by dsimp [A,T,H];ring]
       _=(Real.sqrt (π/c)*Real.exp T)*Real.exp H:=by rw [Real.exp_add T H];ring
def dWingZ(c t:ℝ):ℂ:=(c:ℂ)+(t:ℂ)*I
def dVert(k:ℕ)(c α:ℝ)(z:ℂ):ℂ:=I*(∫t:ℝ in Ioi 0,integrand (gammaRoot k) (z*cis α) (dWingZ c t))
theorem dVertRotate(k:ℕ)[NeZero k]{c L α:ℝ}(cp:0<c)(lp:0<L)(ls:L<1)(sp:0<Real.sin α):
 (∫x:ℝ in Ioi c,integrand (gammaRoot k) ((L:ℂ)*cis α) (x:ℂ))=dVert k c α (L:ℂ):=by
 apply rect_rotate (integrand_cont _ _) (integrand_diff _ _) cp (show 0≤ Real.sqrt (π/c)*Real.exp (4*(k:ℝ)*L) by positivity) (sub_pos.mpr ls) (mul_pos lp sp)
 intro x y hx hy;exact denseWingInequality k cp hx hy lp.le sp.le
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem dVertAnalytic(k:ℕ)[NeZero k]{x l α:ℝ}(xp:0<x)(lp:0<l)(sp:0<Real.sin α):
    AnalyticAt ℂ (dVert k x α) (l:ℂ):=by
  let r:=gammaRoot k
  let v:=fun t:ℝ=>rho (dWingZ x t)
  let w:=fun t:ℝ=>cis α*windB r (dWingZ x t)
  let C:=(Real.sqrt (π/x)*Real.exp (4*(k:ℝ)*l))*Real.exp (-(1-l)*x)
  let a:=l*Real.sin α
  let M:=x+∑ i:Fin k,|r i|
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have zc:Continuous (dWingZ x):=by unfold dWingZ;fun_prop
  have zr(t:ℝ):(dWingZ x t).re=x:=by simp [dWingZ]
  have zi(t:ℝ):(dWingZ x t).im=t:=by simp [dWingZ]
  have vc:ContinuousOn v (Set.Ioi 0):=fun t _=>((rho_diff _ ((zr t).symm ▸ xp)).continuousAt.comp zc.continuousAt).continuousWithinAt
  have wc:ContinuousOn w (Set.Ioi 0):=continuousOn_const.mul ((windB_cont r).comp zc.continuousOn (fun t ht=>by simpa only [closedU,Set.mem_setOf_eq,zi] using ht.le))
  have eq(z:ℂ)(t:ℝ):v t*Complex.exp (z*w t)=integrand r (z*cis α) (dWingZ x t):=by dsimp only [v,w,integrand];rw [mul_assoc z];ring
  have vb(t:ℝ)(tp:0<t):‖v t*Complex.exp ((l:ℂ)*w t)‖≤C*Real.exp (-a*t):=by
    rw [eq];apply (denseWingInequality k xp (show x≤x from le_rfl) tp.le lp.le sp.le).trans_eq
    dsimp [C,a];rw [Real.exp_add];ring
  have wb(t:ℝ)(tp:0<t):‖w t‖≤M+2*t:=by
    dsimp only [w];rw [norm_mul,cis_norm,one_mul]
    have z:‖dWingZ x t‖≤x+t:=by
      apply (norm_add_le _ _).trans_eq
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp,Complex.norm_I,mul_one]
    apply (windB_le r _).trans;dsimp [M];linarith only [z,tp]
  have A:=movingLaplace_analytic v w vc wc (show 0≤C by dsimp [C];positivity) (show 0≤M by dsimp [M];positivity) (mul_pos lp sp) vb wb
  have E(z:ℂ):dVert k x α z=I*(∫ t:ℝ in Set.Ioi 0,v t*Complex.exp (z*w t)):=by unfold dVert;simp_rw [eq];rfl
  simp_rw [show dVert k x α = fun z:ℂ=>I*(∫ t:ℝ in Set.Ioi 0,v t*Complex.exp (z*w t)) from funext E]
  exact analyticAt_const.mul A
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set Finset MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end
end
section
namespace Wick
inductive eTally where | empty | tip (m:ℕ) | fork (l r:eTally)
deriving Repr
def eTally.left:eTally→eTally | .fork l _=>l | _=>.empty
def eTally.right:eTally→eTally | .fork _ r=>r | _=>.empty
def eTally.mass:eTally→ℕ | .tip m=> m | _=>0
def eTally.add:(d b:ℕ)→eTally→ℕ×ℕ→eTally
 | 0,_,t,x=>.tip (t.mass+x.2)
 | d+1,b,t,x=>if x.1<b+2^d then .fork (eTally.add d b t.left x) t.right
   else .fork t.left (eTally.add d (b+2^d) t.right x)
end Wick
end
section
namespace Wick
end Wick
end
section
open Complex Real Set Finset MeasureTheory
namespace Wick
noncomputable section
end
end Wick
end
section
namespace Wick
end Wick
end
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Set Finset
noncomputable section
namespace Wick
end Wick
end
end
section
namespace Wick
end Wick
end
section
namespace Wick
end Wick
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def oneRealWing(k:ℕ)(c:ℝ)(z:ℂ):ℂ:=
 rWingC k z+(π:ℂ)*massMode (gammaRoot k) π (Ioc c (2*(k:ℝ))) z-(π:ℂ)*massMode (gammaRoot k) π (Ioc (2*(k:ℝ)) c) z
def oneMix(k:ℕ)(c α:ℝ)(z:ℂ):ℂ:=if α=π then oneRealWing k c z else dVert k c α z
def oneRep(m:ℕ)(c:ℝ)(z:ℂ):ℂ:=
 let k:=m+2;let r:=gammaRoot k;let b:=gRight m
 ((k:ℂ)⁻¹)*∑j:Fin k,(massMode r (modeAngle j) (Ioc 0 b) z+
 (oneMix k c (modeAngle (positiveArm j)) z/(π:ℂ)-massMode r (modeAngle (positiveArm j)) (Ioc c b) z))
theorem oneRealRotate(k:ℕ)[NeZero k]{c L:ℝ}(cp:0<c)(lp:0<L)(ls:L<1):
 (∫x:ℝ in Ioi c,integrand (gammaRoot k) ((L:ℂ)*cis π) (x:ℂ))=oneRealWing k c (L:ℂ):=by
 let r:=gammaRoot k
 let f:=fun x:ℝ=>(gammaPDF x:ℂ)*mode r π L x
 have kp : 0 < 2*(k:ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k)))
 have it : IntegrableOn f (Ioi 0) := gamma_mode_Ioi r π lp.le ls
 rw [oneRealWing,rWingC,gamma_tail_eq r π L c cp,gamma_tail_eq r π L (2*(k:ℝ)) kp,massMode_as_integral,massMode_as_integral]
 change (π:ℂ)*(∫x:ℝ in Ioi c,f x)=(π:ℂ)*(∫x:ℝ in Ioi (2*(k:ℝ)),f x)+(π:ℂ)*(∫x:ℝ in Ioc c (2*(k:ℝ)),f x)-(π:ℂ)*(∫x:ℝ in Ioc (2*(k:ℝ)) c,f x)
 rcases le_total c (2*(k:ℝ)) with hc|hc
 · have sp := int_split hc (it.mono_set (Ioi_subset_Ioi cp.le))
   rw [Set.Ioc_eq_empty_of_le hc, MeasureTheory.setIntegral_empty, sp];ring
 · have sp := int_split hc (it.mono_set (Ioi_subset_Ioi kp.le))
   rw [Set.Ioc_eq_empty_of_le hc, MeasureTheory.setIntegral_empty, sp];ring
theorem oneMixAnalytic(k:ℕ)[NeZero k](j:Fin k){c L:ℝ}(cp:0<c)(lp:0<L):
 AnalyticAt ℂ (oneMix k c (modeAngle (positiveArm j))) (L:ℂ):=by
 by_cases eq:modeAngle (positiveArm j)=π
 · have sel:oneMix k c (modeAngle (positiveArm j))=oneRealWing k c:=by funext z;simp [oneMix,eq]
   rw [sel]
   have ma:AnalyticAt ℂ (massMode (gammaRoot k) π (Ioc c (2*(k:ℝ)))) (L:ℂ):=
    (massMode_diff _ _ measurableSet_Ioc (R:=2*(k:ℝ)) (fun _ h=>⟨cp.le.trans_lt h.1,h.2⟩)).analyticAt _
   have kp : 0 < 2*(k:ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k)))
   have mb : AnalyticAt ℂ (massMode (gammaRoot k) π (Ioc (2*(k:ℝ)) c)) (L:ℂ) :=
    (massMode_diff _ _ measurableSet_Ioc (R:=c) (fun _ h=>⟨kp.le.trans_lt h.1,h.2⟩)).analyticAt _
   exact ((rWing_analytic k lp.le).add (analyticAt_const.mul ma)).sub (analyticAt_const.mul mb)
 · have sel:oneMix k c (modeAngle (positiveArm j))=dVert k c (modeAngle (positiveArm j)):=by funext z;simp [oneMix,eq]
   rw [sel];exact dVertAnalytic k cp lp ((arm_dichotomy j).resolve_left eq)
theorem oneRepAnalytic(m:ℕ){c L:ℝ}(cp:0<c)(lp:0<L):AnalyticAt ℂ (oneRep m c) (L:ℂ):=by
  let k:=m+2
  let r:=gammaRoot k
  let a:=c
  let b:=gRight m
  have ap:0≤ a:=cp.le
  have d(j:Fin k):AnalyticAt ℂ (massMode r (modeAngle j) (Set.Ioc 0 b)) (L:ℂ):=(massMode_diff r _ measurableSet_Ioc (R:=b) (fun _ h=>h)).analyticAt _
  have e(j:Fin k):AnalyticAt ℂ (massMode r (modeAngle (positiveArm j)) (Set.Ioc a b)) (L:ℂ):=(massMode_diff r _ measurableSet_Ioc (R:=b) (fun _ h=>⟨ap.trans_lt h.1,h.2⟩)).analyticAt _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_sum
  intro j _
  simpa only [div_eq_mul_inv,Pi.mul_def,Pi.sub_def,Pi.add_def] using (d j).add (((oneMixAnalytic k j cp lp).mul (analyticAt_const (v:=((π:ℂ)⁻¹)))).sub (e j))
theorem oneRepSmall(m:ℕ){c L:ℝ}(cp:0<c)(cb:c≤ gRight m)(lp:0<L)(ls:L<1):
  (∫ x:ℝ in Set.Ioi 0,gammaPDF x • fullMode (m+2) (gammaRoot (m+2)) L x).re=(oneRep m c (L:ℂ)).re:=by
  let k:=m+2
  let r:=gammaRoot k
  let a:=c
  let b:=gRight m
  have ap:0<a:=cp
  have ab:a≤ b:=cb
  have rot(j:Fin k): (∫ x:ℝ in Set.Ioi a,integrand r ((L:ℂ)*cis (modeAngle (positiveArm j))) (x:ℂ))=oneMix k c (modeAngle (positiveArm j)) (L:ℂ):=by
    by_cases h:modeAngle (positiveArm j)=π
    · rw [h,oneMix,if_pos rfl];exact oneRealRotate k cp lp ls
    · rw [oneMix,if_neg h];exact dVertRotate k cp lp ls ((arm_dichotomy j).resolve_left h)
  rw [normed_full r lp.le ls,oneRep]
  have ic:(k:ℂ)⁻¹=(((k:ℝ)⁻¹:ℝ):ℂ):=by simp
  change ((k:ℂ)⁻¹*_).re=((k:ℂ)⁻¹*_).re
  rw [ic,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.re_sum,Complex.re_sum]
  congr 1;apply Finset.sum_congr rfl;intro j _
  have tail:=tail_fold_at r (fun _=>oneMix k c (modeAngle (positiveArm j)) (L:ℂ)) ap ab (gmax m) lp ls j (rot j)
  rw [int_split (ap.le.trans ab) (gamma_mode_Ioi r (modeAngle j) lp.le ls),Complex.add_re,Complex.add_re,massMode_as_integral,tail]
theorem oneFullRep(m:ℕ)(hk:3≤ m+2){c:ℝ}(cp:0<c)(cb:c≤ gRight m)(G0:ℝ→ℝ)(ga0:AnalyticOnNhd ℝ G0 (Ici 0))
 (sm0:∀ t:ℝ,0<t → t<R_conv (m+2)/2 → G0 t=(A_series (m+2) (t:ℂ)).re):
 ∀ L:ℝ,0<L → G0 (R_conv (m+2)*L^(m+2))=(oneRep m c (L:ℂ)).re:=by
  let k:=m+2
  let F:=fun L:ℝ=>G0 (R_conv k*L^k)
  let G:=fun L:ℝ=>(oneRep m c (L:ℂ)).re
  have af(L:ℝ):AnalyticAt ℝ (fun x:ℝ=>R_conv k*x^k) L:=by fun_prop
  have fa:AnalyticOnNhd ℝ F (Set.Ioi 0):=fun L hl=>(ga0 _ (show 0≤ R_conv k*L^k from mul_nonneg (R_conv_pos k).le (pow_nonneg hl.le _))).comp (f:=fun x:ℝ=>R_conv k*x^k) (x:=L) (af L)
  have ga:AnalyticOnNhd ℝ G (Set.Ioi 0):=fun L hl=>re_analytic_real (oneRepAnalytic m cp hl)
  have same(L:ℝ)(lp:0<L)(ls:L<1/2):F L=G L:=by
    have pw:L^k≤ L:=by simpa using pow_le_pow_of_le_one lp.le (show L≤1 by linarith) (show 1≤ k by dsimp [k];omega)
    have rp:=R_conv_pos k
    have ir:R_conv k*L^k<R_conv k/2:=by nlinarith only [mul_lt_mul_of_pos_left (pw.trans_lt ls) rp]
    change G0 (R_conv k*L^k)=_
    rw [sm0 _ (by positivity) ir,project_series_small (show 3≤ k by dsimp [k];omega) lp ls]
    exact oneRepSmall m cp cb lp (by linarith)
  apply fa.eqOn_of_preconnected_of_eventuallyEq ga isPreconnected_Ioi (show (1/4:ℝ)∈Set.Ioi 0 by norm_num)
  filter_upwards [Ioo_mem_nhds (by norm_num: (0:ℝ)<1/4) (by norm_num:(1/4:ℝ)<1/2)] with x hx
  exact same x hx.1 hx.2
end Wick
end
end

open Real Complex Finset Set
namespace Wick
private theorem pairSum {k : ℕ} (a : Fin k → ℝ) (i j : Fin k) (h : i ≠ j) :
    (∑ t, a t) = (∑ t ∈ ((Finset.univ.erase i).erase j), a t) + a i + a j := by
  have ej : j ∈ (Finset.univ : Finset (Fin k)).erase i := Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩
  have p := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) a (Finset.mem_univ i)
  have q := Finset.sum_erase_add (Finset.univ.erase i) a ej
  linarith only [p,q]
/-- The nonreal branch of the genuine product has aperture [pi/k,pi/2] on a single vertical
ray. Only smallest, penultimate and largest real physical roots enter; the interior roots
need only lie to the left of the cut. -/
theorem threeRootUpperCone {k : ℕ} [NeZero k] (r : Fin k → ℝ) (small pen last : Fin k)
    (sl : small ≠ last) (pl : pen ≠ last) {z : ℂ} (ht : 0 < z.im)
    (inner : ∀ i, i ≠ last → r i ≤ z.re)
    (left : r small + r last ≤ 2*z.re) (right : 2*z.re ≤ r pen + r last) :
    π/(k:ℝ) ≤ vAvg (fun i => (z - (r i : ℂ)).arg) ∧
    vAvg (fun i => (z - (r i : ℂ)).arg) ≤ π/2 := by
  let a := fun i : Fin k => Real.arctan ((z.re-r i)/z.im)
  let ang := fun i : Fin k => (z-(r i:ℂ)).arg
  have id (i : Fin k) : ang i = π/2-a i := by
    have d := arg_cot (z := z-(r i:ℂ)) (by simpa using ht)
    simp at d
    dsimp [ang,a]; linarith only [d]
  have bounded (i : Fin k) : 0 ≤ ang i := by
    rw [id]; dsimp [a]; linarith only [Real.arctan_lt_pi_div_two ((z.re-r i)/z.im)]
  have left' : -(z.re-r last)/z.im ≤ (z.re-r small)/z.im := by
    apply div_le_div_of_nonneg_right _ ht.le; linarith only [left]
  have right' : (z.re-r pen)/z.im ≤ -(z.re-r last)/z.im := by
    apply div_le_div_of_nonneg_right _ ht.le; linarith only [right]
  have la := Real.arctan_mono left'
  have ra := Real.arctan_mono right'
  rw [neg_div,Real.arctan_neg] at la ra
  change -a last ≤ a small at la
  change a pen ≤ -a last at ra
  have lsum : 0 ≤ ∑ t, a t := by
    rw [pairSum a small last sl]
    have nn : 0 ≤ ∑ t ∈ (Finset.univ.erase small).erase last, a t := by
      apply Finset.sum_nonneg
      intro i hi
      have hh := inner i (Finset.mem_erase.mp hi).1
      simpa only [Real.arctan_zero] using Real.arctan_mono (div_nonneg (sub_nonneg.mpr hh) ht.le)
    linarith only [nn,la]
  have asum : π ≤ ∑ t, ang t := by
    rw [pairSum ang pen last pl, id pen, id last]
    have nn : 0 ≤ ∑ t ∈ (Finset.univ.erase pen).erase last, ang t := Finset.sum_nonneg (fun i _ => bounded i)
    linarith only [nn,ra]
  have upper : (∑ t, ang t) ≤ (k:ℝ)*(π/2) := by
    simp_rw [id, Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [lsum]
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  change π/(k:ℝ) ≤ vAvg ang ∧ vAvg ang ≤ π/2
  rw [vAvg,←Finset.mul_sum,←div_eq_inv_mul]
  exact ⟨(div_le_div_iff_of_pos_right kp).mpr asum,(div_le_iff₀ kp).mpr (by linarith only [upper])⟩
end Wick

open Finset Filter Topology
namespace Wick
private theorem ascMono {i j : ℕ} (ij : i ≤ j) (k : ℕ) :
    i.ascFactorial k ≤ j.ascFactorial k := by
  induction k with
  | zero => simp
  | succ k h => rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ];exact Nat.mul_le_mul (Nat.add_le_add_right ij k) h

/-- A lower Taylor bound holding on the entire positive ray and a verified negative
interval; no control of the sign of a measured physical moment is assumed. -/
theorem actualSparseOddTaylor (k d : ℕ) (hk : 0 < k) (q : ℝ)
    (floor : -(((k*(2*d)+1).ascFactorial k : ℕ):ℝ) ≤ q) :
    (∑ j ∈ range (2*d), q^j/((k*j).factorial:ℝ)) ≤ ∑' j : ℕ, q^j/((k*j).factorial:ℝ) := by
  let f := fun j : ℕ => q^j/((k*j).factorial:ℝ)
  have summ : Summable f := by
    apply Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖q‖)
    intro n
    dsimp [f]
    rw [abs_div,abs_pow,abs_of_nonneg (by positivity : 0 ≤ ((k*n).factorial:ℝ))]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.factorial_le (Nat.le_mul_of_pos_left n hk)
  have pair (i : ℕ) : 0 ≤ f (2*(d+i)) + f (2*(d+i)+1) := by
    let n := 2*(d+i)
    let w := ((k*n+1).ascFactorial k : ℝ)
    have nw : (0:ℝ) < ((k*n).factorial : ℝ) := by positivity
    have pos : (0:ℝ) < ((k*(n+1)).factorial:ℝ) := by positivity
    have eq : ((k*(n+1)).factorial:ℝ) = ((k*n).factorial:ℝ)*w := by
      dsimp [w]; norm_cast; rw [Nat.factorial_mul_ascFactorial,Nat.mul_succ]
    have nn : k*(2*d)+1 ≤ k*n+1 := Nat.succ_le_succ (Nat.mul_le_mul_left k (by dsimp [n];omega))
    have co : -w ≤ q := by
      apply le_trans _ floor;apply neg_le_neg;dsimp only [w];exact_mod_cast ascMono nn k
    have pn : 0 ≤ q^n := by dsimp [n];rw [pow_mul];positivity
    have bank : 0 ≤ q^n*(w+q)/((k*(n+1)).factorial : ℝ) := div_nonneg (mul_nonneg pn (by linarith)) pos.le
    change 0 ≤ q^n/((k*n).factorial:ℝ) + q^(n+1)/((k*(n+1)).factorial:ℝ)
    convert bank using 1
    rw [pow_succ];field_simp [nw.ne',pos.ne'];rw [eq];ring
  have even (i : ℕ) : (∑ j ∈ range (2*d),f j) ≤ ∑ j ∈ range (2*(d+i)),f j := by
    induction i with
    | zero => simp
    | succ i h =>
      rw [show 2*(d+(i+1))=2*(d+i)+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
      linarith only [h,pair i]
  change _ ≤ ∑' j, f j
  apply ge_of_tendsto summ.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop (2*d)] with n hn
  rcases Nat.even_or_odd n with ⟨i,hi⟩|⟨i,hi⟩
  · have eq : n=2*(d+(i-d)) := by omega
    rw [eq];exact even _
  · have eq : n=2*(d+(i-d))+1 := by omega
    rw [eq,Finset.sum_range_succ]
    apply (even _).trans (le_add_of_nonneg_right _)
    dsimp only [f];apply div_nonneg _ (by positivity);rw [pow_mul];positivity
end Wick
open Complex Real Set Finset
namespace Wick
/-- Over the physical cone the cosine attains its maximum at an endpoint, including
the case where the arc crosses pi. No individual root-angle approximations enter. -/
theorem rayConeCosine {α δ Ω : ℝ} (alo : 0 ≤ α) (ahi : α ≤ π)
    (dl : 0 ≤ δ) (bo : δ ≤ Ω) (ot : Ω ≤ π/2) :
    Real.cos (α+Ω) ≤ max (Real.cos (α+δ)) (-Real.sin α) := by
  by_cases hh : α+Ω ≤ π
  · exact (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [alo,dl]) hh
      (by linarith only [bo])).trans (le_max_left _ _)
  · have right : Real.cos (α+Ω) ≤ Real.cos (α+π/2) := by
      rw [←Real.cos_two_pi_sub (α+Ω),←Real.cos_two_pi_sub (α+π/2)]
      apply Real.cos_le_cos_of_nonneg_of_le_pi <;> linarith only [ahi,hh,ot,Real.pi_pos]
    rw [Real.cos_add_pi_div_two] at right
    exact right.trans (le_max_right _ _)
theorem threeRootPhysicalPrice {k : ℕ} [NeZero k] (r : Fin k → ℝ)
    (small pen last : Fin k) (sl : small ≠ last) (pl : pen ≠ last)
    {z : ℂ} (ht : 0<z.im) (inner : ∀ i, i ≠ last → r i ≤ z.re)
    (left : r small + r last ≤ 2*z.re) (right : 2*z.re ≤ r pen + r last)
    {α lo hi cap : ℝ} (al : 0 ≤ α) (ah : α ≤ π)
    (cn : max (Real.cos (α+π/(k:ℝ))) (-Real.sin α) ≤ cap)
    (lb : lo ≤ ‖windB r z‖) (ub : ‖windB r z‖ ≤ hi) :
    (cis α * windB r z).re ≤ if 0 ≤ cap then hi*cap else lo*cap := by
  let ang := vAvg (fun i => (z - (r i : ℂ)).arg)
  have cone := threeRootUpperCone r small pen last sl pl ht inner left right
  have tariff := (rayConeCosine al ah (by positivity : 0 ≤ π/(k:ℝ)) cone.1 cone.2).trans cn
  change Real.cos (α+ang) ≤ cap at tariff
  have im : (cis α).im=Real.sin α := by simp [cis,Complex.exp_im,Complex.mul_im,Complex.mul_re]
  have proj : (cis α*windB r z).re=‖windB r z‖*Real.cos (α+ang) := by
    rw [Complex.mul_re,cis_re,im,(wind_arg_form r ht).1,(wind_arg_form r ht).2,Real.cos_add]
    dsimp only [ang];ring
  rw [proj]
  apply (mul_le_mul_of_nonneg_left tariff (norm_nonneg _)).trans
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right ub h
  · exact mul_le_mul_of_nonpos_right lb (le_of_not_ge h)
end Wick
open Set Complex Real Finset MeasureTheory
open OMA.P_mo_507347_R1_H1
namespace Wick
/-- Uniform physical lower bound, including shifted cuts to the RIGHT of 2k. On the
last negative lobe the reflected modes telescope; on [0,c] keep the signed root filter. -/
theorem oneAllHeightModeFloor (m : ℕ) {c L : ℝ} (cp : 0<c)
    (ac : gLeft (m+1) ≤ c) (cb : c ≤ gRight (m+1)) (lp : 0<L)
    (data : dEulerData (m+3)) :
    let k := m+3
    let r := gammaRoot k
    modeBlock r modeAngle L 0 c + dLastExp (m+1) c L - mass (Ioc c (gRight (m+1))) +
      ∑ j : Fin k,(oneMix k c (modeAngle (positiveArm j)) (L:ℂ)/(π:ℂ)).re ≤
      (k:ℝ) * data.G (R_conv k*L^k) := by
  let k := m+3
  let r := gammaRoot k
  let b := gRight (m+1)
  let β := fun j : Fin k => modeAngle (positiveArm j)
  let W := ∑ j : Fin k,(oneMix k c (β j) (L:ℂ)/(π:ℂ)).re
  have kp : 0 < (k:ℝ) := by dsimp [k];positivity
  have rep := oneFullRep (m+1) (by omega) cp cb data.G data.analytic data.small L lp
  rw [oneRep,show (↑k:ℂ)⁻¹=(((k:ℝ)⁻¹:ℝ):ℂ) by simp,Complex.re_ofReal_mul,Complex.re_sum] at rep
  simp only [Complex.add_re,Complex.sub_re,Finset.sum_add_distrib,Finset.sum_sub_distrib] at rep
  have eq : data.G (R_conv k*L^k)=(k:ℝ)⁻¹*(modeBlock r modeAngle L 0 b+(W-modeBlock r β L c b)) := by
    simpa only [modeBlock,Complex.re_sum] using rep
  have gain := dLastGain (m+1) ac lp.le
  change dLastExp (m+1) c L - mass (Ioc c b) ≤ modeBlock r modeAngle L c b - modeBlock r β L c b at gain
  change modeBlock r modeAngle L 0 c + dLastExp (m+1) c L - mass (Ioc c b) + W ≤ (k:ℝ)*data.G (R_conv k*L^k)
  rw [eq,←mul_assoc,mul_inv_cancel₀ kp.ne',one_mul, modeBlock_split r modeAngle L (a:=0) (b:=c) (c:=b) le_rfl cp.le cb]
  linarith only [gain]
end Wick
open Real Set MeasureTheory Polynomial
noncomputable section
namespace Wick
def lowBoundaryPrimitive (D : ℝ[X]) (x : ℝ) : ℝ :=
  Real.sqrt x * Real.exp (-x) * D.eval x / Real.sqrt π

/-- A pointwise polynomial identity yields the true incomplete Gamma(1/2) moment, with
one boundary evaluation. This applies to every signed power of the actual Hermite P. -/
theorem physicalIncompleteGaussianPoly (P D : ℝ[X]) (M b : ℝ) (bp : 0 ≤ b)
    (ode : ∀ x : ℝ, x * (derivative D).eval x + (1/2-x)*D.eval x = P.eval x-M) :
    (∫ x : ℝ in Ioc 0 b, gammaPDF x * P.eval x) =
      M * mass (Ioc 0 b) + lowBoundaryPrimitive D b := by
  let G := fun x : ℝ => gammaPDF x*(P.eval x-M)
  have di {x : ℝ} (xp : 0<x) : HasDerivAt (lowBoundaryPrimitive D) (G x) x := by
    have d := (((Real.hasDerivAt_sqrt xp.ne').mul ((hasDerivAt_id x).neg.exp)).mul (Polynomial.hasDerivAt D x)).div_const (Real.sqrt π)
    apply d.congr_deriv
    have zp := Real.sqrt_pos.mpr xp
    have pp := Real.sqrt_pos.mpr Real.pi_pos
    have sz := Real.sq_sqrt xp.le
    change ((1/(2*Real.sqrt x)*Real.exp (-x)+Real.sqrt x*(Real.exp (-x)*(-1)))*D.eval x +
      Real.sqrt x * Real.exp (-x) * (derivative D).eval x) / Real.sqrt π = G x
    dsimp [G]; rw [gammaPDF,Real.sqrt_mul Real.pi_pos.le,←ode x]
    field_simp [zp.ne',pp.ne'];rw [sz];ring
  have co : Continuous (lowBoundaryPrimitive D) := by unfold lowBoundaryPrimitive;fun_prop
  have it : IntegrableOn G (Ioc 0 b) :=
    int_gamma_cont (show Continuous (fun x : ℝ => P.eval x-M) by fun_prop) le_rfl
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le bp co.continuousOn
    (fun x hx=>di hx.1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le bp).mpr it)
  rw [intervalIntegral.integral_of_le bp] at eq
  have z : lowBoundaryPrimitive D 0=0 := by simp [lowBoundaryPrimitive]
  rw [z,sub_zero] at eq
  have parts (x : ℝ) : gammaPDF x*P.eval x=M*gammaPDF x+G x := by dsimp [G];ring
  simp_rw [parts];rw [integral_add,integral_const_mul,eq,mass]
  · exact (gamma_int.mono_set (fun _ hx => hx.1)).const_mul _
  · exact it
end Wick
end
open Set Finset Real Complex
namespace Wick
def singleLowRootTicks : ℕ → Array ℤ
 | 3 => #[204186513,1916084498,5932792668]
 | 4 => #[156018468,1437844764,4216544952,9221977350]
 | 5 => #[126251981,1153802175,3313500099,6887763604,12677873179]
 | 6 => #[106028799,964545324,2740822430,5579326295,9797086730,16245670612]
 | 7 => #[91392011,829076778,2341392711,4713504221,8111143799,12874156996,19894586473]
 | 8 => #[80307172,727190670,2045600189,4090394096,6961224397,10837623773,16076735919,23605433219]
 | 9 => #[71620975,647720106,1817195379,3617625473,6114340506,9416454587,13713643052,19377287697,27365361756]
 | 10 => #[64630735,583973281,1635248781,3245399025,5459878122,8350961786,12034638169,16708671899,22756768357,31165303119]
 | 11 => #[58883861,531689166,1486762779,2944114117,4936783264,7515545805,10757720846,14784679595,19801001482,26201406373,34998593376]
 | 12 => #[54075666,488022833,1363211818,2694928873,4508014472,6839708991,9744673304,13304142196,17643935125,22974591746,29700889395,38860177286]
 | 13 => #[49993508,451000993,1258759107,2485219329,4149566587,6280031184,8916946411,12117982856,15967572120,20595355474,26217223761,33247275561,42746119501]
 | 14 => #[46484469,419211277,1169268196,2306182121,3845099804,5807990140,8225604451,11140675951,14613316374,18730668568,23625752630,29519354790,36834305797,46653290161]
 | _ => #[]
def singleLowCutTicks : ℕ → ℤ
 | 3 => 3221225472
 | 4 => 5368709120
 | 5 => 6887768064
 | 6 => 9797091328
 | 7 => 12874170368
 | 8 => 16076750848
 | 9 => 19377291264
 | 10 => 22756769792
 | 11 => 26201407488
 | 12 => 29700898816
 | 13 => 33247281152
 | 14 => 36834312192
 | _ => 0
abbrev singleLowScale : ℤ := 1073741824
def singleLowA (k : ℕ) (i : Fin k) : ℤ := (singleLowRootTicks k).getD i.val 0
def singleLowBoxFacts (m : ℕ) : Prop :=
  let k := m+3
  let A := singleLowA k
  let c := singleLowCutTicks k
  let last : Fin k := ⟨m+2,by dsimp [k];omega⟩
  let pen : Fin k := ⟨m+1,by dsimp [k];omega⟩
  rootTableOK k singleLowScale A ∧ 0 < c ∧ A pen+1 ≤ c ∧ c ≤ A last ∧
  A 0+1 + (A last+1) ≤ 2*c ∧ 2*c ≤ A pen + A last ∧
  ∀ i : Fin k, i ≠ last → A i+1 ≤ c
instance (m : ℕ) : Decidable (singleLowBoxFacts m) := by unfold singleLowBoxFacts;infer_instance
set_option maxHeartbeats 1500000 in
theorem singleLowBoxCase0 : singleLowBoxFacts 0 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem singleLowBoxCase1 : singleLowBoxFacts 1 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem singleLowBoxCase2 : singleLowBoxFacts 2 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem singleLowBoxCase3 : singleLowBoxFacts 3 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem singleLowBoxCase4 : singleLowBoxFacts 4 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem singleLowBoxCase5 : singleLowBoxFacts 5 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem singleLowBoxCase6 : singleLowBoxFacts 6 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem singleLowBoxCase7 : singleLowBoxFacts 7 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem singleLowBoxCase8 : singleLowBoxFacts 8 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem singleLowBoxCase9 : singleLowBoxFacts 9 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem singleLowBoxCase10 : singleLowBoxFacts 10 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem singleLowBoxCase11 : singleLowBoxFacts 11 := by decide +kernel
theorem allTwelveTrueLowBoxFacts (m : ℕ) (hm : m≤11) : singleLowBoxFacts m := by
  interval_cases m <;> first
    | exact singleLowBoxCase0
    | exact singleLowBoxCase1
    | exact singleLowBoxCase2
    | exact singleLowBoxCase3
    | exact singleLowBoxCase4
    | exact singleLowBoxCase5
    | exact singleLowBoxCase6
    | exact singleLowBoxCase7
    | exact singleLowBoxCase8
    | exact singleLowBoxCase9
    | exact singleLowBoxCase10
    | exact singleLowBoxCase11
end Wick

open Set Finset Real Polynomial MeasureTheory
noncomputable section
namespace Wick
def rawHalfMoment (b:ℝ)(j:ℕ) : ℝ := ∫ x:ℝ in Ioc 0 b, gammaPDF x * x^j
def rawHalfBoundary (b:ℝ) : ℝ := Real.sqrt b * Real.exp (-b) / Real.sqrt π
/-- The incomplete moments, not whole-line Hermite orthogonality. -/
theorem rawHalfMomentStep {b:ℝ}(bp:0≤b)(j:ℕ) :
    rawHalfMoment b (j+1)=((j:ℝ)+1/2)*rawHalfMoment b j - b^j*rawHalfBoundary b := by
  let a:ℝ:=(j:ℝ)+1/2
  let P:ℝ[X]:=X^(j+1)-C a * X^j
  let D:ℝ[X]:=-X^j
  have ode(x:ℝ) : x*(derivative D).eval x + (1/2-x)*D.eval x=P.eval x-0 := by
    dsimp [D,P,a]
    simp only [derivative_neg,derivative_X_pow,Polynomial.eval_neg,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,sub_zero]
    cases j with
    | zero => norm_num
    | succ n => simp only [Nat.succ_sub_one,Nat.cast_succ];ring
  have eq:=physicalIncompleteGaussianPoly P D 0 b bp ode
  have pw(x:ℝ) : gammaPDF x*P.eval x=gammaPDF x*x^(j+1)-a*(gammaPDF x*x^j) := by
    simp [P];ring
  have it(n:ℕ) : IntegrableOn (fun x:ℝ=>gammaPDF x*x^n) (Ioc 0 b) :=
    int_gamma_cont (continuous_id.pow n) le_rfl
  simp_rw [pw] at eq
  rw [integral_sub (it _) ((it _).const_mul a),integral_const_mul,zero_mul,zero_add] at eq
  have bd : lowBoundaryPrimitive D b= -(b^j*rawHalfBoundary b) := by
    simp [lowBoundaryPrimitive,D,rawHalfBoundary];ring
  rw [bd] at eq
  dsimp only [rawHalfMoment,a] at *;linarith
def halfTapeNorm : ℕ → ℚ
 | 0 => 1
 | n+1 => ((n:ℚ)+1/2)*halfTapeNorm n
def halfTapeEdge (b:ℚ) : ℕ→ℚ
 | 0 => 0
 | n+1 => ((n:ℚ)+1/2)*halfTapeEdge b n+b^n
/-- An exact rational tape gives true Gaussian moments at every rational cut, independent
of a table of floating point special functions. -/
theorem physicalHalfTape (b:ℚ) (bp:0≤b) (j:ℕ) :
    rawHalfMoment (b:ℝ) j=(halfTapeNorm j : ℝ)*mass (Ioc 0 (b:ℝ))-
      (halfTapeEdge b j : ℝ)*rawHalfBoundary b := by
  induction j with
  | zero => simp [halfTapeNorm,halfTapeEdge,rawHalfMoment,mass]
  | succ n ih =>
    rw [rawHalfMomentStep (by exact_mod_cast bp) n,ih,halfTapeNorm,halfTapeEdge]
    push_cast;ring
end Wick
end
open Set Finset Real MeasureTheory
noncomputable section
namespace Wick
def singleCutMoment (k n : ℕ) (b:ℝ) : ℝ :=
  (∫ x:ℝ in Ioc 0 b, gammaPDF x*(-gammaP k x)^n)/((k*n).factorial:ℝ)
/-- Directly on the original degree-k root-of-unity filter: the three true signed
incomplete moments together give the physical core a lower bound. -/
theorem physicalCompressedFilter (m d:ℕ) (L c:ℝ)
    (floor : ∀ x∈Ioc 0 c, -((((m+3)*(2*d)+1).ascFactorial (m+3) : ℕ):ℝ)
      ≤ L^(m+3)*(-gammaP (m+3) x)) :
    (∑ n ∈ range (2*d),(L^(m+3))^n*singleCutMoment (m+3) n c) ≤
      ((m+3:ℕ):ℝ)⁻¹*modeBlock (gammaRoot (m+3)) modeAngle L 0 c := by
  let k := m+3
  let y:=L^k
  let M:=fun (n:ℕ) (x:ℝ)=>gammaPDF x*(-gammaP k x)^n
  let w:=fun n:ℕ=> y^n/((k*n).factorial:ℝ)
  let B:=fun x:ℝ=>gammaPDF x*∑j:Fin k,(mode (gammaRoot k) (modeAngle j) L x).re
  have it(n:ℕ):IntegrableOn (M n) (Ioc 0 c) :=
    int_gamma_cont (show Continuous (fun x:ℝ=>(-gammaP k x)^n) by unfold gammaP;fun_prop) le_rfl
  have bit:IntegrableOn B (Ioc 0 c) := modeBlock_int (gammaRoot k) modeAngle L 0 c le_rfl
  have lo : ∫ x:ℝ in Ioc 0 c, (∑n ∈ range (2*d),w n * M n x) ≤
      ∫ x:ℝ in Ioc 0 c, ((k:ℝ)⁻¹)*B x := by
    apply integral_mono_ae (integrable_finsetSum _ (fun n _ => (it n).const_mul _)) (bit.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have low := actualSparseOddTaylor k d (by dsimp [k];omega) (y*(-gammaP k x)) (floor x hx)
    rw [←Sector.uniform_E_real (m:=m) L x] at low
    have u:=mul_le_mul_of_nonneg_left low (gamma_nonneg x)
    refine le_trans (le_of_eq ?_) (u.trans (le_of_eq ?_))
    · rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro n _;dsimp [w,M,y,k];rw [mul_pow];ring
    · dsimp [B,k];ring
  rw [integral_finsetSum (range (2*d)) (fun n _ => (it n).const_mul _),integral_const_mul] at lo
  simp_rw [integral_const_mul] at lo
  unfold modeBlock;rw [interval_modes_sum (gammaRoot (m+3)) modeAngle L 0 c le_rfl]
  refine le_trans (le_of_eq ?_) lo
  apply Finset.sum_congr rfl;intro n _;dsimp [w,M,y,k,singleCutMoment];ring
end Wick
end
open Set Finset Real Polynomial MeasureTheory
noncomputable section
namespace Wick
def singleLowRationalPair : ℕ → ℚ[X] × ℚ[X]
 | 0 => (1,1)
 | n+1 =>
   let (u,v):=singleLowRationalPair n
   let w := X*v-C ((2*(n:ℚ)+1)/2)*u
   (w,w-C ((n:ℚ)+1)*v)
def realQEval (p : ℚ[X]) (x : ℝ) : ℝ := p.eval₂ (Rat.castHom ℝ) x
theorem physicalExactRationalPair (k:ℕ) (t:ℝ) :
    (P0 (2*k)).eval t = (2:ℝ)^k * realQEval (singleLowRationalPair k).1 (t^2/2) ∧
    (P0 (2*k+1)).eval t = t*(2:ℝ)^k*realQEval (singleLowRationalPair k).2 (t^2/2) := by
  induction k with
  | zero => simp [singleLowRationalPair,realQEval,P0,Polynomial.hermite_zero,Polynomial.hermite_one]
  | succ k ih =>
    let u:=realQEval (singleLowRationalPair k).1 (t^2/2)
    let v:=realQEval (singleLowRationalPair k).2 (t^2/2)
    let w:=t^2/2*v-((2*(k:ℝ)+1)/2)*u
    have e:(P0 (2*k+2)).eval t=(2:ℝ)^(k+1)*w:=by
      rw [he_two_term (2*k) t,ih.1,ih.2];dsimp only [u,v,w];push_cast;ring
    have o:(P0 (2*k+1+2)).eval t=t*2^(k+1)*(w-((k:ℝ)+1)*v) := by
      rw [he_two_term (2*k+1) t,ih.2,e];push_cast;ring
    have u1 : realQEval (singleLowRationalPair (k+1)).1 (t^2/2)=w := by
      simp [realQEval,singleLowRationalPair,w,u,v]
    have v1 : realQEval (singleLowRationalPair (k+1)).2 (t^2/2)=w-((k:ℝ)+1)*v := by
      simp [realQEval,singleLowRationalPair,w,u,v]
    rw [u1,v1,show 2*(k+1)=2*k+2 by omega,show 2*k+2+1=2*k+1+2 by omega]
    exact ⟨e,o⟩
theorem actualGammaQEval (k:ℕ)(x:ℝ)(xp:0≤x) :
    gammaP k x=realQEval (singleLowRationalPair k).1 x := by
  let t:=Real.sqrt (2*x)
  have st:t^2/2=x:=by rw [Real.sq_sqrt (mul_nonneg (by norm_num) xp)];ring
  have gp:=gammaProd k t
  change (P0 (2*k)).eval t/2^k=gammaP k (t^2/2) at gp
  rw [st,(physicalExactRationalPair k t).1,st] at gp
  rw [←gp];field_simp
end Wick
end

section
namespace Wick
end Wick
end
section
open Real Set Finset MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
namespace Wick
end Wick
end
section
namespace Wick
end Wick
end
section
open Finset
namespace Wick
end Wick
end
section
open Finset
namespace Wick
end Wick
end
section
namespace Wick
end Wick
end
section
namespace Wick
end Wick
end
section
namespace Wick
end Wick
end
section
namespace Wick
end Wick
end
section
namespace Wick
end Wick
end
section
namespace Wick
end Wick
end
section
namespace Wick
end Wick
end
section
namespace Wick
end Wick
end
section
open Complex Real Set Filter Topology MeasureTheory
noncomputable section
namespace Wick
def dWingSource(k:ℕ)(c L α y:ℝ):ℂ:=integrand (gammaRoot k) ((L:ℂ)*cis α) (dWingZ c y)
theorem dWingPoint {k:ℕ}{c:ℝ}(cp:0<c){y L α B:ℝ}(lp:0≤L)
 (cap:(cis α*windB (gammaRoot k) (dWingZ c y)).re≤B):
 ‖dWingSource k c L α y‖≤Real.exp (L*B-c)*Real.sqrt (π/(c)):=by
  have re:(dWingZ c y).re=c:=by simp [dWingZ]
  have hp:0<c:=cp
  have rho:=rho_bound hp (dWingZ c y) re.ge
  rw [re] at rho
  rw [dWingSource,integrand,norm_mul,Complex.norm_exp,mul_assoc,Complex.re_ofReal_mul]
  apply (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left cap lp)) rho (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  rw [←mul_assoc,←Real.exp_add];congr 2 <;> ring
theorem dWingSlab {k:ℕ}{c:ℝ}(cp:0<c){L α u v B:ℝ}(lp:0≤L)(uv:u≤v)
 (cap:∀y∈Ioc u v,(cis α*windB (gammaRoot k) (dWingZ c y)).re≤B):
 ‖∫y:ℝ in Ioc u v,dWingSource k c L α y‖≤
 (v-u)*(Real.exp (L*B-c)*Real.sqrt (π/(c))):=by
  let C:=Real.exp (L*B-c)*Real.sqrt (π/(c))
  have it:IntegrableOn (fun _:ℝ=>C) (Ioc u v):=integrableOn_const (hs:=by
    rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)
  have eq:=norm_integral_le_of_norm_le (f:=dWingSource k c L α) it
     (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy;exact dWingPoint cp lp (cap y hy))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le uv] at eq;exact eq
end Wick
end
end

section
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Complex Set Finset
noncomputable section
namespace Wick
end Wick
end
end
section
open Real Complex Set Finset MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
end

section
section
open Complex Real Set Finset MeasureTheory
noncomputable section
namespace Wick
theorem dTailMass {c b:ℝ}(cp:0<c):mass (Ioc c b)≤Real.exp (-c)/Real.sqrt (π*c):=by
 let C:ℝ:=(Real.sqrt (π*c))⁻¹
 let f:=fun x:ℝ=>C*Real.exp ((-1:ℝ)*x)
 have fi:IntegrableOn f (Ioi c):=(integrableOn_exp_mul_Ioi (by norm_num:(-1:ℝ)<0) c).const_mul C
 have zi:IntegrableOn gammaPDF (Ioi c):=gamma_int.mono_set (Ioi_subset_Ioi cp.le)
 have ineq(x:ℝ)(hx:x∈Ioi c):gammaPDF x≤f x:=by
   dsimp only [f,C,gammaPDF];rw [neg_one_mul,mul_comm (Real.sqrt (π*c))⁻¹,←div_eq_mul_inv]
   exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr (mul_pos Real.pi_pos cp)) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx.le Real.pi_pos.le))
 have s:mass (Ioc c b)≤∫x:ℝ in Ioi c,gammaPDF x:=setIntegral_mono_set zi (ae_of_all _ gamma_nonneg) (Filter.Eventually.of_forall (fun x (hx:x∈Ioc c b)=>hx.1))
 have h:=setIntegral_mono_on zi fi measurableSet_Ioi ineq
 apply s.trans (h.trans_eq _);change (∫x:ℝ in Ioi c,C*Real.exp ((-1)*x))=_
 rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num:(-1:ℝ)<0)];simp [C,div_eq_mul_inv,mul_comm]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem dLeftWind(m:ℕ){x:ℝ}(hx:gLeft m<x):
  0≤(windB (gammaRoot (m+2)) (x:ℂ)).re:=by
  let k:=m+2;let r:=gammaRoot k
  by_cases h:gRight m≤x
  · rw [outer_wind h,Complex.ofReal_re];exact amp_nonneg _ _
  have ct:=gcount m ⟨hx,lt_of_not_ge h⟩
  rw [windB_real,Complex.re_ofReal_mul,cis_re,shellPhase,Fintype.card_fin,ct,Nat.cast_one,one_mul]
  apply mul_nonneg (amp_nonneg _ _)
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · have z:0≤π/((m+2:ℕ):ℝ):=by positivity
    linarith only [z,Real.pi_pos]
  · apply (div_le_iff₀ (by positivity)).mpr
    have p:2≤((m+2:ℕ):ℝ):=by exact_mod_cast (by omega:2≤ m+2)
    linarith only [mul_le_mul_of_nonneg_right p Real.pi_pos.le]
end Wick
end
end
section
open Real Complex Set Finset MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
section
open Complex Real Set Finset MeasureTheory
noncomputable section
namespace Wick
end Wick
end
end
end

open Real Set Finset Complex
namespace Wick
/-- Adding the same squared height to all physical squared root distances increases
their geometric mean by at least that amount. This sharpens the entire vertical slab,
not just its endpoints. -/
theorem physicalCommonHeightShift {k : ℕ} (x : Fin k → ℝ) (nn : ∀ i, 0≤ x i)
    {m d : ℝ} (mp : 0< m) (dp : 0≤ d) (id : (∏ i,x i)=m^k) :
    (m+d)^k ≤ ∏ i,(x i+d) := by
  let t := m/(m+d)
  let s := d/(m+d)
  have pl := add_pos_of_pos_of_nonneg mp dp
  have ts : t+s=1 := by dsimp [t,s];field_simp
  have e (i : Fin k) : (m+d)*(x i/m)^t ≤ x i + d := by
    have q := Real.geom_mean_le_arith_mean2_weighted (show 0≤ t by dsimp [t];positivity)
      (show 0≤ s by dsimp [s];positivity) (div_nonneg (nn i) mp.le) (show (0:ℝ)≤1 by norm_num) ts
    simp only [Real.one_rpow,mul_one] at q
    apply (mul_le_mul_of_nonneg_left q pl.le).trans_eq
    dsimp [t,s];field_simp [mp.ne',pl.ne']
  have h := Finset.prod_le_prod (s:=Finset.univ)
    (fun i _ => mul_nonneg pl.le (Real.rpow_nonneg (div_nonneg (nn i) mp.le) _)) (fun i _ => e i)
  rw [Finset.prod_mul_distrib,Finset.prod_const, Finset.card_univ,Fintype.card_fin,
    Real.finsetProd_rpow _ _ (fun i _ => div_nonneg (nn i) mp.le) _,
    Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,id,
    div_self (pow_ne_zero _ mp.ne'),Real.one_rpow,mul_one] at h
  exact h
/-- Sharp endpoint-only slab bound |Re W(c+iy)|² <= G(v²)-v² for y<=v, with no
inverse trigonometric table and no mixed-endpoint loss. -/
theorem actualWindVarianceUpper {k : ℕ} [NeZero k] (r : Fin k → ℝ)
    {z : ℂ} {v U : ℝ} (yp : 0< z.im) (yv : z.im≤ v) (up : 0≤ U)
    (cap : (∏ i,((z.re-r i)^2+v^2)) ≤ (U^2+v^2)^k) :
    |(windB r z).re| ≤ U := by
  let d := v^2-z.im^2
  let x := fun i : Fin k => (z.re-r i)^2+z.im^2
  let m := ‖windB r z‖^2
  have ys := wind_im_ge r yp
  have np : 0<‖windB r z‖ := yp.trans_le (ys.trans (le_abs_self _ |>.trans (Complex.abs_im_le_norm _)))
  have mp : 0< m := sq_pos_of_pos np
  have dp : 0≤ d := sub_nonneg.mpr (pow_le_pow_left₀ yp.le yv 2)
  have ident : (∏ i,x i)=m^k := by
    dsimp [x,m];rw [←pow_mul];exact (wind_product_square r yp).symm
  have sh := physicalCommonHeightShift x (fun i=> add_nonneg (sq_nonneg _) (sq_nonneg _)) mp dp ident
  have he (i : Fin k) : x i+d=(z.re-r i)^2+v^2 := by dsimp [x,d];ring
  simp_rw [he] at sh
  have mk := (pow_le_pow_iff_left₀ (add_nonneg mp.le dp) (add_nonneg (sq_nonneg U) (sq_nonneg v)) (NeZero.ne k)).mp (sh.trans cap)
  have imag : z.im^2 ≤ (windB r z).im^2 := pow_le_pow_left₀ yp.le ys 2
  have nn := Complex.sq_norm (windB r z)
  rw [Complex.normSq_apply] at nn
  dsimp only [m,d] at mk
  exact (sq_le_sq₀ (abs_nonneg _) up).mp (by rw [sq_abs];nlinarith only [mk,imag,nn])
end Wick
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem oneWholePiWing(m:ℕ){c L:ℝ}(ac:gLeft m≤ c)(lp:0≤ L):
 ‖oneRealWing (m+2) c (L:ℂ)/(π:ℂ)‖ ≤ Real.exp (-c)/Real.sqrt (π*c):=by
  let k:=m+2;let r:=gammaRoot k
  let f:=fun x:ℝ=>(gammaPDF x:ℂ)*mode r π L x
  let v:=fun x:ℝ=> Real.exp ((-1:ℝ)*x)
  let C:ℝ:=(Real.sqrt (π*c))⁻¹
  have cp:0< c:=(gLeft_pos _).trans_le ac
  have cv:ContinuousOn f (Ioi c):=(Complex.continuous_ofReal.comp_continuousOn (gamma_cont.mono (Ioi_subset_Ioi cp.le))).mul (mode_cont r π L).continuousOn
  have vi:IntegrableOn v (Ioi c):=integrableOn_exp_mul_Ioi (by norm_num: (-1:ℝ)<0) c
  have dom(x:ℝ)(hx:x∈Ioi c):‖f x‖≤ C*v x:=by
    have z:=dLeftWind m (ac.trans_lt hx)
    have ci:cis π=-1:=by simp [cis,Complex.exp_pi_mul_I]
    have u:‖mode r π L x‖≤1:=by
      rw [mode,ci,neg_one_mul,neg_mul,Complex.norm_exp,Complex.neg_re,Complex.re_ofReal_mul]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg lp z))
    have B:Real.sqrt (π*c)≤ Real.sqrt (π*x):=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx.le Real.pi_pos.le)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gamma_nonneg _)]
    apply (mul_le_mul_of_nonneg_left u (gamma_nonneg x)).trans
    rw [mul_one];dsimp only [gammaPDF,C,v];rw [neg_one_mul,mul_comm (Real.sqrt (π*c))⁻¹,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr (mul_pos Real.pi_pos cp)) B
  have it:IntegrableOn f (Ioi c):=(vi.const_mul C).mono' (cv.aestronglyMeasurable measurableSet_Ioi) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;exact dom x hx)
  have kp : 0 < 2*(k:ℝ) := by dsimp [k];positivity
  have eq:oneRealWing k c (L:ℂ)/(π:ℂ)=∫x:ℝ in Ioi c,f x:=by
    rw [oneRealWing,rWingC,gamma_tail_eq r π L (2*(k:ℝ)) kp,massMode_as_integral,massMode_as_integral]
    change ((π:ℂ)*(∫x:ℝ in Ioi (2*(k:ℝ)),f x)+(π:ℂ)*(∫x:ℝ in Ioc c (2*(k:ℝ)),f x)-(π:ℂ)*(∫x:ℝ in Ioc (2*(k:ℝ)) c,f x))/(π:ℂ)=_
    rcases le_total c (2*(k:ℝ)) with hc|hc
    · have sp:=int_split hc it
      rw [Set.Ioc_eq_empty_of_le hc,MeasureTheory.setIntegral_empty,sp]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'];ring
    · have cv2:ContinuousOn f (Ioi (2*(k:ℝ))):=(Complex.continuous_ofReal.comp_continuousOn (gamma_cont.mono (Ioi_subset_Ioi kp.le))).mul (mode_cont r π L).continuousOn
      have dom2(x:ℝ)(hx:x∈Ioi (2*(k:ℝ))):‖f x‖≤ gammaPDF x:=by
        have z:=positive_real_wind k hx.le
        have ci:cis π=-1:=by simp [cis,Complex.exp_pi_mul_I]
        have u:‖mode r π L x‖≤1:=by
          rw [mode,ci,neg_one_mul,neg_mul,Complex.norm_exp,Complex.neg_re,Complex.re_ofReal_mul]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg lp z))
        change ‖(gammaPDF x:ℂ)*mode r π L x‖≤ gammaPDF x
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gamma_nonneg _)]
        simpa using mul_le_mul_of_nonneg_left u (gamma_nonneg x)
      have it2:IntegrableOn f (Ioi (2*(k:ℝ))):=(gamma_int.mono_set (Ioi_subset_Ioi kp.le)).mono' (cv2.aestronglyMeasurable measurableSet_Ioi) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;exact dom2 x hx)
      have sp:=int_split hc it2
      rw [Set.Ioc_eq_empty_of_le hc,MeasureTheory.setIntegral_empty,sp]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'];ring
  rw [eq]
  apply (norm_integral_le_of_norm_le (vi.const_mul C) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;exact dom x hx)).trans_eq
  dsimp only [C,v];rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num:(-1:ℝ)<0)];simp [div_eq_mul_inv,mul_comm]
end Wick
end
open Set Finset Real MeasureTheory Polynomial
noncomputable section
namespace Wick
/-- Each genuine root lies outside the segment: the absolute root-distance is affine,
so bounds on both ENDPOINT PRODUCTS bound every interior product from below. -/
theorem oneLobeProductFloor {k:ℕ} (r:Fin k→ℝ) {u v s t M:ℝ} (uv:u≤v)
    (sp:0 ≤ s) (tp:0≤t) (su:s+t=1) (mp:0< M)
    (outside:∀i,r i≤u ∨ v≤r i) (left:M≤∏i,|u-r i|) (right:M≤∏i,|v-r i|) :
    M ≤ ∏i,|s*u+t*v-r i| := by
  have aff(i:Fin k) : s*|u-r i|+t*|v-r i|=|s*u+t*v-r i| := by
    have eq: s*u+t*v-r i=s*(u-r i)+t*(v-r i):=by linear_combination (r i)*su
    rcases outside i with lo|hi
    · have h1:=sub_nonneg.mpr lo;have h2:=sub_nonneg.mpr (lo.trans uv)
      rw [eq,abs_of_nonneg h1,abs_of_nonneg h2,abs_of_nonneg (add_nonneg (mul_nonneg sp h1) (mul_nonneg tp h2))]
    · have h1:=sub_nonpos.mpr (uv.trans hi);have h2:=sub_nonpos.mpr hi
      rw [eq,abs_of_nonpos h1,abs_of_nonpos h2,abs_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos sp h1) (mul_nonpos_of_nonneg_of_nonpos tp h2))];ring
  have bounds(i:Fin k):|u-r i|^s*|v-r i|^t ≤ |s*u+t*v-r i| := (Real.geom_mean_le_arith_mean2_weighted sp tp (abs_nonneg _) (abs_nonneg _) su).trans_eq (aff i)
  have bound:=Finset.prod_le_prod (s:=Finset.univ) (fun i _=>mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)) (fun i _=>bounds i)
  rw [Finset.prod_mul_distrib,Real.finsetProd_rpow _ _ (fun i _=>abs_nonneg _) _,Real.finsetProd_rpow _ _ (fun i _=>abs_nonneg _) _] at bound
  refine le_trans ?_ bound
  calc M = M^s*M^t := by rw [←Real.rpow_add mp,su,Real.rpow_one]
       _ ≤ _ := mul_le_mul (Real.rpow_le_rpow mp.le left sp) (Real.rpow_le_rpow mp.le right tp) (Real.rpow_nonneg mp.le _) (Real.rpow_nonneg (Finset.prod_nonneg (fun _ _=>abs_nonneg _)) _)
theorem rationalLobeWholeFloor {k:ℕ} (r:Fin k→ℝ) {u v x M:ℝ} (xu:u≤x) (xv:x≤v)
    (mp:0< M) (outside:∀i,r i≤u ∨ v≤r i) (left:M≤∏i,|u-r i|) (right:M≤∏i,|v-r i|):
    M≤∏i,|x-r i| := by
  rcases eq_or_lt_of_le (xu.trans xv) with e|e
  · have ex:x=u:=le_antisymm (xv.trans e.ge) xu;simpa only [ex] using left
  let s:ℝ:=(v-x)/(v-u);let t:ℝ:=(x-u)/(v-u)
  have dp:=sub_pos.mpr e
  have su:s+t=1:=by dsimp [s,t];field_simp <;> ring
  have xx:s*u+t*v=x:=by dsimp [s,t];field_simp <;> ring
  simpa only [xx] using (oneLobeProductFloor r e.le (s:=s) (t:=t) (div_nonneg (sub_nonneg.mpr xv) dp.le) (div_nonneg (sub_nonneg.mpr xu) dp.le) su mp outside left right)
/-- If the sum of the ratios of all genuine distances drops, their product cannot
increase: exact tangent control on either side of a critical bracket. -/
theorem genuineLobeRatioUpper {k:ℕ} [NeZero k] (r:Fin k→ℝ) {x u:ℝ}
    (pos:∀i, 0 < |u-r i|) (total:(∑i,|x-r i|/|u-r i|)≤(k:ℝ)):
    (∏i,|x-r i|) ≤ ∏i,|u-r i| := by
  let z:=fun i:Fin k=>|x-r i|/|u-r i|
  have kp:0<(k:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have zn(i:Fin k):0≤z i:=div_nonneg (abs_nonneg _) (pos i).le
  have norm:(∑i:Fin k,(k:ℝ)⁻¹)=1:=by simp [kp.ne']
  have g:=Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin k=>(k:ℝ)⁻¹) z (fun _ _=>inv_nonneg.mpr kp.le) norm (fun i _=>zn i)
  rw [Real.finsetProd_rpow _ _ (fun i _=>zn i) _,←Finset.mul_sum] at g
  have one: (∏ i,z i)^((k:ℝ)⁻¹) ≤1 := by
    refine g.trans ?_
    have h: ∑ i,z i≤(k:ℝ):=total
    calc (k:ℝ)⁻¹*(∑ i,z i) ≤ (k:ℝ)⁻¹*(k:ℝ) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr kp.le)
         _ = 1:=inv_mul_cancel₀ kp.ne'
  have pp:0≤∏i,z i:=Finset.prod_nonneg (fun i _=>zn i)
  have out:=Real.rpow_le_rpow (Real.rpow_nonneg pp _) one kp.le
  rw [←Real.rpow_mul pp,inv_mul_cancel₀ kp.ne',Real.rpow_one,Real.one_rpow] at out
  dsimp only [z] at out;rw [Finset.prod_div_distrib] at out
  exact (div_le_one (Finset.prod_pos (fun i _ => pos i))).mp out
end Wick
end

open Set Finset Real MeasureTheory
namespace Wick
/-- A same-lobe tangent sign bounds the WHOLE product, not just a local extremum.
It is enough to sum reciprocal root brackets; no algebraic critical points are input. -/
theorem wholePositiveLobeTangent {k:ℕ}[NeZero k](r:Fin k→ℝ) {x u:ℝ}
   (un:∀i,u-r i≠0)(same:∀i,0 ≤ (x-r i)/(u-r i))
   (slope:(x-u)*(∑i,(u-r i)⁻¹) ≤ 0) :
   (∏i,|x-r i|) ≤ ∏i,|u-r i| := by
  apply genuineLobeRatioUpper r (fun i=>abs_pos.mpr (un i))
  have eq(i:Fin k):|x-r i|/|u-r i|=1+(x-u)*(u-r i)⁻¹ := by
    rw [←abs_div,abs_of_nonneg (same i)];field_simp [un i];ring
  simp_rw [eq];rw [Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith only [slope]
theorem positiveLobeFromBrackets {k:ℕ}[NeZero k] (r:Fin k→ℝ)(l h:Fin k→ℝ) {x u:ℝ}
   (rr:∀i,r i∈Icc (l i) (h i))
   (outside:∀i,(h i < u ∧ r i ≤ x) ∨ (u < l i ∧ x ≤ r i))
   (price: (x≤u ∧ 0 ≤ ∑i,(u-l i)⁻¹) ∨ (u≤x ∧ (∑i,(u-h i)⁻¹)≤0)) :
   (∏i,|x-r i|) ≤ ∏i,|u-r i| := by
  have invs(i:Fin k): (u-l i)⁻¹ ≤ (u-r i)⁻¹ ∧ (u-r i)⁻¹ ≤ (u-h i)⁻¹ := by
    rcases outside i with lo|hi
    · have hpos:=sub_pos.mpr lo.1
      have rpos:=sub_pos.mpr ((rr i).2.trans_lt lo.1)
      exact ⟨inv_anti₀ rpos (sub_le_sub_left (rr i).1 u),inv_anti₀ hpos (sub_le_sub_left (rr i).2 u)⟩
    · have lpos:=sub_pos.mpr hi.1;have rpos:=sub_pos.mpr (hi.1.trans_le (rr i).1)
      have a:=inv_anti₀ lpos (sub_le_sub_right (rr i).1 u)
      have b:=inv_anti₀ rpos (sub_le_sub_right (rr i).2 u)
      constructor
      · simpa only [←inv_neg,neg_sub] using neg_le_neg a
      · simpa only [←inv_neg,neg_sub] using neg_le_neg b
  apply wholePositiveLobeTangent r
  · intro i;rcases outside i with lo|hi
    · exact (sub_pos.mpr ((rr i).2.trans_lt lo.1)).ne'
    · exact (sub_neg.mpr (hi.1.trans_le (rr i).1)).ne
  · intro i;rcases outside i with lo|hi
    · exact div_nonneg (sub_nonneg.mpr lo.2) (sub_nonneg.mpr ((rr i).2.trans lo.1.le))
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr hi.2) (sub_nonpos.mpr (hi.1.le.trans (rr i).1))
  · rcases price with lo|hi
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lo.1) (lo.2.trans (Finset.sum_le_sum (fun i _=>(invs i).1)))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.1) ((Finset.sum_le_sum (fun i _=>(invs i).2)).trans hi.2)
end Wick

open Set Finset Real Complex MeasureTheory
namespace Wick
theorem trueCommonHeightArithmeticCap {k:ℕ}[NeZero k] (r:Fin k→ℝ) {B:ℝ}{z:ℂ}
  (yp:0<z.im)(bp:0≤B)(budget:vAvg (fun i=>(z.re-r i)^2)≤B^2) :
  |(windB r z).re|≤B := by
  let W:=windB r z
  have raw:=wind_norm_sq_avg r z
  have sep:vAvg (fun i=>(z.re-r i)^2+z.im^2)=vAvg (fun i=>(z.re-r i)^2)+z.im^2:=by
    conv_rhs=>rw [←vAvg_const k (z.im^2)]
    unfold vAvg;simp only [mul_add,Finset.sum_add_distrib]
  rw [sep] at raw
  have yy:=pow_le_pow_left₀ yp.le (wind_im_ge r yp) 2
  rw [Complex.sq_norm,Complex.normSq_apply] at raw
  apply (sq_le_sq₀ (abs_nonneg _) bp).mp;rw [sq_abs];nlinarith only [yy,raw,budget]
/-- The nonreal reflected mode is priced using a signed projection, not the
absolute sum of the k root distances. -/
theorem signedPhysicalVerticalCut {k:ℕ}[NeZero k] (r:Fin k→ℝ) {z:ℂ} (yp:0<z.im)
    {α ν a U d C s:ℝ} (vp:0≤ν) (ua:0≤U) (lb:ν≤‖windB r z‖)
    (reCap:|(windB r z).re|≤U) (low:π/(k:ℝ)≤vAvg (fun i=>(z-(r i:ℂ)).arg))
    (top:vAvg (fun i=>(z-(r i:ℂ)).arg)≤π/2) (hy:a≤z.im)
    (ds:0≤d) (dlo:d≤Real.sin (π/(k:ℝ))) (clo:Real.cos α≤C) (cp:0≤C)
    (sp:0 ≤ s) (slo:s≤Real.sin α) (ap:0≤a) :
    (cis α*windB r z).re ≤ C*U-s*max a (ν*d) := by
  let W:=windB r z; let Ω:=vAvg (fun i=>(z-(r i:ℂ)).arg)
  have nonneg:0≤Ω:= (show 0≤π/(k:ℝ) by positivity).trans low
  have R:0≤W.re:=by rw [(wind_arg_form r yp).2];exact mul_nonneg (norm_nonneg _) (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [nonneg,Real.pi_pos],top⟩)
  have Si: d≤Real.sin Ω:=dlo.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [nonneg,low,show 0≤π/(k:ℝ) by positivity,Real.pi_pos]) top low)
  have im:max a (ν*d)≤W.im:=by
    apply max_le (hy.trans (wind_im_ge r yp))
    rw [(wind_arg_form r yp).1]
    exact mul_le_mul lb Si ds (norm_nonneg _)
  have Rupper:=mul_le_mul (a:=Real.cos α) (b:=C) (c:=W.re) (d:=U) clo ((le_abs_self _).trans reCap) R cp
  have Iupper:=mul_le_mul slo im (ap.trans (le_max_left _ _)) (sp.trans slo)
  change (cis α*W).re ≤ _
  rw [Complex.mul_re,cis_re,show (cis α).im=Real.sin α by simp [cis,Complex.exp_im]]
  linarith only [Rupper,Iupper]
end Wick
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem truePhysicalGaussianWingTail {k:ℕ}[NeZero k]{c:ℝ}(cp:0<c){L α u A s:ℝ}(lp:0<L)(sp:0 < s)(up:0≤u)
 (project:∀ y,0<y → (cis α*windB (gammaRoot k) (dWingZ c y)).re ≤ A-y*s):
 ‖∫y:ℝ in Ioi u,dWingSource k c L α y‖≤
 Real.exp (L*(A-u*s)-c)*Real.sqrt (π/(c))/(L*s):=by
  let b:=A
  let a:=L*s
  let C:=Real.exp (L*b-c)*Real.sqrt (π/(c))
  have ap:0<a:=mul_pos lp sp
  let d:=fun y:ℝ=>Real.exp ((-a)*y)
  have it:IntegrableOn d (Ioi u):=integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ap) u
  have dom(y:ℝ)(hy:y∈Ioi u):‖dWingSource k c L α y‖≤C*d y:=by
    have h:=dWingPoint cp lp.le (project y (up.trans_lt hy))
    apply h.trans_eq;dsimp only [C,d,a,b];rw [mul_right_comm (Real.exp _) (Real.sqrt _),←Real.exp_add];congr 2 <;> ring
  have ub:=norm_integral_le_of_norm_le (f:=dWingSource k c L α) (it.const_mul C)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy;exact dom y hy)
  apply ub.trans_eq
  change (∫y:ℝ in Ioi u,C*Real.exp ((-a)*y))=_
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr ap)]
  dsimp only [C,a,b];field_simp [lp.ne',sp.ne']
  rw [←Real.exp_add];congr 1 <;> ring
theorem truePhysicalGaussianWingInt(k:ℕ)[NeZero k]{c L α A s:ℝ}(cp:0<c)(lp:0<L)(sp:0 < s)
 (project:∀ y,0<y → (cis α*windB (gammaRoot k) (dWingZ c y)).re ≤ A-y*s):
 IntegrableOn (dWingSource k c L α) (Ioi 0):=by
 let C:=Real.exp (L*(A)-c)*Real.sqrt (π/c)
 let a:=L*s;have ap:0<a:=mul_pos lp sp
 have zc:Continuous (dWingZ c):=by unfold dWingZ;fun_prop
 have ms:MapsTo (dWingZ c) (Ioi 0) bankSet:=by
   intro t ht;change 0<(dWingZ c t).re ∧ 0≤(dWingZ c t).im;simpa [dWingZ] using And.intro cp ht.le
 have co:ContinuousOn (dWingSource k c L α) (Ioi 0):=(integrand_cont _ _).comp zc.continuousOn ms
 have it:=integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ap) 0
 apply (it.const_mul C).mono' (co.aestronglyMeasurable measurableSet_Ioi)
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
 have w:=dWingPoint cp lp.le (project y hy)
 apply w.trans_eq;dsimp only [C,a];rw [mul_right_comm (Real.exp _) (Real.sqrt _),←Real.exp_add];congr 2 <;> ring
end Wick
end

open Set Finset Real Complex
noncomputable section
namespace Wick
def singleLowRootLo (k:ℕ)(i:Fin k):ℝ:=(singleLowA k i:ℝ)/(singleLowScale:ℝ)
def singleLowRootHi (k:ℕ)(i:Fin k):ℝ:=((singleLowA k i+1:ℤ):ℝ)/(singleLowScale:ℝ)
def singleLowRealCut(k:ℕ):ℝ:=(singleLowCutTicks k:ℝ)/(singleLowScale:ℝ)
/-- A single genuine cut and three genuine roots work for every degree three
through fourteen; the resulting phase control is independent of ray height. -/
theorem singleLowTrueGeometry (m:ℕ)(hm:m≤11):
 let k:=m+3;let c:=singleLowRealCut k
 let r:=gammaRoot k;let last:Fin k:=⟨m+2,by omega⟩;let pen:Fin k:=⟨m+1,by omega⟩
 (∀i,r i∈Icc (singleLowRootLo k i) (singleLowRootHi k i)) ∧ 0<c ∧
  gLeft (m+1)≤c ∧ c≤gRight (m+1) ∧ r 0+r last≤2*c ∧ 2*c≤r pen+r last ∧
  ∀i,i≠last → r i≤c := by
 let k:=m+3;let c:=singleLowRealCut k;let r:=gammaRoot k
 let last:Fin k:=⟨m+2,by dsimp [k];omega⟩;let pen:Fin k:=⟨m+1,by dsimp [k];omega⟩
 let A:=singleLowA k;let C:=singleLowCutTicks k
 obtain ⟨tab,cp,lw,up,sm,lg,all⟩:=allTwelveTrueLowBoxFacts m hm
 have xx:=rootTable_sound k singleLowScale A tab
 have xp:(0:ℝ)<(singleLowScale:ℝ):=by norm_num [singleLowScale]
 change (∀i,r i∈Icc (singleLowRootLo k i) (singleLowRootHi k i)) ∧ 0<c ∧
  r pen≤c ∧ c≤r last ∧ r 0+r last≤2*c ∧ 2*c≤r pen+r last ∧ ∀i,i≠last → r i≤c
 have bound(i:Fin k):r i∈Icc ((A i:ℝ)/singleLowScale) (((A i+1:ℤ):ℝ)/singleLowScale) := xx i
 have pp:0<c:=div_pos (by exact_mod_cast cp) xp
 have lo : r pen≤c:=(bound pen).2.trans (div_le_div_of_nonneg_right (by exact_mod_cast lw) xp.le)
 have hi : c≤r last:=(div_le_div_of_nonneg_right (show (C:ℝ)≤(A last:ℝ) by exact_mod_cast up) xp.le).trans (bound last).1
 refine ⟨xx,pp,lo,hi,?_,?_,?_⟩
 · apply (add_le_add (bound 0).2 (bound last).2).trans
   dsimp only [c,singleLowRealCut];rw [←add_div,←mul_div_assoc];apply div_le_div_of_nonneg_right _ xp.le
   exact_mod_cast sm
 · apply le_trans _ (add_le_add (bound pen).1 (bound last).1)
   dsimp only [c,singleLowRealCut];rw [←add_div,←mul_div_assoc];apply div_le_div_of_nonneg_right _ xp.le
   exact_mod_cast lg
 · intro i ne;exact (bound i).2.trans (div_le_div_of_nonneg_right (by exact_mod_cast all i ne) xp.le)
end Wick
end

open Set Finset Real Complex MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem physicalPeakAngle {k:ℕ}[NeZero k](j:Fin k):
 Real.cos (modeAngle j) ≤ Real.cos (π/(k:ℝ)) := by
  have u:=Real.cos_le_cos_of_nonneg_of_le_pi (by positivity:0≤π/(k:ℝ)) (positive_le j) (arm_lower (positiveArm j))
  unfold positiveArm at u
  split_ifs at u
  · exact u
  · simpa only [arm_rev,Real.cos_two_pi_sub] using u
theorem actualEulerNegativeCutBound {k:ℕ}[NeZero k] (X:ℝ) (xp:0≤X):
 -Real.exp (X*Real.cos (π/(k:ℝ))) ≤ (∑' j:ℕ, (-(X^k))^j/((k*j).factorial:ℝ)) := by
  have eq:(E_k k (-((X:ℂ)^k))).re=(∑'j:ℕ, (-(X^k))^j/((k*j).factorial:ℝ)):=by
    have q:E_k k (-((X:ℂ)^k))=((∑'j:ℕ, (-(X^k))^j/((k*j).factorial:ℝ):ℝ):ℂ):=by
      rw [E_k,Complex.ofReal_tsum];congr 1;ext j;push_cast;rfl
    rw [q,Complex.ofReal_re]
  rw [←eq,E_k_neg_pow (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)) (X:ℂ)]
  have ci : (k:ℂ)⁻¹=(((k:ℝ)⁻¹:ℝ):ℂ):=by simp
  rw [ci,Complex.re_ofReal_mul,Complex.re_sum]
  have kp:(0:ℝ)<k:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  let C:=Real.exp (X*Real.cos (π/(k:ℝ)))
  have one(j:Fin k): -C ≤ (Complex.exp (alpha k j * (X:ℂ))).re := by
    have h: alpha k j=cis (modeAngle j):=by unfold alpha cis modeAngle;rw [mul_comm I]
    have bd: ‖Complex.exp (alpha k j*(X:ℂ))‖ ≤ C := by
      rw [h,Complex.norm_exp,Complex.re_mul_ofReal,cis_re]
      apply Real.exp_le_exp.mpr;rw [mul_comm];exact mul_le_mul_of_nonneg_left (physicalPeakAngle j) xp
    exact (neg_le_neg bd).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  have s:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>one j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  calc -C=(k:ℝ)⁻¹*((k:ℝ)*(-C)):=by field_simp [kp.ne']
       _ ≤ _:=mul_le_mul_of_nonneg_left s (inv_nonneg.mpr kp.le)
theorem signedCutShellLower (m:ℕ)(L x:ℝ)(lp:0≤L)(p:0≤gammaP (m+3) x) :
 -Real.exp (L*ampP (gammaRoot (m+3)) x*Real.cos (π/((m+3:ℕ):ℝ))) ≤
 ((m+3:ℕ):ℝ)⁻¹*(∑j:Fin (m+3),(mode (gammaRoot (m+3)) (modeAngle j) L x).re) := by
  rw [Sector.uniform_E_real]
  have pa: (ampP (gammaRoot (m+3)) x)^(m+3)=gammaP (m+3) x := by
    unfold ampP;simp only [Fintype.card_fin];rw [Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun _ _=>abs_nonneg _)) (by omega),←Finset.abs_prod]
    exact abs_of_nonneg p
  have h:=actualEulerNegativeCutBound (k:=m+3) (L*ampP (gammaRoot (m+3)) x) (mul_nonneg lp (amp_nonneg _ _))
  simpa only [mul_pow,pa,neg_mul,mul_neg] using h
theorem nonnegativeCutShell (m:ℕ)(L x:ℝ)(lp:0≤L)(p:gammaP (m+3) x≤0) :
 (1:ℝ) ≤ ((m+3:ℕ):ℝ)⁻¹*(∑j:Fin (m+3),(mode (gammaRoot (m+3)) (modeAngle j) L x).re) := by
  let k:=m+3;let q:=L^k*(-gammaP k x)
  have nn:0≤q:=mul_nonneg (pow_nonneg lp _) (neg_nonneg.mpr p)
  have h:=actualSparseOddTaylor k 1 (by dsimp [k];omega) q (show -(((k*(2*1)+1).ascFactorial k:ℕ):ℝ)≤q from (neg_nonpos.mpr (Nat.cast_nonneg _)).trans nn)
  rw [Sector.uniform_E_real]
  have cut:(∑ j ∈ range (2*1),q^j/((k*j).factorial:ℝ))=1+q/(k.factorial:ℝ):=by simp [Finset.sum_range_succ]
  rw [cut] at h;exact (le_add_of_nonneg_right (div_nonneg nn (by positivity))).trans h
end Wick
end
open Set Finset Real MeasureTheory
noncomputable section
namespace Wick
def oneTrueGainDensity {k:ℕ}(r:Fin k→ℝ)(L x:ℝ):=gammaPDF x*(Real.exp (L*ampP r x)-1)
theorem trueGainDensityInt {k:ℕ}[NeZero k](r:Fin k→ℝ)(L:ℝ){u v:ℝ}(up:0≤u):
 IntegrableOn (oneTrueGainDensity r L) (Ioc u v) :=
  int_gamma_cont (((continuous_const.mul (ampP_cont r)).rexp).sub continuous_const) up
theorem trueGainNonneg {k:ℕ}(r:Fin k→ℝ){L:ℝ}(lp:0≤L)(x:ℝ):0≤oneTrueGainDensity r L x:=
 mul_nonneg (gamma_nonneg _) (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg lp (amp_nonneg _ _))))
theorem trueGainPanel {k:ℕ}[NeZero k](r:Fin k→ℝ){u v L p w:ℝ}(up:0<u)(uv:u≤v)(lp:0≤L)(pp:0≤p)
 (ga:∀x∈Ioc u v,p≤ampP r x)(wc:w≤(v-u)*gammaPDF v):
 w*(Real.exp (L*p)-1)≤∫x:ℝ in Ioc u v,oneTrueGainDensity r L x:=by
  let C:=gammaPDF v*(Real.exp (L*p)-1)
  have ep:0≤Real.exp (L*p)-1:=sub_nonneg.mpr (Real.one_le_exp (mul_nonneg lp pp))
  have vc:=up.trans_le uv
  have it:IntegrableOn (fun _:ℝ=>C) (Ioc u v):=integrableOn_const (hs:=by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)
  have lh:=setIntegral_mono_on it (trueGainDensityInt r L up.le) measurableSet_Ioc (fun x hx=>by
    have xp:=up.trans hx.1
    have gp:gammaPDF v≤gammaPDF x := by
      unfold gammaPDF
      apply div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg hx.2)) (Real.sqrt_pos.mpr (mul_pos Real.pi_pos xp))
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le)
    exact mul_le_mul gp (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ga x hx) lp)) 1) ep (gamma_nonneg x))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le uv] at lh
  exact (mul_le_mul_of_nonneg_right wc ep).trans (by simpa only [C,mul_assoc] using lh)
theorem oneGainCashSum {k:ℕ}[NeZero k](r:Fin k→ℝ)(s a:ℕ→ℝ)(n:ℕ){L b:ℝ}(lp:0≤L)(sp:0 ≤ s 0)
    (asc:Monotone s)(sb:s n≤b)(each:∀i<n,a i≤∫x:ℝ in Ioc (s i) (s (i+1)),oneTrueGainDensity r L x):
    ∑ i ∈ range n,a i ≤ ∫ x:ℝ in Ioc (s 0) b,oneTrueGainDensity r L x := by
  have walk : ∀j≤n, ∑i ∈ range j,a i ≤ ∫x:ℝ in Ioc (s 0) (s j),oneTrueGainDensity r L x := by
    intro j;induction j with
    | zero=>intro _;simp
    | succ j ih=>
      intro hj;rw [Finset.sum_range_succ,←Set.Ioc_union_Ioc_eq_Ioc (asc (Nat.zero_le j)) (asc (Nat.le_succ j)),
        setIntegral_union (Set.Ioc_disjoint_Ioi_same.mono_right (fun _ hx=>hx.1)) measurableSet_Ioc
          (trueGainDensityInt r L sp) (trueGainDensityInt r L (sp.trans (asc (Nat.zero_le j))))]
      exact add_le_add (ih (Nat.le_of_succ_le hj)) (each j (Nat.lt_of_succ_le hj))
  exact (walk n le_rfl).trans (setIntegral_mono_set (trueGainDensityInt r L sp) (Filter.Eventually.of_forall (trueGainNonneg r lp))
     (Filter.Eventually.of_forall (fun x (hx:x∈Ioc (s 0) (s n))=>⟨hx.1,hx.2.trans sb⟩)))
theorem physicalLastGainIdentity (m:ℕ){c L:ℝ}(cp:0≤c):
 (∫x:ℝ in Ioc c (gRight m),oneTrueGainDensity (gammaRoot (m+2)) L x)=
   dLastExp m c L-mass (Ioc c (gRight m)) := by
  have it:=int_gamma_cont (f:=fun x:ℝ=>Real.exp (L*ampP (gammaRoot (m+2)) x)) ((continuous_const.mul (ampP_cont (gammaRoot (m+2)))).rexp) (b:=gRight m) cp
  unfold oneTrueGainDensity dLastExp mass;simp_rw [mul_sub,mul_one]
  rw [integral_sub it (gamma_int.mono_set (fun _ hx=>cp.trans_lt hx.1))]
end Wick
end
namespace Wick
def trueLowWingHeightDataPage3p0 : Array (ℤ × ℤ × ℤ) := #[(530,525,546),(541,545,599),(552,598,672),(560,671,759),(566,758,855),(571,854,957),(574,956,1064),(577,1063,1175),(578,1174,1289),(580,1288,1406),(581,1405,1523),(582,1522,1643),(583,1642,1763),(583,1762,1885),(584,1884,2007),(584,2006,2130)]
def trueLowWingHeightDataPage3p1 : Array (ℤ × ℤ × ℤ) := #[(584,2129,2253),(585,2252,2377),(585,2376,2502),(585,2501,2626),(585,2625,2751),(585,2750,2877),(586,2876,3002),(586,3001,3128),(586,3127,3254),(586,3253,3380),(586,3379,3506),(586,3505,3632),(586,3631,3758),(586,3757,3885),(586,3884,4011),(586,4010,4138)]
def trueLowWingHeightDataPage3p2 : Array (ℤ × ℤ × ℤ) := #[(586,4137,4265),(586,4264,4392),(586,4391,4519),(586,4518,4646),(586,4645,4773),(586,4772,4900),(587,4899,5027),(587,5026,5154),(587,5153,5281),(587,5280,5408),(587,5407,5536),(587,5535,5663),(587,5662,5790),(587,5789,5918),(587,5917,6045),(587,6044,6172)]
def trueLowWingHeightDataPage4p0 : Array (ℤ × ℤ × ℤ) := #[(749,736,760),(774,759,816),(800,815,888),(822,887,968),(839,967,1055),(852,1054,1147),(862,1146,1244),(871,1243,1344),(877,1343,1448),(882,1447,1555),(887,1554,1664),(890,1663,1776),(893,1775,1889),(896,1888,2004),(898,2003,2120),(899,2119,2237)]
def trueLowWingHeightDataPage4p1 : Array (ℤ × ℤ × ℤ) := #[(901,2236,2355),(902,2354,2475),(903,2474,2595),(904,2594,2715),(905,2714,2837),(906,2836,2959),(907,2958,3081),(907,3080,3204),(908,3203,3327),(908,3326,3450),(909,3449,3574),(909,3573,3698),(910,3697,3822),(910,3821,3947),(910,3946,4071),(910,4070,4196)]
def trueLowWingHeightDataPage4p2 : Array (ℤ × ℤ × ℤ) := #[(911,4195,4321),(911,4320,4447),(911,4446,4572),(911,4571,4698),(911,4697,4823),(912,4822,4949),(912,4948,5075),(912,5074,5201),(912,5200,5327),(912,5326,5453),(912,5452,5580),(912,5579,5706),(912,5705,5832),(913,5831,5959),(913,5958,6085),(913,6084,6212)]
def trueLowWingHeightDataPage4p3 : Array (ℤ × ℤ × ℤ) := #[(913,6211,6338),(913,6337,6465),(913,6464,6592),(913,6591,6719),(913,6718,6846),(913,6845,6972),(913,6971,7099),(913,7098,7226),(913,7225,7353),(913,7352,7480),(913,7479,7607),(913,7606,7735),(913,7734,7862),(913,7861,7989),(913,7988,8116),(914,8115,8243)]
def trueLowWingHeightDataPage5p0 : Array (ℤ × ℤ × ℤ) := #[(796,77,806),(903,805,938),(966,937,1039),(1009,1038,1131),(1041,1130,1222),(1065,1221,1313),(1084,1312,1407),(1100,1406,1503),(1112,1502,1601),(1122,1600,1703),(1131,1702,1806),(1138,1805,1912),(1144,1911,2020),(1149,2019,2129),(1154,2128,2240),(1157,2239,2353)]
def trueLowWingHeightDataPage5p1 : Array (ℤ × ℤ × ℤ) := #[(1161,2352,2467),(1164,2466,2581),(1166,2580,2697),(1168,2696,2814),(1170,2813,2932),(1172,2931,3050),(1173,3049,3170),(1175,3169,3289),(1176,3288,3410),(1177,3409,3530),(1178,3529,3652),(1179,3651,3773),(1180,3772,3895),(1181,3894,4018),(1181,4017,4140),(1182,4139,4263)]
def trueLowWingHeightDataPage5p2 : Array (ℤ × ℤ × ℤ) := #[(1183,4262,4387),(1183,4386,4510),(1184,4509,4634),(1184,4633,4758),(1184,4757,4882),(1185,4881,5007),(1185,5006,5131),(1185,5130,5256),(1186,5255,5381),(1186,5380,5506),(1186,5505,5631),(1187,5630,5756),(1187,5755,5881),(1187,5880,6007),(1187,6006,6132),(1187,6131,6258)]
def trueLowWingHeightDataPage5p3 : Array (ℤ × ℤ × ℤ) := #[(1188,6257,6384),(1188,6383,6510),(1188,6509,6636),(1188,6635,6762),(1188,6761,6888),(1188,6887,7014),(1189,7013,7140),(1189,7139,7266),(1189,7265,7393),(1189,7392,7519),(1189,7518,7645),(1189,7644,7772),(1189,7771,7898),(1189,7897,8025),(1189,8024,8152),(1189,8151,8278)]
def trueLowWingHeightDataPage5p4 : Array (ℤ × ℤ × ℤ) := #[(1190,8277,8405),(1190,8404,8532),(1190,8531,8659),(1190,8658,8785),(1190,8784,8912),(1190,8911,9039),(1190,9038,9166),(1190,9165,9293),(1190,9292,9420),(1190,9419,9547),(1190,9546,9674),(1190,9673,9801),(1190,9800,9928),(1190,9927,10055),(1190,10054,10182),(1190,10181,10309)]
def trueLowWingHeightDataPage6p0 : Array (ℤ × ℤ × ℤ) := #[(1080,155,1087),(1204,1086,1231),(1279,1230,1336),(1332,1335,1428),(1373,1427,1515),(1406,1514,1602),(1432,1601,1689),(1455,1688,1779),(1474,1778,1871),(1490,1870,1964),(1504,1963,2060),(1516,2059,2158),(1527,2157,2259),(1536,2258,2361),(1545,2360,2464),(1552,2463,2570)]
def trueLowWingHeightDataPage6p1 : Array (ℤ × ℤ × ℤ) := #[(1558,2569,2677),(1564,2676,2785),(1569,2784,2895),(1574,2894,3005),(1578,3004,3117),(1582,3116,3230),(1586,3229,3344),(1589,3343,3459),(1591,3458,3574),(1594,3573,3690),(1596,3689,3807),(1599,3806,3925),(1600,3924,4043),(1602,4042,4161),(1604,4160,4280),(1606,4279,4400)]
def trueLowWingHeightDataPage6p2 : Array (ℤ × ℤ × ℤ) := #[(1607,4399,4520),(1608,4519,4640),(1609,4639,4761),(1611,4760,4882),(1612,4881,5003),(1613,5002,5125),(1614,5124,5247),(1614,5246,5369),(1615,5368,5491),(1616,5490,5614),(1617,5613,5737),(1617,5736,5860),(1618,5859,5983),(1618,5982,6107),(1619,6106,6230),(1620,6229,6354)]
def trueLowWingHeightDataPage6p3 : Array (ℤ × ℤ × ℤ) := #[(1620,6353,6478),(1621,6477,6602),(1621,6601,6727),(1621,6726,6851),(1622,6850,6976),(1622,6975,7100),(1622,7099,7225),(1623,7224,7350),(1623,7349,7475),(1623,7474,7600),(1624,7599,7725),(1624,7724,7850),(1624,7849,7976),(1625,7975,8101),(1625,8100,8226),(1625,8225,8352)]
def trueLowWingHeightDataPage6p4 : Array (ℤ × ℤ × ℤ) := #[(1625,8351,8478),(1625,8477,8603),(1626,8602,8729),(1626,8728,8855),(1626,8854,8981),(1626,8980,9107),(1626,9106,9233),(1626,9232,9359),(1627,9358,9485),(1627,9484,9611),(1627,9610,9737),(1627,9736,9864),(1627,9863,9990),(1627,9989,10116),(1627,10115,10243),(1628,10242,10369)]
def trueLowWingHeightDataPage6p5 : Array (ℤ × ℤ × ℤ) := #[(1628,10368,10495),(1628,10494,10622),(1628,10621,10748),(1628,10747,10875),(1628,10874,11002),(1628,11001,11128),(1628,11127,11255),(1628,11254,11382),(1628,11381,11508),(1629,11507,11635),(1629,11634,11762),(1629,11761,11889),(1629,11888,12015),(1629,12014,12142),(1629,12141,12269),(1629,12268,12396)]
def trueLowWingHeightDataPage7p0 : Array (ℤ × ℤ × ℤ) := #[(1395,307,1401),(1535,1400,1556),(1620,1555,1665),(1682,1664,1758),(1731,1757,1845),(1770,1844,1930),(1804,1929,2014),(1833,2013,2100),(1858,2099,2186),(1881,2185,2275),(1900,2274,2365),(1918,2364,2458),(1934,2457,2552),(1949,2551,2647),(1962,2646,2745),(1973,2744,2844)]
def trueLowWingHeightDataPage7p1 : Array (ℤ × ℤ × ℤ) := #[(1984,2843,2945),(1994,2944,3047),(2003,3046,3151),(2011,3150,3256),(2018,3255,3362),(2025,3361,3469),(2031,3468,3577),(2037,3576,3686),(2042,3685,3797),(2047,3796,3908),(2052,3907,4019),(2056,4018,4132),(2060,4131,4246),(2064,4245,4360),(2067,4359,4474),(2070,4473,4590)]
def trueLowWingHeightDataPage7p2 : Array (ℤ × ℤ × ℤ) := #[(2073,4589,4705),(2076,4704,4822),(2078,4821,4939),(2080,4938,5056),(2083,5055,5174),(2085,5173,5292),(2087,5291,5411),(2088,5410,5530),(2090,5529,5649),(2092,5648,5769),(2093,5768,5889),(2095,5888,6009),(2096,6008,6130),(2097,6129,6251),(2098,6250,6372),(2100,6371,6493)]
def trueLowWingHeightDataPage7p3 : Array (ℤ × ℤ × ℤ) := #[(2101,6492,6615),(2102,6614,6737),(2103,6736,6859),(2104,6858,6981),(2104,6980,7103),(2105,7102,7226),(2106,7225,7349),(2107,7348,7472),(2108,7471,7595),(2108,7594,7718),(2109,7717,7841),(2110,7840,7965),(2110,7964,8088),(2111,8087,8212),(2111,8211,8336),(2112,8335,8460)]
def trueLowWingHeightDataPage7p4 : Array (ℤ × ℤ × ℤ) := #[(2112,8459,8584),(2113,8583,8709),(2113,8708,8833),(2114,8832,8957),(2114,8956,9082),(2114,9081,9207),(2115,9206,9331),(2115,9330,9456),(2116,9455,9581),(2116,9580,9706),(2116,9705,9831),(2117,9830,9956),(2117,9955,10081),(2117,10080,10206),(2117,10205,10332),(2118,10331,10457)]
def trueLowWingHeightDataPage7p5 : Array (ℤ × ℤ × ℤ) := #[(2118,10456,10583),(2118,10582,10708),(2119,10707,10834),(2119,10833,10959),(2119,10958,11085),(2119,11084,11211),(2119,11210,11336),(2120,11335,11462),(2120,11461,11588),(2120,11587,11714),(2120,11713,11840),(2120,11839,11966),(2121,11965,12092),(2121,12091,12218),(2121,12217,12344),(2121,12343,12470)]
def trueLowWingHeightDataPage7p6 : Array (ℤ × ℤ × ℤ) := #[(2121,12469,12596),(2121,12595,12723),(2122,12722,12849),(2122,12848,12975),(2122,12974,13101),(2122,13100,13228),(2122,13227,13354),(2122,13353,13481),(2122,13480,13607),(2123,13606,13733),(2123,13732,13860),(2123,13859,13986),(2123,13985,14113),(2123,14112,14240),(2123,14239,14366),(2123,14365,14493)]
def trueLowWingHeightDataPage8p0 : Array (ℤ × ℤ × ℤ) := #[(1736,468,1741),(1890,1740,1907),(1985,1906,2022),(2054,2021,2117),(2109,2116,2204),(2155,2203,2288),(2194,2287,2370),(2229,2369,2453),(2260,2452,2537),(2288,2536,2621),(2313,2620,2708),(2336,2707,2796),(2357,2795,2885),(2376,2884,2976),(2394,2975,3069),(2410,3068,3163)]
def trueLowWingHeightDataPage8p1 : Array (ℤ × ℤ × ℤ) := #[(2425,3162,3258),(2439,3257,3355),(2452,3354,3454),(2464,3453,3553),(2475,3552,3654),(2485,3653,3756),(2495,3755,3859),(2504,3858,3963),(2512,3962,4068),(2520,4067,4175),(2527,4174,4282),(2534,4281,4389),(2540,4388,4498),(2546,4497,4608),(2552,4607,4718),(2557,4717,4829)]
def trueLowWingHeightDataPage8p2 : Array (ℤ × ℤ × ℤ) := #[(2562,4828,4940),(2566,4939,5052),(2570,5051,5165),(2575,5164,5279),(2578,5278,5393),(2582,5392,5507),(2585,5506,5622),(2588,5621,5737),(2591,5736,5853),(2594,5852,5970),(2597,5969,6086),(2600,6085,6203),(2602,6202,6321),(2604,6320,6439),(2606,6438,6557),(2609,6556,6675)]
def trueLowWingHeightDataPage8p3 : Array (ℤ × ℤ × ℤ) := #[(2610,6674,6794),(2612,6793,6913),(2614,6912,7032),(2616,7031,7152),(2617,7151,7272),(2619,7271,7392),(2620,7391,7512),(2622,7511,7633),(2623,7632,7754),(2624,7753,7875),(2626,7874,7996),(2627,7995,8117),(2628,8116,8239),(2629,8238,8360),(2630,8359,8482),(2631,8481,8604)]
def trueLowWingHeightDataPage8p4 : Array (ℤ × ℤ × ℤ) := #[(2632,8603,8727),(2633,8726,8849),(2634,8848,8972),(2635,8971,9094),(2635,9093,9217),(2636,9216,9340),(2637,9339,9463),(2638,9462,9586),(2638,9585,9710),(2639,9709,9833),(2640,9832,9957),(2640,9956,10080),(2641,10079,10204),(2641,10203,10328),(2642,10327,10452),(2643,10451,10576)]
def trueLowWingHeightDataPage8p5 : Array (ℤ × ℤ × ℤ) := #[(2643,10575,10700),(2644,10699,10824),(2644,10823,10948),(2645,10947,11073),(2645,11072,11197),(2645,11196,11322),(2646,11321,11446),(2646,11445,11571),(2647,11570,11696),(2647,11695,11821),(2647,11820,11945),(2648,11944,12070),(2648,12069,12195),(2649,12194,12320),(2649,12319,12446),(2649,12445,12571)]
def trueLowWingHeightDataPage8p6 : Array (ℤ × ℤ × ℤ) := #[(2649,12570,12696),(2650,12695,12821),(2650,12820,12947),(2650,12946,13072),(2651,13071,13197),(2651,13196,13323),(2651,13322,13448),(2651,13447,13574),(2652,13573,13699),(2652,13698,13825),(2652,13824,13951),(2652,13950,14077),(2653,14076,14202),(2653,14201,14328),(2653,14327,14454),(2653,14453,14580)]
def trueLowWingHeightDataPage8p7 : Array (ℤ × ℤ × ℤ) := #[(2653,14579,14706),(2654,14705,14832),(2654,14831,14958),(2654,14957,15084),(2654,15083,15210),(2654,15209,15336),(2655,15335,15462),(2655,15461,15588),(2655,15587,15714),(2655,15713,15841),(2655,15840,15967),(2655,15966,16093),(2656,16092,16219),(2656,16218,16346),(2656,16345,16472),(2656,16471,16598)]
def trueLowWingHeightDataPage9p0 : Array (ℤ × ℤ × ℤ) := #[(2101,558,2104),(2267,2103,2281),(2369,2280,2400),(2445,2399,2498),(2505,2497,2586),(2556,2585,2669),(2601,2668,2751),(2640,2750,2832),(2676,2831,2913),(2708,2912,2996),(2738,2995,3079),(2766,3078,3164),(2791,3163,3250),(2815,3249,3337),(2837,3336,3426),(2857,3425,3516)]
def trueLowWingHeightDataPage9p1 : Array (ℤ × ℤ × ℤ) := #[(2877,3515,3607),(2895,3606,3700),(2911,3699,3794),(2927,3793,3889),(2942,3888,3985),(2956,3984,4083),(2969,4082,4181),(2981,4180,4281),(2992,4280,4381),(3003,4380,4483),(3013,4482,4585),(3023,4584,4689),(3032,4688,4793),(3040,4792,4898),(3048,4897,5004),(3056,5003,5111)]
def trueLowWingHeightDataPage9p2 : Array (ℤ × ℤ × ℤ) := #[(3063,5110,5218),(3070,5217,5326),(3076,5325,5435),(3082,5434,5544),(3088,5543,5654),(3094,5653,5765),(3099,5764,5876),(3104,5875,5987),(3108,5986,6100),(3113,6099,6212),(3117,6211,6325),(3121,6324,6439),(3125,6438,6553),(3128,6552,6668),(3132,6667,6783),(3135,6782,6898)]
def trueLowWingHeightDataPage9p3 : Array (ℤ × ℤ × ℤ) := #[(3138,6897,7013),(3141,7012,7130),(3144,7129,7246),(3147,7245,7363),(3149,7362,7480),(3152,7479,7597),(3154,7596,7715),(3156,7714,7832),(3159,7831,7951),(3161,7950,8069),(3163,8068,8188),(3165,8187,8307),(3166,8306,8426),(3168,8425,8545),(3170,8544,8665),(3171,8664,8785)]
def trueLowWingHeightDataPage9p4 : Array (ℤ × ℤ × ℤ) := #[(3173,8784,8905),(3175,8904,9025),(3176,9024,9146),(3177,9145,9266),(3179,9265,9387),(3180,9386,9508),(3181,9507,9629),(3183,9628,9750),(3184,9749,9872),(3185,9871,9993),(3186,9992,10115),(3187,10114,10237),(3188,10236,10359),(3189,10358,10481),(3190,10480,10604),(3191,10603,10726)]
def trueLowWingHeightDataPage9p5 : Array (ℤ × ℤ × ℤ) := #[(3192,10725,10848),(3192,10847,10971),(3193,10970,11094),(3194,11093,11217),(3195,11216,11340),(3196,11339,11463),(3196,11462,11586),(3197,11585,11709),(3198,11708,11833),(3198,11832,11956),(3199,11955,12080),(3200,12079,12203),(3200,12202,12327),(3201,12326,12451),(3201,12450,12575),(3202,12574,12699)]
def trueLowWingHeightDataPage9p6 : Array (ℤ × ℤ × ℤ) := #[(3203,12698,12823),(3203,12822,12947),(3204,12946,13071),(3204,13070,13195),(3205,13194,13320),(3205,13319,13444),(3205,13443,13568),(3206,13567,13693),(3206,13692,13818),(3207,13817,13942),(3207,13941,14067),(3208,14066,14192),(3208,14191,14316),(3208,14315,14441),(3209,14440,14566),(3209,14565,14691)]
def trueLowWingHeightDataPage9p7 : Array (ℤ × ℤ × ℤ) := #[(3209,14690,14816),(3210,14815,14941),(3210,14940,15066),(3210,15065,15192),(3211,15191,15317),(3211,15316,15442),(3211,15441,15567),(3212,15566,15693),(3212,15692,15818),(3212,15817,15943),(3212,15942,16069),(3213,16068,16194),(3213,16193,16320),(3213,16319,16445),(3214,16444,16571),(3214,16570,16697)]
def trueLowWingHeightDataPage9p8 : Array (ℤ × ℤ × ℤ) := #[(3214,16696,16822),(3214,16821,16948),(3214,16947,17074),(3215,17073,17200),(3215,17199,17325),(3215,17324,17451),(3215,17450,17577),(3216,17576,17703),(3216,17702,17829),(3216,17828,17955),(3216,17954,18081),(3216,18080,18207),(3217,18206,18333),(3217,18332,18459),(3217,18458,18585),(3217,18584,18711)]
def trueLowWingHeightDataPage10p0 : Array (ℤ × ℤ × ℤ) := #[(2485,688,2488),(2662,2487,2674),(2771,2673,2798),(2852,2797,2898),(2918,2897,2987),(2973,2986,3071),(3022,3070,3152),(3065,3151,3232),(3105,3231,3312),(3141,3311,3392),(3175,3391,3473),(3206,3472,3555),(3236,3554,3639),(3263,3638,3723),(3289,3722,3809),(3313,3808,3895)]
def trueLowWingHeightDataPage10p1 : Array (ℤ × ℤ × ℤ) := #[(3336,3894,3983),(3358,3982,4073),(3379,4072,4163),(3398,4162,4254),(3416,4253,4347),(3433,4346,4441),(3450,4440,4535),(3465,4534,4631),(3480,4630,4727),(3493,4726,4825),(3507,4824,4924),(3519,4923,5023),(3531,5022,5123),(3542,5122,5224),(3553,5223,5326),(3563,5325,5429)]
def trueLowWingHeightDataPage10p2 : Array (ℤ × ℤ × ℤ) := #[(3572,5428,5532),(3581,5531,5636),(3590,5635,5741),(3598,5740,5847),(3606,5846,5953),(3614,5952,6060),(3621,6059,6167),(3628,6166,6275),(3634,6274,6384),(3640,6383,6493),(3646,6492,6602),(3652,6601,6713),(3657,6712,6823),(3662,6822,6934),(3667,6933,7046),(3672,7045,7158)]
def trueLowWingHeightDataPage10p3 : Array (ℤ × ℤ × ℤ) := #[(3676,7157,7270),(3681,7269,7383),(3685,7382,7496),(3689,7495,7610),(3693,7609,7724),(3696,7723,7839),(3700,7838,7953),(3703,7952,8068),(3706,8067,8184),(3709,8183,8299),(3712,8298,8415),(3715,8414,8532),(3718,8531,8648),(3721,8647,8765),(3723,8764,8882),(3726,8881,9000)]
def trueLowWingHeightDataPage10p4 : Array (ℤ × ℤ × ℤ) := #[(3728,8999,9117),(3730,9116,9235),(3732,9234,9353),(3735,9352,9472),(3737,9471,9590),(3739,9589,9709),(3740,9708,9828),(3742,9827,9947),(3744,9946,10067),(3746,10066,10186),(3747,10185,10306),(3749,10305,10426),(3751,10425,10546),(3752,10545,10666),(3754,10665,10787),(3755,10786,10907)]
def trueLowWingHeightDataPage10p5 : Array (ℤ × ℤ × ℤ) := #[(3756,10906,11028),(3758,11027,11149),(3759,11148,11270),(3760,11269,11391),(3761,11390,11512),(3762,11511,11634),(3764,11633,11755),(3765,11754,11877),(3766,11876,11999),(3767,11998,12121),(3768,12120,12243),(3769,12242,12365),(3770,12364,12487),(3771,12486,12609),(3772,12608,12732),(3772,12731,12854)]
def trueLowWingHeightDataPage10p6 : Array (ℤ × ℤ × ℤ) := #[(3773,12853,12977),(3774,12976,13100),(3775,13099,13223),(3776,13222,13346),(3776,13345,13469),(3777,13468,13592),(3778,13591,13715),(3779,13714,13838),(3779,13837,13962),(3780,13961,14085),(3780,14084,14209),(3781,14208,14332),(3782,14331,14456),(3782,14455,14580),(3783,14579,14703),(3783,14702,14827)]
def trueLowWingHeightDataPage10p7 : Array (ℤ × ℤ × ℤ) := #[(3784,14826,14951),(3785,14950,15075),(3785,15074,15199),(3786,15198,15323),(3786,15322,15448),(3787,15447,15572),(3787,15571,15696),(3788,15695,15820),(3788,15819,15945),(3788,15944,16069),(3789,16068,16194),(3789,16193,16318),(3790,16317,16443),(3790,16442,16568),(3791,16567,16692),(3791,16691,16817)]
def trueLowWingHeightDataPage10p8 : Array (ℤ × ℤ × ℤ) := #[(3791,16816,16942),(3792,16941,17067),(3792,17066,17192),(3792,17191,17317),(3793,17316,17442),(3793,17441,17567),(3793,17566,17692),(3794,17691,17817),(3794,17816,17942),(3794,17941,18067),(3795,18066,18193),(3795,18192,18318),(3795,18317,18443),(3796,18442,18568),(3796,18567,18694),(3796,18693,18819)]
def trueLowWingHeightDataPage10p9 : Array (ℤ × ℤ × ℤ) := #[(3796,18818,18945),(3797,18944,19070),(3797,19069,19196),(3797,19195,19321),(3798,19320,19447),(3798,19446,19572),(3798,19571,19698),(3798,19697,19824),(3798,19823,19949),(3799,19948,20075),(3799,20074,20201),(3799,20200,20327),(3799,20326,20452),(3800,20451,20578),(3800,20577,20704),(3800,20703,20830)]
def trueLowWingHeightDataPage11p0 : Array (ℤ × ℤ × ℤ) := #[(2886,878,2889),(3073,2888,3084),(3189,3083,3212),(3275,3211,3315),(3344,3314,3405),(3403,3404,3489),(3456,3488,3570),(3503,3569,3649),(3545,3648,3728),(3585,3727,3807),(3622,3806,3886),(3657,3885,3967),(3690,3966,4048),(3721,4047,4130),(3750,4129,4213),(3778,4212,4297)]
def trueLowWingHeightDataPage11p1 : Array (ℤ × ℤ × ℤ) := #[(3804,4296,4382),(3829,4381,4469),(3852,4468,4556),(3875,4555,4644),(3896,4643,4734),(3917,4733,4824),(3936,4823,4915),(3955,4914,5008),(3972,5007,5101),(3989,5100,5195),(4005,5194,5290),(4020,5289,5386),(4035,5385,5483),(4049,5482,5580),(4062,5579,5678),(4074,5677,5778)]
def trueLowWingHeightDataPage11p2 : Array (ℤ × ℤ × ℤ) := #[(4086,5777,5877),(4098,5876,5978),(4109,5977,6079),(4119,6078,6181),(4130,6180,6284),(4139,6283,6387),(4148,6386,6491),(4157,6490,6595),(4166,6594,6700),(4174,6699,6806),(4181,6805,6912),(4189,6911,7019),(4196,7018,7126),(4203,7125,7234),(4209,7233,7343),(4216,7342,7451)]
def trueLowWingHeightDataPage11p3 : Array (ℤ × ℤ × ℤ) := #[(4222,7450,7561),(4227,7560,7670),(4233,7669,7781),(4238,7780,7891),(4244,7890,8002),(4248,8001,8114),(4253,8113,8225),(4258,8224,8337),(4262,8336,8450),(4266,8449,8563),(4271,8562,8676),(4274,8675,8790),(4278,8789,8904),(4282,8903,9018),(4285,9017,9132),(4289,9131,9247)]
def trueLowWingHeightDataPage11p4 : Array (ℤ × ℤ × ℤ) := #[(4292,9246,9362),(4295,9361,9478),(4298,9477,9593),(4301,9592,9709),(4304,9708,9825),(4307,9824,9942),(4310,9941,10058),(4312,10057,10175),(4315,10174,10292),(4317,10291,10410),(4320,10409,10527),(4322,10526,10645),(4324,10644,10763),(4326,10762,10881),(4328,10880,11000),(4330,10999,11118)]
def trueLowWingHeightDataPage11p5 : Array (ℤ × ℤ × ℤ) := #[(4332,11117,11237),(4334,11236,11356),(4336,11355,11475),(4338,11474,11594),(4339,11593,11714),(4341,11713,11833),(4343,11832,11953),(4344,11952,12073),(4346,12072,12193),(4347,12192,12313),(4349,12312,12434),(4350,12433,12554),(4351,12553,12675),(4353,12674,12795),(4354,12794,12916),(4355,12915,13037)]
def trueLowWingHeightDataPage11p6 : Array (ℤ × ℤ × ℤ) := #[(4357,13036,13158),(4358,13157,13280),(4359,13279,13401),(4360,13400,13523),(4361,13522,13644),(4362,13643,13766),(4363,13765,13888),(4364,13887,14009),(4365,14008,14131),(4366,14130,14254),(4367,14253,14376),(4368,14375,14498),(4369,14497,14620),(4370,14619,14743),(4371,14742,14865),(4372,14864,14988)]
def trueLowWingHeightDataPage11p7 : Array (ℤ × ℤ × ℤ) := #[(4372,14987,15111),(4373,15110,15234),(4374,15233,15356),(4375,15355,15479),(4375,15478,15602),(4376,15601,15726),(4377,15725,15849),(4378,15848,15972),(4378,15971,16095),(4379,16094,16219),(4380,16218,16342),(4380,16341,16466),(4381,16465,16589),(4381,16588,16713),(4382,16712,16837),(4383,16836,16960)]
def trueLowWingHeightDataPage11p8 : Array (ℤ × ℤ × ℤ) := #[(4383,16959,17084),(4384,17083,17208),(4384,17207,17332),(4385,17331,17456),(4385,17455,17580),(4386,17579,17704),(4386,17703,17828),(4387,17827,17953),(4387,17952,18077),(4388,18076,18201),(4388,18200,18326),(4389,18325,18450),(4389,18449,18574),(4390,18573,18699),(4390,18698,18823),(4390,18822,18948)]
def trueLowWingHeightDataPage11p9 : Array (ℤ × ℤ × ℤ) := #[(4391,18947,19073),(4391,19072,19197),(4392,19196,19322),(4392,19321,19447),(4392,19446,19572),(4393,19571,19696),(4393,19695,19821),(4393,19820,19946),(4394,19945,20071),(4394,20070,20196),(4395,20195,20321),(4395,20320,20446),(4395,20445,20571),(4395,20570,20697),(4396,20696,20822),(4396,20821,20947)]
def trueLowWingHeightDataPage11p10 : Array (ℤ × ℤ × ℤ) := #[(4396,20946,21072),(4397,21071,21197),(4397,21196,21323),(4397,21322,21448),(4398,21447,21573),(4398,21572,21699),(4398,21698,21824),(4398,21823,21950),(4399,21949,22075),(4399,22074,22201),(4399,22200,22326),(4399,22325,22452),(4400,22451,22577),(4400,22576,22703),(4400,22702,22828),(4400,22827,22954)]
def trueLowWingHeightDataPage12p0 : Array (ℤ × ℤ × ℤ) := #[(3302,1325,3305),(3499,3304,3508),(3620,3507,3641),(3710,3640,3746),(3784,3745,3837),(3846,3836,3922),(3901,3921,4003),(3951,4002,4082),(3997,4081,4160),(4040,4159,4238),(4079,4237,4316),(4117,4315,4394),(4153,4393,4474),(4186,4473,4554),(4219,4553,4635),(4249,4634,4717)]
def trueLowWingHeightDataPage12p1 : Array (ℤ × ℤ × ℤ) := #[(4278,4716,4800),(4306,4799,4884),(4333,4883,4969),(4358,4968,5054),(4382,5053,5141),(4406,5140,5229),(4428,5228,5317),(4449,5316,5407),(4469,5406,5497),(4489,5496,5588),(4508,5587,5680),(4525,5679,5773),(4543,5772,5866),(4559,5865,5961),(4575,5960,6056),(4590,6055,6152)]
def trueLowWingHeightDataPage12p2 : Array (ℤ × ℤ × ℤ) := #[(4604,6151,6248),(4618,6247,6346),(4631,6345,6444),(4644,6443,6542),(4656,6541,6642),(4668,6641,6742),(4679,6741,6842),(4690,6841,6944),(4701,6943,7046),(4711,7045,7148),(4720,7147,7251),(4730,7250,7355),(4739,7354,7459),(4747,7458,7564),(4755,7563,7669),(4763,7668,7774)]
def trueLowWingHeightDataPage12p3 : Array (ℤ × ℤ × ℤ) := #[(4771,7773,7881),(4778,7880,7987),(4785,7986,8094),(4792,8093,8202),(4799,8201,8310),(4805,8309,8418),(4811,8417,8527),(4817,8526,8637),(4823,8636,8746),(4829,8745,8856),(4834,8855,8967),(4839,8966,9078),(4844,9077,9189),(4849,9188,9300),(4853,9299,9412),(4858,9411,9524)]
def trueLowWingHeightDataPage12p4 : Array (ℤ × ℤ × ℤ) := #[(4862,9523,9637),(4866,9636,9750),(4871,9749,9863),(4874,9862,9976),(4878,9975,10090),(4882,10089,10204),(4885,10203,10318),(4889,10317,10433),(4892,10432,10548),(4896,10547,10663),(4899,10662,10778),(4902,10777,10893),(4905,10892,11009),(4908,11008,11125),(4910,11124,11241),(4913,11240,11358)]
def trueLowWingHeightDataPage12p5 : Array (ℤ × ℤ × ℤ) := #[(4916,11357,11475),(4918,11474,11591),(4921,11590,11709),(4923,11708,11826),(4925,11825,11943),(4928,11942,12061),(4930,12060,12179),(4932,12178,12297),(4934,12296,12415),(4936,12414,12533),(4938,12532,12652),(4940,12651,12771),(4942,12770,12889),(4944,12888,13008),(4946,13007,13128),(4947,13127,13247)]
def trueLowWingHeightDataPage12p6 : Array (ℤ × ℤ × ℤ) := #[(4949,13246,13366),(4951,13365,13486),(4952,13485,13606),(4954,13605,13725),(4955,13724,13845),(4957,13844,13966),(4958,13965,14086),(4960,14085,14206),(4961,14205,14327),(4962,14326,14447),(4964,14446,14568),(4965,14567,14689),(4966,14688,14810),(4967,14809,14931),(4969,14930,15052),(4970,15051,15173)]
def trueLowWingHeightDataPage12p7 : Array (ℤ × ℤ × ℤ) := #[(4971,15172,15295),(4972,15294,15416),(4973,15415,15538),(4974,15537,15659),(4975,15658,15781),(4976,15780,15903),(4977,15902,16025),(4978,16024,16147),(4979,16146,16269),(4980,16268,16391),(4981,16390,16513),(4982,16512,16636),(4983,16635,16758),(4984,16757,16881),(4984,16880,17003),(4985,17002,17126)]
def trueLowWingHeightDataPage12p8 : Array (ℤ × ℤ × ℤ) := #[(4986,17125,17249),(4987,17248,17372),(4988,17371,17494),(4988,17493,17617),(4989,17616,17740),(4990,17739,17863),(4990,17862,17987),(4991,17986,18110),(4992,18109,18233),(4993,18232,18356),(4993,18355,18480),(4994,18479,18603),(4994,18602,18727),(4995,18726,18850),(4996,18849,18974),(4996,18973,19098)]
def trueLowWingHeightDataPage12p9 : Array (ℤ × ℤ × ℤ) := #[(4997,19097,19221),(4997,19220,19345),(4998,19344,19469),(4998,19468,19593),(4999,19592,19717),(5000,19716,19841),(5000,19840,19965),(5001,19964,20089),(5001,20088,20213),(5002,20212,20337),(5002,20336,20461),(5003,20460,20585),(5003,20584,20710),(5003,20709,20834),(5004,20833,20958),(5004,20957,21083)]
def trueLowWingHeightDataPage12p10 : Array (ℤ × ℤ × ℤ) := #[(5005,21082,21207),(5005,21206,21332),(5006,21331,21456),(5006,21455,21581),(5006,21580,21706),(5007,21705,21830),(5007,21829,21955),(5008,21954,22080),(5008,22079,22205),(5008,22204,22329),(5009,22328,22454),(5009,22453,22579),(5009,22578,22704),(5010,22703,22829),(5010,22828,22954),(5010,22953,23079)]
def trueLowWingHeightDataPage12p11 : Array (ℤ × ℤ × ℤ) := #[(5011,23078,23204),(5011,23203,23329),(5011,23328,23454),(5012,23453,23579),(5012,23578,23704),(5012,23703,23830),(5013,23829,23955),(5013,23954,24080),(5013,24079,24205),(5013,24204,24331),(5014,24330,24456),(5014,24455,24581),(5014,24580,24707),(5015,24706,24832),(5015,24831,24957),(5015,24956,25083)]
def trueLowWingHeightDataPage13p0 : Array (ℤ × ℤ × ℤ) := #[(3732,1544,3735),(3937,3734,3946),(4064,3945,4082),(4158,4081,4189),(4234,4188,4282),(4300,4281,4368),(4358,4367,4449),(4410,4448,4527),(4458,4526,4605),(4503,4604,4682),(4546,4681,4759),(4586,4758,4836),(4624,4835,4914),(4660,4913,4993),(4695,4992,5072),(4728,5071,5152)]
def trueLowWingHeightDataPage13p1 : Array (ℤ × ℤ × ℤ) := #[(4760,5151,5233),(4790,5232,5315),(4819,5314,5398),(4847,5397,5482),(4874,5481,5566),(4900,5565,5651),(4924,5650,5737),(4948,5736,5824),(4971,5823,5912),(4993,5911,6001),(5014,6000,6090),(5034,6089,6180),(5054,6179,6271),(5073,6270,6362),(5091,6361,6455),(5108,6454,6548)]
def trueLowWingHeightDataPage13p2 : Array (ℤ × ℤ × ℤ) := #[(5125,6547,6641),(5141,6640,6736),(5157,6735,6831),(5171,6830,6927),(5186,6926,7023),(5200,7022,7120),(5213,7119,7218),(5226,7217,7316),(5238,7315,7415),(5250,7414,7515),(5262,7514,7615),(5273,7614,7715),(5284,7714,7817),(5294,7816,7918),(5304,7917,8020),(5314,8019,8123)]
def trueLowWingHeightDataPage13p3 : Array (ℤ × ℤ × ℤ) := #[(5323,8122,8227),(5332,8226,8330),(5341,8329,8435),(5349,8434,8539),(5357,8538,8644),(5365,8643,8750),(5373,8749,8856),(5380,8855,8963),(5387,8962,9069),(5394,9068,9177),(5401,9176,9285),(5407,9284,9393),(5413,9392,9501),(5419,9500,9610),(5425,9609,9719),(5431,9718,9829)]
def trueLowWingHeightDataPage13p4 : Array (ℤ × ℤ × ℤ) := #[(5436,9828,9939),(5441,9938,10049),(5447,10048,10160),(5452,10159,10271),(5456,10270,10382),(5461,10381,10493),(5466,10492,10605),(5470,10604,10717),(5474,10716,10830),(5479,10829,10943),(5483,10942,11056),(5486,11055,11169),(5490,11168,11282),(5494,11281,11396),(5498,11395,11510),(5501,11509,11624)]
def trueLowWingHeightDataPage13p5 : Array (ℤ × ℤ × ℤ) := #[(5505,11623,11739),(5508,11738,11854),(5511,11853,11969),(5514,11968,12084),(5517,12083,12199),(5520,12198,12315),(5523,12314,12431),(5526,12430,12547),(5529,12546,12663),(5531,12662,12779),(5534,12778,12896),(5536,12895,13013),(5539,13012,13130),(5541,13129,13247),(5544,13246,13364),(5546,13363,13482)]
def trueLowWingHeightDataPage13p6 : Array (ℤ × ℤ × ℤ) := #[(5548,13481,13599),(5550,13598,13717),(5552,13716,13835),(5554,13834,13953),(5556,13952,14072),(5558,14071,14190),(5560,14189,14309),(5562,14308,14428),(5564,14427,14546),(5566,14545,14665),(5567,14664,14785),(5569,14784,14904),(5571,14903,15023),(5572,15022,15143),(5574,15142,15263),(5576,15262,15382)]
def trueLowWingHeightDataPage13p7 : Array (ℤ × ℤ × ℤ) := #[(5577,15381,15502),(5579,15501,15622),(5580,15621,15742),(5581,15741,15863),(5583,15862,15983),(5584,15982,16104),(5585,16103,16224),(5587,16223,16345),(5588,16344,16466),(5589,16465,16586),(5590,16585,16707),(5592,16706,16829),(5593,16828,16950),(5594,16949,17071),(5595,17070,17192),(5596,17191,17314)]
def trueLowWingHeightDataPage13p8 : Array (ℤ × ℤ × ℤ) := #[(5597,17313,17435),(5598,17434,17557),(5599,17556,17679),(5600,17678,17800),(5601,17799,17922),(5602,17921,18044),(5603,18043,18166),(5604,18165,18288),(5605,18287,18410),(5606,18409,18533),(5607,18532,18655),(5608,18654,18777),(5609,18776,18900),(5609,18899,19022),(5610,19021,19145),(5611,19144,19267)]
def trueLowWingHeightDataPage13p9 : Array (ℤ × ℤ × ℤ) := #[(5612,19266,19390),(5613,19389,19513),(5613,19512,19636),(5614,19635,19759),(5615,19758,19882),(5616,19881,20005),(5616,20004,20128),(5617,20127,20251),(5618,20250,20374),(5618,20373,20497),(5619,20496,20621),(5620,20620,20744),(5620,20743,20867),(5621,20866,20991),(5621,20990,21114),(5622,21113,21238)]
def trueLowWingHeightDataPage13p10 : Array (ℤ × ℤ × ℤ) := #[(5623,21237,21362),(5623,21361,21485),(5624,21484,21609),(5624,21608,21733),(5625,21732,21857),(5625,21856,21980),(5626,21979,22104),(5626,22103,22228),(5627,22227,22352),(5627,22351,22476),(5628,22475,22600),(5628,22599,22724),(5629,22723,22849),(5629,22848,22973),(5630,22972,23097),(5630,23096,23221)]
def trueLowWingHeightDataPage13p11 : Array (ℤ × ℤ × ℤ) := #[(5631,23220,23346),(5631,23345,23470),(5632,23469,23594),(5632,23593,23719),(5632,23718,23843),(5633,23842,23968),(5633,23967,24092),(5634,24091,24217),(5634,24216,24341),(5635,24340,24466),(5635,24465,24591),(5635,24590,24715),(5636,24714,24840),(5636,24839,24965),(5636,24964,25090),(5637,25089,25215)]
def trueLowWingHeightDataPage13p12 : Array (ℤ × ℤ × ℤ) := #[(5637,25214,25339),(5637,25338,25464),(5638,25463,25589),(5638,25588,25714),(5638,25713,25839),(5639,25838,25964),(5639,25963,26089),(5639,26088,26214),(5640,26213,26339),(5640,26338,26464),(5640,26463,26590),(5641,26589,26715),(5641,26714,26840),(5641,26839,26965),(5642,26964,27090),(5642,27089,27216)]
def trueLowWingHeightDataPage14p0 : Array (ℤ × ℤ × ℤ) := #[(4175,1857,4177),(4388,4176,4395),(4519,4394,4535),(4616,4534,4645),(4696,4644,4739),(4763,4738,4825),(4824,4824,4906),(4878,4905,4985),(4929,4984,5062),(4976,5061,5138),(5020,5137,5214),(5063,5213,5291),(5103,5290,5367),(5141,5366,5445),(5178,5444,5523),(5213,5522,5601)]
def trueLowWingHeightDataPage14p1 : Array (ℤ × ℤ × ℤ) := #[(5247,5600,5681),(5280,5680,5761),(5311,5760,5842),(5341,5841,5923),(5371,5922,6006),(5399,6005,6089),(5426,6088,6173),(5452,6172,6258),(5477,6257,6343),(5501,6342,6429),(5524,6428,6516),(5547,6515,6604),(5569,6603,6693),(5590,6692,6782),(5610,6781,6872),(5630,6871,6962)]
def trueLowWingHeightDataPage14p2 : Array (ℤ × ℤ × ℤ) := #[(5648,6961,7053),(5667,7052,7145),(5684,7144,7238),(5701,7237,7331),(5718,7330,7425),(5734,7424,7519),(5749,7518,7614),(5764,7613,7710),(5778,7709,7806),(5792,7805,7903),(5805,7902,8000),(5818,7999,8098),(5831,8097,8196),(5843,8195,8295),(5855,8294,8395),(5866,8394,8495)]
def trueLowWingHeightDataPage14p3 : Array (ℤ × ℤ × ℤ) := #[(5877,8494,8595),(5888,8594,8696),(5898,8695,8798),(5908,8797,8900),(5917,8899,9002),(5927,9001,9105),(5936,9104,9209),(5945,9208,9312),(5953,9311,9417),(5961,9416,9521),(5969,9520,9627),(5977,9626,9732),(5985,9731,9838),(5992,9837,9944),(5999,9943,10051),(6006,10050,10158)]
def trueLowWingHeightDataPage14p4 : Array (ℤ × ℤ × ℤ) := #[(6013,10157,10265),(6019,10264,10373),(6025,10372,10481),(6031,10480,10590),(6037,10589,10699),(6043,10698,10808),(6049,10807,10917),(6054,10916,11027),(6059,11026,11137),(6065,11136,11247),(6070,11246,11358),(6074,11357,11469),(6079,11468,11580),(6084,11579,11692),(6088,11691,11804),(6093,11803,11916)]
def trueLowWingHeightDataPage14p5 : Array (ℤ × ℤ × ℤ) := #[(6097,11915,12028),(6101,12027,12141),(6105,12140,12253),(6109,12252,12366),(6113,12365,12480),(6116,12479,12593),(6120,12592,12707),(6124,12706,12821),(6127,12820,12935),(6130,12934,13050),(6134,13049,13165),(6137,13164,13279),(6140,13278,13394),(6143,13393,13510),(6146,13509,13625),(6149,13624,13741)]
def trueLowWingHeightDataPage14p6 : Array (ℤ × ℤ × ℤ) := #[(6152,13740,13857),(6154,13856,13973),(6157,13972,14089),(6160,14088,14205),(6162,14204,14322),(6165,14321,14439),(6167,14438,14555),(6170,14554,14672),(6172,14671,14790),(6174,14789,14907),(6176,14906,15025),(6179,15024,15142),(6181,15141,15260),(6183,15259,15378),(6185,15377,15496),(6187,15495,15614)]
def trueLowWingHeightDataPage14p7 : Array (ℤ × ℤ × ℤ) := #[(6189,15613,15733),(6191,15732,15851),(6193,15850,15970),(6194,15969,16089),(6196,16088,16207),(6198,16206,16326),(6200,16325,16446),(6201,16445,16565),(6203,16564,16684),(6204,16683,16804),(6206,16803,16923),(6208,16922,17043),(6209,17042,17163),(6211,17162,17283),(6212,17282,17403),(6213,17402,17523)]
def trueLowWingHeightDataPage14p8 : Array (ℤ × ℤ × ℤ) := #[(6215,17522,17643),(6216,17642,17764),(6218,17763,17884),(6219,17883,18004),(6220,18003,18125),(6221,18124,18246),(6223,18245,18367),(6224,18366,18487),(6225,18486,18608),(6226,18607,18730),(6227,18729,18851),(6228,18850,18972),(6230,18971,19093),(6231,19092,19215),(6232,19214,19336),(6233,19335,19458)]
def trueLowWingHeightDataPage14p9 : Array (ℤ × ℤ × ℤ) := #[(6234,19457,19579),(6235,19578,19701),(6236,19700,19823),(6237,19822,19945),(6238,19944,20066),(6239,20065,20188),(6240,20187,20311),(6240,20310,20433),(6241,20432,20555),(6242,20554,20677),(6243,20676,20799),(6244,20798,20922),(6245,20921,21044),(6246,21043,21167),(6246,21166,21289),(6247,21288,21412)]
def trueLowWingHeightDataPage14p10 : Array (ℤ × ℤ × ℤ) := #[(6248,21411,21535),(6249,21534,21657),(6249,21656,21780),(6250,21779,21903),(6251,21902,22026),(6252,22025,22149),(6252,22148,22272),(6253,22271,22395),(6254,22394,22518),(6254,22517,22641),(6255,22640,22765),(6256,22764,22888),(6256,22887,23011),(6257,23010,23135),(6258,23134,23258),(6258,23257,23381)]
def trueLowWingHeightDataPage14p11 : Array (ℤ × ℤ × ℤ) := #[(6259,23380,23505),(6259,23504,23629),(6260,23628,23752),(6260,23751,23876),(6261,23875,23999),(6262,23998,24123),(6262,24122,24247),(6263,24246,24371),(6263,24370,24495),(6264,24494,24619),(6264,24618,24742),(6265,24741,24866),(6265,24865,24990),(6266,24989,25115),(6266,25114,25239),(6267,25238,25363)]
def trueLowWingHeightDataPage14p12 : Array (ℤ × ℤ × ℤ) := #[(6267,25362,25487),(6268,25486,25611),(6268,25610,25735),(6268,25734,25860),(6269,25859,25984),(6269,25983,26108),(6270,26107,26233),(6270,26232,26357),(6271,26356,26482),(6271,26481,26606),(6271,26605,26731),(6272,26730,26855),(6272,26854,26980),(6273,26979,27104),(6273,27103,27229),(6273,27228,27354)]
def trueLowWingHeightDataPage14p13 : Array (ℤ × ℤ × ℤ) := #[(6274,27353,27478),(6274,27477,27603),(6275,27602,27728),(6275,27727,27852),(6275,27851,27977),(6276,27976,28102),(6276,28101,28227),(6276,28226,28352),(6277,28351,28477),(6277,28476,28602),(6277,28601,28727),(6278,28726,28852),(6278,28851,28977),(6278,28976,29102),(6279,29101,29227),(6279,29226,29352)]
def trueLowWingHeightData : ℕ → Array (ℤ × ℤ × ℤ)
 | 3 => trueLowWingHeightDataPage3p0 ++ trueLowWingHeightDataPage3p1 ++ trueLowWingHeightDataPage3p2
 | 4 => trueLowWingHeightDataPage4p0 ++ trueLowWingHeightDataPage4p1 ++ trueLowWingHeightDataPage4p2 ++ trueLowWingHeightDataPage4p3
 | 5 => trueLowWingHeightDataPage5p0 ++ trueLowWingHeightDataPage5p1 ++ trueLowWingHeightDataPage5p2 ++ trueLowWingHeightDataPage5p3 ++ trueLowWingHeightDataPage5p4
 | 6 => trueLowWingHeightDataPage6p0 ++ trueLowWingHeightDataPage6p1 ++ trueLowWingHeightDataPage6p2 ++ trueLowWingHeightDataPage6p3 ++ trueLowWingHeightDataPage6p4 ++ trueLowWingHeightDataPage6p5
 | 7 => trueLowWingHeightDataPage7p0 ++ trueLowWingHeightDataPage7p1 ++ trueLowWingHeightDataPage7p2 ++ trueLowWingHeightDataPage7p3 ++ trueLowWingHeightDataPage7p4 ++ trueLowWingHeightDataPage7p5 ++ trueLowWingHeightDataPage7p6
 | 8 => trueLowWingHeightDataPage8p0 ++ trueLowWingHeightDataPage8p1 ++ trueLowWingHeightDataPage8p2 ++ trueLowWingHeightDataPage8p3 ++ trueLowWingHeightDataPage8p4 ++ trueLowWingHeightDataPage8p5 ++ trueLowWingHeightDataPage8p6 ++ trueLowWingHeightDataPage8p7
 | 9 => trueLowWingHeightDataPage9p0 ++ trueLowWingHeightDataPage9p1 ++ trueLowWingHeightDataPage9p2 ++ trueLowWingHeightDataPage9p3 ++ trueLowWingHeightDataPage9p4 ++ trueLowWingHeightDataPage9p5 ++ trueLowWingHeightDataPage9p6 ++ trueLowWingHeightDataPage9p7 ++ trueLowWingHeightDataPage9p8
 | 10 => trueLowWingHeightDataPage10p0 ++ trueLowWingHeightDataPage10p1 ++ trueLowWingHeightDataPage10p2 ++ trueLowWingHeightDataPage10p3 ++ trueLowWingHeightDataPage10p4 ++ trueLowWingHeightDataPage10p5 ++ trueLowWingHeightDataPage10p6 ++ trueLowWingHeightDataPage10p7 ++ trueLowWingHeightDataPage10p8 ++ trueLowWingHeightDataPage10p9
 | 11 => trueLowWingHeightDataPage11p0 ++ trueLowWingHeightDataPage11p1 ++ trueLowWingHeightDataPage11p2 ++ trueLowWingHeightDataPage11p3 ++ trueLowWingHeightDataPage11p4 ++ trueLowWingHeightDataPage11p5 ++ trueLowWingHeightDataPage11p6 ++ trueLowWingHeightDataPage11p7 ++ trueLowWingHeightDataPage11p8 ++ trueLowWingHeightDataPage11p9 ++ trueLowWingHeightDataPage11p10
 | 12 => trueLowWingHeightDataPage12p0 ++ trueLowWingHeightDataPage12p1 ++ trueLowWingHeightDataPage12p2 ++ trueLowWingHeightDataPage12p3 ++ trueLowWingHeightDataPage12p4 ++ trueLowWingHeightDataPage12p5 ++ trueLowWingHeightDataPage12p6 ++ trueLowWingHeightDataPage12p7 ++ trueLowWingHeightDataPage12p8 ++ trueLowWingHeightDataPage12p9 ++ trueLowWingHeightDataPage12p10 ++ trueLowWingHeightDataPage12p11
 | 13 => trueLowWingHeightDataPage13p0 ++ trueLowWingHeightDataPage13p1 ++ trueLowWingHeightDataPage13p2 ++ trueLowWingHeightDataPage13p3 ++ trueLowWingHeightDataPage13p4 ++ trueLowWingHeightDataPage13p5 ++ trueLowWingHeightDataPage13p6 ++ trueLowWingHeightDataPage13p7 ++ trueLowWingHeightDataPage13p8 ++ trueLowWingHeightDataPage13p9 ++ trueLowWingHeightDataPage13p10 ++ trueLowWingHeightDataPage13p11 ++ trueLowWingHeightDataPage13p12
 | 14 => trueLowWingHeightDataPage14p0 ++ trueLowWingHeightDataPage14p1 ++ trueLowWingHeightDataPage14p2 ++ trueLowWingHeightDataPage14p3 ++ trueLowWingHeightDataPage14p4 ++ trueLowWingHeightDataPage14p5 ++ trueLowWingHeightDataPage14p6 ++ trueLowWingHeightDataPage14p7 ++ trueLowWingHeightDataPage14p8 ++ trueLowWingHeightDataPage14p9 ++ trueLowWingHeightDataPage14p10 ++ trueLowWingHeightDataPage14p11 ++ trueLowWingHeightDataPage14p12 ++ trueLowWingHeightDataPage14p13
 | _ => #[]
def lowLeftDistance (k:ℕ)(i:Fin k):ℤ := max 0 (max ((singleLowA k i)-(singleLowCutTicks k)) ((singleLowCutTicks k)-(singleLowA k i+1)))
def lowRightDistance (k:ℕ)(i:Fin k):ℤ := max ((singleLowA k i+1)-(singleLowCutTicks k)) ((singleLowCutTicks k)-(singleLowA k i))
def singleLowWingHeightOK (k j:ℕ) : Prop :=
 let v:=(trueLowWingHeightData k).getD j (0,0,0);let U:=v.1*4194304;let A:=v.2.1*4194304;let B:=v.2.2*4194304
 let lo:ℤ:=j*536870912;let hi:ℤ:=(j+1)*536870912
 let p:=(∏i:Fin k,((lowRightDistance k i)^2+hi^2))
 0≤A ∧ 0≤B ∧ 0≤U ∧ A^(2*k)≤(∏i:Fin k,((lowLeftDistance k i)^2+lo^2)) ∧ p≤B^(2*k) ∧ p≤(U^2+hi^2)^k
instance(k j:ℕ):Decidable (singleLowWingHeightOK k j):=by unfold singleLowWingHeightOK;infer_instance
end Wick

open Real Complex Set Finset
namespace Wick
theorem allLowTrueVerticalPanel {k:ℕ}[NeZero k] (r l h:Fin k→ℝ) {a b c L U V:ℝ}{z:ℂ}
  (rr:∀i,r i∈Icc (l i) (h i))(re:z.re=c)(y:0<z.im)(sl:z.im∈Icc a b)(ap:0≤a)(lp:0≤L)(up:0≤U)(vp:0≤V)
  (lo:L^(2*k)≤∏i,((boxNormLo (l i) (h i) c c)^2+a^2))
  (hi:(∏i,((boxNormHi (l i) (h i) c c)^2+b^2))≤U^(2*k))
  (vr:(∏i,((boxNormHi (l i) (h i) c c)^2+b^2))≤(V^2+b^2)^k):
  L≤‖windB r z‖ ∧ ‖windB r z‖≤U ∧ |(windB r z).re|≤V := by
  let Lsq:=fun i:Fin k=>(boxNormLo (l i) (h i) c c)^2+a^2
  let Usq:=fun i:Fin k=>(boxNormHi (l i) (h i) c c)^2+b^2
  have abox(i:Fin k):boxNormLo (l i) (h i) c c≤|z.re-r i| ∧ |z.re-r i|≤boxNormHi (l i) (h i) c c:=by
    rw [re];exact norm_in_rectangle (rr i) (show c∈Icc c c from ⟨le_rfl,le_rfl⟩)
  have lq(i:Fin k):Lsq i ≤ (z.re-r i)^2+z.im^2:=by
    apply add_le_add _ (pow_le_pow_left₀ ap sl.1 2)
    rw [←sq_abs (z.re-r i)];exact pow_le_pow_left₀ (le_max_left _ _) (abox i).1 2
  have uq(i:Fin k):(z.re-r i)^2+b^2 ≤ Usq i:=by
    dsimp only [Usq];apply add_le_add_left _ _;rw [←sq_abs (z.re-r i)];exact pow_le_pow_left₀ (abs_nonneg _) (abox i).2 2
  have upb:=Finset.prod_le_prod (s:=Finset.univ) (fun i _=>add_nonneg (sq_nonneg (z.re-r i)) (sq_nonneg b)) (fun i _=>uq i)
  have nzh:2*k≠0:=Nat.mul_ne_zero (by decide) (NeZero.ne k)
  refine ⟨(pow_le_pow_iff_left₀ lp (norm_nonneg _) nzh).mp ?_,(pow_le_pow_iff_left₀ (norm_nonneg _) up nzh).mp ?_,
    actualWindVarianceUpper r y sl.2 vp (upb.trans vr)⟩
  · rw [wind_product_square r y];exact lo.trans (Finset.prod_le_prod (fun i _=>add_nonneg (sq_nonneg _) (sq_nonneg _)) (fun i _=>lq i))
  · rw [wind_product_square r y]
    exact (Finset.prod_le_prod (fun i _=>add_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun i _=>add_le_add_right (pow_le_pow_left₀ y.le sl.2 2) ((z.re-r i)^2))).trans (upb.trans hi)
end Wick
open Complex Real Finset Set
noncomputable section
namespace Wick
theorem trueHeightProdScale {k:ℕ}(x:Fin k→ℝ)(h D:ℝ):
 (∏ i:Fin k,((x i/D)^2+(h/D)^2))=(∏i:Fin k,((x i)^2+h^2))/D^(2*k) := by
   simp_rw [div_pow,←add_div];rw [Finset.prod_div_distrib,Finset.prod_const, Finset.card_univ,Fintype.card_fin,←pow_mul]
theorem trueLowScaledDistances (k:ℕ)(i:Fin k):
 boxNormLo (singleLowRootLo k i) (singleLowRootHi k i) (singleLowRealCut k) (singleLowRealCut k)=(lowLeftDistance k i:ℝ)/(singleLowScale:ℝ) ∧
 boxNormHi (singleLowRootLo k i) (singleLowRootHi k i) (singleLowRealCut k) (singleLowRealCut k)=(lowRightDistance k i:ℝ)/(singleLowScale:ℝ) := by
   have scaled (x w c D:ℝ)(d:0≤D) :
    max 0 (max (x/D-c/D) (c/D-w/D))=max 0 (max (x-c) (c-w))/D ∧
    max (w/D-c/D) (c/D-x/D)=max (w-c) (c-x)/D := by
      constructor
      · rw [←sub_div,←sub_div,max_div_div_right d]
        simpa only [zero_div] using (max_div_div_right d 0 (max (x-c) (c-w)))
      · rw [←sub_div,←sub_div,max_div_div_right d]
   simpa only [singleLowRootLo,singleLowRootHi,singleLowRealCut,boxNormLo,boxNormHi,lowLeftDistance,lowRightDistance,
      Int.cast_max,Int.cast_sub,Int.cast_zero] using scaled (singleLowA k i:ℝ) ((singleLowA k i+1:ℤ):ℝ) (singleLowCutTicks k:ℝ) (singleLowScale:ℝ) (by norm_num [singleLowScale])
theorem trueHeightFromInteger {k:ℕ}[NeZero k] (r:Fin k→ℝ)(rr:∀i,r i∈Icc (singleLowRootLo k i) (singleLowRootHi k i))
  {z:ℂ}(y:0<z.im)(re:z.re=singleLowRealCut k)(lo hi V L U:ℤ)(l0:0≤lo)(v0:0≤V)(p0:0≤L)(q0:0≤U)
  (sl:z.im∈Icc ((lo:ℝ)/singleLowScale) ((hi:ℝ)/singleLowScale))
  (hl:L^(2*k)≤(∏i:Fin k,((lowLeftDistance k i)^2+lo^2)))
  (hu:(∏i:Fin k,((lowRightDistance k i)^2+hi^2))≤U^(2*k))
  (hv:(∏i:Fin k,((lowRightDistance k i)^2+hi^2))≤(V^2+hi^2)^k):
  (L:ℝ)/singleLowScale≤‖windB r z‖ ∧ ‖windB r z‖≤(U:ℝ)/singleLowScale ∧ |(windB r z).re|≤(V:ℝ)/singleLowScale := by
   let D:ℝ:=(singleLowScale:ℝ)
   have pos:0<D:=by norm_num [D,singleLowScale]
   have dl:(0:ℝ)≤lo:=by exact_mod_cast l0
   have vl:(0:ℝ)≤V:=by exact_mod_cast v0
   have ll:(0:ℝ)≤L:=by exact_mod_cast p0
   have ul:(0:ℝ)≤U:=by exact_mod_cast q0
   apply allLowTrueVerticalPanel r _ _ rr re y sl (div_nonneg dl pos.le) (div_nonneg ll pos.le) (div_nonneg ul pos.le) (div_nonneg vl pos.le)
   · simp_rw [(trueLowScaledDistances k _).1];rw [trueHeightProdScale,div_pow];exact div_le_div_of_nonneg_right (by exact_mod_cast hl) (pow_nonneg pos.le _)
   · simp_rw [(trueLowScaledDistances k _).2];rw [trueHeightProdScale,div_pow];exact div_le_div_of_nonneg_right (by exact_mod_cast hu) (pow_nonneg pos.le _)
   · simp_rw [(trueLowScaledDistances k _).2];rw [trueHeightProdScale,div_pow,div_pow,←add_div,div_pow,←pow_mul];exact div_le_div_of_nonneg_right (by exact_mod_cast hv) (pow_nonneg pos.le _)
end Wick
end
open Set Finset Real MeasureTheory
namespace Wick
/-- A single strictly positive (or identically trivial, at the endpoint) lower price
on a physical negative lobe. Keep endpoint PRODUCTS, not a product of pointwise minima. -/
theorem oneTrueLobeAmplitude {k:ℕ}[NeZero k](r l h:Fin k→ℝ)(rr:∀i,r i∈Icc (l i) (h i))
 {u v x p:ℝ}(xu:u≤x)(xv:x≤v)(pp:0≤p)(outside:∀i,r i≤u ∨ v≤r i)
 (lp:p^k≤∏i,boxNormLo (l i) (h i) u u)(rp:p^k≤∏i,boxNormLo (l i) (h i) v v): p≤ampP r x := by
   rcases eq_or_lt_of_le pp with hp|hp
   · rw [←hp];exact amp_nonneg _ _
   have endl (z:ℝ) : (∏i,boxNormLo (l i) (h i) z z) ≤ ∏i,|z-r i| :=
      Finset.prod_le_prod (fun i _=>le_max_left 0 _) (fun i _=>(norm_in_rectangle (rr i) (show z∈Icc z z from ⟨le_rfl,le_rfl⟩)).1)
   have floor:=rationalLobeWholeFloor r xu xv (pow_pos hp _) outside (lp.trans (endl u)) (rp.trans (endl v))
   apply (pow_le_pow_iff_left₀ pp (amp_nonneg r x) (NeZero.ne k)).mp
   simpa only [ampP,Fintype.card_fin,Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun _ _=>abs_nonneg _)) (NeZero.ne k)] using floor
/-- Physical paper-weighted positive gain, one whole original subinterval. -/
theorem oneLobeRationalPayment {k:ℕ}[NeZero k](r l h:Fin k→ℝ)(rr:∀i,r i∈Icc (l i) (h i))
  {u v d pay:ℚ} (up:0<u)(uv:u≤v)(dp:0<d)(rad:piQU*v≤d^2)
  (wc:pay≤(v-u)*(fineLoVal (-v)/d))
  {L p:ℝ}(lp:0≤L)(pp:0≤p)(outside:∀i,r i≤(u:ℝ) ∨ (v:ℝ)≤r i)
  (a:p^k≤∏i,boxNormLo (l i) (h i) (u:ℝ) u)(b:p^k≤∏i,boxNormLo (l i) (h i) (v:ℝ) v):
  (pay:ℝ)*(Real.exp (L*p)-1)≤∫x:ℝ in Ioc (u:ℝ) v,oneTrueGainDensity r L x := by
    have leq: (u:ℝ)≤v:=by exact_mod_cast uv
    apply trueGainPanel r (by exact_mod_cast up) leq lp pp (fun x hx=>oneTrueLobeAmplitude r l h rr hx.1.le hx.2 pp outside a b)
    have rr0 : (pay:ℝ)≤((v:ℝ)-u)*((fineLoVal (-v):ℝ)/(d:ℝ)) := by exact_mod_cast wc
    exact rr0.trans (mul_le_mul_of_nonneg_left (dPdfLo (up.trans_le uv) dp rad) (sub_nonneg.mpr leq))
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem allTrueLowVerticalDegree3 : ∀j:Fin 48, singleLowWingHeightOK 3 j.val := by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem allTrueLowVerticalDegree4 : ∀j:Fin 64, singleLowWingHeightOK 4 j.val := by decide +kernel
end Wick
namespace Wick
set_option maxHeartbeats 1500000 in
theorem allTrueLowVerticalDegree5 : ∀j:Fin 80, singleLowWingHeightOK 5 j.val := by decide +kernel
end Wick
namespace Wick
set_option maxHeartbeats 1500000 in
theorem allTrueLowVerticalDegree6 : ∀j:Fin 96, singleLowWingHeightOK 6 j.val := by decide +kernel
end Wick
namespace Wick
set_option maxHeartbeats 1500000 in
theorem allTrueLowVerticalDegree7 : ∀j:Fin 112, singleLowWingHeightOK 7 j.val := by decide +kernel
end Wick
namespace Wick
set_option maxHeartbeats 1500000 in
theorem allTrueLowVerticalDegree8 : ∀j:Fin 128, singleLowWingHeightOK 8 j.val := by decide +kernel
end Wick
namespace Wick
set_option maxHeartbeats 1500000 in
theorem allTrueLowVerticalDegree9 : ∀j:Fin 144, singleLowWingHeightOK 9 j.val := by decide +kernel
end Wick
namespace Wick
set_option maxHeartbeats 1500000 in
theorem allTrueLowVerticalDegree10 : ∀j:Fin 160, singleLowWingHeightOK 10 j.val := by decide +kernel
end Wick
namespace Wick
set_option maxHeartbeats 1500000 in
theorem allTrueLowVerticalDegree11 : ∀j:Fin 176, singleLowWingHeightOK 11 j.val := by decide +kernel
end Wick
namespace Wick
set_option maxHeartbeats 1500000 in
theorem allTrueLowVerticalDegree12 : ∀j:Fin 192, singleLowWingHeightOK 12 j.val := by decide +kernel
end Wick
namespace Wick
set_option maxHeartbeats 1500000 in
theorem allTrueLowVerticalDegree13 : ∀j:Fin 208, singleLowWingHeightOK 13 j.val := by decide +kernel
end Wick
namespace Wick
set_option maxHeartbeats 1500000 in
theorem allTrueLowVerticalDegree14 : ∀j:Fin 224, singleLowWingHeightOK 14 j.val := by decide +kernel
end Wick
namespace Wick
theorem allTrueLowVerticalPanels (k j:ℕ)(lk:3≤k)(hk:k≤14)(hj:j<16*k) : singleLowWingHeightOK k j := by
   interval_cases k
   · exact allTrueLowVerticalDegree3 ⟨j,hj⟩
   · exact allTrueLowVerticalDegree4 ⟨j,hj⟩
   · exact allTrueLowVerticalDegree5 ⟨j,hj⟩
   · exact allTrueLowVerticalDegree6 ⟨j,hj⟩
   · exact allTrueLowVerticalDegree7 ⟨j,hj⟩
   · exact allTrueLowVerticalDegree8 ⟨j,hj⟩
   · exact allTrueLowVerticalDegree9 ⟨j,hj⟩
   · exact allTrueLowVerticalDegree10 ⟨j,hj⟩
   · exact allTrueLowVerticalDegree11 ⟨j,hj⟩
   · exact allTrueLowVerticalDegree12 ⟨j,hj⟩
   · exact allTrueLowVerticalDegree13 ⟨j,hj⟩
   · exact allTrueLowVerticalDegree14 ⟨j,hj⟩
end Wick

open Set Finset Real MeasureTheory Polynomial
namespace Wick
def rawListSum : List ℚ → List ℚ → List ℚ
 | [],y => y
 | x,[] => x
 | a::x,b::y => (a+b)::rawListSum x y
def rawListScale (s:ℚ) (a:List ℚ) := a.map (s*·)
def rawListMul : List ℚ → List ℚ → List ℚ
 | [],_ => []
 | a::x,y => rawListSum (rawListScale a y) (0::rawListMul x y)
def rawListPow (a:List ℚ) : ℕ → List ℚ
 | 0 => [1]
 | n+1 => rawListMul a (rawListPow a n)
def rawListPhysicalPair : ℕ→List ℚ × List ℚ
 | 0 => ([1],[1])
 | n+1 =>
   let (u,v):=rawListPhysicalPair n
   let w:=rawListSum (0::v) (rawListScale (-((2*(n:ℚ)+1)/2)) u)
   (w,rawListSum w (rawListScale (-((n:ℚ)+1)) v))
def rawListCash (b:ℚ) : List ℚ → ℕ → ℚ × ℚ
 | [],_ => (0,0)
 | a::x,j =>
   let (M,B) := rawListCash b x (j+1)
   (a*halfTapeNorm j+M,a*halfTapeEdge b j+B)
noncomputable section
def realListAt (x:ℝ) : List ℚ → ℝ
 | [] => 0
 | a::s => (a:ℝ)+x*realListAt x s
theorem realListSum_ok (x:ℝ)(a b:List ℚ) :
 realListAt x (rawListSum a b)=realListAt x a+realListAt x b := by
  induction a generalizing b with
  | nil => simp [rawListSum,realListAt]
  | cons c t ih => cases b with
    | nil => simp [realListAt,rawListSum]
    | cons h s => simp [rawListSum,realListAt,ih];ring
theorem realListScale_ok (x:ℝ)(c:ℚ)(a:List ℚ) :
 realListAt x (rawListScale c a)=(c:ℝ)*realListAt x a := by
  induction a with
  | nil => simp [rawListScale,realListAt]
  | cons h t ih =>
    change (↑(c*h):ℝ)+x*realListAt x (rawListScale c t)=_
    rw [ih];simp [realListAt];ring
theorem realListMul_ok (x:ℝ)(a b:List ℚ):
 realListAt x (rawListMul a b)=realListAt x a * realListAt x b := by
  induction a with
  | nil => simp [realListAt,rawListMul]
  | cons h t ih => simp [rawListMul,realListSum_ok,realListScale_ok,realListAt,ih];ring
theorem realListPow_ok (x:ℝ)(a:List ℚ)(n:ℕ):
 realListAt x (rawListPow a n)=(realListAt x a)^n := by
  induction n with
  | zero => simp [realListAt,rawListPow]
  | succ n ih => rw [rawListPow,realListMul_ok,ih,pow_succ];ring
theorem realListPhysicalPair_ok(k:ℕ)(x:ℝ):
 realListAt x (rawListPhysicalPair k).1=realQEval (singleLowRationalPair k).1 x ∧
 realListAt x (rawListPhysicalPair k).2=realQEval (singleLowRationalPair k).2 x := by
  induction k with
  | zero => simp [singleLowRationalPair,realQEval,rawListPhysicalPair,realListAt]
  | succ k ih =>
    simp [rawListPhysicalPair,singleLowRationalPair,realListSum_ok,realListScale_ok,realListAt,ih.1,ih.2,realQEval]
    constructor <;> ring
theorem lowListEvalCont (a:List ℚ):Continuous (fun x:ℝ=>realListAt x a):=by
  induction a with
  | nil => exact continuous_const
  | cons q a ih => exact continuous_const.add (continuous_id.mul ih)
theorem realListPhysicalCash {b:ℚ}(bp:0≤b)(a:List ℚ)(j:ℕ):
  (∫ x:ℝ in Ioc 0 (b:ℝ),gammaPDF x*(x^j*realListAt x a))=
    ((rawListCash b a j).1:ℝ)*mass (Ioc 0 (b:ℝ))-((rawListCash b a j).2:ℝ)*rawHalfBoundary b := by
  induction a generalizing j with
  | nil => simp [realListAt,rawListCash]
  | cons q a ih =>
    have sp(x:ℝ):gammaPDF x*(x^j*realListAt x (q::a))=
       (q:ℝ)*(gammaPDF x*x^j)+gammaPDF x*(x^(j+1)*realListAt x a):=by rw [realListAt,pow_succ];ring
    have I1 : IntegrableOn (fun x:ℝ=>gammaPDF x*x^j) (Ioc 0 (b:ℝ)) := int_gamma_cont (continuous_id.pow j) (b:=(b:ℝ)) le_rfl
    have I2 : IntegrableOn (fun x:ℝ=>gammaPDF x*(x^(j+1)*realListAt x a)) (Ioc 0 (b:ℝ)) := int_gamma_cont ((continuous_id.pow (j+1)).mul (lowListEvalCont a)) (b:=(b:ℝ)) le_rfl
    simp_rw [sp];rw [integral_add (I1.const_mul _) I2,integral_const_mul,ih]
    change (q:ℝ)*rawHalfMoment (b:ℝ) j+_ = _
    rw [physicalHalfTape b bp];simp [rawListCash];ring
def concreteSignedMoment (k n:ℕ) (b:ℚ) : ℚ×ℚ :=
  let v:=rawListCash b (rawListPow (rawListScale (-1) (rawListPhysicalPair k).1) n) 0
  (v.1/((k*n).factorial:ℚ),v.2/((k*n).factorial:ℚ))
theorem concreteSignedMoment_ok (k n:ℕ)(b:ℚ)(bp:0≤b):
 singleCutMoment k n (b:ℝ) =
   ((concreteSignedMoment k n b).1:ℝ)*mass (Ioc 0 (b:ℝ))-
   ((concreteSignedMoment k n b).2:ℝ)*rawHalfBoundary b := by
  let a:=rawListPow (rawListScale (-1) (rawListPhysicalPair k).1) n
  have I:=realListPhysicalCash bp a 0
  simp only [pow_zero,one_mul] at I
  have eq:(∫x:ℝ in Ioc 0 (b:ℝ),gammaPDF x*(-gammaP k x)^n)=∫x:ℝ in Ioc 0 (b:ℝ),gammaPDF x*realListAt x a:=by
    apply setIntegral_congr_fun measurableSet_Ioc;intro x hx
    dsimp only [a];rw [realListPow_ok,realListScale_ok,(realListPhysicalPair_ok k x).1,actualGammaQEval k x hx.1.le];simp
  unfold singleCutMoment;rw [eq,I];simp [concreteSignedMoment,a];ring
end
end Wick
open Set Finset Real MeasureTheory
noncomputable section
namespace Wick
/-- The incomplete mass need not be sampled or evaluated by an error function:
two elementary tail bounds already suffice at every physical cut. -/
theorem massBracketFromBoundary {b:ℝ} (bp:0< b):
     1-rawHalfBoundary b/b ≤ mass (Ioc 0 b) ∧ mass (Ioc 0 b) ≤ 1 := by
  let C:ℝ:=(Real.sqrt (π*b))⁻¹
  let f:=fun x:ℝ=>C*Real.exp ((-1:ℝ)*x)
  have fi:IntegrableOn f (Ioi b):=(integrableOn_exp_mul_Ioi (by norm_num:(-1:ℝ)<0) b).const_mul C
  have zi:IntegrableOn gammaPDF (Ioi b):=gamma_int.mono_set (Ioi_subset_Ioi bp.le)
  have ineq(x:ℝ)(hx:x∈Ioi b):gammaPDF x≤f x:=by
    dsimp only [f,C,gammaPDF];rw [neg_one_mul,mul_comm (Real.sqrt (π*b))⁻¹,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr (mul_pos Real.pi_pos bp)) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx.le Real.pi_pos.le))
  have t:=setIntegral_mono_on zi fi measurableSet_Ioi ineq
  change mass (Ioi b) ≤ (∫x:ℝ in Ioi b,C*Real.exp ((-1)*x)) at t
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num:(-1:ℝ)<0)] at t
  have tail:mass (Ioi b)≤rawHalfBoundary b/b:=by
    apply t.trans_eq;dsimp [C,rawHalfBoundary];rw [Real.sqrt_mul Real.pi_pos.le]
    have p:=Real.sqrt_pos.mpr Real.pi_pos;have u:=Real.sqrt_pos.mpr bp
    simp only [neg_mul,one_mul,div_neg,div_one,neg_neg];field_simp [p.ne',u.ne',bp.ne'];nlinarith only [Real.sq_sqrt bp.le]
  have tot:=normal_moment 3 0
  simp [OMA.P_mo_507347_R1_H1.momentC] at tot;change 1=mass (Ioi 0) at tot
  have split:mass (Ioc 0 b)+mass (Ioi b)=mass (Ioi 0):=by
    unfold mass;rw [←setIntegral_union (f:=gammaPDF) Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (gamma_int.mono_set (fun _ h=>h.1)) zi,Set.Ioc_union_Ioi_eq_Ioi bp.le]
  have nn:0 ≤ mass (Ioi b):=integral_nonneg gamma_nonneg
  constructor <;> linarith only [tot,tail,split,nn]
def milliGammaD:ℕ:=2^256
def milliGammaN:ℕ:=2^64
def milliGammaNeg:FBand:=(milliGammaD*(milliGammaN-1)/milliGammaN,(milliGammaD*milliGammaN+milliGammaN)/(milliGammaN+1))
def milliGammaTick (n:ℕ):FBand:=fixedPow milliGammaD milliGammaNeg n.bits
theorem milliGammaBase_ok:fixedContains milliGammaD milliGammaNeg (Real.exp (-1/milliGammaN)):=by
  have q:=exp_cell_base (t:=-1/(milliGammaN:ℝ)) (by norm_num [milliGammaN])
  constructor
  · apply le_trans _ q.1;norm_num [fixedVal,milliGammaD,milliGammaN,milliGammaNeg]
  · apply q.2.trans;norm_num [fixedVal,milliGammaD,milliGammaN,milliGammaNeg]
theorem milliGammaTick_ok(n:ℕ):
   fixedContains milliGammaD (milliGammaTick n) (Real.exp (-((n:ℝ)/(milliGammaN:ℝ)))) := by
  have v:=exp_bits_sound (d:=milliGammaD) (by decide +kernel) milliGammaNeg milliGammaBase_ok n
  rw [show -((n:ℝ)/(milliGammaN:ℝ))=(n:ℝ)*(-1/(milliGammaN:ℝ)) by ring];exact v
def sqrtGammaLoPi:ℚ:=314159265358979323846/10^20
def sqrtGammaHiPi:ℚ:=314159265358979323847/10^20
theorem sqrtGammaPiBounds:(sqrtGammaLoPi:ℝ)≤π ∧ π≤(sqrtGammaHiPi:ℝ):=by
  constructor
  · norm_num [sqrtGammaLoPi];linarith only [Real.pi_gt_d20]
  · norm_num [sqrtGammaHiPi];linarith only [Real.pi_lt_d20]
theorem massBoundaryBox {b l u:ℚ} (bp:0< b) (lp:0≤l) (up:0≤u) (lo:l^2*sqrtGammaHiPi≤b) (hi:b≤u^2*sqrtGammaLoPi):
 (l:ℝ) ≤ Real.sqrt (b:ℝ)/Real.sqrt π ∧ Real.sqrt (b:ℝ)/Real.sqrt π ≤ (u:ℝ) := by
  have bpos:(0:ℝ)<b:=by exact_mod_cast bp
  have lpos:(0:ℝ)≤l:=by exact_mod_cast lp
  have upos:(0:ℝ)≤u:=by exact_mod_cast up
  have pp:=Real.sqrt_pos.mpr Real.pi_pos;have rb:=Real.sqrt_nonneg (b:ℝ)
  have z1:(l:ℝ)^2*π≤(b:ℝ):=(mul_le_mul_of_nonneg_left sqrtGammaPiBounds.2 (sq_nonneg _)).trans (by exact_mod_cast lo)
  have z2:(b:ℝ)≤(u:ℝ)^2*π:=(show (b:ℝ)≤(u:ℝ)^2*(sqrtGammaLoPi:ℝ) by exact_mod_cast hi).trans (mul_le_mul_of_nonneg_left sqrtGammaPiBounds.1 (sq_nonneg _))
  constructor
  · apply (le_div_iff₀ pp).mpr;apply (sq_le_sq₀ (mul_nonneg lpos pp.le) rb).mp
    rwa [mul_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt bpos.le]
  · apply (div_le_iff₀ pp).mpr;apply (sq_le_sq₀ rb (mul_nonneg upos pp.le)).mp
    rwa [mul_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt bpos.le]
end Wick
end

open Set Finset Real MeasureTheory
namespace Wick
def singleTicketCut (t:ℕ):ℚ:=(t:ℚ)/(milliGammaN:ℚ)
def singleTicketDensity (t:ℕ)(l h:ℚ):ℚ×ℚ:=
 (l*((milliGammaTick t).1:ℚ)/(milliGammaD:ℚ),h*((milliGammaTick t).2:ℚ)/(milliGammaD:ℚ))
def singleTicketLower (k n t:ℕ)(l h:ℚ):ℚ:=
 let b:=singleTicketCut t
 let D:=singleTicketDensity t l h
 let W:=concreteSignedMoment k n b
 min (W.1*(1-D.2/b)) W.1-max (W.2*D.1) (W.2*D.2)
theorem priceByExtremes {w L U x:ℝ}(lx:L≤x)(xu:x≤U):
 min (w*L) (w*U) ≤ w*x ∧ w*x ≤ max (w*L) (w*U) := by
  rcases le_total 0 w with h|h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left lx h),
      (mul_le_mul_of_nonneg_left xu h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left xu h),
      (mul_le_mul_of_nonpos_left lx h).trans (le_max_left _ _)⟩
theorem singleTicketLower_sound (k n t:ℕ)(l h:ℚ)(bp:0< singleTicketCut t)
   (lp:0≤l)(hp:0≤h) (lo:l^2*sqrtGammaHiPi ≤ singleTicketCut t) (hi:singleTicketCut t≤h^2*sqrtGammaLoPi):
   (singleTicketLower k n t l h:ℝ) ≤ singleCutMoment k n (singleTicketCut t:ℝ) := by
  let b:=singleTicketCut t;let D:=singleTicketDensity t l h;let W:=concreteSignedMoment k n b
  have br:(0:ℝ)<b:=by exact_mod_cast bp
  have q:=massBoundaryBox bp lp hp lo hi
  have exp:=milliGammaTick_ok t
  change fixedVal milliGammaD (milliGammaTick t).1 ≤ Real.exp (-((t:ℝ)/milliGammaN)) ∧ _ at exp
  have eq:(b:ℝ)=(t:ℝ)/(milliGammaN:ℝ):=by simp [b,singleTicketCut]
  have bd:rawHalfBoundary b=(Real.sqrt (b:ℝ)/Real.sqrt π)*Real.exp (-b):=by dsimp only [rawHalfBoundary];ring
  have comp : ((D.1:ℝ)≤rawHalfBoundary b) ∧ (rawHalfBoundary b≤(D.2:ℝ)) := by
    have ep1:fixedVal milliGammaD (milliGammaTick t).1≤Real.exp (-(b:ℝ)):=by rw [eq];exact exp.1
    have ep2:Real.exp (-(b:ℝ))≤fixedVal milliGammaD (milliGammaTick t).2:=by rw [eq];exact exp.2
    have v1:=mul_le_mul q.1 ep1 (show 0≤fixedVal milliGammaD (milliGammaTick t).1 by unfold fixedVal;positivity)
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have v2:=mul_le_mul q.2 ep2 (Real.exp_pos _).le (show (0:ℝ)≤h by exact_mod_cast hp)
    rw [bd];dsimp only [D,singleTicketDensity];push_cast
    constructor
    · simpa only [fixedVal,div_eq_mul_inv,mul_assoc,b] using v1
    · simpa only [fixedVal,div_eq_mul_inv,mul_assoc,b] using v2
  have m:=massBracketFromBoundary br
  have ml:(1-(D.2:ℝ)/(b:ℝ)) ≤ mass (Ioc 0 (b:ℝ)) :=
    (sub_le_sub_left (div_le_div_of_nonneg_right comp.2 br.le) 1).trans m.1
  have cash: min ((W.1:ℝ)*(1-(D.2:ℝ)/(b:ℝ))) (W.1:ℝ) ≤ (W.1:ℝ)*mass (Ioc 0 (b:ℝ)) := by
    simpa using (priceByExtremes (w:=(W.1:ℝ)) ml m.2).1
  have debt:= (priceByExtremes (w:=(W.2:ℝ)) comp.1 comp.2).2
  rw [concreteSignedMoment_ok _ _ _ bp.le]
  simpa only [singleTicketLower,Rat.cast_sub,Rat.cast_min,Rat.cast_mul,Rat.cast_max,Rat.cast_one,Rat.cast_div,b,D,W] using sub_le_sub cash debt
end Wick

open Set Finset Real MeasureTheory
namespace Wick
def trueMomentAxisTicks : ℕ→ℕ
 | 3 => 55340232221128654848
 | 4 => 92233720368547758080
 | 5 => 118330954309252939776
 | 6 => 168312747398740836352
 | 7 => 221176562774769139712
 | 8 => 276196476472401068032
 | 9 => 332899329055786008576
 | 10 => 390958328076962889728
 | 11 => 450136753080518049792
 | 12 => 510257556306100486144
 | 13 => 571183940915028819968
 | 14 => 632808664941176291328
 | _ => 0
def trueMomentSqrtTicks : ℕ→ℤ×ℤ
 | 3 => (332525638467683199563950080617478376993,332525638467683199564479311608147579816)
 | 4 => (429288753324108474429462162715015314044,429288753324108474430145396986068205834)
 | 5 => (486243524723023363022419956772111529608,486243524723023363023193837377172483470)
 | 6 => (579913410535373500679064276575207425325,579913410535373500679987237433727268392)
 | 7 => (664774266764034715262800069728043352179,664774266764034715263858090834001216120)
 | 8 => (742871529423055511686545989102830403795,742871529423055511687728305862729560311)
 | 9 => (815569746575332412015397459552828691941,815569746575332412016695479118865377251)
 | 10 => (883832326055904131155403446981681910939,883832326055904131156810109817243959992)
 | 11 => (948367984420486994276610532137329210928,948367984420486994278119906663235391829)
 | 12 => (1009716306063986490264438268196941397606,1009716306063986490266045281609247123038)
 | 13 => (1068298556761615865803664731825623434435,1068298556761615865805364981785688923359)
 | 14 => (1124451831139849849338163296210077621104,1124451831139849849339952916882024024169)
 | _ => (0,0)
def trueMomentPrices : ℕ→Array ℤ
 | 3 => #[-6208303761171806913362158724314697759,1602708031577502619489186754317828221,-44177212803081101475385815938270582]
 | 4 => #[-2335111220917730704042190257077058506,450827912022848326667456297141673055,-1418780216842482581721843735761123]
 | 5 => #[-800927396931015518898173449974090781,123438076479191234916172298278709206,-100831831223912137491962031633735]
 | 6 => #[-168402041704210263887057836240047750,34202965504527362690057039722364147,-4322274597387362724328257051126]
 | 7 => #[-33768019858121957661976600614091153,9209555081941585032184169644481305,-443782779392427561012100444203]
 | 8 => #[-6533278894884543809917392729012419,2436979603679136774103908404913536,-62560297224077629997994874900]
 | 9 => #[-1228906558759699037591432002721770,637474191564311520083813109556572,-9642746493258858110637186655]
 | 10 => #[-225918657038062995818546544621131,165410379093150203133519485257052,-1562541814249578531009443007]
 | 11 => #[-40746410684521203604934296970381,42666624428692458302616552391643,-263304118047662801986934522]
 | 12 => #[-7230684016786167015483860056896,10956193922224802312873620735491,-45843682222201634796491717]
 | 13 => #[-1265289145050574335419772125892,2803539609307219573689431035400,-8207394862350286552152509]
 | 14 => #[-218719775765942620364443323608,715380947786948109451561827462,-1505197921687905077042936]
 | _ => #[]
def trueMomentSig : ℚ := 340282366920938463463374607431768211456
def physicalTicketQ (k n:ℕ) : ℚ := (((trueMomentPrices k).getD (n-1) 0:ℤ):ℚ)/trueMomentSig
def lowSqrtTicket (k:ℕ):ℚ := ((trueMomentSqrtTicks k).1:ℚ)/trueMomentSig
def hiSqrtTicket (k:ℕ):ℚ := ((trueMomentSqrtTicks k).2:ℚ)/trueMomentSig
def physicalCutTicket (k:ℕ):Prop :=
  let b:=singleTicketCut (trueMomentAxisTicks k);let l:=lowSqrtTicket k;let h:=hiSqrtTicket k
  0<b ∧ 0≤l ∧ 0≤h ∧ l^2*sqrtGammaHiPi≤ b ∧ b≤h^2*sqrtGammaLoPi
instance (k:ℕ):Decidable (physicalCutTicket k):=by unfold physicalCutTicket;infer_instance
def physicalPriceTicket(k n:ℕ):Prop:=physicalTicketQ k n ≤ singleTicketLower k n (trueMomentAxisTicks k) (lowSqrtTicket k) (hiSqrtTicket k)
instance(k n:ℕ):Decidable (physicalPriceTicket k n):=by unfold physicalPriceTicket;infer_instance
theorem actualConcreteMomentPrice (k n:ℕ) (cut:physicalCutTicket k) (pr:physicalPriceTicket k n):
    (physicalTicketQ k n:ℝ) ≤ singleCutMoment k n (singleTicketCut (trueMomentAxisTicks k):ℝ) := by
  exact (show (physicalTicketQ k n:ℝ)≤(singleTicketLower k n (trueMomentAxisTicks k) (lowSqrtTicket k) (hiSqrtTicket k):ℝ) by exact_mod_cast pr).trans
    (singleTicketLower_sound k n (trueMomentAxisTicks k) (lowSqrtTicket k) (hiSqrtTicket k) cut.1 cut.2.1 cut.2.2.1 cut.2.2.2.1 cut.2.2.2.2)
end Wick

namespace Wick
theorem trueCutCertificate3 : physicalCutTicket 3 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate3_1 : physicalPriceTicket 3 1 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate3_2 : physicalPriceTicket 3 2 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate3_3 : physicalPriceTicket 3 3 := by decide +kernel
end Wick
namespace Wick
theorem trueCutCertificate14 : physicalCutTicket 14 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate14_1 : physicalPriceTicket 14 1 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate14_2 : physicalPriceTicket 14 2 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate14_3 : physicalPriceTicket 14 3 := by decide +kernel
end Wick

namespace Wick
theorem trueCutCertificate4 : physicalCutTicket 4 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate4_1 : physicalPriceTicket 4 1 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate4_2 : physicalPriceTicket 4 2 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate4_3 : physicalPriceTicket 4 3 := by decide +kernel
end Wick
namespace Wick
theorem trueCutCertificate5 : physicalCutTicket 5 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate5_1 : physicalPriceTicket 5 1 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate5_2 : physicalPriceTicket 5 2 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate5_3 : physicalPriceTicket 5 3 := by decide +kernel
end Wick
namespace Wick
theorem trueCutCertificate6 : physicalCutTicket 6 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate6_1 : physicalPriceTicket 6 1 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate6_2 : physicalPriceTicket 6 2 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate6_3 : physicalPriceTicket 6 3 := by decide +kernel
end Wick
namespace Wick
theorem trueCutCertificate7 : physicalCutTicket 7 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate7_1 : physicalPriceTicket 7 1 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate7_2 : physicalPriceTicket 7 2 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate7_3 : physicalPriceTicket 7 3 := by decide +kernel
end Wick
namespace Wick
theorem trueCutCertificate8 : physicalCutTicket 8 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate8_1 : physicalPriceTicket 8 1 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate8_2 : physicalPriceTicket 8 2 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate8_3 : physicalPriceTicket 8 3 := by decide +kernel
end Wick
namespace Wick
theorem trueCutCertificate9 : physicalCutTicket 9 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate9_1 : physicalPriceTicket 9 1 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate9_2 : physicalPriceTicket 9 2 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate9_3 : physicalPriceTicket 9 3 := by decide +kernel
end Wick
namespace Wick
theorem trueCutCertificate10 : physicalCutTicket 10 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate10_1 : physicalPriceTicket 10 1 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate10_2 : physicalPriceTicket 10 2 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate10_3 : physicalPriceTicket 10 3 := by decide +kernel
end Wick
namespace Wick
theorem trueCutCertificate11 : physicalCutTicket 11 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate11_1 : physicalPriceTicket 11 1 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate11_2 : physicalPriceTicket 11 2 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate11_3 : physicalPriceTicket 11 3 := by decide +kernel
end Wick
namespace Wick
theorem trueCutCertificate12 : physicalCutTicket 12 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate12_1 : physicalPriceTicket 12 1 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate12_2 : physicalPriceTicket 12 2 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate12_3 : physicalPriceTicket 12 3 := by decide +kernel
end Wick
namespace Wick
theorem trueCutCertificate13 : physicalCutTicket 13 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate13_1 : physicalPriceTicket 13 1 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate13_2 : physicalPriceTicket 13 2 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePriceCertificate13_3 : physicalPriceTicket 13 3 := by decide +kernel
end Wick
namespace Wick
theorem allTwelveActualPhysicalMomentBounds {k n:ℕ}(lo:3≤k)(hi:k≤14)(hp:1≤n)(hh:n≤3):
 (physicalTicketQ k n:ℝ) ≤ singleCutMoment k n (singleTicketCut (trueMomentAxisTicks k):ℝ) := by
  apply actualConcreteMomentPrice
  · interval_cases k
    · exact trueCutCertificate3
    · exact trueCutCertificate4
    · exact trueCutCertificate5
    · exact trueCutCertificate6
    · exact trueCutCertificate7
    · exact trueCutCertificate8
    · exact trueCutCertificate9
    · exact trueCutCertificate10
    · exact trueCutCertificate11
    · exact trueCutCertificate12
    · exact trueCutCertificate13
    · exact trueCutCertificate14
  · interval_cases k <;> interval_cases n
    · exact truePriceCertificate3_1
    · exact truePriceCertificate3_2
    · exact truePriceCertificate3_3
    · exact truePriceCertificate4_1
    · exact truePriceCertificate4_2
    · exact truePriceCertificate4_3
    · exact truePriceCertificate5_1
    · exact truePriceCertificate5_2
    · exact truePriceCertificate5_3
    · exact truePriceCertificate6_1
    · exact truePriceCertificate6_2
    · exact truePriceCertificate6_3
    · exact truePriceCertificate7_1
    · exact truePriceCertificate7_2
    · exact truePriceCertificate7_3
    · exact truePriceCertificate8_1
    · exact truePriceCertificate8_2
    · exact truePriceCertificate8_3
    · exact truePriceCertificate9_1
    · exact truePriceCertificate9_2
    · exact truePriceCertificate9_3
    · exact truePriceCertificate10_1
    · exact truePriceCertificate10_2
    · exact truePriceCertificate10_3
    · exact truePriceCertificate11_1
    · exact truePriceCertificate11_2
    · exact truePriceCertificate11_3
    · exact truePriceCertificate12_1
    · exact truePriceCertificate12_2
    · exact truePriceCertificate12_3
    · exact truePriceCertificate13_1
    · exact truePriceCertificate13_2
    · exact truePriceCertificate13_3
    · exact truePriceCertificate14_1
    · exact truePriceCertificate14_2
    · exact truePriceCertificate14_3
end Wick

open Finset
namespace Wick
def trueLowGainReceiptsPage3p0 : Array (ℤ × ℤ × ℤ) := #[(32,51843340,50771974592190317536220109845788),(33,52178772,48493799809318515276258555913350),(33,52512061,46321653945904566376847665830723),(33,52843248,44250343865379341382598198215940),(34,53172373,42274955900043861023842562837355),(34,53499473,40390979991575035337437171753086),(34,53824585,38593685795612286519271009864894),(34,54147745,36879039681194090377821338699957),(35,54468988,35243068526146662094332841943372),(35,54788347,33682000302778024697067308756975),(35,55105856,32192374305716420748934834013442),(35,55421546,30770544236300903140134091799229),(35,55735447,29413408689351954470259240843166),(36,56047591,28117904235906756148462276493016),(36,56358005,26881117477937166614554442621185),(36,56666720,25700381125066838777727760932939)]
def trueLowGainReceiptsPage3p1 : Array (ℤ × ℤ × ℤ) := #[(36,56973761,24572864259632741541821656306292),(36,57279157,23496171067895001468631350174088),(36,57582933,22467925932135815194941143164365),(37,57885115,21485867685425886310380460944540),(37,58185728,20547927938884479732590027832923),(37,58484795,19651900940804182456494103985558),(37,58782341,18795925407563076071415374856755),(37,59078388,17978149426368120509020257342455),(37,59372959,17196813090028061563391393427202),(37,59666076,16450240059006066718424203807659),(37,59957760,15736893515116092148699962641558),(37,60248032,15055132865736457436794973888046),(37,60536912,14403572601142681502475247735108),(37,60824420,13780836043826387888120155938631),(37,61110575,13185609323523554926027518847554),(37,61395397,12616691125959266264295404827221)]
def trueLowGainReceiptsPage3p2 : Array (ℤ × ℤ × ℤ) := #[(37,61678903,12072790768207291278765928453158),(37,61961113,11552823720235144389819296141916),(37,62242042,11055708441684545859708770786368),(36,62521710,10580412344556093358398820941204),(36,62800132,10125992321066727460472794983848),(36,63077325,9691431149882068884037181852718),(36,63353305,9275876516430249845117449404677),(36,63628088,8878475351218987012014478707636),(35,63901690,8498415575748389807499886544109),(35,64174125,8134953253678953150363057866959),(35,64445408,7787285045334517491149000358482),(35,64715554,7454738752764167491977992555788),(34,64984578,7136640670175536645701899219709),(34,65252492,6832349655409733698400178414769),(34,65519310,6541277287254815456733221760577),(33,65785047,6262788387014201020371215184408)]
def trueLowGainReceiptsPage3p3 : Array (ℤ × ℤ × ℤ) := #[(33,66049714,5996350595843398983400092590712),(32,66313325,5741431617167273716855559366751),(31,66575892,5497523054499931463801378685772),(31,66837428,5264139090750819426344678127428),(30,67097944,5040836152409913809338703461886),(29,67357453,4827131936898892577072777583972),(29,67615966,4622624549498196027841849458847),(28,67873494,4426910112458159955351939113378),(27,68130049,4239603588258991825178512326463),(25,68385641,4060352507594025426568946839873),(24,68640282,3888773371037151426754441041592),(22,68893981,3724547048782418268667352430134),(20,69146749,3567352385225337557639567836987),(18,69398597,3416883245321737916362388811331),(14,69649535,3272859011333135249846491700919),(0,69899571,3134974845278477702596706853316)]
def trueLowGainReceiptsPage4p0 : Array (ℤ × ℤ × ℤ) := #[(46,66865409,7445899463704003068567907424036),(46,67235159,7001165248295360975220675971157),(47,67602887,6583390446519687794536060223523),(48,67968625,6190909606269431991911741146259),(48,68332406,5822162542121091648238103459519),(49,68694261,5475687740449789863391189893413),(49,69054219,5150115905945774136707056694844),(50,69412311,4844163669959281470316794381252),(51,69768565,4556628403264886167871794765982),(51,70123009,4286382776463213515617705352254),(52,70475670,4032370044956178363195284885165),(52,70826576,3793599070412858316346325872137),(53,71175751,3569141041299659104590400587351),(53,71523222,3358124469368286084245503120092),(54,71869013,3159732159513720677409047685867),(54,72213148,2973197538509456002610347079360)]
def trueLowGainReceiptsPage4p1 : Array (ℤ × ℤ × ℤ) := #[(54,72555650,2797801485122075988101084538096),(55,72896544,2632869210150853941765542326823),(55,73235851,2477767679437051559190794169860),(56,73573593,2331893893020582594000622230845),(56,73909792,2194708581476501886953865611387),(56,74244468,2065679029621571916402134875342),(57,74577642,1944313880679983560382837739839),(57,74909335,1830152055424323226009728207634),(57,75239565,1722760600404796364821546755070),(57,75568352,1621732973293977381598594827722),(58,75895715,1526687439893206086099290570581),(58,76221672,1437265528052820152359980592494),(58,76546241,1353130562933735566986186899387),(58,76869440,1273966317921715515887513249134),(58,77191285,1199475781912925606517475590123),(59,77511794,1129379926074636260882574064475)]
def trueLowGainReceiptsPage4p2 : Array (ℤ × ℤ × ℤ) := #[(59,77830983,1063416565576902796203884855159),(59,78148869,1001339460511420000433416167470),(59,78465466,942917207002474427977514888498),(59,78780791,887932339279946107148330027955),(59,79094860,836180509317790909053113203831),(59,79407686,787469700974612134704732485427),(59,79719284,741616593263188276186614809851),(59,80029669,698457360422915358075794719911),(59,80338855,657829541179726658773838721631),(58,80646856,619583238532966420800588763898),(58,80953685,583577551405080570475483511613),(58,81259356,549679965075201907645774970465),(58,81563880,517765964181574703642936871915),(57,81867272,487718408092103433982836193620),(57,82169544,459427175991906950651119571484),(57,82470708,432788713167796053301759658757)]
def trueLowGainReceiptsPage4p3 : Array (ℤ × ℤ × ℤ) := #[(56,82770777,407705629606662237817133318411),(56,83069761,384086347825603894985894850080),(55,83367673,361844723002881191315971202361),(54,83664524,340899739675955896986601058266),(53,83960326,321175189608640093827098767425),(53,84255089,302599399718434992918049434851),(52,84548825,285104919683761589315392043513),(50,84841544,268628332151463427206568480426),(49,85133256,253109955047281838074284284095),(48,85423972,238492729372510254350612760430),(46,85713702,224725700778899624521690930151),(44,86002456,211758198568600125119472157541),(41,86290243,199543454621146875390016296426),(37,86577075,188037453389683770048723788787),(31,86862958,177198787823224558689374274526),(0,87147905,166988478770204141141070425827)]
def trueLowGainReceiptsPage5p0 : Array (ℤ × ℤ × ℤ) := #[(4,75808487,2331342171148793722604384918192),(35,76298319,2129203800221947564992985903886),(40,76785027,1944743653405954893323708085723),(44,77268669,1776412505323708749006933586684),(47,77749303,1622771794348665387291690243436),(50,78226984,1482537602029719031300699411195),(52,78701765,1354517214317068549105539427748),(54,79173700,1237645930855597180852500921815),(56,79642838,1130934165699464990548867804750),(57,80109228,1033498531089074794677365107163),(59,80572919,944517491212079940161964606932),(60,81033957,863257607694834424697178074333),(62,81492387,789036537443239282520424470591),(63,81948252,721244995440559984632804334354),(64,82401595,659315962799373589387780928711),(66,82852457,602742986638598744177938031097)]
def trueLowGainReceiptsPage5p1 : Array (ℤ × ℤ × ℤ) := #[(67,83300880,551054648392878722499572231434),(68,83746901,503829814126895345450668045809),(69,84190560,460676344559787059498376939098),(70,84631892,421243884900438598901925000327),(71,85070935,385206095013933950376465802758),(72,85507724,352271385986429850363180884355),(73,85942293,322168051392897123554216584123),(73,86374676,294653316922751773661121411734),(74,86804905,269500882553114389068984352958),(75,87233012,246508525217433525093012172001),(76,87659028,225487703090021323603805195103),(77,88082984,206269893096585772389974407762),(77,88504910,188697957548127909013608821527),(78,88924833,172631424768690234741439234826),(79,89342782,157939276180250030240260800947),(79,89758786,144504374304263882892041624543)]
def trueLowGainReceiptsPage5p2 : Array (ℤ × ℤ × ℤ) := #[(80,90172870,132217447415746397059462620486),(80,90585061,120980796201583615611920780102),(81,90995386,110703242133233702653447909501),(81,91403868,101303277344282506382242578983),(82,91810533,92704806942212787894295936764),(82,92215405,84839801370232404076993771454),(82,92618506,77644740356700972640072187152),(83,93019861,71062827053075347909726554302),(83,93419492,65041023605634332244459942226),(83,93817420,59531898440603399495875745441),(83,94213668,54491154227171108587722932963),(83,94608256,49879171564092508749612324768),(83,95001205,45658942815441923792856909273),(83,95392535,41797367918185251186956029216),(83,95782267,38263518649383459754129688059),(83,96170419,35029736192962984132518689223)]
def trueLowGainReceiptsPage5p3 : Array (ℤ × ℤ × ℤ) := #[(83,96557011,32070169385797494256158562495),(83,96942061,29361698649587571512758511963),(82,97325588,26882712141604451281743271866),(82,97707610,24613880137525968692805792192),(81,98088143,22537132650234882439204572669),(80,98467207,20636303334403865143309143994),(79,98844816,18896280493997758233727239386),(78,99220988,17303542577867926580112201680),(77,99595740,15845447623213992928266750838),(75,99969086,14510684599474057304545119801),(73,100341044,13288675782987787435289397424),(70,100711628,12169957543422835616407837221),(67,101080853,11145677524842094676674212897),(62,101448734,10207916256523100347974310515),(54,101815287,9349264201653793182742788140),(0,102180524,8563092898218254304066122646)]
def trueLowGainReceiptsPage6p0 : Array (ℤ × ℤ × ℤ) := #[(9,90284951,143745178550850902190290728535),(51,90743333,130208890081676074810830527920),(58,91199411,117952835106105120347963975032),(62,91653219,106856122201798496814921779982),(66,92104792,96808081217675635515026228182),(69,92554161,87708754490373973572755846360),(71,93001360,79468736380559205450258928222),(74,93446418,72005885864049175569029690637),(76,93889366,65247061950584929612340745913),(78,94330235,59125273835564333299833658202),(80,94769052,53579985862995338979229498248),(81,95205847,48557041755948291374346862662),(83,95640648,44006826008666315333404173747),(85,96073480,39884493705323769682830030125),(86,96504371,36149919258840273539422115325),(88,96933347,32766206609156871879156671090)]
def trueLowGainReceiptsPage6p1 : Array (ℤ × ℤ × ℤ) := #[(89,97360433,29700487889546742566292907702),(90,97785653,26922640396743817252066036662),(91,98209032,24405427194713382554352317157),(93,98630594,22124471768074602570490569996),(94,99050362,20057425982524486048477969279),(95,99468358,18184081544881799359223366812),(96,99884605,16486348548199992003376900389),(97,100299125,14947581806283800309580133326),(98,100711939,13552950002230918201281357479),(99,101123067,12288850912132566417928666456),(100,101532531,11142979857326881234446636940),(101,101940349,10104321407795161953974811293),(102,102346543,9162770420526189043046355865),(102,102751132,8309184787687275346322944841),(103,103154133,7535379159966772033706652913),(104,103555566,6833817148703857847107842568)]
def trueLowGainReceiptsPage6p2 : Array (ℤ × ℤ × ℤ) := #[(105,103955449,6197781318307350789079596246),(105,104353799,5621108307928932379021801182),(106,104750635,5098220406348185307018507280),(107,105145973,4624122618692032212977900852),(107,105539830,4194230575729290800145015551),(108,105932223,3804395504759162027953820823),(108,106323167,3450901445590998222254930058),(109,106712679,3130325414677754721339204656),(109,107100775,2839615951158833613972420737),(109,107487470,2575971742073908944613968681),(110,107872778,2336856916046861731150488632),(110,108256715,2119999950143601437562957481),(110,108639295,1923315233015273338377049324),(110,109020533,1744914527501702345129624877),(110,109400442,1583106358375952607950005447),(110,109779036,1436331930105540860064778163)]
def trueLowGainReceiptsPage6p3 : Array (ℤ × ℤ × ℤ) := #[(110,110156329,1303201225060015611124066872),(110,110532334,1182437797421424751341111702),(109,110907065,1072885771491127854120977244),(109,111280533,973509549074069108548276314),(108,111652753,883354501563003767951190722),(107,112023735,801569390379621077935740847),(106,112393493,727372234552962907445389489),(105,112762039,660054835034881059957649630),(104,113129384,598982625476263404363663651),(102,113495540,543572612113929134231751490),(100,113860519,493296748151734719252990966),(97,114224331,447681861843883007284594988),(93,114586988,406291630729639079812096758),(87,114948501,368736877838196886230159219),(78,115308881,334660024973444018106965411),(0,115668138,303737147709656057665657499)]
def trueLowGainReceiptsPage7p0 : Array (ℤ × ℤ × ℤ) := #[(19,103406278,7715500755622435334017247397),(70,103842173,6936957612185275355661637673),(77,104276245,6237193253741334708833258105),(83,104708518,5608211133611650879206004187),(87,105139014,5042848310858181509150644902),(90,105567754,4534613729984472884457811475),(93,105994760,4077734714878258323151327656),(96,106420053,3667006445124041065356810117),(98,106843653,3297766094461301119028545484),(100,107265580,2965787122670305420766374821),(102,107685854,2667309942608973880276262212),(104,108104494,2398944319618665560176109585),(106,108521519,2157652459863388346588126680),(108,108936947,1940680011876482608949018759),(110,109350798,1745576794377637692317318551),(111,109763088,1570132776763584204024987111)]
def trueLowGainReceiptsPage7p1 : Array (ℤ × ℤ × ℤ) := #[(113,110173835,1412367326291992756240873450),(114,110583057,1270484354221255602051318818),(116,110990769,1142885787863013047481497583),(117,111396990,1028129954121265766076683058),(118,111801734,924921155209125806608205507),(120,112205019,832097860231434364267908437),(121,112606859,748606545469122299037955203),(122,113007271,673509709785261923227533716),(123,113406268,605961412902010364991693838),(125,113803867,545203256899350219566823304),(126,114200081,490547235774139963453190528),(127,114594926,441380997838248023183688179),(128,114988415,397151965996715485062846658),(129,115380562,357364650406419573366231629),(130,115771380,321569467710093258821303542),(130,116160884,289366260753880773099430217)]
def trueLowGainReceiptsPage7p2 : Array (ℤ × ℤ × ℤ) := #[(131,116549086,260393841409731670027817511),(132,116935999,234328322159078078730031189),(133,117321636,210875772495657712258506675),(134,117706010,189774536135204298520448177),(134,118089133,170788419139553689403199428),(135,118471017,153705595045814153278737969),(136,118851673,138333788085814016254906347),(136,119231115,124501833603945523343799865),(137,119609352,112055194867260057862424837),(137,119986398,100854874345049799410127682),(137,120362262,90776201977914065362355488),(138,120736956,81705991906342977003803354),(138,121110491,73543473844553024518419833),(138,121482877,66197657287559989842930369),(138,121854126,59586912932623210936687712),(138,122224247,53637129884073084390474288)]
def trueLowGainReceiptsPage7p3 : Array (ℤ × ℤ × ℤ) := #[(138,122593250,48282319587132534573713860),(138,122961146,43462886187076927662479101),(138,123327944,39125365342759465675923343),(137,123693655,35221208928142233906884805),(137,124058288,31707184038771857302528401),(136,124421852,28544246251832759033573483),(135,124784357,25697361373734302947247334),(134,125145812,23134713881899682297959130),(132,125506226,20827971111881847038345566),(130,125865607,18751540073252558904860611),(128,126223966,16882456049708360699947752),(125,126581310,15199862085015438145006296),(121,126937648,13685181640122276250668346),(115,127292989,12321634006930084273703714),(105,127647340,11094118585253696740964366),(0,128000711,9989083130652609087490693)]
def trueLowGainReceiptsPage8p0 : Array (ℤ × ℤ × ℤ) := #[(29,115485424,372548667727066336717493698),(90,115904107,332683139480041900123308442),(99,116321283,297092383490554685218208840),(105,116736968,265314949235097247252940128),(109,117151178,236942463197614896511349853),(113,117563928,211610179749255994109152659),(116,117975235,188990172623754161879521363),(119,118385113,168792213473070511885927203),(122,118793576,150757050049083477141423834),(124,119200640,134651572043105799681006112),(127,119606318,120269449405273446038567787),(129,120010625,107426352877174089234062749),(131,120413575,95956523979745308735585843),(133,120815180,85713233913298928789198200),(135,121215456,76565385251322493894146635),(137,121614413,68395078500845288303629021)]
def trueLowGainReceiptsPage8p1 : Array (ℤ × ℤ × ℤ) := #[(138,122012066,61098170288706442027713255),(140,122408427,54580699478499687090892619),(142,122803509,48759480090997249720255685),(143,123197325,43560178429546489602863377),(145,123589885,38915931343803480784581230),(146,123981202,34767538673935839100534268),(147,124371288,31062094642380549769882625),(149,124760154,27752007038618755011657416),(150,125147812,24795134397234046661099086),(151,125534273,22153813801276333616514835),(153,125919548,19794160416087684077554236),(154,126303647,17686169354543534964091240),(155,126686582,15803021700706095511818329),(156,127068363,14120586940593974530851769),(157,127449001,12617544171627312587927359),(158,127828505,11274647907059750899195047)]
def trueLowGainReceiptsPage8p2 : Array (ℤ × ℤ × ℤ) := #[(159,128206885,10074854392890492088853953),(160,128584152,9002927790585540553665724),(161,128960316,8045157521560530571321271),(162,129335385,7189401019136457778918546),(163,129709370,6424802833518392085872379),(163,130082280,5741593514193107689706522),(164,130454124,5131120321897875099390906),(165,130824910,4585647340624856076411148),(165,131194649,4098211838487160579051844),(166,131563349,3662646746119913969199186),(167,131931019,3273438049650485091876124),(167,132297666,2925622487836700523567665),(167,132663300,2614813732289495518984340),(168,133027930,2337050778283318405004933),(168,133391562,2088824979122167727628041),(168,133754206,1866998840103660472634700)]
def trueLowGainReceiptsPage8p3 : Array (ℤ × ℤ × ℤ) := #[(168,134115870,1668747980650598185745972),(168,134476561,1491570408319299409600309),(168,134836287,1333228698251220575882465),(167,135195056,1191708554370087249229811),(167,135552875,1065225519595577886311229),(166,135909752,952183739515999908034101),(165,136265695,851146413963956269017819),(164,136620710,760840636024121117640184),(162,136974805,680127965268856742754034),(160,137327987,607983366428379757625695),(158,137680263,543500753093842811309472),(155,138031640,485861646627493599376288),(150,138382125,434340872027392570425215),(144,138731724,388289812677854896925593),(133,139080445,347124395632354562978881),(0,139428293,310327119379737506143312)]
def trueLowGainReceiptsPage9p0 : Array (ℤ × ℤ × ℤ) := #[(34,126731818,16545384421787342117854815),(112,127136714,14682784544026333662681791),(122,127540324,13030130854486985568253632),(128,127942661,11563725974943294226824105),(133,128343736,10262552179482434446115935),(137,128743562,9107966244956525413293024),(141,129142151,8083432238539377665015057),(144,129539512,7174281924028527421659969),(147,129935659,6367503954876032507101070),(150,130330602,5651556323910124406477099),(152,130724351,5016200010902920805111670),(155,131116918,4452351995235185751520792),(157,131508313,3951954128376014099267771),(159,131898546,3507857786900631351779753),(161,132287629,3113708660651613520794017),(163,132675570,2763905116508712541292813)]
def trueLowGainReceiptsPage9p1 : Array (ℤ × ℤ × ℤ) := #[(165,133062381,2453441342962853923402894),(167,133448070,2177888058907365118302921),(169,133832648,1933315196316242136651101),(170,134216124,1716235656119362721538135),(172,134598507,1523555416007424494608587),(174,134979807,1352528959951958285510769),(175,135360033,1200720177524421996832445),(177,135739194,1065967274711124420861148),(178,136117298,946351990142926778213445),(179,136494356,840172012104762211699053),(181,136870374,745916695270820960111230),(182,137245362,662245459476653944375892),(183,137619329,587966322656347928485028),(185,137992282,522028213381366029969045),(186,138364230,463491548280351039331701),(187,138735181,411524721227637302975318)]
def trueLowGainReceiptsPage9p2 : Array (ℤ × ℤ × ℤ) := #[(188,139105142,365389638979217526721990),(189,139474122,324431233115287379427526),(190,139842129,288068088561655277258118),(191,140209170,255784154747978257911001),(192,140575252,227121406917798642709560),(193,140940383,201673284271431837868041),(194,141304571,179078930506372374879789),(195,141667823,159018026911867327504703),(195,142030146,141206252824414173639179),(196,142391546,125391223832668530305074),(197,142752032,111348473767183430585253),(197,143111610,98880028898495123418200),(198,143470287,87808864853432553118868),(198,143828069,77978264435829715165908),(198,144184963,69249098178776828196443),(199,144540976,61497858671680917109838)]
def trueLowGainReceiptsPage9p3 : Array (ℤ × ℤ × ℤ) := #[(199,144896114,54614896700037603839336),(199,145250384,48502871050369901361661),(199,145603792,43075361916777021892179),(198,145956345,38255644148382834680868),(198,146308048,33975602497139089693713),(197,146658907,30174759457198347861560),(196,147008929,26799422269477983732150),(195,147358120,23801917799660431594643),(193,147706485,21139839436460607147583),(191,148054030,18775776158876684801193),(189,148400762,16676268505995697474494),(185,148746685,14811689490836462079555),(181,149091806,13155731369817039976879),(174,149436129,11685035821550904528801),(162,149779661,10378860902341599397842),(0,150122407,9218789541686921192050)]
def trueLowGainReceiptsPage10p0 : Array (ℤ × ℤ × ℤ) := #[(43,137293602,686497317415830255136608),(135,137687086,605697053859766515369311),(146,138079450,534415625267257995984305),(153,138470702,471530542179341373001894),(158,138860851,416051822949264654769438),(163,139249907,367106319587923914102606),(166,139637879,323923948132354969342252),(170,140024776,285825479223754018653479),(173,140410608,252211820223002391267108),(176,140795382,222554545482191459706240),(179,141179107,196387560261249847410426),(181,141561792,173299727550580450441786),(184,141943445,152928391137253713608686),(186,142324075,134953643444327460251563),(188,142703690,119093293828780181174121),(191,143082297,105098406835698799709223)]
def trueLowGainReceiptsPage10p1 : Array (ℤ × ℤ × ℤ) := #[(193,143459905,92749381783673948077832),(195,143836522,81852494390861947130829),(197,144212156,72236840927873752158043),(198,144586813,63751653870037707268393),(200,144960503,56263919082865860813583),(202,145333231,49656289898459184981782),(204,145705006,43825234271797951408802),(205,146075835,38679412423045507153274),(207,146445724,34138235997846157350670),(209,146814682,30130602254430183581419),(210,147182715,26593776484383155824657),(211,147549830,23472407530863769839124),(213,147916034,20717656238832480699667),(214,148281333,18286429854738926527575),(216,148645735,16140704106173284500521),(217,149009245,14246928368703549162300)]
def trueLowGainReceiptsPage10p2 : Array (ℤ × ℤ × ℤ) := #[(218,149371871,12575497066357800017010),(219,149733619,11100286442583765593754),(220,150094494,9798244575024097478733),(222,150454505,8649029202933058701743),(223,150813656,7634690176850565186440),(224,151171953,6739386881441377590445),(224,151529403,5949140548874334917358),(225,151886013,5251615026276152220206),(226,152241786,4635924135475748889729),(227,152596731,4092460408434420034029),(228,152950851,3612745331210947834154),(228,153304154,3189296132031495733480),(229,153656644,2815509205368436848912),(229,154008328,2485556361118972549587),(230,154359210,2194293939488586157624),(230,154709297,1937182160605678908880)]
def trueLowGainReceiptsPage10p3 : Array (ℤ × ℤ × ℤ) := #[(230,155058593,1710214408368400400533),(230,155407104,1509854363945533326685),(230,155754835,1332980864968033164170),(230,156101792,1176839110313962367084),(230,156447979,1038997606893852275172),(229,156793402,917310252392165131534),(228,157138065,809882763215565569837),(227,157481974,715043126776321519805),(225,157825134,631315485859265142058),(223,158167549,557397158763730177748),(221,158509225,492138248156695600345),(217,158850165,434523751863855842325),(212,159190376,383657688050154825113),(205,159529861,338749180530886496246),(192,159868625,299100078179668963572),(0,160206673,264094097088547616047)]
def trueLowGainReceiptsPage11p0 : Array (ℤ × ℤ × ℤ) := #[(54,147279886,26919359978506095865830),(160,147663694,23623110226154811198916),(171,148046508,20730841108390316477506),(179,148428334,18192857333619531124745),(184,148809181,15965797972442263187067),(189,149189055,14011598534760631854281),(193,149567965,12296703258262374234950),(197,149945917,10791875473909602768041),(200,150322918,9471287106137444591424),(203,150698977,8312401856160839406911),(206,151074100,7295433534612971220415),(209,151448293,6402939138521726465125),(212,151821564,5619718755868011118428),(214,152193920,4932344189120997238130),(217,152565367,4329097322486908548856),(219,152935911,3799689644827566575793)]
def trueLowGainReceiptsPage11p1 : Array (ℤ × ℤ × ℤ) := #[(221,153305560,3335049798386890873759),(223,153674320,2927272961266483719953),(226,154042197,2569374718698254883401),(228,154409198,2255260009307364471031),(229,154775329,1979576713464915877927),(231,155140595,1737605790297601701881),(233,155505003,1525234526934869120876),(235,155868560,1338828985792270342075),(237,156231270,1175217623892457803584),(238,156593141,1031615397607127053140),(240,156954177,905566404684084266896),(242,157314384,794930277258560827616),(243,157673769,697815566118572652826),(245,158032336,612571486642590129074),(246,158390092,537748258478283037144),(247,158747041,472067411263808013690)]
def trueLowGainReceiptsPage11p2 : Array (ℤ × ℤ × ℤ) := #[(249,159103189,414414612715699509926),(250,159458543,363805105366100525354),(251,159813105,319379341197112228713),(253,160166883,280382419211923685514),(254,160519882,246148560315976639229),(255,160872105,216097468620661249440),(256,161223560,189716256614629934405),(257,161574249,166557250534029635268),(258,161924180,146227235200336293457),(259,162273355,128379415892131203665),(259,162621781,112711488077671368496),(260,162969462,98956266253119305216),(261,163316403,86880508765577059502),(261,163662608,76279350491940875884),(262,164008083,66972086700658428500),(262,164352831,58801199610864148882)]
def trueLowGainReceiptsPage11p3 : Array (ℤ × ℤ × ℤ) := #[(263,164696858,51627451909005976887),(263,165040167,45329297237361152805),(263,165382764,39799964118827276817),(263,165724653,34945273490115128391),(262,166065838,30683121987832583383),(262,166406323,26940934708438634823),(261,166746113,23655350866045774687),(260,167085212,20770712348242291953),(258,167423624,18237919577946395023),(256,167761354,16014168885719646440),(253,168098405,14061620199030956614),(250,168434782,12347237816705061664),(245,168770488,10841999219838172655),(237,169105527,9520301695694161846),(224,169439905,8359823343666730512),(0,169773623,7340830873516569447)]
def trueLowGainReceiptsPage12p0 : Array (ℤ × ℤ × ℤ) := #[(82,156773816,1006302090653530903158),(185,157149262,878626466791905843162),(197,157523814,767158553067179706574),(205,157897477,669839697275714879496),(211,158270258,584872881170093855193),(216,158642163,510689460713008571478),(221,159013198,445920120299617123646),(225,159383369,389371013267996053198),(228,159752683,339995510056030784046),(232,160121144,296884402091489538612),(235,160488760,259242481200496098526),(238,160855536,226375539544721937246),(241,161221477,197677544491984748560),(243,161586590,172619414773367891691),(246,161950879,150739256581387243961),(248,162314351,131634321235194223912)]
def trueLowGainReceiptsPage12p1 : Array (ℤ × ℤ × ℤ) := #[(251,162677011,114951487757473605181),(253,163038864,100383968943583766144),(255,163399915,87663417979365451582),(257,163760171,76555547276749325169),(259,164119636,66855805585371474898),(261,164478315,58385600164965142243),(263,164836214,50988998948730101234),(265,165193337,44530028160463165139),(267,165549690,38889454096094245898),(269,165905278,33963679874833660004),(271,166260105,29662080801061326155),(272,166614176,25905527325486283145),(274,166967497,22624926272821403303),(276,167320072,19759947631368869313),(277,167671905,17257912238304490072),(279,168023001,15072878553097327775)]
def trueLowGainReceiptsPage12p2 : Array (ℤ × ℤ × ℤ) := #[(280,168373365,13164557485168480534),(282,168723002,11497941256099611464),(283,169071916,10042402589584658793),(284,169420111,8771196949957799914),(286,169767592,7660969950000054700),(287,170114363,6691327505713058461),(288,170460429,5844460337285326904),(289,170805793,5104835786455154694),(290,171150461,4458831099388852403),(291,171494436,3894608283663828523),(292,171837723,3401809847024936515),(293,172180325,2971390562253492048),(293,172522246,2595451286463390277),(294,172863492,2267093471417115984),(295,173204065,1980292535366782594),(295,173543969,1729793594522328473)]
def trueLowGainReceiptsPage12p3 : Array (ℤ × ℤ × ℤ) := #[(296,173883210,1510987543135926532),(296,174221789,1319868872234840232),(296,174559712,1152932711984548621),(296,174896982,1007118063579673265),(295,175233603,879751534360005149),(295,175569579,768498247663820447),(294,175904912,671318942822976715),(293,176239608,586434794591126712),(291,176573669,512285460095058246),(289,176907100,447514828554174914),(287,177239903,390936222900998131),(283,177572083,341513164861902356),(278,177903642,298340369111245532),(270,178234585,260627120050005401),(256,178564914,227682776095302241),(0,178894633,198904852283592092)]
def trueLowGainReceiptsPage13p0 : Array (ℤ × ℤ × ℤ) := #[(96,165840348,36105389690423125923),(212,166208459,31374614889258369338),(225,166575756,27263965481637573450),(233,166942245,23692116321963427897),(239,167307932,20588412785623430810),(245,167672821,17891401299125495672),(249,168036917,15547895490384302849),(254,168400226,13511480448151789402),(257,168762753,11741897780882624346),(261,169124503,10204169305861283351),(264,169485481,8867870018110551791),(267,169845692,7706666625388928125),(270,170205140,6697577179481206679),(273,170563831,5820666885694312498),(276,170921769,5058614691630513830),(278,171278959,4396353393291557105)]
def trueLowGainReceiptsPage13p1 : Array (ℤ × ℤ × ℤ) := #[(281,171635406,3820841460723894414),(283,171991114,3320696462290930540),(286,172346088,2886044667807969113),(288,172700332,2508306470471784340),(290,173053852,2180018254128286102),(292,173406650,1894719575286895784),(294,173758732,1646771496073382524),(296,174110102,1431282296213542521),(298,174460765,1244001171502385683),(300,174810724,1081230082226782032),(302,175159984,939767852009351656),(304,175508548,816820252983274167),(306,175856422,709963182643706874),(307,176203609,617090063486924308),(309,176550114,536370195039429941),(311,176895940,466210882489138817)]
def trueLowGainReceiptsPage13p2 : Array (ℤ × ℤ × ℤ) := #[(312,177241090,405233321682961616),(314,177585571,352233919301285353),(315,177929384,306168473194077919),(317,178272534,266129484415550110),(318,178615025,231327398798678086),(319,178956860,201078668904751738),(320,179298044,174786582261038776),(322,179638579,151933423402705784),(323,179978471,132069235296919798),(324,180317721,114802526071098006),(325,180656335,99794348700022977),(326,180994315,86748804630245532),(327,181331665,75409155327268758),(327,181668389,65552256673808580),(328,182004490,56983949028340240),(329,182339971,49536127562383657)]
def trueLowGainReceiptsPage13p3 : Array (ℤ × ℤ × ℤ) := #[(329,182674836,43062029866678515),(329,183009088,37434312337974881),(330,183342731,32542289692309140),(330,183675768,28289649804455524),(329,184008202,24593001915564490),(329,184340037,21379539399579240),(328,184671275,18586086741515546),(327,185001921,16157730343530302),(325,185331976,14046739462452247),(323,185661445,12211578061996281),(320,185990330,10616281868676928),(317,186318635,9229449639016295),(311,186646362,8023832526142715),(303,186973514,6975744800529904),(289,187300095,6064574137209319),(0,187626108,5272472578347976)]
def trueLowGainReceiptsPage14p0 : Array (ℤ × ℤ × ℤ) := #[(116,174531485,1250024285759472324),(239,174893080,1081349450452490979),(253,175253929,935439538995001223),(261,175614037,809227646876859794),(268,175973408,700047786063214785),(274,176332046,605605680384938731),(279,176689957,523908897705336853),(283,177047144,453235072950258671),(287,177403611,392099627187589020),(291,177759364,339211990879238739),(294,178114407,293461468747245849),(297,178468743,253882500573849742),(300,178822377,219644088045876645),(303,179175313,190024529236083837),(306,179527555,164399887765979998),(309,179879107,142232342471662714)]
def trueLowGainReceiptsPage14p1 : Array (ℤ × ℤ × ℤ) := #[(312,180229974,123054318998241384),(314,180580159,106463392248267107),(317,180929666,92109695859527561),(319,181278499,79692102666159907),(321,181626662,68949073300886391),(324,181974160,59654485521006229),(326,182320995,51613415699645062),(328,182667171,44656386329673761),(330,183012692,38637527078063875),(332,183357563,33430009236722484),(334,183701786,28924669243276466),(336,184045365,25026686189723818),(338,184388304,21654076105097147),(340,184730606,18736161590210614),(341,185072276,16211489189079679),(343,185413315,14027161937628022)]
def trueLowGainReceiptsPage14p2 : Array (ℤ × ℤ × ℤ) := #[(345,185753729,12137185354263204),(346,186093519,10501968939375717),(348,186432691,9087122011807042),(349,186771246,7862908289290036),(351,187109189,6803690705914679),(352,187446523,5887176898409651),(354,187783251,5094177471786996),(355,188119376,4408006168708770),(356,188454901,3814299046723948),(357,188789830,3300578245293159),(358,189124166,2856053874312055),(359,189457912,2471423261173615),(360,189791072,2138596706435623),(361,190123647,1850610357906890),(362,190455642,1601408301367568),(362,190787058,1385777361746050)]
def trueLowGainReceiptsPage14p3 : Array (ℤ × ℤ × ℤ) := #[(363,191117901,1199188510860204),(363,191448171,1037725288336229),(364,191777873,898010835282000),(364,192107009,777108496091495),(364,192435581,672490180703273),(363,192763594,581957277797375),(362,193091050,503617052656726),(361,193417951,435825104276681),(360,193744301,377159353886290),(358,194070102,326393602751067),(355,194395356,282461448820963),(351,194720068,244444801206234),(346,195044239,211545206708882),(338,195367872,183075244552249),(323,195690970,158437665846400),(0,196013535,137115943501596)]
def trueLowGainReceipts : ℕ → Array (ℤ × ℤ × ℤ)
 | 3 => trueLowGainReceiptsPage3p0 ++ trueLowGainReceiptsPage3p1 ++ trueLowGainReceiptsPage3p2 ++ trueLowGainReceiptsPage3p3
 | 4 => trueLowGainReceiptsPage4p0 ++ trueLowGainReceiptsPage4p1 ++ trueLowGainReceiptsPage4p2 ++ trueLowGainReceiptsPage4p3
 | 5 => trueLowGainReceiptsPage5p0 ++ trueLowGainReceiptsPage5p1 ++ trueLowGainReceiptsPage5p2 ++ trueLowGainReceiptsPage5p3
 | 6 => trueLowGainReceiptsPage6p0 ++ trueLowGainReceiptsPage6p1 ++ trueLowGainReceiptsPage6p2 ++ trueLowGainReceiptsPage6p3
 | 7 => trueLowGainReceiptsPage7p0 ++ trueLowGainReceiptsPage7p1 ++ trueLowGainReceiptsPage7p2 ++ trueLowGainReceiptsPage7p3
 | 8 => trueLowGainReceiptsPage8p0 ++ trueLowGainReceiptsPage8p1 ++ trueLowGainReceiptsPage8p2 ++ trueLowGainReceiptsPage8p3
 | 9 => trueLowGainReceiptsPage9p0 ++ trueLowGainReceiptsPage9p1 ++ trueLowGainReceiptsPage9p2 ++ trueLowGainReceiptsPage9p3
 | 10 => trueLowGainReceiptsPage10p0 ++ trueLowGainReceiptsPage10p1 ++ trueLowGainReceiptsPage10p2 ++ trueLowGainReceiptsPage10p3
 | 11 => trueLowGainReceiptsPage11p0 ++ trueLowGainReceiptsPage11p1 ++ trueLowGainReceiptsPage11p2 ++ trueLowGainReceiptsPage11p3
 | 12 => trueLowGainReceiptsPage12p0 ++ trueLowGainReceiptsPage12p1 ++ trueLowGainReceiptsPage12p2 ++ trueLowGainReceiptsPage12p3
 | 13 => trueLowGainReceiptsPage13p0 ++ trueLowGainReceiptsPage13p1 ++ trueLowGainReceiptsPage13p2 ++ trueLowGainReceiptsPage13p3
 | 14 => trueLowGainReceiptsPage14p0 ++ trueLowGainReceiptsPage14p1 ++ trueLowGainReceiptsPage14p2 ++ trueLowGainReceiptsPage14p3
 | _ => #[]
def lowGainJ (k j:ℕ) : ℤ := singleLowCutTicks k + (((singleLowRootTicks k).getD (k-1) 0-singleLowCutTicks k)*(j:ℤ))/64
def lowDistAt (k:ℕ)(i:Fin k)(t:ℤ):ℤ := max 0 (max ((singleLowA k i)-t) (t-(singleLowA k i+1)))
def lowGainGeoOK (k j:ℕ) : Prop :=
 let u:=lowGainJ k j; let v:=lowGainJ k (j+1); let s:=(trueLowGainReceipts k).getD j (0,0,0);let q:=s.1*67108864
 0<u ∧ u≤v ∧ 0≤q ∧ (∀i:Fin k,singleLowA k i+1≤u ∨ v ≤ singleLowA k i) ∧
 q^k≤(∏i:Fin k,lowDistAt k i u) ∧ q^k≤(∏i:Fin k,lowDistAt k i v)
instance(k j:ℕ):Decidable (lowGainGeoOK k j):=by unfold lowGainGeoOK;infer_instance
def lowGainWeightOK (k j:ℕ) : Prop :=
 let s:=(trueLowGainReceipts k).getD j (0,0,0);let d:ℚ:=(s.2.1:ℚ)/16777216;let w:ℚ:=(s.2.2:ℚ)/83076749736557242056487941267521536
 let u:ℚ:=(lowGainJ k j:ℚ)/(singleLowScale:ℚ);let v:ℚ:=(lowGainJ k (j+1):ℚ)/(singleLowScale:ℚ)
 0<d ∧ 0≤w ∧ piQU*v≤d^2 ∧ w≤(v-u)*(fineLoVal (-v)/d)
instance(k j:ℕ):Decidable (lowGainWeightOK k j):=by unfold lowGainWeightOK;infer_instance
end Wick
open Finset
namespace Wick
def trueLowPhysicalArms : ℕ → Array (ℤ × ℤ × ℤ)
 | 3 => #[(0,0,0),(2050,3546,-2046),(0,0,0),(0,0,0)]
 | 4 => #[(0,0,0),(2898,2895,0),(0,0,0),(-2895,2895,-2895),(0,0,0)]
 | 5 => #[(0,0,0),(3315,2406,1267),(0,0,0),(-1264,3894,-3312),(0,0,0),(0,0,0)]
 | 6 => #[(0,0,0),(3549,2046,2050),(0,0,0),(0,4096,-2046),(0,0,0),(-3546,2046,-2046),(0,0,0)]
 | 7 => #[(0,0,0),(3692,1776,2555),(0,0,0),(913,3992,-910),(0,0,0),(-2552,3201,-3201),(0,0,0),(0,0,0)]
 | 8 => #[(0,0,0),(3786,1566,2898),(0,0,0),(1569,3783,0),(0,0,0),(-1566,3783,-2895),(0,0,0),(-3783,1566,-1566),(0,0,0)]
 | 9 => #[(0,0,0),(3850,1399,3139),(0,0,0),(2050,3546,713),(0,0,0),(-710,4032,-2046),(0,0,0),(-3136,2631,-2631),(0,0,0),(0,0,0)]
 | 10 => #[(0,0,0),(3897,1264,3315),(0,0,0),(2409,3312,1267),(0,0,0),(0,4096,-1264),(0,0,0),(-2406,3312,-3312),(0,0,0),(-3894,1264,-1264),(0,0,0)]
 | 11 => #[(0,0,0),(3932,1152,3447),(0,0,0),(2684,3094,1703),(0,0,0),(584,4053,-581),(0,0,0),(-1700,3724,-2681),(0,0,0),(-3444,2213,-2213),(0,0,0),(0,0,0)]
 | 12 => #[(0,0,0),(3958,1059,3549),(0,0,0),(2898,2895,2050),(0,0,0),(1062,3955,0),(0,0,0),(-1059,3955,-2046),(0,0,0),(-2895,2895,-2895),(0,0,0),(-3955,1059,-1059),(0,0,0)]
 | 13 => #[(0,0,0),(3978,979,3628),(0,0,0),(3067,2715,2328),(0,0,0),(1454,3828,495),(0,0,0),(-492,4065,-1451),(0,0,0),(-2325,3369,-3064),(0,0,0),(-3625,1902,-1902),(0,0,0),(0,0,0)]
 | 14 => #[(0,0,0),(3995,910,3692),(0,0,0),(3204,2552,2555),(0,0,0),(1779,3689,913),(0,0,0),(0,4096,-910),(0,0,0),(-1776,3689,-2552),(0,0,0),(-3201,2552,-2552),(0,0,0),(-3992,910,-910),(0,0,0)]
 | _ => #[]
def trueLowFirstSine : ℕ → ℤ
 | 3 => 3546
 | 4 => 2895
 | 5 => 2406
 | 6 => 2046
 | 7 => 1776
 | 8 => 1566
 | 9 => 1399
 | 10 => 1264
 | 11 => 1152
 | 12 => 1059
 | 13 => 979
 | 14 => 910
 | _ => 0
def lowCosineCap (r b:ℚ):Prop := (r=0 ∧ 1≤b) ∨ (r=1/2 ∧ 0≤b) ∨ (r=1 ∧ -1≤b) ∨ (r=3/2 ∧ 0≤b) ∨
 (0≤r ∧ cUpperValid (r*piQL) (r*piQU) ((r*piQL+r*piQU)/2) b)
instance(r b:ℚ):Decidable (lowCosineCap r b):=by unfold lowCosineCap cUpperValid;infer_instance
def lowTrueArmChecks(k j:ℕ):Prop := let a:=(trueLowPhysicalArms k).getD j (0,0,0);let r:ℚ:=(j:ℚ)/k
 let c:ℚ:=(a.1:ℚ)/4096;let s:ℚ:=(a.2.1:ℚ)/4096;let b:ℚ:=(a.2.2:ℚ)/4096;let d:ℚ:=(trueLowFirstSine k:ℚ)/4096
 0 ≤ s ∧ 0<d ∧ -s≤b ∧ lowCosineCap r c ∧ lowCosineCap (r+1/2) (-s) ∧ lowCosineCap ((j+1:ℕ)/ (k:ℚ)) b ∧ lowCosineCap ((1:ℚ)/k+1/2) (-d)
instance(k j:ℕ):Decidable (lowTrueArmChecks k j):=by unfold lowTrueArmChecks;infer_instance
def lowTrueWingPrice(k n j:ℕ):ℤ := let h:=(trueLowWingHeightData k).getD n (0,0,0);let a:=(trueLowPhysicalArms k).getD j (0,0,0)
 let d:=trueLowFirstSine k; let x:=a.2.2*(if 0≤a.2.2 then h.2.2 else h.2.1)*4096
 let y:=(max a.1 0)*h.1*4096-a.2.1*max ((n:ℤ)*128*4096) (h.2.1*d)
 Neg.neg ((-(min x y))/268435456)
end Wick
open Set Complex Real Finset
noncomputable section
namespace Wick
theorem trueLowCosineCap (r b:ℚ)(hr:lowCosineCap r b):Real.cos ((r:ℝ)*π)≤(b:ℝ):=by
 rcases hr with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rp,h⟩
 · simp only [Rat.cast_zero,zero_mul,Real.cos_zero];exact_mod_cast h
 · have e:((1/2:ℚ):ℝ)*π=π/2:=by push_cast;ring
   rw [e,Real.cos_pi_div_two];exact_mod_cast h
 · simp only [Rat.cast_one,one_mul,Real.cos_pi];exact_mod_cast h
 · have e:((3/2:ℚ):ℝ)*π=π+π/2:=by push_cast;ring
   rw [e,Real.cos_add_pi_div_two,Real.sin_pi,neg_zero];exact_mod_cast h
 · have rr:0≤(r:ℝ):=by exact_mod_cast rp
   exact cos_tile_cap _ _ _ _ (by push_cast;exact mul_le_mul_of_nonneg_left arcPi.1 rr)
     (by push_cast;exact mul_le_mul_of_nonneg_left arcPi.2 rr) h.1 h.2
/-- A single signed integer-square-root angle packet drives both prices on the genuine complex ray. -/
theorem signedArmPricesFromTicks {k j:ℕ}[NeZero k](pr:lowTrueArmChecks k j):
 let si:=(trueLowPhysicalArms k).getD j (0,0,0);let r:ℚ:=(j:ℚ)/k
 let c:=(si.1:ℝ)/4096;let s:=(si.2.1:ℝ)/4096;let b:=(si.2.2:ℝ)/4096
 let d:=(trueLowFirstSine k:ℝ)/4096;let α:=(r:ℝ)*π
 0 ≤ s ∧ 0<d ∧ d≤Real.sin (π/(k:ℝ)) ∧ s≤Real.sin α ∧ Real.cos α≤c ∧ max (Real.cos (α+π/(k:ℝ))) (-Real.sin α) ≤ b := by
   let si:=(trueLowPhysicalArms k).getD j (0,0,0);let r:ℚ:=(j:ℚ)/k
   let s:ℚ:=(si.2.1:ℚ)/4096;let b:ℚ:=(si.2.2:ℚ)/4096
   let d:ℚ:=(trueLowFirstSine k:ℚ)/4096;let c:ℚ:=(si.1:ℚ)/4096
   have h:0 ≤ s ∧ 0<d ∧ -s≤b ∧ lowCosineCap r c ∧ lowCosineCap (r+1/2) (-s) ∧ lowCosineCap (((j+1:ℕ):ℚ)/k) b ∧ lowCosineCap ((1:ℚ)/k+1/2) (-d):=pr
   have cv:=trueLowCosineCap _ _ h.2.2.2.1
   have sv:=trueLowCosineCap _ _ h.2.2.2.2.1
   have av:=trueLowCosineCap _ _ h.2.2.2.2.2.1
   have dv:=trueLowCosineCap _ _ h.2.2.2.2.2.2
   have cp: ((r+1/2:ℚ):ℝ)*π=(r:ℝ)*π+π/2:=by push_cast;ring
   have bp: (((j+1:ℕ)/(k:ℚ):ℚ):ℝ)*π=(r:ℝ)*π+π/(k:ℝ):=by dsimp only [r];push_cast;ring
   have dp: (((1:ℚ)/k+1/2:ℚ):ℝ)*π=π/(k:ℝ)+π/2:=by push_cast;ring
   rw [cp,Real.cos_add_pi_div_two] at sv;rw [dp,Real.cos_add_pi_div_two] at dv;rw [bp] at av
   have si0:(s:ℝ)≤ Real.sin ((r:ℝ)*π) :=by push_cast at sv;linarith only [sv]
   have di0:(d:ℝ)≤ Real.sin (π/(k:ℝ)):=by push_cast at dv;linarith only [dv]
   have ne:-(s:ℝ)≤b:=by exact_mod_cast h.2.2.1
   have slab:max (Real.cos ((r:ℝ)*π+π/(k:ℝ))) (-Real.sin ((r:ℝ)*π))≤(b:ℝ):=max_le av ((neg_le_neg si0).trans ne)
   have ss:0≤(s:ℝ):=by exact_mod_cast h.1
   have dd:0<(d:ℝ):=by exact_mod_cast h.2.1
   simpa only [s,d,c,b,si,r,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using And.intro ss (And.intro dd (And.intro di0 (And.intro si0 (And.intro cv slab))))
end Wick
end
namespace Wick
end Wick
open Set Finset Complex Real
noncomputable section
namespace Wick
def singleLowUpperRe (k j:ℕ):ℝ:=(((trueLowWingHeightData k).getD j (0,0,0)).1:ℝ)/256
def singleLowLowerAbs (k j:ℕ):ℝ:=(((trueLowWingHeightData k).getD j (0,0,0)).2.1:ℝ)/256
def singleLowUpperAbs (k j:ℕ):ℝ:=(((trueLowWingHeightData k).getD j (0,0,0)).2.2:ℝ)/256
/-- Uniform rigorous bounds for all points of all 1,632 genuine vertical slabs. -/
theorem allTwelveActualPhysicalVerticalBounds (m j:ℕ)(hm:m≤11)(hj:j<16*(m+3)){z:ℂ}(y:0<z.im)
 (zr:z.re=singleLowRealCut (m+3))(sl:z.im∈Icc ((j:ℝ)/2) (((j:ℝ)+1)/2)):
 let k:=m+3;let W:=windB (gammaRoot k) z
 0 ≤ singleLowLowerAbs k j ∧ 0 ≤ singleLowUpperRe k j ∧ singleLowLowerAbs k j ≤ ‖W‖ ∧
 ‖W‖ ≤ singleLowUpperAbs k j ∧ |W.re| ≤ singleLowUpperRe k j := by
   let k:=m+3;let t:=(trueLowWingHeightData k).getD j (0,0,0)
   let a:ℤ:=(j:ℤ)*536870912;let b:ℤ:=(j+1:ℤ)*536870912
   have h:=allTrueLowVerticalPanels k j (by dsimp [k];omega) (by dsimp [k];omega) hj
   have aa:(a:ℝ)/(singleLowScale:ℝ) = (j:ℝ)/2:=by dsimp [a,singleLowScale];push_cast;ring
   have bb:(b:ℝ)/(singleLowScale:ℝ) = ((j:ℝ)+1)/2:=by dsimp [b,singleLowScale];push_cast;ring
   have sc(i:ℤ):((i*4194304:ℤ):ℝ)/(singleLowScale:ℝ)=(i:ℝ)/256:=by unfold singleLowScale;push_cast;ring
   have sp(i:ℤ)(ip:0 ≤ i*4194304):0≤(i:ℝ)/256 :=by apply div_nonneg _ (by norm_num);exact_mod_cast (show 0 ≤ i by omega)
   obtain ⟨hl,hu,hv,fl,fu,fv⟩:=h
   have slide:z.im∈Icc ((a:ℝ)/singleLowScale) ((b:ℝ)/singleLowScale):=by simpa only [aa,bb] using sl
   have pack:=trueHeightFromInteger (gammaRoot k) (singleLowTrueGeometry m hm).1 y zr a b (t.1*4194304) (t.2.1*4194304) (t.2.2*4194304)
     (by dsimp [a];positivity) hv hl hu slide fl fu fv
   change 0≤(t.2.1:ℝ)/256 ∧ 0≤(t.1:ℝ)/256 ∧ _ ∧ _ ∧ _
   exact ⟨sp _ hl,sp _ hv,by simpa only [sc,t,k,singleLowLowerAbs,singleLowUpperAbs,singleLowUpperRe] using pack.1,by simpa only [sc,t,k,singleLowLowerAbs,singleLowUpperAbs,singleLowUpperRe] using pack.2.1,by simpa only [sc,t,k,singleLowLowerAbs,singleLowUpperAbs,singleLowUpperRe] using pack.2.2⟩
end Wick
end
open Set Finset Real MeasureTheory
noncomputable section
namespace Wick
def singleLowCutQ (k:ℕ):ℚ:=(singleLowCutTicks k:ℚ)/(singleLowScale:ℚ)
theorem allLowCutsAgree {k:ℕ}(lo:3≤k)(hi:k≤14): singleLowCutQ k=singleTicketCut (trueMomentAxisTicks k):=by
 interval_cases k <;> decide +kernel
theorem allOriginalLowMoments (m n:ℕ)(hm:m≤11)(nl:1≤n)(nh:n≤3):
 (physicalTicketQ (m+3) n:ℝ) ≤ singleCutMoment (m+3) n (singleLowRealCut (m+3)) := by
   have re:singleLowRealCut (m+3)=(singleLowCutQ (m+3):ℝ):=by simp [singleLowRealCut,singleLowCutQ]
   rw [re,allLowCutsAgree (by omega) (by omega)]
   exact allTwelveActualPhysicalMomentBounds (by omega) (by omega) nl nh
theorem singleZeroMoment(k:ℕ)(c:ℝ):singleCutMoment k 0 c=mass (Ioc 0 c):=by
 simp [singleCutMoment,mass]
/-- Actual central signed price after subtracting the full finite Gaussian mass. The integral
is the root filter, not an interpolation in L. -/
theorem oneOriginalLowSignedCash (m d:ℕ)(hm:m≤11)(count:2*d≤4){L:ℝ}(lp:0≤L)
 (floor:∀x∈Ioc 0 (singleLowRealCut (m+3)), -((((m+3)*(2*d)+1).ascFactorial (m+3):ℕ):ℝ) ≤ L^(m+3)*(-gammaP (m+3) x)):
 let k:=m+3;let c:=singleLowRealCut k
 (∑n ∈ range (2*d),(L^k)^n*(if n=0 then mass (Ioc 0 c) else (physicalTicketQ k n:ℝ))) ≤
 (k:ℝ)⁻¹*modeBlock (gammaRoot k) modeAngle L 0 c := by
 let k:=m+3;let c:=singleLowRealCut k
 apply le_trans _ (physicalCompressedFilter m d L c floor)
 apply Finset.sum_le_sum
 intro n hn
 apply mul_le_mul_of_nonneg_left _ (pow_nonneg (pow_nonneg lp _) _)
 by_cases h:n=0
 · simp [h,singleZeroMoment,c,k]
 · rw [if_neg h]
   exact allOriginalLowMoments m n hm (Nat.pos_of_ne_zero h) (by have := Finset.mem_range.mp hn;omega)
end Wick
end

open Set Real Finset MeasureTheory
noncomputable section
namespace Wick
def singleLowTickQ (t:ℤ):ℚ:=(t:ℚ)/(singleLowScale:ℚ)
theorem lowBoxAtSingleTick(k:ℕ)(i:Fin k)(t:ℤ):
 boxNormLo (singleLowRootLo k i) (singleLowRootHi k i) (singleLowTickQ t:ℝ) (singleLowTickQ t:ℝ)=
 (lowDistAt k i t:ℝ)/(singleLowScale:ℝ):=by
 have scaled (x w c D:ℝ)(d:0≤D) :
   max 0 (max (x/D-c/D) (c/D-w/D))=max 0 (max (x-c) (c-w))/D := by
    rw [←sub_div,←sub_div,max_div_div_right d]
    simpa only [zero_div] using (max_div_div_right d 0 (max (x-c) (c-w)))
 simpa only [singleLowRootLo,singleLowRootHi,singleLowTickQ,Rat.cast_div,Rat.cast_intCast,boxNormLo,
   lowDistAt,Int.cast_max,Int.cast_sub,Int.cast_zero] using scaled (singleLowA k i:ℝ) ((singleLowA k i+1:ℤ):ℝ) (t:ℝ) (singleLowScale:ℝ) (by norm_num [singleLowScale])
theorem lowBoxProductEndpoint(k:ℕ)(q t:ℤ)(h:q^k≤∏i:Fin k,lowDistAt k i t):
  ((q:ℝ)/(singleLowScale:ℝ))^k ≤ ∏i:Fin k,boxNormLo (singleLowRootLo k i) (singleLowRootHi k i) (singleLowTickQ t:ℝ) (singleLowTickQ t:ℝ):=by
   simp_rw [lowBoxAtSingleTick];rw [Finset.prod_div_distrib,Finset.prod_const, Finset.card_univ,Fintype.card_fin,div_pow]
   exact div_le_div_of_nonneg_right (by exact_mod_cast h) (pow_nonneg (by norm_num [singleLowScale]) _)
def singleLowGainRate(k j:ℕ):ℝ:=(((trueLowGainReceipts k).getD j (0,0,0)).1:ℝ)/16
def singleLowGainPayment(k j:ℕ):ℝ:=(((trueLowGainReceipts k).getD j (0,0,0)).2.2:ℝ)/83076749736557242056487941267521536
theorem trueLowGainTicketSound(m j:ℕ)(hm:m≤11)(geo:lowGainGeoOK (m+3) j)(pay:lowGainWeightOK (m+3) j){L:ℝ}(lp:0≤L):
 let k:=m+3
 singleLowGainPayment k j*(Real.exp (L*singleLowGainRate k j)-1) ≤
 ∫ x:ℝ in Ioc ((singleLowTickQ (lowGainJ k j):ℚ):ℝ) ((singleLowTickQ (lowGainJ k (j+1)):ℚ):ℝ),oneTrueGainDensity (gammaRoot k) L x := by
   let k:=m+3;let T:=(trueLowGainReceipts k).getD j (0,0,0)
   let u:=lowGainJ k j;let v:=lowGainJ k (j+1);let q:=T.1*67108864
   let w:ℚ:=(T.2.2:ℚ)/83076749736557242056487941267521536;let d:ℚ:=(T.2.1:ℚ)/16777216
   have Dpos:0<(singleLowScale:ℝ):=by norm_num [singleLowScale]
   rcases geo with ⟨up,uv,qp,ot,a,b⟩
   rcases pay with ⟨dp,wp,sqr,wc⟩
   have qeq:(q:ℝ)/(singleLowScale:ℝ)=singleLowGainRate k j:=by dsimp only [q,T,singleLowGainRate,singleLowScale];push_cast;ring
   have ud:0<singleLowTickQ u:=div_pos (by exact_mod_cast up) (by norm_num [singleLowScale])
   have vd:singleLowTickQ u ≤ singleLowTickQ v:=div_le_div_of_nonneg_right (by exact_mod_cast uv) (by norm_num [singleLowScale])
   have out (i:Fin k): gammaRoot k i ≤ (singleLowTickQ u:ℝ) ∨ (singleLowTickQ v:ℝ) ≤ gammaRoot k i:=by
      have bb:=(singleLowTrueGeometry m hm).1 i
      rcases ot i with ok|ok
      · left;apply bb.2.trans;change (((singleLowA k i+1:ℤ):ℝ)/(singleLowScale:ℝ)) ≤ _
        simp only [singleLowTickQ,Rat.cast_div,Rat.cast_intCast];exact div_le_div_of_nonneg_right (by exact_mod_cast ok) Dpos.le
      · right;apply le_trans _ bb.1;change _ ≤ (singleLowA k i:ℝ)/(singleLowScale:ℝ)
        simp only [singleLowTickQ,Rat.cast_div,Rat.cast_intCast];exact div_le_div_of_nonneg_right (by exact_mod_cast ok) Dpos.le
   have rt:=oneLobeRationalPayment (gammaRoot k) (singleLowRootLo k) (singleLowRootHi k) (singleLowTrueGeometry m hm).1
     (u:=singleLowTickQ u) (v:=singleLowTickQ v) (d:=d) (pay:=w) ud vd dp sqr wc lp
     (div_nonneg (show 0≤(q:ℝ) by exact_mod_cast qp) Dpos.le) out (lowBoxProductEndpoint k q u a) (lowBoxProductEndpoint k q v b)
   simpa only [qeq,w,T,singleLowGainPayment,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using rt
end Wick
end

open Set Real Finset
namespace Wick
def lowRadialD:ℕ:=83076749736557242056487941267521536
theorem lowRadialScale_pos:0<lowRadialD:=by decide +kernel
def lowRadialBaseP:FBand:=(lowRadialD*1073741825/1073741824,(lowRadialD*1073741824+1073741822)/1073741823)
def lowRadialBaseN:FBand:=(lowRadialD*1073741823/1073741824,(lowRadialD*1073741824+1073741824)/1073741825)
def lowRadialPowP(n:ℕ):FBand:=fixedPow lowRadialD lowRadialBaseP n.bits
def lowRadialPowN(n:ℕ):FBand:=fixedPow lowRadialD lowRadialBaseN n.bits
noncomputable section
theorem lowRadialBaseP_ok:fixedContains lowRadialD lowRadialBaseP (Real.exp (1/1073741824)):=by
  have c:=exp_cell_base (t:=1/1073741824) (by norm_num)
  constructor
  · apply le_trans _ c.1;norm_num [lowRadialBaseP,fixedVal,lowRadialD]
  · apply c.2.trans;norm_num [lowRadialBaseP,fixedVal,lowRadialD]
theorem lowRadialBaseN_ok:fixedContains lowRadialD lowRadialBaseN (Real.exp (-1/1073741824)):=by
  have c:=exp_cell_base (t:=-1/1073741824) (by norm_num)
  constructor
  · apply le_trans _ c.1;norm_num [lowRadialBaseN,fixedVal,lowRadialD]
  · apply c.2.trans;norm_num [lowRadialBaseN,fixedVal,lowRadialD]
theorem lowRadialPowP_ok(n:ℕ):fixedContains lowRadialD (lowRadialPowP n) (Real.exp ((n:ℝ)/1073741824)):=by
  have h:=exp_bits_sound lowRadialScale_pos lowRadialBaseP lowRadialBaseP_ok n
  simpa only [lowRadialPowP,mul_one_div] using h
theorem lowRadialPowN_ok(n:ℕ):fixedContains lowRadialD (lowRadialPowN n) (Real.exp (-((n:ℝ)/1073741824))):=by
  have h:=exp_bits_sound lowRadialScale_pos lowRadialBaseN lowRadialBaseN_ok n
  rw [lowRadialPowN,show -((n:ℝ)/1073741824)=(n:ℝ)*(-1/1073741824) by ring];exact h
def lowRadialSigned:ℤ→FBand
 | .ofNat n=> lowRadialPowP n
 | .negSucc n=>lowRadialPowN (n+1)
def lowRadialUpper(q:ℚ):ℕ:=(lowRadialSigned ⌈1073741824*q⌉).2
def lowRadialLower(q:ℚ):ℕ:=(lowRadialSigned ⌊1073741824*q⌋).1
theorem lowRadialSigned_ok(z:ℤ):fixedContains lowRadialD (lowRadialSigned z) (Real.exp ((z:ℝ)/1073741824)):=by
 cases z with
 | ofNat n=> simpa only [lowRadialSigned,Int.ofNat_eq_natCast,Int.cast_natCast] using lowRadialPowP_ok n
 | negSucc n=>
   have e:=lowRadialPowN_ok (n+1)
   have eq:((Int.negSucc n:ℤ):ℝ)/1073741824=-(((n+1:ℕ):ℝ)/1073741824):=by push_cast;ring
   rw [eq];exact e
theorem lowRadialLower_ok(q:ℚ):fixedVal lowRadialD (lowRadialLower q)≤Real.exp (q:ℝ):=by
  have v:((⌊1073741824*q⌋:ℤ):ℝ)≤1073741824*(q:ℝ):=by exact_mod_cast Int.floor_le (1073741824*q)
  have u:((⌊1073741824*q⌋:ℤ):ℝ)/1073741824≤(q:ℝ):=by linarith only [v]
  exact (lowRadialSigned_ok _).1.trans (Real.exp_le_exp.mpr u)
theorem lowRadialUpper_ok(q:ℚ):Real.exp (q:ℝ)≤fixedVal lowRadialD (lowRadialUpper q):=by
  have v:1073741824*(q:ℝ)≤((⌈1073741824*q⌉:ℤ):ℝ):=by exact_mod_cast Int.le_ceil (1073741824*q)
  have u:(q:ℝ)≤((⌈1073741824*q⌉:ℤ):ℝ)/1073741824:=by linarith only [v]
  exact (Real.exp_le_exp.mpr u).trans (lowRadialSigned_ok _).2
def lowSingleShelf(q:ℚ):FBand:=(lowRadialLower q,lowRadialUpper q)
theorem lowSingleShelf_ok(q:ℚ):fixedContains lowRadialD (lowSingleShelf q) (Real.exp (q:ℝ)):=
 ⟨lowRadialLower_ok q,lowRadialUpper_ok q⟩
def lowSharedPricePow(q:ℚ):ℤ→FBand
 | .ofNat n=>fixedPow lowRadialD (lowSingleShelf q) n.bits
 | .negSucc n=>fixedPow lowRadialD (lowSingleShelf (-q)) (n+1).bits
theorem lowSharedPricePow_ok(q:ℚ)(n:ℤ):fixedContains lowRadialD (lowSharedPricePow q n) (Real.exp ((n:ℝ)*(q:ℝ))):=by
 cases n with
 | ofNat n=>simpa only [lowSharedPricePow,Int.ofNat_eq_natCast,Int.cast_natCast] using exp_bits_sound lowRadialScale_pos _ (lowSingleShelf_ok q) n
 | negSucc n=>
   have h:=exp_bits_sound lowRadialScale_pos _ (lowSingleShelf_ok (-q)) (n+1)
   have eq:((Int.negSucc n:ℤ):ℝ)*(q:ℝ)=((n+1:ℕ):ℝ)*((-q:ℚ):ℝ):=by push_cast;ring
   rw [eq];exact h
end
end Wick

open Set Finset Real MeasureTheory
noncomputable section
namespace Wick
theorem originalGapExists (k n:ℕ)(nk:n≤k){x:ℝ}(xn:x∈Set.Ioc 0 (hcut k n)):
 ∃j<n,x∈Set.Ioc (hcut k j) (hcut k (j+1)):=by
 induction n with
 | zero=>rw [hcut_zero] at xn;exact False.elim (not_lt_of_ge xn.2 xn.1)
 | succ n ih=>
   by_cases a:x≤hcut k n
   · obtain ⟨j,hj,h⟩:=ih (by omega) ⟨xn.1,a⟩;exact ⟨j,by omega,h⟩
   · exact ⟨n,Nat.lt_succ_self _,lt_of_not_ge a,xn.2⟩
theorem positiveOriginalGap (m:ℕ){c x:ℝ}(bound:c≤gRight (m+1))(hx:x∈Set.Ioc 0 c)(p:0<gammaP (m+3) x):
 ∃j < m+3, (m+3-j)%2=0 ∧ x∈Set.Ioc (hcut (m+3) j) (hcut (m+3) (j+1)):=by
 let k:=m+3
 have eq:hcut k k=gRight (m+1):=by rw [show k=m+2+1 by rfl,hcut_succ (by omega)];rfl
 obtain ⟨j,hj,h⟩:=originalGapExists k k le_rfl (x:=x) ⟨hx.1,by rw [eq];exact hx.2.trans bound⟩
 refine ⟨j,hj,?_,h⟩
 by_contra v
 have par:Odd (k-j):=Nat.odd_iff.mpr (by change (k-j)%2≠0 at v;omega)
 have q:=poly_lobe_sign hj h;rw [par.neg_one_pow,neg_one_mul] at q
 have nn:0≤|gammaP k x|:=abs_nonneg _;change 0<gammaP k x at p;linarith
theorem lastLowRootOrdering (k j:ℕ)(jk:j<k){x:ℝ}(hx:x∈Ioc (hcut k j) (hcut k (j+1))) :
 (∀i:Fin k,i.val<j → gammaRoot k i≤x) ∧ (∀i:Fin k,j ≤ i.val → x≤gammaRoot k i):=by
 constructor
 · intro i ih;cases j with
   | zero=>omega
   | succ q=>
     have cut:gammaRoot k ⟨q,by omega⟩≤x:=by simpa only [hcut_succ (by omega:q<k)] using hx.1.le
     exact ((gammaRoot_inc k).monotone (show i≤(⟨q,by omega⟩:Fin k) by change i.val≤q;omega)).trans cut
 · intro i ih;exact (show x≤gammaRoot k ⟨j,jk⟩ by simpa only [hcut_succ jk] using hx.2).trans ((gammaRoot_inc k).monotone ih)
theorem trueFirstPositiveLobeCap {k:ℕ}[NeZero k]{x:ℝ}(hx:x∈Ioc (hcut k 0) (hcut k (0+1))):
 |gammaP k x|≤|gammaP k 0|:=by
 have wh:=lastLowRootOrdering k 0 (Nat.pos_of_ne_zero (NeZero.ne k)) hx
 have xp:0≤x:=by simpa only [hcut_zero] using hx.1.le
 unfold gammaP;rw [Finset.abs_prod,Finset.abs_prod]
 apply Finset.prod_le_prod (fun i _=>abs_nonneg _) (fun i _=>by
   rw [abs_of_nonpos (sub_nonpos.mpr (wh.2 i (Nat.zero_le _))),zero_sub,abs_neg,abs_of_pos (gammaRoot_pos _)]
   linarith only [xp])
/-- For an entire positive lobe, the true product is at most its compact reciprocal bracket maximum. -/
theorem realCentreLobeBracket (k j:ℕ)[NeZero k](jk:j<k)(l h:Fin k→ℝ)(rr:∀i,gammaRoot k i∈Icc (l i) (h i))
 {u v x M:ℝ}(hx:x∈Ioc (hcut k j) (hcut k (j+1)))(uv:u≤v)
 (loc:∀i:Fin k, (i.val<j ∧ h i<u) ∨ (j ≤ i.val ∧ v<l i))
 (ul:0≤∑i:Fin k,(u-l i)⁻¹)(vh:(∑i:Fin k,(v-h i)⁻¹)≤0)
 (tariff:(∏i:Fin k,boxNormHi (l i) (h i) u v) ≤ M):
 |gammaP k x|≤M:=by
  let r:=gammaRoot k
  have side:=lastLowRootOrdering k j jk hx
  have box(t:ℝ)(ht:t∈Icc u v): (∏i,|t-r i|)≤M :=
    (Finset.prod_le_prod (s:=Finset.univ) (fun i _=>abs_nonneg _) (fun i _=>(norm_in_rectangle (rr i) ht).2)).trans tariff
  change |(∏ i : Fin k, (x - r i))| ≤ M
  rw [Finset.abs_prod]
  by_cases left:x≤u
  · apply (positiveLobeFromBrackets r l h rr _ (Or.inl ⟨left,ul⟩)).trans (box u ⟨le_rfl,uv⟩)
    intro i;rcases loc i with ⟨ix,iv⟩|⟨ix,iv⟩
    · exact Or.inl ⟨iv,side.1 i ix⟩
    · exact Or.inr ⟨uv.trans_lt iv,side.2 i ix⟩
  · by_cases mid:x≤v
    · exact box x ⟨(lt_of_not_ge left).le,mid⟩
    · apply (positiveLobeFromBrackets r l h rr _ (Or.inr ⟨(lt_of_not_ge mid).le,vh⟩)).trans (box v ⟨uv,le_rfl⟩)
      intro i;rcases loc i with ⟨ix,iv⟩|⟨ix,iv⟩
      · exact Or.inl ⟨iv.trans_le uv,side.1 i ix⟩
      · exact Or.inr ⟨iv,side.2 i ix⟩
end Wick
end
open Set Real Finset
noncomputable section
namespace Wick
/- One tested height pays for the entire unbounded physical ray: prices on one side
grow faster than the separating rate, and every opposing cost grows no faster. -/
end Wick
end
namespace Wick
set_option maxHeartbeats 1500000 in
theorem truePhysicalArmSet3 : ∀j:Fin 1,lowTrueArmChecks 3 (2*j.val+1) := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePhysicalArmSet4 : ∀j:Fin 2,lowTrueArmChecks 4 (2*j.val+1) := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePhysicalArmSet5 : ∀j:Fin 2,lowTrueArmChecks 5 (2*j.val+1) := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePhysicalArmSet6 : ∀j:Fin 3,lowTrueArmChecks 6 (2*j.val+1) := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePhysicalArmSet7 : ∀j:Fin 3,lowTrueArmChecks 7 (2*j.val+1) := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePhysicalArmSet8 : ∀j:Fin 4,lowTrueArmChecks 8 (2*j.val+1) := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePhysicalArmSet9 : ∀j:Fin 4,lowTrueArmChecks 9 (2*j.val+1) := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePhysicalArmSet10 : ∀j:Fin 5,lowTrueArmChecks 10 (2*j.val+1) := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePhysicalArmSet11 : ∀j:Fin 5,lowTrueArmChecks 11 (2*j.val+1) := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePhysicalArmSet12 : ∀j:Fin 6,lowTrueArmChecks 12 (2*j.val+1) := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePhysicalArmSet13 : ∀j:Fin 6,lowTrueArmChecks 13 (2*j.val+1) := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePhysicalArmSet14 : ∀j:Fin 7,lowTrueArmChecks 14 (2*j.val+1) := by decide +kernel
end Wick

open Set Finset Real MeasureTheory
noncomputable section
namespace Wick
structure trueLobeQuote where
  u : ℤ
  v : ℤ
  a : ℤ
  d : ℤ
  w : ℤ
  b : ℤ
deriving Inhabited, DecidableEq
def trueLowCentralQuotes : ℕ → Array trueLobeQuote
 | 3 => #[default,⟨986619668,986619670,93519,12967563,83076749736557242056487941267521536,183⟩,default]
 | 4 => #[⟨0,0,104894,0,83076749736557242056487941267521536,304⟩,default,⟨3007309314,3007309316,146981,34411281,10615430920248975987710825201368624,416⟩,default]
 | 5 => #[default,⟨562131844,562131846,135729,10196801,83076749736557242056487941267521536,432⟩,default,⟨5516227873,5516227875,212266,52238217,1219016637400460998449857783909675,672⟩,default]
 | 6 => #[⟨0,0,153081,0,83076749736557242056487941267521536,528⟩,default,⟨1889521145,1889521147,176675,28184229,20140357299248499512627998527393328,608⟩,default,⟨8317959845,8317959847,287025,67785332,113869639246215779340274752248790,976⟩,default]
 | 7 => #[default,⟨394009430,394009432,181798,8675588,83076749736557242056487941267521536,656⟩,default,⟨3687237979,3687237981,225342,43911875,3585917765665715301861553420017788,800⟩,default,⟨11317743331,11317743333,369639,81730828,8935539112297016903851370209385,1312⟩,default]
 | 8 => #[⟨0,0,201284,0,83076749736557242056487941267521536,736⟩,default,⟨1385941517,1385941519,217905,24471973,28933883450090657639072375348721210,800⟩,default,⟨5807903452,5807903454,280565,58040003,532158709943362635298698436899032,1024⟩,default,⟨14461730134,14461730136,458890,94473909,610128753361055547683017158951,1664⟩,default]
 | 9 => #[default,⟨303475568,303475570,228903,7680066,83076749736557242056487941267521536,848⟩,default,⟨2793366029,2793366031,259877,38685272,6632200594848524439946739651625516,960⟩,default,⟨8166081770,8166081772,341569,70960989,66089022282813864804083848753861,1264⟩,default,⟨17716107444,17716107446,553830,106272591,37243978487293202209703064915,2048⟩,default]
 | 10 => #[⟨0,0,249492,0,83076749736557242056487941267521536,928⟩,default,⟨1096123196,1096123198,262384,21930136,36894434796312230292456162878519384,976⟩,default,⟨4509018372,4509018374,306909,51698614,1312391329366127302963394353440731,1152⟩,default,⟨10707363303,10707363305,407754,82930274,7043586348613030646185865402199,1520⟩,default,⟨21058120304,21058120306,653703,117304809,2073815394723289316941078227,2432⟩,default]
 | 11 => #[default,⟨246824232,246824234,276438,6963747,83076749736557242056487941267521536,1040⟩,default,⟨2254224818,2254224820,300651,34991752,9974401064193103808941346481856976,1136⟩,default,⟨6463837762,6463837764,358479,63762727,220224072216745877069359487626647,1360⟩,default,⟨13394749299,13394749301,478630,94124999,659701199146396562827636128832,1808⟩,default,⟨24471653018,24471653020,757897,127699274,106942707944208547875834434,2848⟩,default]
 | 12 => #[⟨0,0,297704,0,83076749736557242056487941267521536,1136⟩,default,⟨907139415,907139417,308254,20047716,44131171348436163679737854380992259,1168⟩,default,⟨3697469986,3697469988,343091,47110585,2404754921781607489963024270886494,1296⟩,default,⟨8610456684,8610456686,414195,75052240,31797810872427999494343055253677,1568⟩,default,⟨16201828056,16201828058,553778,104673872,55369317111049471197924197885,2096⟩,default,⟨27944834680,27944834682,865909,137552584,5167204403525080195241055,3280⟩,default]
 | 13 => #[default,⟨208015621,208015623,324194,6416551,83076749736557242056487941267521536,1232⟩,default,⟨1891583120,1891583122,344139,32197056,13404681241565962495490975552233627,1312⟩,default,⟨5370400261,5370400263,389299,58458305,500022688727158851973693074794534,1488⟩,default,⟨10914826722,10914826724,473743,85694496,4023768896401532551648885145571,1808⟩,default,⟨19109024229,19109024231,632837,114673824,4230302707966225930687556730,2416⟩,default,⟨31468644039,31468644041,977321,146939379,236073547445138220656774,3712⟩,default]
 | 14 => #[⟨0,0,345918,0,83076749736557242056487941267521536,1328⟩,default,⟨773974859,773974861,354855,18580668,50767008496562893832337221784076856,1360⟩,default,⟨3138115622,3138115624,383602,43580444,3733647357558976724558504278227194,1472⟩,default,⟨7232924612,7232924614,438977,69160446,90198438472428025197930590438614,1680⟩,default,⟨13351569169,13351569171,536852,95785688,453793822581560358903513369096,2048⟩,default,⟨22101388533,22101388535,715492,124199970,297942006067056660152376208,2736⟩,default,⟨35036049151,35036049153,1091780,155918727,10272666056484365113402,4160⟩,default]
 | _ => #[]
def lowCentralQ(k j:ℕ):trueLobeQuote := (trueLowCentralQuotes k).getD j default
def lowCentralLeftQ(k j:ℕ):ℚ := if j=0 then 0 else (((singleLowRootTicks k).getD (j-1) 0:ℤ):ℚ)/1073741824
def lowRootLQ (k:ℕ)(i:Fin k):ℚ := (singleLowA k i:ℚ)/1073741824
def lowRootHQ (k:ℕ)(i:Fin k):ℚ := ((singleLowA k i+1:ℤ):ℚ)/1073741824
def lowActualPositiveLobeTicket(k j:ℕ):Prop :=
 let q:=lowCentralQ k j;let u:ℚ:=(q.u:ℚ)/1073741824;let v:ℚ:=(q.v:ℚ)/1073741824;let a:ℚ:=(q.a:ℚ)/65536
 let d:ℚ:=(q.d:ℚ)/16777216;let w:ℚ:=(q.w:ℚ)/83076749736557242056487941267521536;let b:ℚ:=(q.b:ℚ)/256;let t:=lowCentralLeftQ k j
 let co:ℚ:=(((trueLowPhysicalArms k).getD 1 (0,0,0)).1:ℚ)/4096
 0≤a ∧ 0≤co ∧ a*co≤b ∧ 0≤t ∧ (1≤w ∨ (0<t ∧ 0<d ∧ d^2≤piQL*t ∧ fineHiVal (-t)/d≤w)) ∧
 (if j=0 then (∏ i:Fin k,lowRootHQ k i) ≤ a^k else
 u≤v ∧ (∀i:Fin k, (i.val<j ∧ lowRootHQ k i<u) ∨ (j ≤ i.val ∧ v<lowRootLQ k i)) ∧
 0≤∑i:Fin k,(u-lowRootLQ k i)⁻¹ ∧ (∑i:Fin k,(v-lowRootHQ k i)⁻¹)≤0 ∧
 (∏i:Fin k,max (lowRootHQ k i-u) (v-lowRootLQ k i))≤a^k)
instance(k j:ℕ):Decidable (lowActualPositiveLobeTicket k j):=by unfold lowActualPositiveLobeTicket;infer_instance
set_option maxHeartbeats 1500000 in
theorem actualAllLobeRows3 : ∀j:Fin 3, (3-j.val)%2=0 → lowActualPositiveLobeTicket 3 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualAllLobeRows4 : ∀j:Fin 4, (4-j.val)%2=0 → lowActualPositiveLobeTicket 4 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualAllLobeRows5 : ∀j:Fin 5, (5-j.val)%2=0 → lowActualPositiveLobeTicket 5 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualAllLobeRows6 : ∀j:Fin 6, (6-j.val)%2=0 → lowActualPositiveLobeTicket 6 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualAllLobeRows7 : ∀j:Fin 7, (7-j.val)%2=0 → lowActualPositiveLobeTicket 7 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualAllLobeRows8 : ∀j:Fin 8, (8-j.val)%2=0 → lowActualPositiveLobeTicket 8 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualAllLobeRows9 : ∀j:Fin 9, (9-j.val)%2=0 → lowActualPositiveLobeTicket 9 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualAllLobeRows10 : ∀j:Fin 10, (10-j.val)%2=0 → lowActualPositiveLobeTicket 10 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualAllLobeRows11 : ∀j:Fin 11, (11-j.val)%2=0 → lowActualPositiveLobeTicket 11 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualAllLobeRows12 : ∀j:Fin 12, (12-j.val)%2=0 → lowActualPositiveLobeTicket 12 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualAllLobeRows13 : ∀j:Fin 13, (13-j.val)%2=0 → lowActualPositiveLobeTicket 13 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualAllLobeRows14 : ∀j:Fin 14, (14-j.val)%2=0 → lowActualPositiveLobeTicket 14 j.val := by decide +kernel
end Wick
end

open Set Real Complex Finset
noncomputable section
namespace Wick
/-- Outward signs for the two genuine height and angle bounds after support-grid rounding. -/
theorem signedHermiteQuarterCash (n:ℕ)(u l h b C s d:ℤ)(W:ℝ)
 (one:W ≤ if 0 ≤ (b:ℝ)/4096 then (h:ℝ)/256*((b:ℝ)/4096) else (l:ℝ)/256*((b:ℝ)/4096))
 (two:W ≤ ((max C 0:ℤ):ℝ)/4096*((u:ℝ)/256) - ((s:ℝ)/4096)*max ((n:ℝ)/2) ((l:ℝ)/256*((d:ℝ)/4096))):
 let x:=b*(if 0≤b then h else l)*4096
 let y:=(max C 0)*u*4096-s*max ((n:ℤ)*128*4096) (l*d)
 W ≤ ((-( (-(min x y))/268435456):ℤ):ℝ)/16 :=by
 let x:=b*(if 0≤b then h else l)*4096
 let y:=(max C 0)*u*4096-s*max ((n:ℤ)*128*4096) (l*d)
 have xa:W*4294967296 ≤ (x:ℝ):=by
   by_cases p:0≤b
   · have br:0≤(b:ℝ)/4096:=div_nonneg (by exact_mod_cast p) (by norm_num)
     rw [if_pos br] at one;dsimp only [x];rw [if_pos p];push_cast;nlinarith only [one]
   · have bn:(b:ℝ)<0:=by exact_mod_cast lt_of_not_ge p
     have br:¬0≤(b:ℝ)/4096:=by linarith
     rw [if_neg br] at one;dsimp only [x];rw [if_neg p];push_cast;nlinarith only [one]
 have ya:W*4294967296 ≤ (y:ℝ):=by
   by_cases p: (n:ℤ)*128*4096 ≤ l*d
   · have a:((n:ℤ)*128*4096:ℤ) ≤ l*d:=p
     have rr:((n:ℝ)*128*4096) ≤ (l:ℝ)*(d:ℝ):=by exact_mod_cast a
     rw [max_eq_right (by nlinarith only [rr]:(n:ℝ)/2≤ (l:ℝ)/256*((d:ℝ)/4096))] at two
     dsimp only [y];rw [max_eq_right p];push_cast at two ⊢;nlinarith only [two]
   · have a:l*d≤ (n:ℤ)*128*4096:=le_of_lt (lt_of_not_ge p)
     have rr:(l:ℝ)*(d:ℝ) ≤ ((n:ℝ)*128*4096):=by exact_mod_cast a
     rw [max_eq_left (by nlinarith only [rr]:(l:ℝ)/256*((d:ℝ)/4096) ≤ (n:ℝ)/2)] at two
     dsimp only [y];rw [max_eq_left a];push_cast at two ⊢;nlinarith only [two]
 have both:W*4294967296 ≤ ((min x y:ℤ):ℝ):=by
   by_cases p:x≤y
   · rw [min_eq_left p];exact xa
   · rw [min_eq_right (le_of_lt (lt_of_not_ge p))];exact ya
 have rd:=Int.ediv_mul_le (-(min x y)) (by norm_num:(268435456:ℤ)≠0)
 have zz: (( (-(min x y))/268435456 :ℤ):ℝ)*268435456 ≤ -((min x y:ℤ):ℝ):=by exact_mod_cast rd
 change W ≤ ((-( (-(min x y))/268435456):ℤ):ℝ)/16
 rw [Int.cast_neg];linarith only [zz,both]

theorem actualFoldedArmPrice (m n j:ℕ)(hm:m≤11)(hn:n<16*(m+3))(hj:j ≤ m+3)
 (ticket:lowTrueArmChecks (m+3) j){z:ℂ}(y:0<z.im)(zr:z.re=singleLowRealCut (m+3))
 (sl:z.im∈Icc ((n:ℝ)/2) (((n:ℝ)+1)/2)):
 let k:=m+3;let α:=((j:ℝ)/(k:ℝ))*π
 (cis α*windB (gammaRoot k) z).re ≤ (lowTrueWingPrice k n j:ℝ)/16:=by
  let k:=m+3;let α:=((j:ℝ)/(k:ℝ))*π
  let last:Fin k:=⟨m+2,by dsimp [k];omega⟩;let pen:Fin k:=⟨m+1,by dsimp [k];omega⟩
  let r:=gammaRoot k
  let A:=(trueLowPhysicalArms k).getD j (0,0,0)
  let H:=(trueLowWingHeightData k).getD n (0,0,0)
  let d:=trueLowFirstSine k
  obtain ⟨_,_,_,_,le1,le2,inside⟩:=singleLowTrueGeometry m hm
  have sm:(0:Fin k) ≠ last:=by intro ee;have e:=Fin.ext_iff.mp ee;change 0=m+2 at e;omega
  have pm:pen≠last:=by intro ee;have e:=Fin.ext_iff.mp ee;change m+1=m+2 at e;omega
  have il:∀ i, i ≠ last → r i ≤ z.re:=by rw [zr];exact inside
  have lh:r 0+r last≤2*z.re:=by rw [zr];exact le1
  have rh:2*z.re≤r pen+r last:=by rw [zr];exact le2
  obtain ⟨vp,ua,lb,ub,ubRe⟩:=allTwelveActualPhysicalVerticalBounds m n hm hn y zr sl
  have angles:=signedArmPricesFromTicks ticket
  have eq:((((j:ℚ)/k:ℚ):ℝ)*π)=α:=by unfold α;push_cast <;> rfl
  change 0 ≤ (A.2.1:ℝ)/4096 ∧ 0 < (d:ℝ)/4096 ∧ (d:ℝ)/4096 ≤ Real.sin (π/(k:ℝ)) ∧ (A.2.1:ℝ)/4096 ≤ Real.sin ((((j:ℚ)/k:ℚ):ℝ)*π) ∧ Real.cos ((((j:ℚ)/k:ℚ):ℝ)*π) ≤ (A.1:ℝ)/4096 ∧ max (Real.cos (((((j:ℚ)/k:ℚ):ℝ)*π)+π/(k:ℝ))) (-Real.sin ((((j:ℚ)/k:ℚ):ℝ)*π)) ≤ (A.2.2:ℝ)/4096 at angles
  rw [eq] at angles;obtain ⟨sp,dp,dl,so,co,cp⟩:=angles
  have al:0≤α:=by dsimp [α];positivity
  have ep:(0:ℝ)<(k:ℝ):=by dsimp [k];positivity
  have ah:α≤π:=by
    apply le_of_eq_of_le (by rfl:α=((j:ℝ)/(k:ℝ))*π)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ((div_le_one ep).mpr (by exact_mod_cast hj)) Real.pi_pos.le
  have cone:=threeRootUpperCone r 0 pen last sm pm y il lh rh
  have x:=threeRootPhysicalPrice r 0 pen last sm pm y il lh rh al ah cp lb ub
  have cm : (A.1:ℝ)/4096≤((max A.1 0:ℤ):ℝ)/4096:=by
    apply div_le_div_of_nonneg_right _ (by norm_num);exact_mod_cast le_max_left A.1 0
  have cn :0≤((max A.1 0:ℤ):ℝ)/4096:=div_nonneg (by exact_mod_cast le_max_right A.1 (0:ℤ)) (by norm_num)
  have v:=signedPhysicalVerticalCut r y vp ua lb ubRe cone.1 cone.2 sl.1 dp.le dl (co.trans cm) cn sp so (by positivity)
  exact signedHermiteQuarterCash n H.1 H.2.1 H.2.2 A.2.2 A.1 A.2.1 d _ x v
end Wick
end

open Set Real Complex Finset
noncomputable section
namespace Wick
def lowRmsTicks : ℕ → ℤ
 | 3 => 2460251594
 | 4 => 3834025194
 | 5 => 4997943043
 | 6 => 6844647657
 | 7 => 8928223657
 | 8 => 11176221847
 | 9 => 13545151186
 | 10 => 16007295563
 | 11 => 18543883624
 | 12 => 21141584440
 | 13 => 23790523474
 | 14 => 26483194688
 | _ => 0
def lowRealTailRMS(k:ℕ):ℚ:=(lowRmsTicks k:ℚ)/1073741824
def lowTrueCutQ(k:ℕ):ℚ:=(singleLowCutTicks k:ℚ)/1073741824
def lowUniformCos(k:ℕ):ℚ:=(((trueLowPhysicalArms k).getD 1 (0,0,0)).1:ℚ)/4096
def lowUniformSin(k:ℕ):ℚ:=(trueLowFirstSine k:ℚ)/4096
def lowTailRmsTicket(k:ℕ):Prop :=
 let c:=lowTrueCutQ k;let B:=lowRealTailRMS k
 0≤B ∧ 0≤lowUniformCos k ∧ (∑i:Fin k,(max (lowRootHQ k i-c) (c-lowRootLQ k i))^2)≤(k:ℚ)*B^2 ∧
 ∀i:Fin (k/2), let a:=(trueLowPhysicalArms k).getD (2*i.val+1) (0,0,0)
 (a.1:ℚ)/4096≤lowUniformCos k ∧ lowUniformSin k≤(a.2.1:ℚ)/4096
instance(k:ℕ):Decidable (lowTailRmsTicket k):=by unfold lowTailRmsTicket;infer_instance
theorem allTwelveOriginalRmsAndAngles : ∀m:Fin 12,lowTailRmsTicket (m.val+3) :=by decide +kernel
theorem trueUnboundedFoldedHermitePrice (m:ℕ)(hm:m≤11)(j:Fin ((m+3)/2))
 (ar:lowTrueArmChecks (m+3) (2*j.val+1)){z:ℂ}(y:0<z.im)(zr:z.re=singleLowRealCut (m+3)):
 let k:=m+3;let α:=((2*(j.val:ℝ)+1)/(k:ℝ))*π
 (cis α*windB (gammaRoot k) z).re ≤ (lowUniformCos k:ℝ)*(lowRealTailRMS k:ℝ)-z.im*(lowUniformSin k:ℝ):=by
 let k:=m+3;let r:=gammaRoot k;let c:=lowTrueCutQ k;let B:=lowRealTailRMS k
 let jn:=2*j.val+1;let α:=((jn:ℝ)/(k:ℝ))*π
 let last:Fin k:=⟨m+2,by dsimp [k];omega⟩;let pen:Fin k:=⟨m+1,by dsimp [k];omega⟩
 obtain ⟨hb,hc,total,angular⟩:=allTwelveOriginalRmsAndAngles ⟨m,by omega⟩
 have rr:∀i:Fin k,r i∈Icc ((lowRootLQ k i:ℚ):ℝ) ((lowRootHQ k i:ℚ):ℝ):=by
  intro i;convert (singleLowTrueGeometry m hm).1 i using 1 <;> norm_num [r,k,lowRootLQ,lowRootHQ,singleLowRootLo,singleLowRootHi,singleLowScale]
 have cz:z.re=(c:ℝ):=by rw [zr];simp [c,k,lowTrueCutQ,singleLowRealCut,singleLowScale]
 have ind(i:Fin k): (z.re-r i)^2 ≤ (max (lowRootHQ k i-c) (c-lowRootLQ k i):ℚ)^2 :=by
  have est:|z.re-r i| ≤ boxNormHi (lowRootLQ k i:ℝ) (lowRootHQ k i:ℝ) (c:ℝ) (c:ℝ):=
    (norm_in_rectangle (rr i) (show z.re∈Icc (c:ℝ) (c:ℝ) by rw [cz];exact ⟨le_rfl,le_rfl⟩)).2
  have s:=pow_le_pow_left₀ (abs_nonneg _) est 2
  rw [sq_abs] at s
  simpa only [boxNormHi,Rat.cast_max,Rat.cast_sub,Rat.cast_pow] using s
 have tp:0<(k:ℝ):=by dsimp [k];positivity
 have paid:vAvg (fun i=> (z.re-r i)^2)≤(B:ℝ)^2:=by
  unfold vAvg;rw [←Finset.mul_sum,←div_eq_inv_mul,(div_le_iff₀ tp)]
  apply (Finset.sum_le_sum (fun i _=>ind i)).trans
  rw [mul_comm];exact_mod_cast total
 have topB:=trueCommonHeightArithmeticCap r y (by exact_mod_cast hb:0≤(B:ℝ)) paid
 obtain ⟨_,_,_,_,left,right,inside⟩:=singleLowTrueGeometry m hm
 have sm:(0:Fin k) ≠ last:=by intro ee;have e:=Fin.ext_iff.mp ee;change 0=m+2 at e;omega
 have pm:pen≠last:=by intro ee;have e:=Fin.ext_iff.mp ee;change m+1=m+2 at e;omega
 have cone:=threeRootUpperCone r 0 pen last sm pm y (by rw [zr];exact inside) (by rw [zr];exact left) (by rw [zr];exact right)
 have h:=signedArmPricesFromTicks ar
 have eq:((((jn:ℚ)/k:ℚ):ℝ)*π)=α:=by unfold α;push_cast <;> rfl
 change 0 ≤ _ ∧ 0 < _ ∧ _ ≤ Real.sin (π/(k:ℝ)) ∧ _ ≤ Real.sin ((((jn:ℚ)/k:ℚ):ℝ)*π) ∧ Real.cos ((((jn:ℚ)/k:ℚ):ℝ)*π) ≤ _ ∧ _ at h
 rw [eq] at h
 have lo: (lowUniformSin k:ℝ)≤ Real.sin α:= (by exact_mod_cast (angular j).2 : (lowUniformSin k:ℝ) ≤ ((((trueLowPhysicalArms k).getD jn (0,0,0)).2.1:ℝ)/4096)).trans h.2.2.2.1
 have hi: Real.cos α ≤ (lowUniformCos k:ℝ):=h.2.2.2.2.1.trans (by exact_mod_cast (angular j).1)
 have sp:(0:ℝ)≤(lowUniformSin k:ℝ):=by simpa only [lowUniformSin,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using h.2.1.le
 have ds:0 ≤ Real.sin (π/(k:ℝ)):=le_trans (le_of_lt h.2.1) h.2.2.1
 have v:=signedPhysicalVerticalCut r y (ν:=0) (U:=(B:ℝ)) (a:=z.im) le_rfl (by exact_mod_cast hb) (norm_nonneg _) topB cone.1 cone.2 le_rfl
  (le_rfl:0≤(0:ℝ)) ds hi (by exact_mod_cast hc) sp lo y.le
 rw [zero_mul,max_eq_left y.le,mul_comm (lowUniformSin k:ℝ)] at v
 simpa only [jn,α,r,B,k,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using v
end Wick
end
open Set Finset Real Complex Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem trueGaussianRimFactor {c s:ℝ}(cp:0<c):
 Real.exp (s-c)*Real.sqrt (π/c)=π*gammaPDF c*Real.exp s:=by
  have ep:=Real.exp_add s (-c)
  have pi:=Real.sq_sqrt Real.pi_pos.le
  have pp:=Real.sqrt_pos.mpr Real.pi_pos;have cc:=Real.sqrt_pos.mpr cp
  have eq:Real.sqrt (π/c)=π/Real.sqrt (π*c):=by
   rw [Real.sqrt_div Real.pi_pos.le,Real.sqrt_mul Real.pi_pos.le]
   field_simp [pp.ne',cc.ne'];nlinarith only [pi]
  rw [eq,sub_eq_add_neg,ep];unfold gammaPDF;ring

/-- This is the entire genuine complex integral on the unbounded Euler ray, not a sampled value. -/
theorem oneOriginalUnboundedWingTicket (m:ℕ)(hm:m≤11)(j:Fin ((m+3)/2))
 (ar:lowTrueArmChecks (m+3) (2*j.val+1)){L:ℝ}(lp:0<L):
 let k:=m+3;let c:=singleLowRealCut k;let α:=((2*(j.val:ℝ)+1)/(k:ℝ))*π
 let d:ℝ:=(lowUniformSin k:ℝ);let A:ℝ:=(lowUniformCos k:ℝ)*(lowRealTailRMS k:ℝ)
 let rate(n:ℕ):ℝ:=(lowTrueWingPrice k n (2*j.val+1):ℝ)/16
 ‖dVert k c α (L:ℂ)/(π:ℂ)‖ ≤ gammaPDF c*((∑n∈range (16*k),Real.exp (L*rate n))/2+Real.exp (L*(A-8*k*d))/(L*d)):=by
 let k:=m+3;let c:=singleLowRealCut k;let α:=((2*(j.val:ℝ)+1)/(k:ℝ))*π
 let d:ℝ:=(lowUniformSin k:ℝ);let A:ℝ:=(lowUniformCos k:ℝ)*(lowRealTailRMS k:ℝ)
 let rate(n:ℕ):ℝ:=(lowTrueWingPrice k n (2*j.val+1):ℝ)/16
 let N:=16*k;let Y(n:ℕ):ℝ:=(n:ℝ)/2;let gain(n:ℕ):ℝ:=π*gammaPDF c*Real.exp (L*rate n)/2
 let u:=fun x:ℝ=>dWingSource k c L α x
 have cp:0<c:=(singleLowTrueGeometry m hm).2.1
 have dp:0<d:=by simpa only [d,lowUniformSin,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using (signedArmPricesFromTicks ar).2.1
 have inc:Monotone Y:=fun i j ij=>div_le_div_of_nonneg_right (by exact_mod_cast ij) (by norm_num)
 have zero:Y 0=0:=by norm_num [Y]
 have T:0≤Y N:=zero ▸ inc (Nat.zero_le _)
 have proj(y:ℝ)(yp:0<y):(cis α*windB (gammaRoot k) (dWingZ c y)).re≤A-y*d:=by
  simpa only [dWingZ,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,zero_mul,add_zero,zero_add,mul_one] using
    (trueUnboundedFoldedHermitePrice m hm j ar (z:=dWingZ c y) (by simpa [dWingZ] using yp) (by simp [dWingZ,c,k]))
 have each(i:ℕ)(ii:i<N):‖∫y:ℝ in Ioc (Y i) (Y (i+1)),u y‖≤gain i:=by
  have raw:=dWingSlab (k:=k) (α:=α) cp lp.le (inc (Nat.le_succ i)) (B:=rate i) (fun y hy=>by
   have b: (2*j.val+1)≤k:=by have d:=j.isLt;dsimp [k] at *;omega
   have d:0<y:=((zero ▸ inc (Nat.zero_le i)):0≤Y i).trans_lt hy.1
   have sl:(dWingZ c y).im∈Icc ((i:ℝ)/2) (((i:ℝ)+1)/2):=by
    simp only [dWingZ,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,zero_mul,zero_add,add_zero,mul_one]
    exact ⟨hy.1.le,by simpa only [Y,Nat.cast_succ] using hy.2⟩
   simpa only [α,k,rate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
     (actualFoldedArmPrice m i (2*j.val+1) hm ii b ar (z:=dWingZ c y) (by simpa [dWingZ] using d) (by simp [dWingZ,c,k]) sl))
  apply raw.trans_eq
  rw [trueGaussianRimFactor cp];dsimp only [Y,gain];push_cast;ring
 have inte:=truePhysicalGaussianWingInt k cp lp dp proj
 have i1:IntegrableOn u (Ioc 0 (Y N)):=inte.mono_set (fun _ h=>h.1)
 have i2:IntegrableOn u (Ioi (Y N)):=inte.mono_set (Ioi_subset_Ioi T)
 have blocks:=contour_chain Y gain N inc (by rw [zero];exact i1) each
 rw [zero] at blocks
 have tail:=truePhysicalGaussianWingTail (k:=k) cp lp dp T proj
 rw [trueGaussianRimFactor cp] at tail
 have whole:‖∫y:ℝ in Ioi 0,u y‖ ≤ (∑i∈range N,gain i)+π*gammaPDF c*Real.exp (L*(A-Y N*d))/(L*d):=by
  rw [←Ioc_union_Ioi_eq_Ioi T,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi i1 i2]
  exact (norm_add_le _ _).trans (add_le_add blocks tail)
 have endY:Y N=8*(k:ℝ):=by dsimp only [Y,N];push_cast;ring
 have sums:(∑i∈range N,gain i) = π*gammaPDF c*((∑i∈range N,Real.exp (L*rate i))/2):=by
  dsimp only [gain];rw [←Finset.sum_div,←Finset.mul_sum];ring
 rw [endY,sums] at whole
 change ‖dVert k c α (L:ℂ)/(π:ℂ)‖ ≤ gammaPDF c*((∑n∈range N,Real.exp (L*rate n))/2+Real.exp (L*(A-8*k*d))/(L*d))
 rw [dVert,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
 apply (div_le_iff₀ Real.pi_pos).2
 apply whole.trans_eq;ring
end Wick
end

section
open Set Finset Real
namespace Wick
def lowActualRateHistogramPage3p0 : List (ℤ×ℕ) := [(-307,2),(-300,2),(-293,2),(-286,2),(-279,2),(-272,2),(-265,2),(-258,2),(-251,2),(-244,2),(-237,2),(-230,2),(-224,2),(-217,2),(-210,2),(-203,2)]
def lowActualRateHistogramPage3p1 : List (ℤ×ℕ) := [(-196,2),(-189,2),(-182,2),(-175,2),(-168,2),(-161,2),(-154,2),(-147,2),(-140,2),(-134,2),(-127,2),(-120,2),(-113,2),(-106,2),(-99,2),(-92,2)]
def lowActualRateHistogramPage3p2 : List (ℤ×ℕ) := [(-85,2),(-78,2),(-71,2),(-64,2),(-57,2),(-51,2),(-44,2),(-37,2),(-33,2),(-29,2),(-26,2),(-23,2),(-20,2),(-18,2),(-17,2),(-16,2)]
def lowActualRateHistogramPage4p0 : List (ℤ×ℕ) := [(-128,152),(-124,2),(-120,2),(-116,4),(-112,4),(-108,2),(-104,2),(-100,4),(-96,2),(-92,4),(-88,4),(-84,2),(-80,2),(-76,4),(-72,4),(-68,2)]
def lowActualRateHistogramPage4p1 : List (ℤ×ℕ) := [(-64,2),(-60,4),(-56,4),(-52,2),(-48,4),(-44,4),(-40,2),(-36,6),(-32,6),(-28,2),(-20,2),(-16,2),(-8,2),(-4,2),(0,16)]
def lowActualRateHistogramPage5p0 : List (ℤ×ℕ) := [(-128,204),(-124,2),(-120,4),(-116,2),(-112,4),(-108,2),(-104,4),(-100,2),(-96,4),(-92,2),(-88,4),(-84,4),(-80,4),(-76,2),(-72,2),(-68,4)]
def lowActualRateHistogramPage5p1 : List (ℤ×ℕ) := [(-64,4),(-60,4),(-56,4),(-52,4),(-48,2),(-44,4),(-40,2),(-36,2),(-32,2),(-28,2),(-24,2),(-20,2),(-16,2),(-8,2),(-4,2),(0,4)]
def lowActualRateHistogramPage5p2 : List (ℤ×ℕ) := [(4,2),(8,2),(12,2),(16,4),(20,4),(24,8),(28,4)]
def lowActualRateHistogramPage6p0 : List (ℤ×ℕ) := [(-128,374),(-124,4),(-120,6),(-116,6),(-112,6),(-108,4),(-104,8),(-100,4),(-96,6),(-92,4),(-88,6),(-84,4),(-80,8),(-76,4),(-72,6),(-68,4)]
def lowActualRateHistogramPage6p1 : List (ℤ×ℕ) := [(-64,8),(-60,4),(-56,6),(-52,6),(-48,6),(-44,10),(-40,6),(-36,6),(-32,6),(-28,2),(-24,2),(-20,2),(-16,2),(-12,2),(-8,2),(-4,6)]
def lowActualRateHistogramPage6p2 : List (ℤ×ℕ) := [(0,2),(4,2),(8,2),(12,2),(16,2),(20,2),(24,2),(28,4),(32,2),(36,4),(40,4),(44,4),(48,8),(52,4),(56,2)]
def lowActualRateHistogramPage7p0 : List (ℤ×ℕ) := [(-128,458),(-124,6),(-120,8),(-116,2),(-112,6),(-108,4),(-104,6),(-100,4),(-96,8),(-92,4),(-88,6),(-84,4),(-80,6),(-76,2),(-72,8),(-68,4)]
def lowActualRateHistogramPage7p1 : List (ℤ×ℕ) := [(-64,4),(-60,2),(-56,4),(-52,2),(-48,6),(-44,2),(-40,4),(-36,4),(-32,2),(-28,4),(-24,10),(-20,6),(-16,4),(-12,4),(-8,2),(-4,6)]
def lowActualRateHistogramPage7p2 : List (ℤ×ℕ) := [(0,2),(4,2),(8,2),(12,2),(16,4),(20,2),(24,2),(28,2),(32,4),(36,2),(40,2),(44,2),(48,4),(52,2),(56,4),(60,4)]
def lowActualRateHistogramPage7p3 : List (ℤ×ℕ) := [(64,4),(68,6),(72,6),(76,6),(80,6)]
def lowActualRateHistogramPage8p0 : List (ℤ×ℕ) := [(-128,686),(-124,8),(-120,8),(-116,10),(-112,10),(-108,8),(-104,10),(-100,8),(-96,8),(-92,12),(-88,8),(-84,8),(-80,8),(-76,8),(-72,8),(-68,6)]
def lowActualRateHistogramPage8p1 : List (ℤ×ℕ) := [(-64,10),(-60,8),(-56,6),(-52,10),(-48,6),(-44,6),(-40,6),(-36,4),(-32,4),(-28,4),(-24,4),(-20,4),(-16,6),(-12,2),(-8,6),(-4,6)]
def lowActualRateHistogramPage8p2 : List (ℤ×ℕ) := [(0,18),(4,4),(8,2),(12,2),(16,4),(20,2),(24,2),(28,4),(32,2),(36,4),(40,2),(44,2),(48,4),(52,2),(56,4),(60,2)]
def lowActualRateHistogramPage8p3 : List (ℤ×ℕ) := [(64,4),(68,2),(72,4),(76,2),(80,6),(84,2),(88,6),(92,6),(96,6),(100,6),(104,6),(108,8)]
def lowActualRateHistogramPage9p0 : List (ℤ×ℕ) := [(-128,794),(-124,8),(-120,8),(-116,8),(-112,8),(-108,6),(-104,6),(-100,10),(-96,10),(-92,8),(-88,8),(-84,10),(-80,6),(-76,8),(-72,6),(-68,6)]
def lowActualRateHistogramPage9p1 : List (ℤ×ℕ) := [(-64,6),(-60,4),(-56,4),(-52,6),(-48,2),(-44,6),(-40,4),(-36,4),(-32,4),(-28,4),(-24,4),(-20,8),(-16,4),(-12,6),(-8,4),(-4,4)]
def lowActualRateHistogramPage9p2 : List (ℤ×ℕ) := [(0,4),(4,4),(8,4),(12,6),(16,2),(20,6),(24,6),(28,10),(32,12),(36,4),(40,2),(44,4),(48,2),(52,4),(56,4),(60,2)]
def lowActualRateHistogramPage9p3 : List (ℤ×ℕ) := [(64,4),(68,2),(72,4),(76,4),(80,2),(84,4),(88,4),(92,2),(96,4),(100,4),(104,6),(108,2),(112,6),(116,6),(120,6),(124,8)]
def lowActualRateHistogramPage9p4 : List (ℤ×ℕ) := [(128,6),(132,8),(136,10)]
def lowActualRateHistogramPage10p0 : List (ℤ×ℕ) := [(-128,1106),(-124,12),(-120,8),(-116,10),(-112,12),(-108,6),(-104,12),(-100,10),(-96,8),(-92,10),(-88,10),(-84,8),(-80,14),(-76,6),(-72,12),(-68,12)]
def lowActualRateHistogramPage10p1 : List (ℤ×ℕ) := [(-64,8),(-60,14),(-56,14),(-52,10),(-48,10),(-44,10),(-40,2),(-36,6),(-32,8),(-28,2),(-24,6),(-20,4),(-16,4),(-12,10),(-8,4),(-4,4)]
def lowActualRateHistogramPage10p2 : List (ℤ×ℕ) := [(0,6),(4,4),(8,6),(12,4),(16,4),(20,6),(24,4),(28,4),(32,6),(36,6),(40,2),(44,6),(48,6),(52,8),(56,6),(60,12)]
def lowActualRateHistogramPage10p3 : List (ℤ×ℕ) := [(64,10),(68,2),(72,4),(76,4),(80,4),(84,2),(88,4),(92,4),(96,4),(100,2),(104,4),(108,4),(112,4),(116,4),(120,4),(124,4)]
def lowActualRateHistogramPage10p4 : List (ℤ×ℕ) := [(128,6),(132,4),(136,6),(140,4),(144,6),(148,8),(152,6),(156,8),(160,10),(164,10),(168,6)]
def lowActualRateHistogramPage11p0 : List (ℤ×ℕ) := [(-128,1242),(-124,8),(-120,12),(-116,10),(-112,6),(-108,12),(-104,8),(-100,6),(-96,8),(-92,6),(-88,6),(-84,6),(-80,6),(-76,8),(-72,2),(-68,8)]
def lowActualRateHistogramPage11p1 : List (ℤ×ℕ) := [(-64,6),(-60,6),(-56,6),(-52,6),(-48,6),(-44,6),(-40,6),(-36,8),(-32,6),(-28,18),(-24,10),(-20,6),(-16,4),(-12,4),(-8,6),(-4,6)]
def lowActualRateHistogramPage11p2 : List (ℤ×ℕ) := [(0,6),(4,6),(8,4),(12,4),(16,6),(20,6),(24,6),(28,4),(32,4),(36,6),(40,6),(44,6),(48,4),(52,6),(56,4),(60,6)]
def lowActualRateHistogramPage11p3 : List (ℤ×ℕ) := [(64,4),(68,6),(72,6),(76,8),(80,6),(84,8),(88,8),(92,8),(96,10),(100,6),(104,4),(108,4),(112,4),(116,4),(120,4),(124,4)]
def lowActualRateHistogramPage11p4 : List (ℤ×ℕ) := [(128,4),(132,4),(136,4),(140,4),(144,4),(148,4),(152,6),(156,4),(160,6),(164,6),(168,4),(172,8),(176,6),(180,8),(184,8),(188,10)]
def lowActualRateHistogramPage11p5 : List (ℤ×ℕ) := [(192,10),(196,18)]
def lowActualRateHistogramPage12p0 : List (ℤ×ℕ) := [(-128,1624),(-124,12),(-120,10),(-116,10),(-112,12),(-108,8),(-104,8),(-100,8),(-96,10),(-92,8),(-88,12),(-84,10),(-80,14),(-76,14),(-72,10),(-68,14)]
def lowActualRateHistogramPage12p1 : List (ℤ×ℕ) := [(-64,12),(-60,14),(-56,10),(-52,10),(-48,6),(-44,8),(-40,6),(-36,8),(-32,8),(-28,6),(-24,6),(-20,8),(-16,8),(-12,6),(-8,6),(-4,8)]
def lowActualRateHistogramPage12p2 : List (ℤ×ℕ) := [(0,24),(4,6),(8,4),(12,4),(16,6),(20,6),(24,6),(28,6),(32,4),(36,6),(40,6),(44,6),(48,6),(52,4),(56,6),(60,6)]
def lowActualRateHistogramPage12p3 : List (ℤ×ℕ) := [(64,6),(68,6),(72,6),(76,4),(80,6),(84,6),(88,6),(92,6),(96,6),(100,6),(104,8),(108,6),(112,8),(116,10),(120,8),(124,10)]
def lowActualRateHistogramPage12p4 : List (ℤ×ℕ) := [(128,10),(132,6),(136,4),(140,4),(144,4),(148,4),(152,4),(156,6),(160,4),(164,4),(168,4),(172,6),(176,4),(180,6),(184,6),(188,4)]
def lowActualRateHistogramPage12p5 : List (ℤ×ℕ) := [(192,6),(196,6),(200,8),(204,8),(208,6),(212,8),(216,8),(220,10),(224,14),(228,22)]
def lowActualRateHistogramPage13p0 : List (ℤ×ℕ) := [(-128,1818),(-124,10),(-120,4),(-116,6),(-112,4),(-108,10),(-104,8),(-100,8),(-96,6),(-92,6),(-88,6),(-84,4),(-80,4),(-76,4),(-72,4),(-68,4)]
def lowActualRateHistogramPage13p1 : List (ℤ×ℕ) := [(-64,2),(-60,2),(-56,2),(-52,6),(-48,8),(-44,8),(-40,8),(-36,6),(-32,10),(-28,6),(-24,8),(-20,8),(-16,4),(-12,8),(-8,6),(-4,10)]
def lowActualRateHistogramPage13p2 : List (ℤ×ℕ) := [(0,8),(4,4),(8,8),(12,6),(16,8),(20,8),(24,6),(28,8),(32,14),(36,18),(40,6),(44,6),(48,6),(52,6),(56,6),(60,6)]
def lowActualRateHistogramPage13p3 : List (ℤ×ℕ) := [(64,6),(68,6),(72,6),(76,6),(80,6),(84,8),(88,4),(92,6),(96,6),(100,6),(104,6),(108,8),(112,6),(116,6),(120,6),(124,6)]
def lowActualRateHistogramPage13p4 : List (ℤ×ℕ) := [(128,6),(132,8),(136,8),(140,6),(144,8),(148,10),(152,8),(156,10),(160,10),(164,12),(168,4),(172,4),(176,6),(180,4),(184,4),(188,6)]
def lowActualRateHistogramPage13p5 : List (ℤ×ℕ) := [(192,4),(196,4),(200,6),(204,4),(208,8),(212,4),(216,6),(220,8),(224,4),(228,8),(232,8),(236,6),(240,8),(244,10),(248,8),(252,12)]
def lowActualRateHistogramPage13p6 : List (ℤ×ℕ) := [(256,14),(260,30)]
def lowActualRateHistogramPage14p0 : List (ℤ×ℕ) := [(-192,2118),(-190,6),(-188,2),(-186,10),(-184,10),(-182,4),(-180,6),(-178,6),(-176,10),(-174,2),(-172,6),(-170,8),(-168,6),(-166,2),(-164,4),(-162,10)]
def lowActualRateHistogramPage14p1 : List (ℤ×ℕ) := [(-160,4),(-158,6),(-156,4),(-154,2),(-152,6),(-150,6),(-148,4),(-146,2),(-144,8),(-142,4),(-140,2),(-138,8),(-136,4),(-134,4),(-132,4),(-130,4)]
def lowActualRateHistogramPage14p2 : List (ℤ×ℕ) := [(-128,6),(-126,4),(-124,6),(-122,4),(-120,4),(-118,4),(-116,6),(-114,4),(-112,6),(-110,6),(-108,4),(-106,2),(-104,10),(-102,2),(-100,6),(-98,2)]
def lowActualRateHistogramPage14p3 : List (ℤ×ℕ) := [(-96,8),(-94,6),(-92,2),(-90,8),(-88,6),(-86,4),(-84,4),(-82,6),(-80,6),(-78,4),(-76,8),(-74,4),(-72,12),(-70,6),(-68,8),(-66,6)]
def lowActualRateHistogramPage14p4 : List (ℤ×ℕ) := [(-64,8),(-62,8),(-60,4),(-56,8),(-52,2),(-50,2),(-48,2),(-42,4),(-38,2),(-36,2),(-34,2),(-30,2),(-28,2),(-24,8),(-20,2),(-16,2)]
def lowActualRateHistogramPage14p5 : List (ℤ×ℕ) := [(-14,2),(-12,2),(-10,8),(-8,2),(-6,4),(-4,4),(-2,2),(0,4),(2,4),(4,4),(6,4),(8,4),(10,4),(12,4),(14,2),(16,4)]
def lowActualRateHistogramPage14p6 : List (ℤ×ℕ) := [(18,4),(20,4),(22,6),(24,2),(26,4),(28,4),(30,2),(32,4),(34,6),(36,4),(38,2),(40,6),(42,2),(44,4),(46,4),(48,4)]
def lowActualRateHistogramPage14p7 : List (ℤ×ℕ) := [(50,4),(52,2),(54,6),(56,2),(58,4),(60,6),(62,8),(64,4),(66,8),(68,6),(70,6),(72,8),(74,4),(76,4),(78,2),(80,4)]
def lowActualRateHistogramPage14p8 : List (ℤ×ℕ) := [(82,2),(84,4),(86,2),(88,6),(90,2),(92,4),(94,2),(96,4),(98,2),(100,4),(102,4),(104,2),(106,4),(108,2),(110,4),(112,2)]
def lowActualRateHistogramPage14p9 : List (ℤ×ℕ) := [(114,6),(116,2),(118,4),(120,2),(122,4),(124,2),(126,6),(128,2),(130,4),(132,2),(134,4),(136,2),(138,6),(140,2),(142,4),(144,2)]
def lowActualRateHistogramPage14p10 : List (ℤ×ℕ) := [(146,4),(148,4),(150,4),(152,4),(154,2),(156,4),(158,2),(160,6),(162,2),(164,6),(166,2),(168,4),(170,6),(172,4),(174,4),(176,2)]
def lowActualRateHistogramPage14p11 : List (ℤ×ℕ) := [(178,6),(180,4),(182,6),(184,4),(186,4),(188,4),(190,8),(192,4),(194,4),(196,6),(198,6),(200,4),(202,2),(204,2),(206,4),(208,2)]
def lowActualRateHistogramPage14p12 : List (ℤ×ℕ) := [(210,2),(212,2),(214,4),(216,2),(218,2),(220,2),(222,4),(224,2),(226,2),(228,4),(230,2),(232,2),(234,2),(236,6),(238,2),(240,4)]
def lowActualRateHistogramPage14p13 : List (ℤ×ℕ) := [(242,2),(244,2),(246,4),(248,4),(250,4),(252,2),(254,2),(256,6),(258,2),(260,4),(262,4),(264,4),(266,4),(268,4),(270,4),(272,6)]
def lowActualRateHistogramPage14p14 : List (ℤ×ℕ) := [(274,2),(276,4),(278,6),(280,4),(282,6),(284,6),(286,6),(288,8),(290,14),(292,30)]
def lowActualRateHistogram : ℕ → List (ℤ×ℕ)
 | 3 => lowActualRateHistogramPage3p0 ++ lowActualRateHistogramPage3p1 ++ lowActualRateHistogramPage3p2
 | 4 => lowActualRateHistogramPage4p0 ++ lowActualRateHistogramPage4p1
 | 5 => lowActualRateHistogramPage5p0 ++ lowActualRateHistogramPage5p1 ++ lowActualRateHistogramPage5p2
 | 6 => lowActualRateHistogramPage6p0 ++ lowActualRateHistogramPage6p1 ++ lowActualRateHistogramPage6p2
 | 7 => lowActualRateHistogramPage7p0 ++ lowActualRateHistogramPage7p1 ++ lowActualRateHistogramPage7p2 ++ lowActualRateHistogramPage7p3
 | 8 => lowActualRateHistogramPage8p0 ++ lowActualRateHistogramPage8p1 ++ lowActualRateHistogramPage8p2 ++ lowActualRateHistogramPage8p3
 | 9 => lowActualRateHistogramPage9p0 ++ lowActualRateHistogramPage9p1 ++ lowActualRateHistogramPage9p2 ++ lowActualRateHistogramPage9p3 ++ lowActualRateHistogramPage9p4
 | 10 => lowActualRateHistogramPage10p0 ++ lowActualRateHistogramPage10p1 ++ lowActualRateHistogramPage10p2 ++ lowActualRateHistogramPage10p3 ++ lowActualRateHistogramPage10p4
 | 11 => lowActualRateHistogramPage11p0 ++ lowActualRateHistogramPage11p1 ++ lowActualRateHistogramPage11p2 ++ lowActualRateHistogramPage11p3 ++ lowActualRateHistogramPage11p4 ++ lowActualRateHistogramPage11p5
 | 12 => lowActualRateHistogramPage12p0 ++ lowActualRateHistogramPage12p1 ++ lowActualRateHistogramPage12p2 ++ lowActualRateHistogramPage12p3 ++ lowActualRateHistogramPage12p4 ++ lowActualRateHistogramPage12p5
 | 13 => lowActualRateHistogramPage13p0 ++ lowActualRateHistogramPage13p1 ++ lowActualRateHistogramPage13p2 ++ lowActualRateHistogramPage13p3 ++ lowActualRateHistogramPage13p4 ++ lowActualRateHistogramPage13p5 ++ lowActualRateHistogramPage13p6
 | 14 => lowActualRateHistogramPage14p0 ++ lowActualRateHistogramPage14p1 ++ lowActualRateHistogramPage14p2 ++ lowActualRateHistogramPage14p3 ++ lowActualRateHistogramPage14p4 ++ lowActualRateHistogramPage14p5 ++ lowActualRateHistogramPage14p6 ++ lowActualRateHistogramPage14p7 ++ lowActualRateHistogramPage14p8 ++ lowActualRateHistogramPage14p9 ++ lowActualRateHistogramPage14p10 ++ lowActualRateHistogramPage14p11 ++ lowActualRateHistogramPage14p12 ++ lowActualRateHistogramPage14p13 ++ lowActualRateHistogramPage14p14
 | _ => []
def lowWingStep(k:ℕ):ℤ:=if k=3 then 1 else if k=14 then 2 else 4
def lowWingFloor(k:ℕ):ℤ:=if k=3 then -320 else if k=14 then -192 else -128
def lowRoundWingTick(k:ℕ)(v:ℤ):ℤ:=max (lowWingFloor k) ((lowWingStep k)*(-((-v)/(lowWingStep k))))
theorem lowRoundWingTick_ge(k:ℕ)(v:ℤ):v≤lowRoundWingTick k v:=by
 have p:0<lowWingStep k:=by
  by_cases h:k=3
  · simp [lowWingStep,h]
  · by_cases g:k=14 <;> simp [lowWingStep,h,g]
 have rd:=Int.ediv_mul_le (-v) (ne_of_gt p)
 apply le_trans _ (le_max_right _ _)
 rw [mul_neg,mul_comm (lowWingStep k)];omega
def lowOnePhysicalArmRate(k j:ℕ):List ℤ :=
 let folded:=2*indexFold k j+1
 if folded=k then [] else (List.range (16*k)).map (fun n=>lowRoundWingTick k (lowTrueWingPrice k n folded))
def lowWholePhysicalRateList(k:ℕ):List ℤ:=(List.range k).flatMap (lowOnePhysicalArmRate k)
def lowExpandRateList(z:List (ℤ×ℕ)):List ℤ:=z.flatMap (fun p=>List.replicate p.2 p.1)
def lowRatePackingIdentity(k:ℕ):Prop :=
 (lowWholePhysicalRateList k).mergeSort (fun a b=>decide (a≤b)) = lowExpandRateList (lowActualRateHistogram k)
instance(k:ℕ):Decidable (lowRatePackingIdentity k):=by unfold lowRatePackingIdentity;infer_instance
end Wick
end
open Real Set Finset Complex OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem trueEveryFoldedAngularRay (k:ℕ)(lb:3≤k)(ub:k≤14)(j:Fin (k/2)):lowTrueArmChecks k (2*j.val+1):=by
 interval_cases k
 · exact truePhysicalArmSet3 j
 · exact truePhysicalArmSet4 j
 · exact truePhysicalArmSet5 j
 · exact truePhysicalArmSet6 j
 · exact truePhysicalArmSet7 j
 · exact truePhysicalArmSet8 j
 · exact truePhysicalArmSet9 j
 · exact truePhysicalArmSet10 j
 · exact truePhysicalArmSet11 j
 · exact truePhysicalArmSet12 j
 · exact truePhysicalArmSet13 j
 · exact truePhysicalArmSet14 j
theorem sumOfRealHermitePayments (N:ℕ)(f:ℕ→ℝ):((List.range N).map f).sum=∑n∈range N,f n:=by
 induction N with
 | zero=>simp
 | succ n ih=> rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih];simp
def actualHermiteInfiniteWingBill(k:ℕ)(L:ℝ):ℝ:=
 let d:ℝ:=(lowUniformSin k:ℝ);let A:ℝ:=(lowUniformCos k:ℝ)*(lowRealTailRMS k:ℝ)
 Real.exp (L*(A-8*k*d))/(L*d)
def actualBillForEveryOriginalArm(k j:ℕ)(L:ℝ):ℝ:=
 if 2*indexFold k j+1=k then 1 else
 (((lowOnePhysicalArmRate k j).map (fun (n:ℤ)=>(Real.exp (L*(n:ℝ)/16)))).sum)/2+actualHermiteInfiniteWingBill k L
theorem foldedRationalAngleEq (k:ℕ)[NeZero k](j:Fin k):
 modeAngle (positiveArm j)=((2*(indexFold k j:ℝ)+1)/(k:ℝ))*π:=by
 rw [folded_angle_q,indexFold_q];simp only [qArm,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one]
theorem trueBillCoversEveryOriginalArm (m:ℕ)(hm:m≤11)(j:Fin (m+3)){L:ℝ}(lp:0<L):
 let k:=m+3;let c:=singleLowRealCut k
 ‖oneMix k c (modeAngle (positiveArm j)) (L:ℂ)/(π:ℂ)‖ ≤ gammaPDF c*actualBillForEveryOriginalArm k j L:=by
 let k:=m+3;let c:=singleLowRealCut k;let s:=indexFold k j;let α:=modeAngle (positiveArm j)
 have E:α=((2*(s:ℝ)+1)/(k:ℝ))*π:=foldedRationalAngleEq k j
 have kp:0<(k:ℝ):=by dsimp [k];positivity
 have foldBound:2*s+1≤k:=by dsimp only [s,indexFold,k];have h:=j.isLt;omega
 by_cases eq:2*s+1=k
 · have he:(2*(s:ℝ)+1)=(k:ℝ):=by exact_mod_cast eq
   have pi:α=π:=by rw [E,he,div_self kp.ne',one_mul]
   change ‖oneMix k c α (L:ℂ)/(π:ℂ)‖ ≤ gammaPDF c*actualBillForEveryOriginalArm k j L
   rw [pi,oneMix,if_pos rfl,actualBillForEveryOriginalArm,if_pos eq,mul_one]
   exact oneWholePiWing (m+1) (singleLowTrueGeometry m hm).2.2.1 lp.le
 · have hs:s<k/2:=by omega
   have ne:α≠π:=by
    intro q;have xx:=E.symm.trans q
    have r:((2*(s:ℝ)+1)/(k:ℝ))=1:=mul_right_cancel₀ Real.pi_pos.ne' (by simpa only [one_mul] using xx : ((2*(s:ℝ)+1)/(k:ℝ))*π=1*π)
    have rr:2*(s:ℝ)+1=(k:ℝ):=by simpa only [one_mul] using (div_eq_iff kp.ne').mp r
    exact eq (by exact_mod_cast rr)
   let b:Fin (k/2):=⟨s,hs⟩
   have ar:=trueEveryFoldedAngularRay k (by dsimp [k];omega) (by dsimp [k];omega) b
   have ticket:=oneOriginalUnboundedWingTicket m hm b ar lp
   change ‖oneMix k c α (L:ℂ)/(π:ℂ)‖ ≤ gammaPDF c*actualBillForEveryOriginalArm k j L
   rw [oneMix,if_neg ne,E,actualBillForEveryOriginalArm,if_neg eq]
   apply ticket.trans
   refine mul_le_mul_of_nonneg_left (add_le_add ?_ (le_refl _)) (gamma_nonneg c)
   apply div_le_div_of_nonneg_right _ (by norm_num)
   rw [lowOnePhysicalArmRate,if_neg eq,List.map_map,sumOfRealHermitePayments]
   apply Finset.sum_le_sum;intro n hn
   change Real.exp (L*((lowTrueWingPrice k n (2*s+1):ℝ)/16))≤Real.exp (L*(lowRoundWingTick k (lowTrueWingPrice k n (2*s+1)):ℝ)/16)
   apply Real.exp_le_exp.mpr
   rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ (by norm_num)
   exact mul_le_mul_of_nonneg_left (by exact_mod_cast lowRoundWingTick_ge k (lowTrueWingPrice k n (2*s+1))) lp.le
end Wick
end

namespace Wick
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainG3:∀j:Fin 64, lowGainGeoOK 3 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainW3:∀j:Fin 64, lowGainWeightOK 3 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainG4:∀j:Fin 64, lowGainGeoOK 4 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainW4:∀j:Fin 64, lowGainWeightOK 4 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainG5:∀j:Fin 64, lowGainGeoOK 5 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainW5:∀j:Fin 64, lowGainWeightOK 5 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainG6:∀j:Fin 64, lowGainGeoOK 6 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainW6:∀j:Fin 64, lowGainWeightOK 6 j.val := by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainG7:∀j:Fin 64, lowGainGeoOK 7 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainW7:∀j:Fin 64, lowGainWeightOK 7 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainG8:∀j:Fin 64, lowGainGeoOK 8 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainW8:∀j:Fin 64, lowGainWeightOK 8 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainG9:∀j:Fin 64, lowGainGeoOK 9 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainW9:∀j:Fin 64, lowGainWeightOK 9 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainG10:∀j:Fin 64, lowGainGeoOK 10 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainW10:∀j:Fin 64, lowGainWeightOK 10 j.val := by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainG11:∀j:Fin 64, lowGainGeoOK 11 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainW11:∀j:Fin 64, lowGainWeightOK 11 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainG12:∀j:Fin 64, lowGainGeoOK 12 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainW12:∀j:Fin 64, lowGainWeightOK 12 j.val := by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainG13:∀j:Fin 64, lowGainGeoOK 13 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainW13:∀j:Fin 64, lowGainWeightOK 13 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainG14:∀j:Fin 64, lowGainGeoOK 14 j.val := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actualPhysicalGainW14:∀j:Fin 64, lowGainWeightOK 14 j.val := by decide +kernel
end Wick

open Set Finset Real MeasureTheory
noncomputable section
namespace Wick
theorem trueEveryLowGainPanel(k:ℕ)(hm:3≤k)(hk:k≤14)(j:Fin 64):lowGainGeoOK k j.val ∧ lowGainWeightOK k j.val:=by
 interval_cases k
 · exact ⟨actualPhysicalGainG3 j,actualPhysicalGainW3 j⟩
 · exact ⟨actualPhysicalGainG4 j,actualPhysicalGainW4 j⟩
 · exact ⟨actualPhysicalGainG5 j,actualPhysicalGainW5 j⟩
 · exact ⟨actualPhysicalGainG6 j,actualPhysicalGainW6 j⟩
 · exact ⟨actualPhysicalGainG7 j,actualPhysicalGainW7 j⟩
 · exact ⟨actualPhysicalGainG8 j,actualPhysicalGainW8 j⟩
 · exact ⟨actualPhysicalGainG9 j,actualPhysicalGainW9 j⟩
 · exact ⟨actualPhysicalGainG10 j,actualPhysicalGainW10 j⟩
 · exact ⟨actualPhysicalGainG11 j,actualPhysicalGainW11 j⟩
 · exact ⟨actualPhysicalGainG12 j,actualPhysicalGainW12 j⟩
 · exact ⟨actualPhysicalGainG13 j,actualPhysicalGainW13 j⟩
 · exact ⟨actualPhysicalGainG14 j,actualPhysicalGainW14 j⟩
theorem trueLowGainEndpoints:∀m:Fin 12, let k:=m.val+3;let last:Fin k:=⟨m.val+2,by omega⟩
 lowGainJ k 0=singleLowCutTicks k ∧ lowGainJ k 64=singleLowA k last :=by decide +kernel
theorem genuineSumAllSixtyFourGainPayments (m:ℕ)(hm:m≤11){L:ℝ}(lp:0≤L):
 let k:=m+3;let c:=singleLowRealCut k
 (∑j∈range 64,singleLowGainPayment k j*(Real.exp (L*singleLowGainRate k j)-1)) ≤
 dLastExp (m+1) c L-mass (Ioc c (gRight (m+1))):=by
 let k:=m+3;let c:=singleLowRealCut k;let r:=gammaRoot k;let b:=gRight (m+1)
 let last:Fin k:=⟨m+2,by dsimp [k];omega⟩
 let s:ℕ→ℝ:=fun i=>((singleLowTickQ (lowGainJ k (min i 64)):ℚ):ℝ)
 let a:ℕ→ℝ:=fun j=>singleLowGainPayment k j*(Real.exp (L*singleLowGainRate k j)-1)
 have cert(j:ℕ)(h:j<64):lowGainGeoOK k j ∧ lowGainWeightOK k j:=
  trueEveryLowGainPanel k (by dsimp [k];omega) (by dsimp [k];omega) ⟨j,h⟩
 have cp:0<c:=(singleLowTrueGeometry m hm).2.1
 have en:=trueLowGainEndpoints ⟨m,by omega⟩
 change lowGainJ k 0=singleLowCutTicks k ∧ lowGainJ k 64=singleLowA k last at en
 have z:s 0=c:=by simp only [s,min_eq_left (Nat.zero_le 64),en.1,singleLowTickQ,c,singleLowRealCut,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
 have e:s 64 = singleLowRootLo k last:=by simp only [s,min_self,en.2,singleLowTickQ,singleLowRootLo,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
 have hi:s 64≤b:=e.trans_le (((singleLowTrueGeometry m hm).1 last).1.trans (gmax (m+1) last))
 have asc:Monotone s:=monotone_nat_of_le_succ (fun i=>by
   by_cases hh:i<64
   · have ix:lowGainJ k i≤lowGainJ k (i+1):=(cert i hh).1.2.1
     simp only [s,min_eq_left hh.le,min_eq_left (show i+1≤64 by omega),singleLowTickQ,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
     apply div_le_div_of_nonneg_right _ (by norm_num [singleLowScale]);exact_mod_cast ix
   · simp only [s,min_eq_right (by omega:64 ≤ i),min_eq_right (by omega:64 ≤ i+1)];exact le_rfl)
 have each(j:ℕ)(hi:j<64):a j ≤ ∫ x:ℝ in Ioc (s j) (s (j+1)),oneTrueGainDensity r L x:=by
  have t:=trueLowGainTicketSound m j hm (cert j hi).1 (cert j hi).2 lp
  simpa only [s,min_eq_left hi.le,min_eq_left (show j+1≤64 by omega),k,r,a] using t
 have val:=oneGainCashSum r s a 64 lp (z ▸ cp.le) asc hi each
 rw [z] at val
 exact val.trans_eq (physicalLastGainIdentity (m+1) cp.le)
end Wick
end

open Set Finset Real MeasureTheory OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem everyPositiveGaussianMass {t c:ℝ}(p:0≤t): mass (Ioc t c)≤1:=by
 have tot:=normal_moment 3 0
 simp [momentC] at tot
 change 1=mass (Ioi 0) at tot
 rw [tot];unfold mass
 exact setIntegral_mono_set gamma_int (ae_of_all _ gamma_nonneg) (Filter.Eventually.of_forall (fun x (hx:x∈Ioc t c)=>p.trans_lt hx.1))

theorem actualLowFirstAngleTicket(m:ℕ)(hm:m≤11):lowTrueArmChecks (m+3) 1:=by
 interval_cases m
 · exact truePhysicalArmSet3 0
 · exact truePhysicalArmSet4 0
 · exact truePhysicalArmSet5 0
 · exact truePhysicalArmSet6 0
 · exact truePhysicalArmSet7 0
 · exact truePhysicalArmSet8 0
 · exact truePhysicalArmSet9 0
 · exact truePhysicalArmSet10 0
 · exact truePhysicalArmSet11 0
 · exact truePhysicalArmSet12 0
 · exact truePhysicalArmSet13 0
 · exact truePhysicalArmSet14 0
theorem lowMatchedLobeValue (m j:ℕ)(hm:m≤11)(hj:j < m+3)(ticket:lowActualPositiveLobeTicket (m+3) j)
 {x:ℝ}(hx:x∈Ioc (hcut (m+3) j) (hcut (m+3) (j+1))):
 let k:=m+3;let z:=lowCentralQ k j;let a:ℚ:=(z.a:ℚ)/65536
 let w:ℚ:=(z.w:ℚ)/83076749736557242056487941267521536;let b:ℚ:=(z.b:ℚ)/256
 0≤(lowCentralLeftQ k j:ℝ) ∧ (lowCentralLeftQ k j:ℝ)<x ∧
 (∀c:ℝ,mass (Ioc (lowCentralLeftQ k j:ℝ) c)≤(w:ℝ)) ∧ |gammaP k x|≤(a:ℝ)^k ∧
 ampP (gammaRoot k) x*Real.cos (π/(k:ℝ))≤(b:ℝ):=by
 let k:=m+3;let z:=lowCentralQ k j
 let u:ℚ:=(z.u:ℚ)/1073741824;let v:ℚ:=(z.v:ℚ)/1073741824;let a:ℚ:=(z.a:ℚ)/65536
 let w:ℚ:=(z.w:ℚ)/83076749736557242056487941267521536;let b:ℚ:=(z.b:ℚ)/256
 let t:=lowCentralLeftQ k j;let d:ℚ:=(z.d:ℚ)/16777216;let q:=((trueLowPhysicalArms k).getD 1 (0,0,0)).1
 let co:ℚ:=(q:ℚ)/4096
 change 0≤a ∧ 0≤co ∧ a*co≤b ∧ 0≤t ∧ (1≤w ∨ (0<t ∧ 0<d ∧ d^2≤piQL*t ∧ fineHiVal (-t)/d≤w)) ∧
  (if j=0 then (∏ i:Fin k,lowRootHQ k i) ≤ a^k else
    u≤v ∧ (∀i:Fin k, (i.val<j ∧ lowRootHQ k i<u) ∨ (j ≤ i.val ∧ v<lowRootLQ k i)) ∧
    0≤∑i:Fin k,(u-lowRootLQ k i)⁻¹ ∧ (∑i:Fin k,(v-lowRootHQ k i)⁻¹)≤0 ∧
    (∏i:Fin k,max (lowRootHQ k i-u) (v-lowRootLQ k i))≤a^k) at ticket
 rcases ticket with ⟨an,cn,price,tn,ww,shape⟩
 have tt:0≤(t:ℝ):=by exact_mod_cast tn
 have aa:0≤(a:ℝ):=by exact_mod_cast an
 have rr:∀i:Fin k,gammaRoot k i∈Icc ((lowRootLQ k i:ℚ):ℝ) ((lowRootHQ k i:ℚ):ℝ):=by
  intro i;convert (singleLowTrueGeometry m hm).1 i using 1 <;> norm_num [k,lowRootLQ,lowRootHQ,singleLowRootLo,singleLowRootHi,singleLowScale]
 have tx:(t:ℝ)<x:=by
  cases j with
  | zero=> simpa [t,lowCentralLeftQ,hcut_zero] using hx.1
  | succ j=>
    have h:((singleLowA k ⟨j,by omega⟩:ℤ):ℝ)/1073741824≤gammaRoot k ⟨j,by omega⟩:=by simpa [lowRootLQ] using (rr ⟨j,by omega⟩).1
    have th:(t:ℝ)=((singleLowA k ⟨j,by omega⟩:ℤ):ℝ)/1073741824:=by simp [t,lowCentralLeftQ,singleLowA]
    rw [th];apply h.trans_lt;have hh:=hx.1;change hcut k (j+1)<x at hh;rw [hcut_succ (by dsimp only [k];omega:j<k)] at hh;exact hh
 have cash(c:ℝ):mass (Ioc (t:ℝ) c)≤(w:ℝ):=by
  rcases ww with h|⟨up,dp,rad,wc⟩
  · exact (everyPositiveGaussianMass tt).trans (by exact_mod_cast h)
  · exact (dTailMass (by exact_mod_cast up:0<(t:ℝ))).trans ((dPdfHi up dp rad).trans (by exact_mod_cast wc))
 have cap:|gammaP k x|≤(a:ℝ)^k:=by
  by_cases je:j=0
  · subst j
    rw [if_pos rfl] at shape
    have cut:=trueFirstPositiveLobeCap hx
    apply cut.trans
    have p0:|gammaP k 0|=∏i:Fin k,gammaRoot k i:=by unfold gammaP;rw [Finset.abs_prod];apply Finset.prod_congr rfl;intro i _;simp [abs_of_pos (gammaRoot_pos i)]
    rw [p0]
    apply (Finset.prod_le_prod (s:=Finset.univ) (fun i _=>(gammaRoot_pos i).le) (fun i _=>(rr i).2)).trans
    exact_mod_cast shape
  · rw [if_neg je] at shape;obtain ⟨uv,loc,ul,vh,pr⟩:=shape
    apply realCentreLobeBracket k j hj _ _ rr hx (by exact_mod_cast uv:u≤(v:ℝ))
    · intro i;rcases loc i with ⟨jv,vv⟩|⟨jv,vv⟩
      · exact Or.inl ⟨jv,by exact_mod_cast vv⟩
      · exact Or.inr ⟨jv,by exact_mod_cast vv⟩
    · exact_mod_cast ul
    · exact_mod_cast vh
    · unfold boxNormHi;exact_mod_cast pr
 have a0:0≤ampP (gammaRoot k) x:=by unfold ampP;apply Real.rpow_nonneg;exact Finset.prod_nonneg (fun _ _=>abs_nonneg _)
 have av:ampP (gammaRoot k) x≤(a:ℝ):=by
  apply (pow_le_pow_iff_left₀ a0 aa (NeZero.ne k)).mp
  have v0:=dAmpMoment k 1 (NeZero.ne k) x;simp only [Nat.mul_one,pow_one] at v0;rw [v0];exact cap
 have tc:=actualLowFirstAngleTicket m hm
 have st:Real.cos (π/(k:ℝ))≤(co:ℝ):=by
  have h:=(signedArmPricesFromTicks tc).2.2.2.2.1
  change Real.cos (((((1:ℕ):ℚ)/k:ℚ):ℝ)*π)≤(q:ℝ)/4096 at h
  have eq:(((((1:ℕ):ℚ)/k:ℚ):ℝ)*π)=π/(k:ℝ):=by push_cast;ring
  rw [eq] at h;simpa only [co,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using h
 have last:ampP (gammaRoot k) x*Real.cos (π/(k:ℝ))≤(b:ℝ):=
   (mul_le_mul_of_nonneg_left st a0).trans ((mul_le_mul_of_nonneg_right av (by exact_mod_cast cn)).trans (by exact_mod_cast price))
 exact ⟨tt,tx,cash,cap,last⟩
end Wick
end

open Set Finset Real MeasureTheory
noncomputable section
namespace Wick
/-- The selected positive lobe charges use tail indicators. They may overlap: since all
charges are nonnegative, one matching charge suffices pointwise. -/
theorem oneOriginalSignedLobeBill {ι:Type*} (I:Finset ι)(m:ℕ){c L:ℝ}(lp:0≤L)(s w r:ι→ℝ)
 (sl:∀i∈I,0 ≤ s i)(weights:∀i∈I,mass (Ioc (s i) c) ≤ w i)
 (cover:∀x∈Ioc 0 c,0<gammaP (m+3) x →
   ∃i∈I, s i<x ∧ ampP (gammaRoot (m+3)) x * Real.cos (π/((m+3:ℕ):ℝ)) ≤ r i):
 -(∑i∈I,w i*Real.exp (L*r i)) ≤ ((m+3:ℕ):ℝ)⁻¹*modeBlock (gammaRoot (m+3)) modeAngle L 0 c:=by
 classical
 let k:=m+3;let T:=Ioc 0 c
 let F:=fun (i:ι) (x:ℝ)=>(Ioc (s i) c).indicator gammaPDF x * Real.exp (L*r i)
 let G:=fun x:ℝ=>(k:ℝ)⁻¹*modeDensity (gammaRoot k) modeAngle L x
 have fp(i:ι)(x:ℝ):0≤F i x:=by dsimp only [F];apply mul_nonneg _ (Real.exp_pos _).le;apply Set.indicator_nonneg;intro a _;exact gamma_nonneg _
 have gi:IntegrableOn G T:=(modeBlock_int (gammaRoot k) modeAngle L 0 c le_rfl).const_mul _
 have fint(i:ι):IntegrableOn (F i) T:=((gamma_int.mono_set (fun _ hx=>hx.1)).indicator measurableSet_Ioc).mul_const _
 have mono(x:ℝ)(hx:x∈T): -(∑i∈I,F i x) ≤ G x:=by
  have eq:G x=gammaPDF x*((k:ℝ)⁻¹*(∑j:Fin k,(mode (gammaRoot k) (modeAngle j) L x).re)):=by dsimp only [G,modeDensity];ring
  rw [eq]
  by_cases p:0<gammaP k x
  · obtain ⟨i,ii,left,tariff⟩:=cover x hx p
    have low:=signedCutShellLower m L x lp p.le
    have sh: -Real.exp (L*r i)≤((k:ℝ)⁻¹*(∑j:Fin k,(mode (gammaRoot k) (modeAngle j) L x).re)):=by
      apply le_trans _ low;apply neg_le_neg;apply Real.exp_le_exp.mpr
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left tariff lp
    have sm:=Finset.single_le_sum (s:=I) (f:=fun a=>F a x) (fun a _=>fp a x) ii
    refine (neg_le_neg sm).trans ?_;have ee: F i x=gammaPDF x*Real.exp (L*r i):=by simp only [F,Set.indicator_of_mem (show x∈Ioc (s i) c from ⟨left,hx.2⟩)]
    rw [ee,←mul_neg];exact mul_le_mul_of_nonneg_left sh (gamma_nonneg _)
  · have sh:=nonnegativeCutShell m L x lp (le_of_not_gt p)
    exact (neg_nonpos.mpr (Finset.sum_nonneg (fun a _=>fp a x))).trans (mul_nonneg (gamma_nonneg _) (zero_le_one.trans sh))
 have sub: ∀i∈I, (Ioc (s i) c)⊆T:=fun i ii _ h=>⟨(sl i ii).trans_lt h.1,h.2⟩
 have fi(i:ι)(ii:i∈I):(∫x:ℝ in T,F i x)=mass (Ioc (s i) c)*Real.exp (L*r i):=by
   dsimp only [F];rw [integral_mul_const,setIntegral_indicator measurableSet_Ioc,Set.inter_eq_right.mpr (sub i ii)];rfl
 have cmp:=setIntegral_mono_on ((integrable_finsetSum I (fun i _=>fint i)).neg) gi measurableSet_Ioc mono
 change (∫ x:ℝ in T, -(∑ i∈I,F i x)) ≤ ∫ x:ℝ in T,G x at cmp
 rw [integral_neg,integral_finsetSum I (fun i _=>fint i)] at cmp
 have gg:(∫x:ℝ in T,G x)=(k:ℝ)⁻¹*modeBlock (gammaRoot k) modeAngle L 0 c:=by
   dsimp only [G,T,modeBlock];rw [integral_const_mul,interval_modes_sum _ _ _ _ _ le_rfl];rfl
 rw [gg] at cmp
 apply le_trans _ cmp;apply neg_le_neg;apply Finset.sum_le_sum;intro i ii
 rw [fi i ii];exact mul_le_mul_of_nonneg_right (weights i ii) (Real.exp_pos _).le
end Wick
end

open Set Real Finset MeasureTheory
noncomputable section
namespace Wick
def lowMaxLobeAmplitude : ℕ → ℚ
 | 3 => 93519/65536
 | 4 => 146981/65536
 | 5 => 212266/65536
 | 6 => 287025/65536
 | 7 => 369639/65536
 | 8 => 458890/65536
 | 9 => 553830/65536
 | 10 => 653703/65536
 | 11 => 757897/65536
 | 12 => 865909/65536
 | 13 => 977321/65536
 | 14 => 1091780/65536
 | _ => 0
def lowRealLobeA(k j:ℕ):ℚ:=((lowCentralQ k j).a:ℚ)/65536
def lowRealLobeW(k j:ℕ):ℚ:=((lowCentralQ k j).w:ℚ)/83076749736557242056487941267521536
def lowRealLobeB(k j:ℕ):ℚ:=((lowCentralQ k j).b:ℚ)/256
theorem trueLowFullLobeTicket(k:ℕ)(hm:3≤k)(hk:k≤14)(j:Fin k)(p:(k-j.val)%2=0):lowActualPositiveLobeTicket k j.val:=by
 interval_cases k
 · exact actualAllLobeRows3 j p
 · exact actualAllLobeRows4 j p
 · exact actualAllLobeRows5 j p
 · exact actualAllLobeRows6 j p
 · exact actualAllLobeRows7 j p
 · exact actualAllLobeRows8 j p
 · exact actualAllLobeRows9 j p
 · exact actualAllLobeRows10 j p
 · exact actualAllLobeRows11 j p
 · exact actualAllLobeRows12 j p
 · exact actualAllLobeRows13 j p
 · exact actualAllLobeRows14 j p
theorem trueCapOnAllPositiveLobes : ∀m:Fin 12, ∀j:Fin (m.val+3), ((m.val+3-j.val)%2=0) → lowRealLobeA (m.val+3) j.val≤lowMaxLobeAmplitude (m.val+3):=by decide +kernel
theorem lowActualGapHasEndpoint (k j:ℕ)(hj:j<k):
 hcut k (j+1)∈Ioc (hcut k j) (hcut k (j+1)):=by
 refine ⟨?_,le_rfl⟩
 cases j with
 | zero=>rw [hcut_zero,hcut_succ hj];exact gammaRoot_pos _
 | succ b=>
  rw [hcut_succ hj,hcut_succ (by omega:b<k)]
  exact gammaRoot_inc k (show (⟨b,by omega⟩:Fin k) < ⟨b+1,hj⟩ from Fin.mk_lt_mk.mpr (by omega))

theorem originalHermiteAllCentralCharges (m:ℕ)(hm:m≤11){L:ℝ}(lp:0≤L):
 let k:=m+3;let c:=singleLowRealCut k
 let I:Finset (Fin k):=Finset.univ.filter (fun j=>(k-j.val)%2=0)
 (-(∑j∈I,(lowRealLobeW k j:ℝ)*Real.exp (L*(lowRealLobeB k j:ℝ)))≤(k:ℝ)⁻¹*modeBlock (gammaRoot k) modeAngle L 0 c) ∧
 (∀x∈Ioc 0 c, gammaP k x≤(lowMaxLobeAmplitude k:ℝ)^k):=by
 let k:=m+3;let c:=singleLowRealCut k
 let I:Finset (Fin k):=Finset.univ.filter (fun j=>(k-j.val)%2=0)
 have lb:3≤k:=by dsimp [k];omega
 have ub:k≤14:=by dsimp [k];omega
 have tt(j:Fin k)(jj:j∈I):lowActualPositiveLobeTicket k j.val:=
   trueLowFullLobeTicket k lb ub j (Finset.mem_filter.mp jj).2
 have mat(j:Fin k)(jj:j∈I):=lowMatchedLobeValue m j.val hm j.isLt (tt j jj) (lowActualGapHasEndpoint k j.val j.isLt)
 have bound:c≤gRight (m+1):=(singleLowTrueGeometry m hm).2.2.2.1
 have pick(x:ℝ)(hx:x∈Ioc 0 c)(p:0<gammaP k x):∃j∈I,x∈Ioc (hcut k j.val) (hcut k (j.val+1)):=by
  obtain ⟨v,hv,par,q⟩:=positiveOriginalGap m bound hx p
  exact ⟨⟨v,hv⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,par⟩,q⟩
 constructor
 · apply oneOriginalSignedLobeBill I m lp (fun j=>(lowCentralLeftQ k j:ℝ)) (fun j=>(lowRealLobeW k j:ℝ)) (fun j=>(lowRealLobeB k j:ℝ))
   · intro j jj;exact (mat j jj).1
   · intro j jj;exact (mat j jj).2.2.1 c
   · intro x hx p;obtain ⟨j,jj,h⟩:=pick x hx p
     have m0:=lowMatchedLobeValue m j.val hm j.isLt (tt j jj) h
     exact ⟨j,jj,m0.2.1,m0.2.2.2.2⟩
 · intro x hx
   by_cases p:0<gammaP k x
   · obtain ⟨j,jj,h⟩:=pick x hx p
     have m0:=lowMatchedLobeValue m j.val hm j.isLt (tt j jj) h
     have aa:0≤(lowRealLobeA k j:ℝ):=by
       have qq:0≤((lowCentralQ k j).a:ℚ)/65536:=(tt j jj).1
       dsimp only [lowRealLobeA];exact_mod_cast qq
     have larger:(lowRealLobeA k j:ℝ)≤(lowMaxLobeAmplitude k:ℝ):=by
       exact_mod_cast trueCapOnAllPositiveLobes ⟨m,by omega⟩ j (Finset.mem_filter.mp jj).2
     exact (le_abs_self _).trans (m0.2.2.2.1.trans (pow_le_pow_left₀ aa larger k))
   · have none:(0:ℚ)≤lowMaxLobeAmplitude k:=by
       have e:∀n:Fin 12, 0≤lowMaxLobeAmplitude (n.val+3):=by decide +kernel
       exact e ⟨m,by omega⟩
     exact (le_of_not_gt p).trans (pow_nonneg (by exact_mod_cast none) k)
end Wick
end
open Set MeasureTheory Real OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem trueUnboundedGaussianTailFromOriginalCut {c:ℝ}(cp:0<c):1-mass (Ioc 0 c)≤gammaPDF c:=by
 let C:ℝ:=(Real.sqrt (π*c))⁻¹
 let f:=fun x:ℝ=>C*Real.exp ((-1:ℝ)*x)
 have fi:IntegrableOn f (Ioi c):=(integrableOn_exp_mul_Ioi (by norm_num:(-1:ℝ)<0) c).const_mul C
 have zi:IntegrableOn gammaPDF (Ioi c):=gamma_int.mono_set (Ioi_subset_Ioi cp.le)
 have ineq(x:ℝ)(hx:x∈Ioi c):gammaPDF x≤f x:=by
   dsimp only [f,C,gammaPDF];rw [neg_one_mul,mul_comm (Real.sqrt (π*c))⁻¹,←div_eq_mul_inv]
   exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr (mul_pos Real.pi_pos cp)) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx.le Real.pi_pos.le))
 have h:=setIntegral_mono_on zi fi measurableSet_Ioi ineq
 have tail:mass (Ioi c)≤gammaPDF c:=by
  apply h.trans_eq _;change (∫x:ℝ in Ioi c,C*Real.exp ((-1)*x))=_
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num:(-1:ℝ)<0)];simp [C,gammaPDF,div_eq_mul_inv,mul_comm]
 have tot:=normal_moment 3 0
 simp [momentC] at tot;change 1=mass (Ioi 0) at tot
 have parts:mass (Ioc 0 c)+mass (Ioi c)=mass (Ioi 0):=by
  unfold mass
  rw [←setIntegral_union (f:=gammaPDF) Ioc_disjoint_Ioi_same measurableSet_Ioi (gamma_int.mono_set (fun _ h=>h.1)) (gamma_int.mono_set (Ioi_subset_Ioi cp.le)),Ioc_union_Ioi_eq_Ioi cp.le]
 linarith only [tot,parts,tail]
def trueLowSqrtPiCutTicks : ℕ → ℤ
 | 3 => 51505714
 | 4 => 66493591
 | 5 => 75315455
 | 6 => 89824214
 | 7 => 102968521
 | 8 => 115065198
 | 9 => 126325604
 | 10 => 136898963
 | 11 => 146895050
 | 12 => 156397442
 | 13 => 165471391
 | 14 => 174169110
 | _ => 1
def trueLowPdfUpperTicks : ℕ → ℤ
 | 3 => 1347295999744109869729410838484809
 | 4 => 141237927909702109483673420840355
 | 5 => 30299612375962731813109502736792
 | 6 => 1691223838662718855796560912514
 | 7 => 84006255417663241267469611355
 | 8 => 3808311326542971144099704202
 | 9 => 160407168835241192744491385
 | 10 => 6359541748293885475114177
 | 11 => 239648590475126823775835
 | 12 => 8648124707542022016348
 | 13 => 300630010645486164544
 | 14 => 10114553109015038073
 | _ => 1

def trueCutQ(k:ℕ):ℚ:=(singleLowCutTicks k:ℚ)/(singleLowScale:ℚ)
def trueLowSqrtPiCut(k:ℕ):ℚ:=(trueLowSqrtPiCutTicks k:ℚ)/16777216
def trueLowPdfUpper(k:ℕ):ℚ:=(trueLowPdfUpperTicks k:ℚ)/83076749736557242056487941267521536
def trueLowPdfCheck(k:ℕ):Prop :=
 let c:=trueCutQ k;let d:=trueLowSqrtPiCut k;0<c ∧ 0<d ∧ d^2≤piQL*c ∧ fineHiVal (-c)/d≤trueLowPdfUpper k
instance(k:ℕ):Decidable (trueLowPdfCheck k):=by unfold trueLowPdfCheck;infer_instance
theorem originalLowCutDensityTicket (k:ℕ)(cert:trueLowPdfCheck k):
 gammaPDF (singleLowRealCut k) ≤ (trueLowPdfUpper k:ℝ):=by
 have p:=dPdfHi cert.1 cert.2.1 cert.2.2.1
 have s:((trueCutQ k:ℚ):ℝ)=singleLowRealCut k:=by simp [trueCutQ,singleLowRealCut]
 rw [←s];apply p.trans
 exact_mod_cast cert.2.2.2
set_option maxHeartbeats 1500000 in
theorem trueAllTwelveDensityCharges : ∀j:Fin 12,trueLowPdfCheck (j.val+3) :=by decide +kernel
end Wick
end

open Real Set Finset Complex OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def wholeHermiteLastLobeGain(k:ℕ)(L:ℝ):ℝ:=
 ∑n∈range 64,singleLowGainPayment k n*(Real.exp (L*singleLowGainRate k n)-1)
def trueHermiteFiniteWingCount : List ℕ→ℕ→ℕ
 | [],_=>0
 | a::xs,k=>if 2*indexFold k a+1=k then trueHermiteFiniteWingCount xs k+1 else trueHermiteFiniteWingCount xs k
theorem trueSumOfRegisteredHermiteWings(k:ℕ)(L:ℝ)(xs:List ℕ):
 ((xs.map (fun j=>actualBillForEveryOriginalArm k j L)).sum)=
 (((xs.flatMap (lowOnePhysicalArmRate k)).map (fun (t:ℤ)=>Real.exp (L*(t:ℝ)/16))).sum)/2+
 (trueHermiteFiniteWingCount xs k:ℝ)+((xs.length:ℝ)-(trueHermiteFiniteWingCount xs k:ℝ))*actualHermiteInfiniteWingBill k L:=by
 induction xs with
 | nil=>simp [trueHermiteFiniteWingCount]
 | cons a xs ih=>
   by_cases e:2*indexFold k a+1=k
   · simp only [List.map_cons,List.sum_cons,List.flatMap_cons,ih,List.map_append,List.sum_append,List.length_cons,Nat.cast_add,Nat.cast_one]
     simp only [actualBillForEveryOriginalArm,if_pos e,lowOnePhysicalArmRate,trueHermiteFiniteWingCount,List.length_cons,Nat.cast_add,Nat.cast_one,List.map_nil,List.sum_nil];ring
   · simp only [List.map_cons,List.sum_cons,List.flatMap_cons,ih,List.map_append,List.sum_append,List.length_cons,Nat.cast_add,Nat.cast_one]
     simp only [actualBillForEveryOriginalArm,if_neg e,trueHermiteFiniteWingCount,if_neg e];ring
theorem trueFiniteWingCountTwelve:∀m:Fin 12,trueHermiteFiniteWingCount (List.range (m.val+3)) (m.val+3)=(m.val+3)%2:=by decide +kernel
theorem paidOriginalHermiteRadiusFloor (m:ℕ)(hm:m≤11){L core:ℝ}(lp:0<L)(V:dEulerData (m+3))
 (hc:core ≤ modeBlock (gammaRoot (m+3)) modeAngle L 0 (singleLowRealCut (m+3))-(m+3:ℕ)):
 let k:=m+3;let c:=singleLowRealCut k
 core+wholeHermiteLastLobeGain k L-gammaPDF c*(∑j:Fin k,actualBillForEveryOriginalArm k j L) ≤ (k:ℝ)*(V.G (R_conv k*L^k)-1):=by
 let k:=m+3;let c:=singleLowRealCut k;let α(j:Fin k):=modeAngle (positiveArm j)
 let f(j:Fin k):=oneMix k c (α j) (L:ℂ)/(π:ℂ)
 let bill(j:Fin k):=actualBillForEveryOriginalArm k j L
 have wings:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>show -(f j).re≤gammaPDF c*bill j from
   (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (trueBillCoversEveryOriginalArm m hm j lp)))
 rw [Finset.sum_neg_distrib,←Finset.mul_sum] at wings
 have geo:=singleLowTrueGeometry m hm
 have full:=oneAllHeightModeFloor m geo.2.1 geo.2.2.1 geo.2.2.2.1 lp V
 have gain:=genuineSumAllSixtyFourGainPayments m hm lp.le
 change wholeHermiteLastLobeGain k L≤dLastExp (m+1) c L-mass (Ioc c (gRight (m+1))) at gain
 change modeBlock (gammaRoot k) modeAngle L 0 c+dLastExp (m+1) c L-mass (Ioc c (gRight (m+1)))+(∑j:Fin k,(f j).re)≤(k:ℝ)*V.G (R_conv k*L^k) at full
 change core ≤ modeBlock (gammaRoot k) modeAngle L 0 c-(k:ℝ) at hc
 change core+wholeHermiteLastLobeGain k L-gammaPDF c*(∑j:Fin k,bill j)≤(k:ℝ)*(V.G (R_conv k*L^k)-1)
 linarith only [wings,full,hc,gain]
end Wick
end

open Set Real Finset OMA.P_mo_507347_R1_H1
namespace Wick
def wholeHermiteQScale(x:ℤ):ℚ:=(x:ℚ)/(lowRadialD:ℚ)
def wholeHermiteNatBand(x:ℕ):ℚ:=(x:ℚ)/(lowRadialD:ℚ)
def originalBillScale(k:ℕ):ℤ:=if k=3 then 256 else 16
def atActualHermiteRate(k:ℕ)(v:ℚ)(n:ℤ):FBand:=lowSharedPricePow (v/(originalBillScale k:ℚ)) n
def originalGainIndex(k j:ℕ):ℤ:=(((trueLowGainReceipts k).getD j (0,0,0)).1*originalBillScale k)/16
def originalGainWeightQ(k j:ℕ):ℚ:=wholeHermiteQScale (((trueLowGainReceipts k).getD j (0,0,0)).2.2)
def originalCoreIndex(k j:ℕ):ℤ:=((lowCentralQ k j).b*originalBillScale k)/256
def originalWingIndex(k:ℕ)(n:ℤ):ℤ:=n*originalBillScale k/16
def actualWidthDependentGain(k:ℕ)(l:ℚ):ℚ:=
 ((List.range 64).map (fun j=>originalGainWeightQ k j*max 0 (wholeHermiteNatBand (atActualHermiteRate k l (originalGainIndex k j)).1-1))).sum
def actualWidthDependentCrude(k:ℕ)(u:ℚ):ℚ:=
 -(k:ℚ)*(1+(((List.range k).filter (fun j=>decide ((k-j)%2=0))).map (fun j=>lowRealLobeW k j*wholeHermiteNatBand (atActualHermiteRate k u (originalCoreIndex k j)).2)).sum)
def actualWidthDependentSigned(k s:ℕ)(l u:ℚ):ℚ:=
 (k:ℚ)*((List.range s).map (fun i=>let z:=physicalTicketQ k (i+1);z*(if z<0 then u else l)^(k*(i+1)))).sum
def trueHermiteTaylorAllowed(k s:ℕ)(u:ℚ):Prop:=
 (u*lowMaxLobeAmplitude k)^k ≤ (((k*s+1).ascFactorial k:ℕ):ℚ)
instance(k s:ℕ)(u:ℚ):Decidable (trueHermiteTaylorAllowed k s u):=by unfold trueHermiteTaylorAllowed;infer_instance
def originalCoreCashBound(k:ℕ)(l u:ℚ):ℚ:=
 let c:=actualWidthDependentCrude k u
 let a:=if trueHermiteTaylorAllowed k 1 u then max c (actualWidthDependentSigned k 1 l u) else c
 if trueHermiteTaylorAllowed k 3 u then max a (actualWidthDependentSigned k 3 l u) else a
def actualWidthDependentWings(k:ℕ)(l u:ℚ):ℚ:=
 wholeHermiteNatBand (((lowActualRateHistogram k).map (fun w=>w.2*(atActualHermiteRate k (if w.1<0 then l else u) (originalWingIndex k w.1)).2)).sum)
def lowRealTailTilt(k:ℕ):ℚ:=lowUniformCos k*lowRealTailRMS k-8*(k:ℚ)*lowUniformSin k
def actualWidthDependentOuterWing(k:ℕ)(l:ℚ):ℚ:=
 wholeHermiteNatBand (lowRadialUpper (l*lowRealTailTilt k))/(l*lowUniformSin k)
def completeOriginalEulerCash(k:ℕ)(l u:ℚ):ℚ:=
 originalCoreCashBound k l u+actualWidthDependentGain k l
 -trueLowPdfUpper k*(actualWidthDependentWings k l u/2+(k-k%2:ℕ)*actualWidthDependentOuterWing k l+(k+k%2:ℕ))
/-- Verify a literal genuine interval lower bound; the height variable ranges over all reals, not only endpoints. -/
def lowHermiteCashClaim(k:ℕ)(l u:ℚ)(w:ℤ):Prop:=
 wholeHermiteQScale w≤completeOriginalEulerCash k l u
instance(k:ℕ)(l u:ℚ)(w:ℤ):Decidable (lowHermiteCashClaim k l u w):=by unfold lowHermiteCashClaim;infer_instance
end Wick

namespace Wick
structure compactHermitePaymentWindow where
  right : ℚ
  minCash : ℤ
  endG : ℤ
deriving Inhabited
def genuineHermitePaymentWindowsPage3p0 : Array compactHermitePaymentWindow := #[⟨129/128,-189403850575,-1259329308474⟩,⟨65/64,-181658857032,-1267457243884⟩,⟨131/128,-173772624797,-1274996729639⟩,⟨33/32,-165739452200,-1281971420713⟩,⟨133/128,-157553542931,-1288403722830⟩,⟨67/64,-149209004228,-1294314865418⟩,⟨135/128,-140699845095,-1299724969836⟩,⟨17/16,-132019974542,-1304653113219⟩,⟨137/128,-123163199849,-1309117388241⟩,⟨69/64,-114123224849,-1313134959093⟩,⟨139/128,-104893648243,-1316722113934⟩,⟨35/32,-95467961923,-1319894314058⟩,⟨141/128,-85839549328,-1322666240014⟩,⟨71/64,-76001683813,-1325051834870⟩,⟨143/128,-65947527043,-1327064344835⟩,⟨9/8,-55670127403,-1328716357398⟩]
def genuineHermitePaymentWindowsPage3p1 : Array compactHermitePaymentWindow := #[⟨145/128,-45162418427,-1330019837164⟩,⟨73/64,-34417217255,-1330986159537⟩,⟨147/128,-23427223095,-1331626142388⟩,⟨37/32,-12185015714,-1331950075846⟩,⟨149/128,-683053949,-1331967750331⟩,⟨75/64,11086325777,-1331688482947⟩,⟨151/128,23130910901,-1331121142334⟩,⟨19/16,35458614165,-1330274172088⟩,⟨153/128,48077475031,-1329155612828⟩,⟨77/64,60995661087,-1327773123007⟩,⟨155/128,74221469422,-1326133998536⟩,⟨39/32,87763327998,-1324245191306⟩,⟨157/128,101629796991,-1322113326665⟩,⟨79/64,115829570118,-1319744719924⟩,⟨159/128,130371475947,-1317145391946⟩,⟨5/4,145264479185,-1314321083875⟩]
def genuineHermitePaymentWindowsPage3p2 : Array compactHermitePaymentWindow := #[⟨161/128,160517681948,-1311277271061⟩,⟨81/64,176140325012,-1308019176223⟩,⟨163/128,192141789045,-1304551781901⟩,⟨41/32,208531595819,-1300879842236⟩,⟨165/128,225319409398,-1297007894124⟩,⟨83/64,242515037316,-1292940267769⟩,⟨167/128,260128431721,-1288681096683⟩,⟨21/16,278169690511,-1284234327158⟩,⟨169/128,296649058442,-1279603727242⟩,⟨85/64,315576928212,-1274792895248⟩,⟨171/128,334963841533,-1269805267824⟩,⟨43/32,354820490174,-1264644127606⟩,⟨173/128,375157716979,-1259312610481⟩,⟨87/64,395986516871,-1253813712477⟩,⟨175/128,417318037829,-1248150296310⟩,⟨11/8,439163581834,-1242325097596⟩]
def genuineHermitePaymentWindowsPage3p3 : Array compactHermitePaymentWindow := #[⟨177/128,461534605809,-1236340730755⟩,⟨89/64,484442722512,-1230199694619⟩,⟨179/128,507899701427,-1223904377766⟩,⟨45/32,531917469612,-1217457063586⟩,⟨181/128,556508112533,-1210859935102⟩,⟨91/64,581683874866,-1204115079557⟩,⟨183/128,607457161277,-1197224492776⟩,⟨23/16,633840537171,-1190190083319⟩,⟨185/128,660846729415,-1183013676433⟩,⟨93/64,688488627039,-1175697017821⟩,⟨187/128,716779281899,-1168241777224⟩,⟨47/32,745731909321,-1160649551841⟩,⟨189/128,775359888707,-1152921869583⟩,⟨95/64,805676764122,-1145060192179⟩,⟨191/128,836696244839,-1137065918135⟩,⟨3/2,868432205865,-1128940385557⟩]
def genuineHermitePaymentWindowsPage3p4 : Array compactHermitePaymentWindow := #[⟨193/128,900898688428,-1120684874847⟩,⟨97/64,934109900434,-1112300611269⟩,⟨195/128,968080216898,-1103788767404⟩,⟨49/32,1002824180334,-1095150465492⟩,⟨197/128,1038356501117,-1086386779668⟩,⟨99/64,1074692057810,-1077498738098⟩,⟨199/128,1111845897459,-1068487325021⟩,⟨201/128,1131624575317,-1050686926140⟩,⟨203/128,1209523135642,-1032403594558⟩,⟨205/128,1290913929810,-1013644038414⟩,⟨207/128,1375923208617,-994414423655⟩,⟨13/8,1485619621011,-984330610561⟩,⟨209/128,1531821083090,-974131241901⟩,⟨105/64,1579017513838,-963816930407⟩,⟨211/128,1627225991904,-953388263434⟩,⟨53/32,1676463764910,-942845804108⟩]
def genuineHermitePaymentWindowsPage3p5 : Array compactHermitePaymentWindow := #[⟨213/128,1726748249209,-932190092432⟩,⟨107/64,1778097029608,-921421646344⟩,⟨215/128,1830527859048,-910540962734⟩,⟨27/16,1884058658238,-899548518416⟩,⟨217/128,1938707515247,-888444771062⟩,⟨109/64,1994492685055,-877230160099⟩,⟨219/128,2051432589059,-865905107570⟩,⟨55/32,2109545814526,-854470018958⟩,⟨221/128,2168851114013,-842925283981⟩,⟨111/64,2229367404732,-831271277353⟩,⟨223/128,2291113767872,-819508359514⟩,⟨7/4,2354109447873,-807636877334⟩,⟨225/128,2418373851654,-795657164790⟩,⟨113/64,2483926547793,-783569543613⟩,⟨227/128,2550787265655,-771374323914⟩,⟨57/32,2618975894476,-759071804782⟩]
def genuineHermitePaymentWindowsPage3p6 : Array compactHermitePaymentWindow := #[⟨229/128,2688512482391,-746662274863⟩,⟨231/128,2727802325437,-722129872889⟩,⟨233/128,2872525956902,-697175303890⟩,⟨59/32,2987994815966,-659870041497⟩,⟨15/8,3184510543984,-609903620302⟩,⟨123/64,3430119800795,-535595331065⟩,⟨129/64,3647768452044,-398756810797⟩,⟨141/64,3806548593758,-181020567325⟩,⟨153/64,6163375057343,69495255319⟩,⟨409/128,0,0⟩,⟨1739/512,0,0⟩,⟨921/256,0,0⟩,⟨3787/1024,0,0⟩,⟨1945/512,0,0⟩,⟨3993/1024,0,0⟩,⟨4,0,0⟩]
def genuineHermitePaymentWindowsPage4p0 : Array compactHermitePaymentWindow := #[⟨35/32,-97934003332,-590241361044⟩,⟨19/16,-74140131898,-619286227770⟩,⟨41/32,-25915832079,-626117846501⟩,⟨11/8,64823290201,-614279159575⟩,⟨3/2,173260574092,-585784224103⟩,⟨51/32,613878900223,-533561151255⟩,⟨27/16,1111325027736,-463152050439⟩,⟨7/4,1971018205408,-397338548919⟩,⟨29/16,2694985932049,-322077453907⟩,⟨61/32,3496653864176,-203702640152⟩,⟨67/32,4758043101302,21796093370⟩,⟨329/128,0,0⟩,⟨195/64,0,0⟩,⟨451/128,0,0⟩,⟨4,0,0⟩]
def genuineHermitePaymentWindowsPage5p0 : Array compactHermitePaymentWindow := #[⟨67/64,-93500595824,-256779997103⟩,⟨35/32,-96008273272,-286816141046⟩,⟨37/32,-105533111060,-319527571191⟩,⟨39/32,-102653348864,-342518519316⟩,⟨41/32,-89835106159,-357301642037⟩,⟨43/32,-60684381749,-364750412053⟩,⟨45/32,-5956467714,-365303281998⟩,⟨47/32,87451688692,-359088328731⟩,⟨49/32,237800803223,-346000569145⟩,⟨51/32,470171874086,-325750216973⟩,⟨105/64,854319470288,-303330099813⟩,⟨27/16,1223349846154,-276285707408⟩,⟨111/64,1708276801153,-244321411800⟩,⟨57/32,2339534065687,-207101458129⟩,⟨117/64,3154442645639,-164250098349⟩,⟨123/64,3986149276881,-77869270863⟩]
def genuineHermitePaymentWindowsPage5p1 : Array compactHermitePaymentWindow := #[⟨139/64,5566668673687,116366552924⟩,⟨673/256,0,0⟩,⟨395/128,0,0⟩,⟨907/256,0,0⟩,⟨4,0,0⟩]
def genuineHermitePaymentWindowsPage6p0 : Array compactHermitePaymentWindow := #[⟨35/32,-39484538702,-120896103169⟩,⟨19/16,-48833604480,-143114611424⟩,⟨21/16,-67488993375,-164845801404⟩,⟨23/16,-51530800133,-173326101883⟩,⟨49/32,94444271792,-166572052287⟩,⟨13/8,348045215837,-150377309234⟩,⟨55/32,887404952642,-122832885017⟩,⟨29/16,1958836720721,-81364405142⟩,⟨31/16,3876155336574,-9255899610⟩,⟨33/16,9313787791928,100889256157⟩,⟨163/64,0,0⟩,⟨97/32,0,0⟩,⟨225/64,0,0⟩,⟨4,0,0⟩]
def genuineHermitePaymentWindowsPage7p0 : Array compactHermitePaymentWindow := #[⟨9/8,-16299745884,-53294290744⟩,⟨21/16,-39090771301,-75921726396⟩,⟨3/2,-56510780461,-86151648502⟩,⟨13/8,144789585558,-78881437752⟩,⟨7/4,676158628082,-60588628722⟩,⟨59/32,2347842840102,-32001482538⟩,⟨63/32,5062343666460,19468037467⟩,⟨569/256,0,0⟩,⟨317/128,0,0⟩,⟨191/64,0,0⟩,⟨447/128,0,0⟩,⟨4,0,0⟩]
def genuineHermitePaymentWindowsPage8p0 : Array compactHermitePaymentWindow := #[⟨19/16,-9005678791,-27216717566⟩,⟨11/8,-24617920212,-35814412867⟩,⟨25/16,-40462881687,-39870367875⟩,⟨27/16,211352418748,-34400448708⟩,⟨29/16,980632758124,-21413901962⟩,⟨31/16,3574617600606,3965371221⟩,⟨281/128,0,0⟩,⟨157/64,0,0⟩,⟨347/128,0,0⟩,⟨95/32,0,0⟩,⟨223/64,0,0⟩,⟨4,0,0⟩]
def genuineHermitePaymentWindowsPage9p0 : Array compactHermitePaymentWindow := #[⟨19/16,-3396426895,-10715429779⟩,⟨11/8,-13062319314,-14791873604⟩,⟨25/16,-37371306686,-17699885979⟩,⟨27/16,109297408929,-15731939295⟩,⟨29/16,677555398526,-9939186900⟩,⟨61/32,3335363645334,1589318219⟩,⟨555/256,0,0⟩,⟨311/128,0,0⟩,⟨689/256,0,0⟩,⟨189/64,0,0⟩,⟨823/256,0,0⟩,⟨445/128,0,0⟩,⟨957/256,0,0⟩,⟨4,0,0⟩]
def genuineHermitePaymentWindowsPage10p0 : Array compactHermitePaymentWindow := #[⟨19/16,-1388741880,-4361440324⟩,⟨11/8,-7935522243,-6550646055⟩,⟨25/16,-40120665292,-8947308596⟩,⟨27/16,6590242238,-8865735135⟩,⟨57/32,461228113404,-6808359847⟩,⟨59/32,2006094349489,-3168859102⟩,⟨61/32,4333698575452,2243758497⟩,⟨523/256,0,0⟩,⟨279/128,0,0⟩,⟨593/256,0,0⟩,⟨157/64,0,0⟩,⟨663/256,0,0⟩,⟨349/128,0,0⟩,⟨3,0,0⟩]
def genuineHermitePaymentWindowsPage11p0 : Array compactHermitePaymentWindow := #[⟨19/16,-576581409,-1782344090⟩,⟨11/8,-4894383994,-2965916944⟩,⟨3/2,-14686801960,-3510684995⟩,⟨13/8,-45460409042,-4126033334⟩,⟨55/32,21930726613,-4029236688⟩,⟨57/32,533627154595,-3132465126⟩,⟨59/32,1337679359749,-1657870426⟩,⟨61/32,3230268548427,711650019⟩,⟨1011/512,0,0⟩,⟨523/256,0,0⟩,⟨279/128,0,0⟩,⟨593/256,0,0⟩,⟨157/64,0,0⟩,⟨663/256,0,0⟩,⟨349/128,0,0⟩,⟨3,0,0⟩]
def genuineHermitePaymentWindowsPage12p0 : Array compactHermitePaymentWindow := #[⟨19/16,-258019513,-759082171⟩,⟨11/8,-3309574617,-1455928624⟩,⟨3/2,-15235472876,-1888274671⟩,⟨51/32,-37349195997,-2185857594⟩,⟨27/16,-113928288595,-2606990560⟩,⟨7/4,-5570441569,-2614379226⟩,⟨115/64,368440156151,-2371599421⟩,⟨59/32,808026563586,-1992403585⟩,⟨15/8,2640282376117,-1367416751⟩,⟨61/32,4281184949985,-551483408⟩,⟨31/16,6956323125748,519751688⟩,⟨513/256,0,0⟩,⟨265/128,0,0⟩,⟨547/256,0,0⟩,⟨141/64,0,0⟩,⟨581/256,0,0⟩]
def genuineHermitePaymentWindowsPage12p1 : Array compactHermitePaymentWindow := #[⟨299/128,0,0⟩,⟨615/256,0,0⟩,⟨79/32,0,0⟩,⟨333/128,0,0⟩,⟨175/64,0,0⟩,⟨367/128,0,0⟩,⟨3,0,0⟩]
def genuineHermitePaymentWindowsPage13p0 : Array compactHermitePaymentWindow := #[⟨19/16,-114809303,-323217884⟩,⟨21/16,-784517990,-445506569⟩,⟨23/16,-5433644783,-665239423⟩,⟨49/32,-20163953979,-867080416⟩,⟨51/32,-36659380836,-983930441⟩,⟨53/32,-92147384561,-1153365238⟩,⟨109/64,-116450356705,-1253783765⟩,⟨111/64,-33300677389,-1267605238⟩,⟨113/64,-43092473395,-1281501676⟩,⟨115/64,-54450704269,-1295205692⟩,⟨233/128,308376215161,-1248234757⟩,⟨59/32,481772908683,-1186959017⟩,⟨239/128,757505633600,-1106323623⟩,⟨121/64,1202784565247,-998926628⟩,⟨61/32,3413567309474,-823251212⟩,⟨247/128,2669173452840,-644582944⟩]
def genuineHermitePaymentWindowsPage13p1 : Array compactHermitePaymentWindow := #[⟨125/64,4376394889809,-397453231⟩,⟨253/128,7253285685427,-51220782⟩,⟨255/128,18040561065998,448291932⟩,⟨8289/4096,0,0⟩,⟨4209/2048,0,0⟩,⟨8547/4096,0,0⟩,⟨2169/1024,0,0⟩,⟨8805/4096,0,0⟩,⟨4467/2048,0,0⟩,⟨9063/4096,0,0⟩,⟨1149/512,0,0⟩,⟨4725/2048,0,0⟩,⟨2427/1024,0,0⟩,⟨4983/2048,0,0⟩,⟨639/256,0,0⟩,⟨2685/1024,0,0⟩]
def genuineHermitePaymentWindowsPage13p2 : Array compactHermitePaymentWindow := #[⟨1407/512,0,0⟩,⟨2943/1024,0,0⟩,⟨3,0,0⟩]
def genuineHermitePaymentWindowsPage14p0 : Array compactHermitePaymentWindow := #[⟨35/32,-9014222,-58007721⟩,⟨19/16,-46848781,-76280098⟩,⟨5/4,-130217054,-88313067⟩,⟨21/16,-378165394,-104776378⟩,⟨87/64,-752701165,-117756205⟩,⟨45/32,-1636744004,-134568011⟩,⟨93/64,-3570231258,-156793001⟩,⟨95/64,-4611238358,-169486239⟩,⟨97/64,-7655976250,-184850927⟩,⟨197/128,-8793315818,-194924708⟩,⟨25/16,-12836821006,-206626717⟩,⟨203/128,-18880857226,-220369581⟩,⟨103/64,-27987705178,-236689608⟩,⟨13/8,-22891084992,-244096640⟩,⟨105/64,-29772303727,-252436206⟩,⟨53/32,-38918422600,-261886301⟩]
def genuineHermitePaymentWindowsPage14p1 : Array compactHermitePaymentWindow := #[⟨107/64,-51103636641,-272657604⟩,⟨27/16,-67358823056,-284997769⟩,⟨109/64,-89048170550,-299195714⟩,⟨55/32,-117963769768,-315585629⟩,⟨111/64,-156439586935,-334550322⟩,⟨223/128,-50730318885,-337326855⟩,⟨7/4,-58371701416,-340313778⟩,⟨225/128,-67061918134,-343523110⟩,⟨113/64,-76886688324,-346965309⟩,⟨227/128,-87918514132,-350648630⟩,⟨57/32,-100207439791,-354578340⟩,⟨229/128,-113768675222,-358755782⟩,⟨115/64,-128566227497,-363177252⟩,⟨231/128,-144491474660,-367832659⟩,⟨29/16,-161335359884,-372703942⟩,⟨233/128,-178752569584,-377763189⟩]
def genuineHermitePaymentWindowsPage14p2 : Array compactHermitePaymentWindow := #[⟨117/64,-196215674475,-382970431⟩,⟨235/128,-212956742565,-388271034⟩,⟨59/32,-227893359570,-393592655⟩,⟨237/128,-239535293203,-398841668⟩,⟨119/64,-245867186813,-403898995⟩,⟨239/128,-244201632973,-408615245⟩,⟨15/8,-230995720349,-412805057⟩,⟨241/128,-201622621269,-416240524⟩,⟨121/64,-150087937023,-418643564⟩,⟨243/128,-68678276059,-419677075⟩,⟨61/32,52473173826,-418934700⟩,⟨245/128,225922601355,-415928991⟩,⟨123/64,467575546485,-410077737⟩,⟨247/128,797498179000,-400688184⟩,⟨31/16,1240912953615,-386938847⟩,⟨249/128,1829418696839,-367858550⟩]
def genuineHermitePaymentWindowsPage14p3 : Array compactHermitePaymentWindow := #[⟨125/64,2602483600136,-342302301⟩,⟨251/128,3609269740039,-308923541⟩,⟨63/32,4910859966289,-266142242⟩,⟨253/128,6582972710664,-212108252⟩,⟨127/64,8719267971132,-144659215⟩,⟨255/128,11435369016483,-61272275⟩,⟨2,14873749951945,40991316⟩,⟨129/64,0,0⟩,⟨65/32,0,0⟩,⟨131/64,0,0⟩,⟨33/16,0,0⟩,⟨133/64,0,0⟩,⟨67/32,0,0⟩,⟨135/64,0,0⟩,⟨17/8,0,0⟩,⟨69/32,0,0⟩]
def genuineHermitePaymentWindowsPage14p4 : Array compactHermitePaymentWindow := #[⟨35/16,0,0⟩,⟨71/32,0,0⟩,⟨9/4,0,0⟩,⟨73/32,0,0⟩,⟨37/16,0,0⟩,⟨19/8,0,0⟩,⟨39/16,0,0⟩,⟨5/2,0,0⟩,⟨41/16,0,0⟩,⟨21/8,0,0⟩,⟨11/4,0,0⟩,⟨23/8,0,0⟩,⟨3,0,0⟩]
def genuineHermitePaymentWindows : ℕ → Array compactHermitePaymentWindow
 | 3 => genuineHermitePaymentWindowsPage3p0 ++ genuineHermitePaymentWindowsPage3p1 ++ genuineHermitePaymentWindowsPage3p2 ++ genuineHermitePaymentWindowsPage3p3 ++ genuineHermitePaymentWindowsPage3p4 ++ genuineHermitePaymentWindowsPage3p5 ++ genuineHermitePaymentWindowsPage3p6
 | 4 => genuineHermitePaymentWindowsPage4p0
 | 5 => genuineHermitePaymentWindowsPage5p0 ++ genuineHermitePaymentWindowsPage5p1
 | 6 => genuineHermitePaymentWindowsPage6p0
 | 7 => genuineHermitePaymentWindowsPage7p0
 | 8 => genuineHermitePaymentWindowsPage8p0
 | 9 => genuineHermitePaymentWindowsPage9p0
 | 10 => genuineHermitePaymentWindowsPage10p0
 | 11 => genuineHermitePaymentWindowsPage11p0
 | 12 => genuineHermitePaymentWindowsPage12p0 ++ genuineHermitePaymentWindowsPage12p1
 | 13 => genuineHermitePaymentWindowsPage13p0 ++ genuineHermitePaymentWindowsPage13p1 ++ genuineHermitePaymentWindowsPage13p2
 | 14 => genuineHermitePaymentWindowsPage14p0 ++ genuineHermitePaymentWindowsPage14p1 ++ genuineHermitePaymentWindowsPage14p2 ++ genuineHermitePaymentWindowsPage14p3 ++ genuineHermitePaymentWindowsPage14p4
 | _ => #[]
def hermiteInitialCreditTicks : ℕ → ℤ
 | 3 => -1250587941144
 | 4 => -531237988086
 | 5 => -218499097796
 | 6 => -88053330939
 | 7 => -34988449919
 | 8 => -13760245880
 | 9 => -5369180124
 | 10 => -2082055191
 | 11 => -803330209
 | 12 => -308669627
 | 13 => -118189929
 | 14 => -45120960
 | _ => 0
def hermiteSqrtUpperTicks : ℕ → ℤ
 | 3 => 7617640011284
 | 4 => 8796093022209
 | 5 => 9834330967035
 | 6 => 10772969817233
 | 7 => 11636137322877
 | 8 => 12439554047902
 | 9 => 13194139533313
 | 10 => 13907844230446
 | 11 => 14586670087864
 | 12 => 15235280022567
 | 13 => 15857382207661
 | 14 => 16455983215648
 | _ => 0

def hermiteCreditQ (w:ℤ):ℚ:=(w:ℚ)/4398046511104
def hermiteWindowEntry (k j:ℕ):compactHermitePaymentWindow:=(genuineHermitePaymentWindows k).getD j default
def hermiteWindowLeft(k j:ℕ):ℚ:=if j=0 then 1 else (hermiteWindowEntry k (j-1)).right
def hermiteWindowCredit(k j:ℕ):ℚ:=hermiteCreditQ (if j=0 then hermiteInitialCreditTicks k else (hermiteWindowEntry k (j-1)).endG)
def allPhysicalCostsAtAWindow(k j:ℕ):Prop :=
 let w:=hermiteWindowEntry k j;let a:=hermiteWindowLeft k j;let b:=w.right;let v:=hermiteWindowCredit k j
 let h:=hermiteCreditQ w.endG;let M:=hermiteCreditQ w.minCash
 0<a ∧ a≤b ∧ M≤completeOriginalEulerCash k a b ∧ h≤v+2*M*(1/a^k-1/b^k) ∧ 0 < min v h+1/b^k
instance(k j:ℕ):Decidable (allPhysicalCostsAtAWindow k j):=by unfold allPhysicalCostsAtAWindow;infer_instance
def correctInitialHermiteCash(k:ℕ):Prop :=
 let u:=hermiteCreditQ (hermiteSqrtUpperTicks k)
 0≤u ∧ (k:ℚ)≤u^2 ∧ hermiteCreditQ (hermiteInitialCreditTicks k)≤ -2*u*wholeHermiteNatBand (lowRadialUpper (1/2-(k:ℚ)))
instance(k:ℕ):Decidable (correctInitialHermiteCash k):=by unfold correctInitialHermiteCash;infer_instance
theorem trueTwelveInitialEulerPrices : ∀j:Fin 12,correctInitialHermiteCash (j.val+3) :=by decide +kernel
end Wick

open Set Real OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def genuineHermiteRegulator(k:ℕ)(v:dEulerData k)(x:ℝ):ℝ:=v.f x/x-1/x
theorem integrateOriginalHermiteGain (k:ℕ)(v:dEulerData k){a b M:ℝ}(ap:0<a)(ab:a≤b)
 (floor:∀x∈Icc a b,M≤(k:ℝ)*(v.G (R_conv k*x)-1)):
 genuineHermiteRegulator k v a+2*M*(1/a-1/b)≤genuineHermiteRegulator k v b :=by
 let Z:=fun x:ℝ=>v.f x/x+(2*M-1)/x
 let D:=fun x:ℝ=>(2*(k:ℝ)*(v.G (R_conv k*x)-1)-2*M)/x^2
 have zd(x:ℝ)(xp:0<x):HasDerivAt Z (D x) x:=by
  apply ((v.slope x xp).add ((hasDerivAt_const x (2*M-1)).div (hasDerivAt_id x) xp.ne')).congr_deriv
  dsimp only [D,id_eq];ring
 have mon:MonotoneOn Z (Icc a b):=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
   (fun x hx=>(zd x (ap.trans_le hx.1)).continuousAt.continuousWithinAt)
   (fun x hx=>(zd x (ap.trans_le (interior_subset hx).1)).hasDerivWithinAt)
   (fun x hx=>div_nonneg (by linarith only [floor x (interior_subset hx)]) (sq_nonneg _))
 have e:=mon (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
 dsimp only [Z] at e;unfold genuineHermiteRegulator; simp only [div_eq_mul_inv] at e ⊢;linear_combination e
theorem trueUnbrokenEulerCell (k:ℕ)(data:dEulerData k){a b M v w:ℝ}(ap:0<a)(ab:a≤b)
 (atStart:v≤genuineHermiteRegulator k data a)(step:w≤v+2*M*(1/a-1/b))
 (floor:∀x∈Icc a b,M≤(k:ℝ)*(data.G (R_conv k*x)-1)):
 w≤genuineHermiteRegulator k data b ∧ ∀x∈Icc a b,min v w+1/b≤data.f x/x :=by
 have bound(x:ℝ)(hx:x∈Icc a b):v+2*M*(1/a-1/x)≤genuineHermiteRegulator k data x:=
  (add_le_add atStart (le_refl _)).trans (integrateOriginalHermiteGain k data ap hx.1 (fun t ht=>floor t ⟨ht.1,ht.2.trans hx.2⟩))
 refine ⟨step.trans (bound b (right_mem_Icc.mpr ab)),?_⟩
 intro x hx;have xp:=ap.trans_le hx.1
 have il:=one_div_le_one_div_of_le ap hx.1;have ih:=one_div_le_one_div_of_le xp hx.2
 have ar:=bound x hx
 have vv:min v w≤genuineHermiteRegulator k data x:=by
  by_cases p:0≤M
  · have gain:0≤2*M*(1/a-1/x):=mul_nonneg (by linarith only [p]) (sub_nonneg.mpr il)
    exact (min_le_left _ w).trans ((le_add_of_nonneg_right gain).trans ar)
  · have minus:2*M≤0:=by linarith only [lt_of_not_ge p]
    have larger:=mul_le_mul_of_nonpos_left (sub_le_sub_left ih (1/a)) minus
    exact (min_le_right v _).trans (step.trans ((add_le_add (le_refl _) larger).trans ar))
 unfold genuineHermiteRegulator at vv;linarith only [vv,ih]
theorem trueEulerPositiveAfterLastShelf(k:ℕ)(data:dEulerData k){a:ℝ}(ap:0<a)
 (atStart:0≤genuineHermiteRegulator k data a)
 (floor:∀x:ℝ,a≤x → 0≤(k:ℝ)*(data.G (R_conv k*x)-1)):
 ∀x:ℝ,a≤x → 0<data.f x:=by
 intro x hx;have xp:=ap.trans_le hx
 have g:=integrateOriginalHermiteGain k data (M:=0) ap hx (fun y hy=>floor y hy.1)
 have raw:0<data.f x/x:=by
  simp only [mul_zero,zero_mul,add_zero] at g
  have v:=atStart.trans g;unfold genuineHermiteRegulator at v
  linarith only [v,(one_div_pos.mpr xp : 0<1/x)]
 simpa only [div_mul_cancel₀ _ xp.ne'] using (mul_pos raw xp)
end Wick
end

open Set Real Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem trueHermiteRegulatorStart (k:ℕ)(v:dEulerData k):
 -2*Real.sqrt (k:ℝ)*Real.exp (1/2-(k:ℝ)) ≤ genuineHermiteRegulator k v 1:=by
 have p:=v.initial
 have eq:-rootCenter k=1/2-(k:ℝ):=by unfold rootCenter;ring
 rw [eq] at p
 unfold genuineHermiteRegulator;rw [div_one,div_one];linarith only [p]
theorem positiveRadiusPreimage (k:ℕ){l u y:ℝ}(ord:l≤u)(incl:y∈Icc (l^k) (u^k)):
 ∃x∈Icc l u,x^k=y:=by
 exact intermediate_value_Icc ord (continuous_pow k).continuousOn incl
theorem anyLaterOriginalRadius (k:ℕ)(kp:0<k){l y:ℝ}(incl:l^k≤y):
 ∃x:ℝ,l≤x ∧ x^k=y:=by
 let u:=max 1 (max l y)
 have hu:1≤u:=le_max_left _ _
 have ly:l≤u:=(le_max_left l y).trans (le_max_right _ _)
 have yu:y≤u:=(le_max_right l y).trans (le_max_right _ _)
 have le:u≤u^k:=by simpa only [pow_one] using (pow_le_pow_right₀ hu (by omega : 1≤k))
 obtain ⟨x,hx,e⟩:=positiveRadiusPreimage k ly ⟨incl,yu.trans le⟩
 exact ⟨x,hx.1,e⟩
theorem actualPositiveOriginalHermiteCell(k:ℕ)(V:dEulerData k){l u M g h:ℝ}(lp:0<l)(ord:l≤u)
 (start:g≤genuineHermiteRegulator k V (l^k))(step:h≤g+2*M*(1/l^k-1/u^k))
 (safe:0 < min g h+1/u^k)(lower:∀L∈Icc l u,M≤(k:ℝ)*(V.G (R_conv k*L^k)-1)):
 h≤genuineHermiteRegulator k V (u^k) ∧ ∀y∈Icc (l^k) (u^k),0<V.f y:=by
 have fl(y:ℝ)(hy:y∈Icc (l^k) (u^k)):M≤(k:ℝ)*(V.G (R_conv k*y)-1):=by
   obtain ⟨L,hL,rfl⟩:=positiveRadiusPreimage k ord hy
   exact lower L hL
 have P:=trueUnbrokenEulerCell k V (pow_pos lp _) (pow_le_pow_left₀ lp.le ord k) start step fl
 refine ⟨P.1,?_⟩;intro y hy
 have yp:0<y:=(pow_pos lp _).trans_le hy.1
 have s:=safe.trans_le (P.2 y hy)
 simpa only [div_mul_cancel₀ _ yp.ne'] using mul_pos s yp
theorem trueHermiteBeyondLastCell (k:ℕ)(kp:0<k)(V:dEulerData k){l:ℝ}(lp:0<l)
 (start:0≤genuineHermiteRegulator k V (l^k))(lower:∀L:ℝ,l≤L → 0≤(k:ℝ)*(V.G (R_conv k*L^k)-1)):
 ∀y:ℝ,l^k≤y → 0<V.f y:=by
 apply trueEulerPositiveAfterLastShelf k V (pow_pos lp _) start
 intro y hy;obtain ⟨L,hl,rfl⟩:=anyLaterOriginalRadius k kp hy;exact lower L hl
end Wick
end

open Set Real Finset OMA.P_mo_507347_R1_H1
namespace Wick
def genuineHermitePaidCount(k:ℕ):ℕ:=(genuineHermitePaymentWindows k).size
theorem trueTwelveRadialEndpoints : ∀m:Fin 12,
 let k:=m.val+3;let N:=genuineHermitePaidCount k
 0<N ∧ hermiteWindowLeft k N=(if k≤9 then 4 else 3) ∧ 0≤hermiteWindowCredit k N ∧ 0<1+hermiteCreditQ (hermiteInitialCreditTicks k):=by decide +kernel
noncomputable section
theorem trueHermiteInitialCreditChecked(m:ℕ)(hm:m≤11)(V:dEulerData (m+3)):
 let k:=m+3
 (hermiteCreditQ (hermiteInitialCreditTicks k):ℝ)≤genuineHermiteRegulator k V 1:=by
 let k:=m+3;let B:=hermiteCreditQ (hermiteSqrtUpperTicks k)
 have t:=trueTwelveInitialEulerPrices ⟨m,by omega⟩;change correctInitialHermiteCash k at t
 have bp:0≤(B:ℝ):=by exact_mod_cast t.1
 have sq:(k:ℝ)≤(B:ℝ)^2:=by exact_mod_cast t.2.1
 have cmp:= (Real.sqrt_le_iff).mpr ⟨bp,sq⟩
 have exp:=lowRadialUpper_ok (1/2-(k:ℚ))
 have ex:Real.exp (1/2-(k:ℝ)) ≤ (wholeHermiteNatBand (lowRadialUpper (1/2-(k:ℚ))):ℝ):=by simpa only [wholeHermiteNatBand,fixedVal,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] using exp
 have mul:=mul_le_mul cmp ex (Real.exp_pos _).le bp
 have init:=trueHermiteRegulatorStart k V
 have price:(hermiteCreditQ (hermiteInitialCreditTicks k):ℝ)≤ -2*(B:ℝ)*(wholeHermiteNatBand (lowRadialUpper (1/2-(k:ℚ))):ℝ):=by exact_mod_cast t.2.2
 linarith only [mul,init,price]
theorem integrateEveryAuthenticatedOriginalHermiteWindow(m:ℕ)(hm:m≤11)(V:dEulerData (m+3))
 (cert:∀j:Fin (genuineHermitePaidCount (m+3)),allPhysicalCostsAtAWindow (m+3) j.val)
 (floor:∀j:Fin (genuineHermitePaidCount (m+3)),∀L∈Icc ((hermiteWindowLeft (m+3) j.val:ℚ):ℝ) (((hermiteWindowEntry (m+3) j.val).right:ℚ):ℝ),
    (completeOriginalEulerCash (m+3) (hermiteWindowLeft (m+3) j.val) (hermiteWindowEntry (m+3) j.val).right:ℝ) ≤ ((m+3:ℕ):ℝ)*(V.G (R_conv (m+3)*L^(m+3))-1)):
 let k:=m+3;let N:=genuineHermitePaidCount k
 (hermiteWindowCredit k N:ℝ)≤genuineHermiteRegulator k V ((hermiteWindowLeft k N:ℝ)^k) ∧
 ∀y∈Icc 1 ((hermiteWindowLeft k N:ℝ)^k),0<V.f y:=by
 let k:=m+3;let N:=genuineHermitePaidCount k
 have init:=trueHermiteInitialCreditChecked m hm V
 have z:=trueTwelveRadialEndpoints ⟨m,by omega⟩
 have start:0<V.f 1:=by
   have p:(0:ℝ)<1+(hermiteCreditQ (hermiteInitialCreditTicks k):ℝ):=by exact_mod_cast z.2.2.2
   change (hermiteCreditQ (hermiteInitialCreditTicks k):ℝ)≤V.f 1/1-1/1 at init
   rw [div_one,div_one] at init;linarith only [p,init]
 have steps(n:ℕ)(hn:n≤N):
   (hermiteWindowCredit k n:ℝ)≤genuineHermiteRegulator k V ((hermiteWindowLeft k n:ℝ)^k) ∧
   ∀y∈Icc 1 ((hermiteWindowLeft k n:ℝ)^k),0<V.f y:=by
   induction n with
   | zero=>
     rw [show hermiteWindowLeft k 0=(1:ℚ) by rfl,show hermiteWindowCredit k 0=hermiteCreditQ (hermiteInitialCreditTicks k) by rfl,Rat.cast_one,one_pow]
     refine ⟨init,?_⟩;intro y hy;rw [le_antisymm hy.2 hy.1];exact start
   | succ n ih=>
     have prev:=ih (by omega)
     let j:Fin N:=⟨n,by omega⟩
     have H:=cert j
     let a:=hermiteWindowLeft k n;let w:=hermiteWindowEntry k n;let b:=w.right;let v:=hermiteWindowCredit k n;let h:=hermiteCreditQ w.endG;let M:=hermiteCreditQ w.minCash
     have ap:0<(a:ℝ):=by exact_mod_cast H.1
     have ab:(a:ℝ)≤(b:ℝ):=by exact_mod_cast H.2.1
     have st:(h:ℝ)≤(v:ℝ)+2*(M:ℝ)*(1/(a:ℝ)^k-1/(b:ℝ)^k):=by exact_mod_cast H.2.2.2.1
     have sa:(0:ℝ) < min (v:ℝ) (h:ℝ)+1/(b:ℝ)^k:=by exact_mod_cast H.2.2.2.2
     have cost:(M:ℝ)≤(completeOriginalEulerCash k a b:ℝ):=by exact_mod_cast H.2.2.1
     have next:=actualPositiveOriginalHermiteCell k V ap ab prev.1 st sa (fun L hL=>cost.trans (floor j L hL))
     have ee:hermiteWindowLeft k (n+1)=b:=by simp [hermiteWindowLeft,b,w]
     have eg:hermiteWindowCredit k (n+1)=h:=by simp [hermiteWindowCredit,h,w]
     rw [ee,eg];refine ⟨next.1,?_⟩
     intro y hy;by_cases old:y≤(a:ℝ)^k
     · exact prev.2 y ⟨hy.1,old⟩
     · exact next.2 y ⟨(lt_of_not_ge old).le,hy.2⟩
 exact steps N le_rfl
end
end Wick

open Real Set Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def trueSignedCentralCash(k:ℕ)(u:ℝ)(j:ℕ):ℝ:=(u^k)^(j+1)*(physicalTicketQ k (j+1):ℝ)
def originalCrudeHermiteCenter(k:ℕ)(u:ℝ):ℝ:=
 -(k:ℝ)*(1+∑j∈(Finset.univ.filter (fun j:Fin k=>(k-j.val)%2=0)),(lowRealLobeW k j:ℝ)*Real.exp (u*(lowRealLobeB k j:ℝ)))
theorem originalCrudeHermiteCenterPaid (m:ℕ)(hm:m≤11){L:ℝ}(lp:0≤L):
 let k:=m+3;let c:=singleLowRealCut k
 originalCrudeHermiteCenter k L ≤ modeBlock (gammaRoot k) modeAngle L 0 c-(k:ℝ):=by
 let k:=m+3;let c:=singleLowRealCut k
 have kp:0<(k:ℝ):=by dsimp [k];positivity
 have h:=mul_le_mul_of_nonneg_left (originalHermiteAllCentralCharges m hm lp).1 kp.le
 rw [←mul_assoc,mul_inv_cancel₀ kp.ne',one_mul] at h
 unfold originalCrudeHermiteCenter;linarith only [h]
theorem trueSignedLowerHermiteCenter (m d:ℕ)(hm:m≤11)(sz:2*d≤4){L:ℝ}(lp:0≤L)
 (cap:L^(m+3)*(lowMaxLobeAmplitude (m+3):ℝ)^(m+3)≤((((m+3)*(2*d)+1).ascFactorial (m+3):ℕ):ℝ)):
 let k:=m+3;let c:=singleLowRealCut k
 (∑j∈range (2*d),(L^k)^j*(if j=0 then mass (Ioc 0 c) else (physicalTicketQ k j:ℝ)))*(k:ℝ) ≤ modeBlock (gammaRoot k) modeAngle L 0 c:=by
 let k:=m+3;let c:=singleLowRealCut k
 have kp:0<(k:ℝ):=by dsimp [k];positivity
 have lobes:=(originalHermiteAllCentralCharges m hm lp).2
 have floor(x:ℝ)(hx:x∈Ioc 0 c):
   -(((k*(2*d)+1).ascFactorial k:ℕ):ℝ)≤L^k*(-gammaP k x):=by
   have q:=(mul_le_mul_of_nonneg_left (lobes x hx) (pow_nonneg lp k)).trans cap
   linarith only [q]
 have h:=oneOriginalLowSignedCash m d hm sz lp floor
 have v:=mul_le_mul_of_nonneg_right h kp.le
 apply v.trans_eq;rw [mul_comm _ (k:ℝ),←mul_assoc,mul_inv_cancel₀ kp.ne',one_mul]
theorem trueOriginalSignedOneOrThreeCash (m:ℕ)(hm:m≤11){L:ℝ}(lp:0≤L)(d:ℕ)(ds:d=1 ∨ d=2)
 (cap:L^(m+3)*(lowMaxLobeAmplitude (m+3):ℝ)^(m+3)≤((((m+3)*(2*d)+1).ascFactorial (m+3):ℕ):ℝ)):
 let k:=m+3;let c:=singleLowRealCut k
 (k:ℝ)*(∑j∈range (2*d-1),trueSignedCentralCash k L j)-(k:ℝ)*(trueLowPdfUpper k:ℝ) ≤
 modeBlock (gammaRoot k) modeAngle L 0 c-(k:ℝ):=by
 let k:=m+3;let c:=singleLowRealCut k
 have kp:0<(k:ℝ):=by dsimp [k];positivity
 have cert:=trueAllTwelveDensityCharges ⟨m,by omega⟩
 have massPay:=mul_le_mul_of_nonneg_left ((trueUnboundedGaussianTailFromOriginalCut (singleLowTrueGeometry m hm).2.1).trans (originalLowCutDensityTicket k cert)) kp.le
 have h:=trueSignedLowerHermiteCenter m d hm (by rcases ds with h|h <;> omega) lp cap
 dsimp only [k] at massPay
 rcases ds with rfl|rfl <;> simp only [trueSignedCentralCash,show 2*1=(2:ℕ) by decide,show 2*2=(4:ℕ) by decide,show 2-1=(1:ℕ) by decide,show 4-1=(3:ℕ) by decide,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceAdd,pow_zero,one_mul,if_true,if_neg (by decide:(1:ℕ)≠0),if_neg (by decide:(2:ℕ)≠0),if_neg (by decide:(3:ℕ)≠0)] at h ⊢ <;> linarith only [h,massPay]
end Wick
end

open Set Real Finset OMA.P_mo_507347_R1_H1
namespace Wick
def authHermiteNumericGeometry (k:ℕ):Prop :=
 0<originalBillScale k ∧ 0<lowUniformSin k ∧ lowRealTailTilt k≤0 ∧ 0≤trueLowPdfUpper k ∧
 (∀j:Fin 64,let q:=(trueLowGainReceipts k).getD j (0,0,0)
   0≤q.1 ∧ 0≤q.2.2 ∧ ((originalGainIndex k j:ℤ):ℚ)/(originalBillScale k:ℚ)=(q.1:ℚ)/16) ∧
 (∀j:Fin k,(k-j.val)%2=0 →
   0≤lowRealLobeW k j ∧ 0≤lowRealLobeB k j ∧ ((originalCoreIndex k j:ℤ):ℚ)/(originalBillScale k:ℚ)=lowRealLobeB k j) ∧
 ∀s:Fin 4,((k*s.val+1).ascFactorial k) ≤ (k*(s.val+1)+1).ascFactorial k
instance(k:ℕ):Decidable (authHermiteNumericGeometry k):=by unfold authHermiteNumericGeometry;infer_instance
theorem authHermiteWindowMetadata:∀m:Fin 12,authHermiteNumericGeometry (m.val+3):=by decide +kernel
noncomputable section
theorem hermitePaidNatReal(z:ℕ):((wholeHermiteNatBand z:ℚ):ℝ)=fixedVal lowRadialD z:=by
 simp only [wholeHermiteNatBand,fixedVal,Rat.cast_div,Rat.cast_natCast]
theorem priceBandTransfers (k:ℕ)(v:ℚ)(n:ℤ):
 (((wholeHermiteNatBand (atActualHermiteRate k v n).1):ℚ):ℝ) ≤
 Real.exp ((n:ℝ)*(v:ℝ)/(originalBillScale k:ℝ)) ∧
 Real.exp ((n:ℝ)*(v:ℝ)/(originalBillScale k:ℝ)) ≤ (((wholeHermiteNatBand (atActualHermiteRate k v n).2):ℚ):ℝ):=by
 have p:=lowSharedPricePow_ok (v/(originalBillScale k:ℚ)) n
 rw [hermitePaidNatReal,hermitePaidNatReal,atActualHermiteRate]
 simpa only [fixedContains,Rat.cast_div,Rat.cast_intCast,mul_div_assoc] using p
theorem castHermiteBillList {ι:Type*}(xs:List ι)(f:ι→ℚ):
 (((xs.map f).sum:ℚ):ℝ)=(xs.map (fun x=>(f x:ℝ))).sum:=by
 induction xs with
 | nil=>simp
 | cons a xs ih=>simp only [List.map_cons,List.sum_cons,Rat.cast_add,ih]
theorem realOriginalGainWeight(k n:ℕ):
 (originalGainWeightQ k n:ℝ)=singleLowGainPayment k n:=by
 simp [originalGainWeightQ,wholeHermiteQScale,singleLowGainPayment,lowRadialD]
theorem trueCostOfWholeLastLobe(m:ℕ)(hm:m≤11)(l:ℚ){L:ℝ}(lp:0≤L)(le:(l:ℝ)≤L):
 let k:=m+3
 (actualWidthDependentGain k l:ℝ)≤wholeHermiteLastLobeGain k L:=by
 let k:=m+3;have geo:=authHermiteWindowMetadata ⟨m,by omega⟩
 change authHermiteNumericGeometry k at geo
 change (actualWidthDependentGain k l:ℝ)≤wholeHermiteLastLobeGain k L
 rw [actualWidthDependentGain,castHermiteBillList,sumOfRealHermitePayments,wholeHermiteLastLobeGain]
 apply Finset.sum_le_sum;intro n hn
 let z:=(trueLowGainReceipts k).getD n (0,0,0)
 have q:=geo.2.2.2.2.1 ⟨n,Finset.mem_range.mp hn⟩
 have wi:0 ≤ singleLowGainPayment k n:=by
   dsimp only [singleLowGainPayment];exact div_nonneg (by exact_mod_cast q.2.1) (by norm_num)
 have rv:0 ≤ singleLowGainRate k n:=by dsimp only [singleLowGainRate];exact div_nonneg (by exact_mod_cast q.1) (by norm_num)
 have d:((originalGainIndex k n:ℤ):ℝ)/(originalBillScale k:ℝ)=singleLowGainRate k n:=by
  dsimp only [singleLowGainRate];exact_mod_cast q.2.2
 have e:((originalGainIndex k n:ℤ):ℝ)*(l:ℝ)/(originalBillScale k:ℝ)≤L*singleLowGainRate k n:=by
  rw [mul_comm _ (l:ℝ),mul_div_assoc,d];exact mul_le_mul_of_nonneg_right le rv
 have x:=(priceBandTransfers k l (originalGainIndex k n)).1.trans (Real.exp_le_exp.mpr e)
 rw [Rat.cast_mul,realOriginalGainWeight]
 apply mul_le_mul_of_nonneg_left _ wi
 rw [Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_one]
 exact max_le (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg lp rv))) (sub_le_sub_right x _)
end
end Wick

namespace Wick
def splitHermitePrices (n:ℕ)(v:ℤ)(xs:List ℤ):List ℤ:=match n with
 | 0=>xs
 | d+1=>if xs=[] then [] else
   let c:=v+(2:ℤ)^d
   splitHermitePrices d v (xs.filter (fun t=>decide (t<c)))++splitHermitePrices d c (xs.filter (fun t=>decide (c≤t)))
theorem partitionedHermitePriceSum (xs:List ℤ)(c:ℤ)(f:ℤ→ℝ):
 ((xs.filter (fun t=>decide (t<c))).map f).sum+((xs.filter (fun t=>decide (c≤t))).map f).sum=(xs.map f).sum:=by
 induction xs with
 | nil=>simp
 | cons a xs ih=>
   by_cases e:a<c
   · simp [List.filter_cons,e,not_le.mpr e,List.map_cons,List.sum_cons,add_assoc,ih]
   · have h:c≤a:=le_of_not_gt e
     simp [List.filter_cons,e,h,List.map_cons,List.sum_cons]
     linarith only [ih]
theorem splitHermitePrices_preserves (n:ℕ)(v:ℤ)(xs:List ℤ)(f:ℤ→ℝ):
 ((splitHermitePrices n v xs).map f).sum=(xs.map f).sum:=by
 induction n generalizing v xs with
 | zero=>rfl
 | succ d ih=>
   rw [splitHermitePrices];split
   · rename_i h;subst xs;simp
   · rw [List.map_append,List.sum_append,ih,ih];exact partitionedHermitePriceSum xs _ f
def truePhysicalCountCertificate(k:ℕ):Prop :=
 splitHermitePrices 10 (-320) (lowWholePhysicalRateList k)=lowExpandRateList (lowActualRateHistogram k)
instance(k:ℕ):Decidable (truePhysicalCountCertificate k):=by unfold truePhysicalCountCertificate;infer_instance
theorem certifiedSumOfOriginalHermitePrices(k:ℕ)(h:truePhysicalCountCertificate k)(f:ℤ→ℝ):
 ((lowWholePhysicalRateList k).map f).sum=((lowActualRateHistogram k).map (fun p=>(p.2:ℝ)*f p.1)).sum:=by
 rw [←splitHermitePrices_preserves 10 (-320) (lowWholePhysicalRateList k) f,show splitHermitePrices 10 (-320) (lowWholePhysicalRateList k)=_ from h]
 generalize lowActualRateHistogram k=v
 induction v with
 | nil=>rfl
 | cons a t ih=>
   dsimp only [lowExpandRateList] at *
   simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,nsmul_eq_mul,List.map_cons,List.sum_cons,ih]
end Wick

open Set Real Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem entireOriginalWingBillAtPrice (k:ℕ)(cert:truePhysicalCountCertificate k)(L:ℝ):
 ∑j:Fin k,actualBillForEveryOriginalArm k j L =
 ((lowActualRateHistogram k).map (fun q=>(q.2:ℝ)*Real.exp (L*(q.1:ℝ)/16))).sum/2+
 (trueHermiteFiniteWingCount (List.range k) k:ℝ)+((k:ℝ)-(trueHermiteFiniteWingCount (List.range k) k:ℝ))*actualHermiteInfiniteWingBill k L:=by
 rw [Fin.sum_univ_eq_sum_range (fun j=>actualBillForEveryOriginalArm k j L),←sumOfRealHermitePayments,trueSumOfRegisteredHermiteWings]
 rw [show (List.range k).flatMap (lowOnePhysicalArmRate k)=lowWholePhysicalRateList k by rfl,certifiedSumOfOriginalHermitePrices k cert,List.length_range]
theorem trueUnboundedHermiteTailPrice(m:ℕ)(hm:m≤11)(l:ℚ){L:ℝ}(p:0<(l:ℝ))(h:(l:ℝ)≤L):
 let k:=m+3
 actualHermiteInfiniteWingBill k L ≤ (actualWidthDependentOuterWing k l:ℝ):=by
 let k:=m+3;have geo:=authHermiteWindowMetadata ⟨m,by omega⟩
 change authHermiteNumericGeometry k at geo
 let s:ℝ:=(lowUniformSin k:ℝ);let b:ℝ:=(lowRealTailTilt k:ℝ)
 have sp:0<s:=by dsimp only [s];exact_mod_cast geo.2.1
 have bp:b≤0:=by dsimp only [b];exact_mod_cast geo.2.2.1
 have eq:(lowRealTailTilt k:ℝ)=(lowUniformCos k:ℝ)*(lowRealTailRMS k:ℝ)-8*(k:ℝ)*(lowUniformSin k:ℝ):=by simp [lowRealTailTilt]
 have u:Real.exp (L*b)≤fixedVal lowRadialD (lowRadialUpper (l*lowRealTailTilt k)):=by
   apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right h bp)).trans
   simpa only [Rat.cast_mul,b] using lowRadialUpper_ok (l*lowRealTailTilt k)
 change actualHermiteInfiniteWingBill k L ≤ (actualWidthDependentOuterWing k l:ℝ)
 rw [actualHermiteInfiniteWingBill,←eq,actualWidthDependentOuterWing,Rat.cast_div,Rat.cast_mul,hermitePaidNatReal]
 exact (div_le_div_of_nonneg_right u (mul_pos (p.trans_le h) sp).le).trans (div_le_div_of_nonneg_left (le_trans (Real.exp_pos _).le u) (mul_pos p sp) (mul_le_mul_of_nonneg_right h sp.le))
theorem trueIntegralWingScaling(k:ℕ)(t:ℤ):((originalWingIndex k t:ℤ):ℝ)/(originalBillScale k:ℝ)=(t:ℝ)/16:=by
 by_cases h:k=3
 · simp only [originalWingIndex,originalBillScale,if_pos h];have eq:t*256/16=t*16:=by omega
   rw [eq];push_cast;ring
 · simp only [originalWingIndex,originalBillScale,if_neg h];have eq:t*16/16=t:=by omega
   rw [eq];norm_num
theorem priceEveryHermiteWingAtUpperEndpoint (k:ℕ)(l u:ℚ){L:ℝ}(lo:(l:ℝ)≤L)(hi:L≤(u:ℝ))(w:ℤ):
 Real.exp (L*(w:ℝ)/16) ≤ (wholeHermiteNatBand (atActualHermiteRate k (if w<0 then l else u) (originalWingIndex k w)).2:ℝ):=by
 let t:ℚ:=if w<0 then l else u
 have ord:L*(w:ℝ)/16 ≤ (t:ℝ)*((w:ℝ)/16):=by
   rw [mul_div_assoc];by_cases hn:w<0
   · simp only [t,if_pos hn];exact mul_le_mul_of_nonpos_right lo (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn.le) (by norm_num))
   · simp only [t,if_neg hn];exact mul_le_mul_of_nonneg_right hi (div_nonneg (by exact_mod_cast le_of_not_gt hn) (by norm_num))
 have q:= (priceBandTransfers k t (originalWingIndex k w)).2
 rw [mul_comm _ (t:ℝ),mul_div_assoc,trueIntegralWingScaling] at q
 exact (Real.exp_le_exp.mpr ord).trans q
theorem trueFullWidthFoldedWingCost (k:ℕ)(l u:ℚ){L:ℝ}(lo:(l:ℝ)≤L)(hi:L≤(u:ℝ)):
 ((lowActualRateHistogram k).map (fun q=>(q.2:ℝ)*Real.exp (L*(q.1:ℝ)/16))).sum ≤
 (actualWidthDependentWings k l u:ℝ):=by
 unfold actualWidthDependentWings
 generalize lowActualRateHistogram k=xs
 induction xs with
 | nil=>simp [wholeHermiteNatBand]
 | cons a t ih=>
   simp only [List.map_cons,List.sum_cons]
   have sc(n A B:ℕ):(wholeHermiteNatBand (n*A+B):ℝ)=(n:ℝ)*(wholeHermiteNatBand A:ℝ)+(wholeHermiteNatBand B:ℝ):=by simp only [hermitePaidNatReal,fixedVal,Nat.cast_add,Nat.cast_mul];ring
   rw [sc]
   exact add_le_add (mul_le_mul_of_nonneg_left (priceEveryHermiteWingAtUpperEndpoint k l u lo hi a.1) (Nat.cast_nonneg _)) ih
end Wick
end

open Set Real Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem trueFilteredListPays (xs:List ℕ)(p:ℕ→Prop)[DecidablePred p](f:ℕ→ℝ):
 ((xs.filter (fun n=>decide (p n))).map f).sum=(xs.map (fun n=>if p n then f n else 0)).sum:=by
 induction xs with
 | nil=>simp
 | cons a xs ih=>by_cases e:p a <;> simp [e,ih]
theorem trueCenterCrudePaidInAnyWindow (m:ℕ)(hm:m≤11)(u:ℚ){L:ℝ}(uc:L≤(u:ℝ)):
 let k:=m+3
 (actualWidthDependentCrude k u:ℝ)≤originalCrudeHermiteCenter k L:=by
 let k:=m+3;have geo:=authHermiteWindowMetadata ⟨m,by omega⟩;change authHermiteNumericGeometry k at geo
 change (actualWidthDependentCrude k u:ℝ)≤originalCrudeHermiteCenter k L
 rw [actualWidthDependentCrude,originalCrudeHermiteCenter,Rat.cast_mul,Rat.cast_neg,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,castHermiteBillList,trueFilteredListPays,sumOfRealHermitePayments,Finset.sum_filter]
 rw [Fin.sum_univ_eq_sum_range (fun n:ℕ=>if (k-n)%2=0 then (lowRealLobeW k n:ℝ)*Real.exp (L*(lowRealLobeB k n:ℝ)) else 0)]
 apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (Nat.cast_nonneg _));apply add_le_add le_rfl
 apply Finset.sum_le_sum;intro n hn
 by_cases active:(k-n)%2=0
 · simp only [active,if_true,Rat.cast_mul]
   have pp:=geo.2.2.2.2.2.1 ⟨n,Finset.mem_range.mp hn⟩ active
   have we:0≤(lowRealLobeW k n:ℝ):=by exact_mod_cast pp.1
   have bp:0≤(lowRealLobeB k n:ℝ):=by exact_mod_cast pp.2.1
   have ex:((originalCoreIndex k n:ℤ):ℝ)/(originalBillScale k:ℝ)=(lowRealLobeB k n:ℝ):=by exact_mod_cast pp.2.2
   have be:=(priceBandTransfers k u (originalCoreIndex k n)).2
   rw [mul_comm _ (u:ℝ),mul_div_assoc,ex] at be
   exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right uc bp)).trans be) we
 · simp only [active,if_false,le_refl]
theorem trueSignedWindowTransfers(k s:ℕ)(l u:ℚ){L:ℝ}(lp:0≤(l:ℝ))(lo:(l:ℝ)≤L)(hi:L≤(u:ℝ)):
 (actualWidthDependentSigned k s l u:ℝ)≤(k:ℝ)*∑j∈range s,trueSignedCentralCash k L j:=by
 rw [actualWidthDependentSigned,Rat.cast_mul,Rat.cast_natCast,castHermiteBillList,sumOfRealHermitePayments]
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 apply Finset.sum_le_sum;intro j _
 let z:=physicalTicketQ k (j+1)
 by_cases h:z<0
 · have zr:(z:ℝ)≤0:=by exact_mod_cast h.le
   change ((z*(if z<0 then u else l)^(k*(j+1)):ℚ):ℝ)≤(L^k)^(j+1)*(z:ℝ)
   rw [if_pos h,Rat.cast_mul,Rat.cast_pow,←pow_mul,mul_comm _ (z:ℝ)]
   exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (lp.trans lo) hi _) zr
 · have zr:(0:ℝ)≤(z:ℝ):=by exact_mod_cast le_of_not_gt h
   change ((z*(if z<0 then u else l)^(k*(j+1)):ℚ):ℝ)≤(L^k)^(j+1)*(z:ℝ)
   rw [if_neg h,Rat.cast_mul,Rat.cast_pow,←pow_mul,mul_comm _ (z:ℝ)]
   exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp lo _) zr
end Wick
end

open Set Real Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem trueTwelveNonnegativeCentralAmplitudes:∀m:Fin 12,0≤lowMaxLobeAmplitude (m.val+3):=by decide +kernel
theorem authFullCashCentralPart(m:ℕ)(hm:m≤11)(l u:ℚ){L:ℝ}(lp:0<(l:ℝ))(lo:(l:ℝ)≤L)(hi:L≤(u:ℝ)):
 let k:=m+3;let c:=singleLowRealCut k
 (originalCoreCashBound k l u:ℝ)-(k:ℝ)*(trueLowPdfUpper k:ℝ) ≤ modeBlock (gammaRoot k) modeAngle L 0 c-(k:ℝ):=by
 let k:=m+3;let c:=singleLowRealCut k;let E:ℝ:=(trueLowPdfUpper k:ℝ);let h:=modeBlock (gammaRoot k) modeAngle L 0 c-(k:ℝ)
 have geo:=authHermiteWindowMetadata ⟨m,by omega⟩;change authHermiteNumericGeometry k at geo
 have fee:0≤(k:ℝ)*E:=mul_nonneg (Nat.cast_nonneg _) (by dsimp only [E];exact_mod_cast geo.2.2.2.1)
 have crude:(actualWidthDependentCrude k u:ℝ)≤h+(k:ℝ)*E:=
  ((trueCenterCrudePaidInAnyWindow m hm u hi).trans (originalCrudeHermiteCenterPaid m hm (lp.le.trans lo))).trans (le_add_of_nonneg_right fee)
 have sk(d s:ℕ)(ds:d=1 ∨ d=2)(eq:2*d=s+1)(sl:s<4)(ta:trueHermiteTaylorAllowed k s u):
  (actualWidthDependentSigned k s l u:ℝ)≤h+(k:ℝ)*E:=by
  let A:=lowMaxLobeAmplitude k
  have ap:0≤(A:ℝ):=by dsimp only [A];exact_mod_cast (trueTwelveNonnegativeCentralAmplitudes ⟨m,by omega⟩)
  have cp:(u*A:ℚ)^k≤(((k*s+1).ascFactorial k:ℕ):ℚ):=ta
  have ord:=geo.2.2.2.2.2.2 ⟨s,sl⟩
  have left:(L*(A:ℝ))^k≤((u:ℝ)*(A:ℝ))^k:=pow_le_pow_left₀ (mul_nonneg (lp.le.trans lo) ap) (mul_le_mul_of_nonneg_right hi ap) k
  have right:((u:ℝ)*(A:ℝ))^k≤(((k*s+1).ascFactorial k:ℕ):ℝ):=by exact_mod_cast cp
  have endv:(((k*s+1).ascFactorial k:ℕ):ℝ)≤(((k*(2*d)+1).ascFactorial k:ℕ):ℝ):=by rw [eq];exact_mod_cast ord
  have v:=(left.trans right).trans endv;rw [mul_pow] at v
  have pay:=trueOriginalSignedOneOrThreeCash m hm (lp.le.trans lo) d ds v
  have idx:2*d-1=s:=by omega
  change (k:ℝ)*(∑j∈range (2*d-1),trueSignedCentralCash k L j)-(k:ℝ)*E≤h at pay
  rw [idx] at pay
  exact (trueSignedWindowTransfers k s l u lp.le lo hi).trans (sub_le_iff_le_add.mp pay)
 have one:=sk 1 1 (Or.inl rfl) (by decide) (by decide)
 have three:=sk 2 3 (Or.inr rfl) (by decide) (by decide)
 change (originalCoreCashBound k l u:ℝ)-(k:ℝ)*E≤h
 apply sub_le_iff_le_add.mpr
 by_cases a:trueHermiteTaylorAllowed k 1 u <;> by_cases b:trueHermiteTaylorAllowed k 3 u
 · simp only [originalCoreCashBound,if_pos a,if_pos b,Rat.cast_max];exact max_le (max_le crude (one a)) (three b)
 · simp only [originalCoreCashBound,if_pos a,if_neg b,Rat.cast_max];exact max_le crude (one a)
 · simp only [originalCoreCashBound,if_neg a,if_pos b,Rat.cast_max];exact max_le crude (three b)
 · simpa only [originalCoreCashBound,if_neg a,if_neg b] using crude
end Wick
end

open Set Real Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem trueUncutEulerPriceCoversRealInterval (m:ℕ)(hm:m≤11)(V:dEulerData (m+3))
 (cert:truePhysicalCountCertificate (m+3))(l u:ℚ){L:ℝ}(p:0<(l:ℝ))(lo:(l:ℝ)≤L)(hi:L≤(u:ℝ)):
 let k:=m+3
 (completeOriginalEulerCash k l u:ℝ)≤(k:ℝ)*(V.G (R_conv k*L^k)-1):=by
 let k:=m+3;let c:=singleLowRealCut k;let E:ℝ:=(trueLowPdfUpper k:ℝ)
 let C:ℝ:=(originalCoreCashBound k l u:ℝ);let G:ℝ:=(actualWidthDependentGain k l:ℝ)
 let W:ℝ:=(actualWidthDependentWings k l u:ℝ);let H:ℝ:=(actualWidthDependentOuterWing k l:ℝ)
 let a:ℝ:=((k-k%2:ℕ):ℝ);let b:ℝ:=((k%2:ℕ):ℝ)
 let X:=∑j:Fin k,actualBillForEveryOriginalArm k j L
 have lp:=p.trans_le lo
 have geo:=authHermiteWindowMetadata ⟨m,by omega⟩;change authHermiteNumericGeometry k at geo
 have ep:0≤E:=by dsimp only [E];exact_mod_cast geo.2.2.2.1
 have s:=(trueFiniteWingCountTwelve ⟨m,by omega⟩);change trueHermiteFiniteWingCount (List.range k) k=k%2 at s
 have pay:=entireOriginalWingBillAtPrice k cert L;rw [s] at pay
 have ap:0≤a:=Nat.cast_nonneg _
 have bp:0≤b:=Nat.cast_nonneg _
 have sub:(k:ℝ)-b=a:=by dsimp only [a,b];rw [Nat.cast_sub (Nat.mod_le _ _)]
 rw [sub] at pay
 have wing:((lowActualRateHistogram k).map (fun q=>(q.2:ℝ)*Real.exp (L*(q.1:ℝ)/16))).sum≤W:=trueFullWidthFoldedWingCost k l u lo hi
 have tail:actualHermiteInfiniteWingBill k L≤H:=trueUnboundedHermiteTailPrice m hm l p lo
 have combined:X≤W/2+b+a*H:=by
   change X=_ at pay;rw [pay];exact add_le_add (add_le_add (div_le_div_of_nonneg_right wing (by norm_num)) le_rfl) (mul_le_mul_of_nonneg_left tail ap)
 have wp:0≤W:=by dsimp only [W,actualWidthDependentWings,wholeHermiteNatBand];positivity
 have hp:0≤H:=by
  dsimp only [H,actualWidthDependentOuterWing,wholeHermiteNatBand]
  have sp:0<(lowUniformSin k:ℝ):=by exact_mod_cast geo.2.1
  push_cast;positivity
 have dp:=originalLowCutDensityTicket k (trueAllTwelveDensityCharges ⟨m,by omega⟩)
 have expense:gammaPDF c*X≤E*(W/2+b+a*H):=(mul_le_mul_of_nonneg_left combined (gamma_nonneg c)).trans (mul_le_mul_of_nonneg_right dp (by positivity))
 have h:=authFullCashCentralPart m hm l u p lo hi
 have orig:=paidOriginalHermiteRadiusFloor m hm lp V h
 have income:=trueCostOfWholeLastLobe m hm l lp.le lo
 change C-(k:ℝ)*E+wholeHermiteLastLobeGain k L-gammaPDF c*X≤(k:ℝ)*(V.G (R_conv k*L^k)-1) at orig
 change G≤wholeHermiteLastLobeGain k L at income
 change (completeOriginalEulerCash k l u:ℝ)≤(k:ℝ)*(V.G (R_conv k*L^k)-1)
 have raw:(completeOriginalEulerCash k l u:ℝ)=C+G-E*(W/2+a*H+((k:ℝ)+b)):=by
   dsimp only [completeOriginalEulerCash,C,G,E,W,a,H,b]
   push_cast;ring
 rw [raw];linarith only [orig,income,expense]
end Wick
end

open Set Real Finset OMA.P_mo_507347_R1_H1
namespace Wick
def wholeHermitePermanentStart(k:ℕ):ℚ:=if k≤9 then 4 else 3
def physicalHermiteMaxRate(k:ℕ):ℚ:=max 0 (max (((List.range k).filter (fun j=>decide ((k-j)%2=0))).foldl (fun x j=>max x (lowRealLobeB k j)) 0)
 ((lowActualRateHistogram k).foldl (fun x p=>max x ((p.1:ℚ)/16)) 0))
def originalLowFusionProfit(k i:ℕ):ℚ×ℚ:=(originalGainWeightQ k i,(((trueLowGainReceipts k).getD i (0,0,0)).1:ℚ)/16)
def hermitePermanentProfits(k:ℕ):List (ℚ×ℚ):=((List.range 64).map (originalLowFusionProfit k)).filter (fun a=>decide (physicalHermiteMaxRate k≤a.2))
def hermitePermanentLosses(k:ℕ):List (ℚ×ℚ):=
 let E:=trueLowPdfUpper k;let j:=k%2;let d:=lowUniformSin k
 let one:ℚ:=(k:ℚ)+(k+j:ℕ)*E+((k-j:ℕ):ℚ)*E/d+((hermitePermanentProfits k).map Prod.fst).sum
 [(one,0)]++(((List.range k).filter (fun n=>decide ((k-n)%2=0))).map (fun n=>((k:ℚ)*lowRealLobeW k n,lowRealLobeB k n)))++
 ((lowActualRateHistogram k).map (fun p=>(E*(p.2:ℚ)/2,(p.1:ℚ)/16)))
def lowHermiteExteriorLower(T:ℚ)(xs:List (ℚ×ℚ)):ℚ:=(xs.map (fun p=>p.1*wholeHermiteNatBand (lowRadialLower (p.2*T)))).sum
def lowHermiteExteriorUpper(T:ℚ)(xs:List (ℚ×ℚ)):ℚ:=(xs.map (fun p=>p.1*wholeHermiteNatBand (lowRadialUpper (p.2*T)))).sum
def physicalPermanentRayTicket(k:ℕ):Prop :=
 let p:=physicalHermiteMaxRate k;let T:=wholeHermitePermanentStart k
 let G:=hermitePermanentProfits k;let C:=hermitePermanentLosses k
 1≤T ∧ 0≤p ∧ (∀x∈G,0≤x.1 ∧ p≤x.2) ∧ (∀x∈C,0≤x.1 ∧ x.2≤p) ∧ lowHermiteExteriorUpper T C<lowHermiteExteriorLower T G
instance(k:ℕ):Decidable (physicalPermanentRayTicket k):=by unfold physicalPermanentRayTicket;infer_instance
end Wick

open Set Real Finset OMA.P_mo_507347_R1_H1
namespace Wick
noncomputable section
def originalHermiteBookAt(xs:List (ℚ×ℚ))(L:ℝ):ℝ:=(xs.map (fun p=>(p.1:ℝ)*Real.exp ((p.2:ℝ)*L))).sum
theorem globalOriginalIntervalPrices(k:ℕ)(cert:physicalPermanentRayTicket k){L:ℝ}(hl:(wholeHermitePermanentStart k:ℝ)≤L):
 originalHermiteBookAt (hermitePermanentLosses k) L < originalHermiteBookAt (hermitePermanentProfits k) L:=by
 let G:=hermitePermanentProfits k;let C:=hermitePermanentLosses k;let T:=wholeHermitePermanentStart k;let θ:=physicalHermiteMaxRate k
 have cash(xs:List (ℚ×ℚ))(nn:∀x∈xs,0≤x.1):
  (lowHermiteExteriorLower T xs:ℝ)≤originalHermiteBookAt xs (T:ℝ) ∧ originalHermiteBookAt xs (T:ℝ)≤(lowHermiteExteriorUpper T xs:ℝ):=by
   induction xs with
   | nil=>simp [lowHermiteExteriorLower,lowHermiteExteriorUpper,originalHermiteBookAt]
   | cons a t ih=>
     have v:=ih (fun x hx=>nn x (List.mem_cons_of_mem _ hx));have ap:0≤(a.1:ℝ):=by exact_mod_cast nn a (List.mem_cons_self ..)
     have p:=lowRadialLower_ok (a.2*T);have q:=lowRadialUpper_ok (a.2*T)
     simp only [Rat.cast_mul] at p q
     simp only [lowHermiteExteriorLower,lowHermiteExteriorUpper,originalHermiteBookAt,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul] at *
     constructor
     · exact add_le_add (mul_le_mul_of_nonneg_left (by simpa only [wholeHermiteNatBand,fixedVal,Rat.cast_div,Rat.cast_natCast] using p) ap) v.1
     · exact add_le_add (mul_le_mul_of_nonneg_left (by simpa only [wholeHermiteNatBand,fixedVal,Rat.cast_div,Rat.cast_natCast] using q) ap) v.2
 have p0:originalHermiteBookAt C T < originalHermiteBookAt G T:=
   ((cash C (fun x hx=>(cert.2.2.2.1 x hx).1)).2.trans_lt (by exact_mod_cast cert.2.2.2.2)).trans_le (cash G (fun x hx=>(cert.2.2.1 x hx).1)).1
 let F:=Real.exp ((θ:ℝ)*(L-(T:ℝ)))
 have fp:0<F:=Real.exp_pos _
 have move(xs:List (ℚ×ℚ))(h:∀x∈xs,0≤x.1)(side:Bool)
  (rates:∀x∈xs,if side then θ≤x.2 else x.2≤θ):
  if side then originalHermiteBookAt xs T*F ≤ originalHermiteBookAt xs L else originalHermiteBookAt xs L ≤ originalHermiteBookAt xs T*F:=by
   induction xs with
   | nil=>cases side <;> simp [originalHermiteBookAt]
   | cons a t ih=>
     have v:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)) (fun x hx=>rates x (List.mem_cons_of_mem _ hx))
     have ap:0≤(a.1:ℝ):=by exact_mod_cast h a (List.mem_cons_self ..)
     have ar:=rates a (List.mem_cons_self ..)
     have ex:Real.exp ((a.2:ℝ)*L)=Real.exp ((a.2:ℝ)*(T:ℝ))*Real.exp ((a.2:ℝ)*(L-(T:ℝ))):=by rw [←Real.exp_add];congr 1;ring
     cases side <;> simp only [Bool.false_eq_true,if_false,if_true,reduceCtorEq] at ar v ⊢
     · change (a.1:ℝ)*Real.exp ((a.2:ℝ)*L)+originalHermiteBookAt t L≤((a.1:ℝ)*Real.exp ((a.2:ℝ)*(T:ℝ))+originalHermiteBookAt t T)*F
       rw [add_mul,ex,←mul_assoc];exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast ar) (sub_nonneg.mpr hl))) (mul_nonneg ap (Real.exp_pos _).le)) v
     · change ((a.1:ℝ)*Real.exp ((a.2:ℝ)*(T:ℝ))+originalHermiteBookAt t T)*F≤(a.1:ℝ)*Real.exp ((a.2:ℝ)*L)+originalHermiteBookAt t L
       rw [add_mul,ex,←mul_assoc];exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast ar) (sub_nonneg.mpr hl))) (mul_nonneg ap (Real.exp_pos _).le)) v
 exact (move C (fun x hx=>(cert.2.2.2.1 x hx).1) false (fun x hx=>(cert.2.2.2.1 x hx).2)).trans_lt ((mul_lt_mul_of_pos_right p0 fp).trans_le (move G (fun x hx=>(cert.2.2.1 x hx).1) true (fun x hx=>(cert.2.2.1 x hx).2)))
end
end Wick

open Set Real Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem trueWeightedHermiteSum {ι:Type*}(v:ℝ)(xs:List ι)(f:ι→ℝ):
 (xs.map (fun x=>v*f x)).sum=v*(xs.map f).sum:=by
 induction xs with
 | nil=>simp
 | cons a xs ih=>simp only [List.map_cons,List.sum_cons,ih,mul_add]
def trueNonconstantWingExpense(k:ℕ)(L:ℝ):ℝ:=((lowActualRateHistogram k).map (fun q=>(q.2:ℝ)*Real.exp (L*(q.1:ℝ)/16))).sum
theorem actualFrozenCostsOnTrueContours (k:ℕ)(L:ℝ):
 let K:ℝ:=(k:ℝ);let E:ℝ:=(trueLowPdfUpper k:ℝ)
 let nonpi:ℝ:=((k-k%2:ℕ):ℝ);let P:=hermitePermanentProfits k
 originalHermiteBookAt (hermitePermanentLosses k) L =
 -originalCrudeHermiteCenter k L + ((k+k%2:ℕ):ℝ)*E+nonpi*E/(lowUniformSin k:ℝ)+((P.map Prod.fst).sum:ℚ)+(E/2)*trueNonconstantWingExpense k L:=by
 let E:=trueLowPdfUpper k
 let J:=(List.range k).filter (fun n=>decide ((k-n)%2=0))
 let core:ℕ→ℝ:=fun n=>(lowRealLobeW k n:ℝ)*Real.exp (L*(lowRealLobeB k n:ℝ))
 let W:=lowActualRateHistogram k
 have toprice:((J.map (fun n=>((k:ℚ)*lowRealLobeW k n,lowRealLobeB k n))).map (fun p:ℚ×ℚ=>(p.1:ℝ)*Real.exp ((p.2:ℝ)*L))).sum=(k:ℝ)*(J.map core).sum:=by
   rw [List.map_map,←trueWeightedHermiteSum];congr 1;apply List.map_congr_left;intro i _
   simp only [Function.comp_apply,Rat.cast_mul,Rat.cast_natCast,core];rw [mul_comm _ L];ring
 have toWing:((W.map (fun p=>(E*(p.2:ℚ)/2,(p.1:ℚ)/16))).map (fun p:ℚ×ℚ=>(p.1:ℝ)*Real.exp ((p.2:ℝ)*L))).sum=
    ((E:ℝ)/2)*trueNonconstantWingExpense k L:=by
   rw [trueNonconstantWingExpense,List.map_map,←trueWeightedHermiteSum];congr 1;apply List.map_congr_left;intro w _
   simp only [Function.comp_apply,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_ofNat];rw [mul_comm _ L,mul_div_assoc];ring
 have toJ:(J.map core).sum=∑j∈(Finset.univ.filter (fun j:Fin k=>(k-j.val)%2=0)),core j:=by
   rw [Finset.sum_filter,Fin.sum_univ_eq_sum_range (fun n:ℕ=>if (k-n)%2=0 then core n else 0),show J=(List.range k).filter (fun n=>decide ((k-n)%2=0)) from rfl,trueFilteredListPays,sumOfRealHermitePayments]
 dsimp only [originalHermiteBookAt,hermitePermanentLosses]
 simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,zero_mul,Real.exp_zero,mul_one]
 rw [toprice,toWing,toJ];simp only [originalCrudeHermiteCenter,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast]
 dsimp only [core,E];ring_nf <;> simp only [Real.exp_zero,mul_one]
end Wick
end

open Set Real Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem originalHermiteKeepOnlyPaidGains(k:ℕ)(L:ℝ)(lp:0≤L)(theta:ℚ)(xs:List ℕ)
 (pos:∀j∈xs,0≤(originalLowFusionProfit k j).1 ∧ 0≤(originalLowFusionProfit k j).2):
 let X:=((xs.map (originalLowFusionProfit k)).filter (fun a=>decide (theta≤a.2)))
 (X.map (fun p=>(p.1:ℝ)*Real.exp ((p.2:ℝ)*L))).sum-((X.map Prod.fst).sum:ℚ)≤
 (xs.map (fun j=>let p:=originalLowFusionProfit k j;(p.1:ℝ)*(Real.exp ((p.2:ℝ)*L)-1))).sum:=by
 induction xs with
 | nil=>simp
 | cons a xs ih=>
   let p:=originalLowFusionProfit k a
   have p0:=pos a (List.mem_cons_self ..)
   have pa:0≤(p.1:ℝ):=by exact_mod_cast p0.1
   have pb:0≤(p.2:ℝ):=by exact_mod_cast p0.2
   have good:=ih (fun j hj=>pos j (List.mem_cons_of_mem _ hj))
   change _ ≤ (p.1:ℝ)*(Real.exp ((p.2:ℝ)*L)-1)+_
   have nn:0≤(p.1:ℝ)*(Real.exp ((p.2:ℝ)*L)-1):=mul_nonneg pa (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg pb lp)))
   let rest:=((xs.map (originalLowFusionProfit k)).filter (fun a=>decide (theta≤a.2)))
   let A:ℝ:=(rest.map (fun v=>(v.1:ℝ)*Real.exp ((v.2:ℝ)*L))).sum
   let B:ℝ:=((rest.map Prod.fst).sum:ℚ)
   let Y:ℝ:=(xs.map (fun j=>let q:=originalLowFusionProfit k j;(q.1:ℝ)*(Real.exp ((q.2:ℝ)*L)-1))).sum
   change A-B≤Y at good
   by_cases incl:theta≤p.2
   · simp only [List.map_cons,List.filter_cons,List.sum_cons,show decide (theta≤(originalLowFusionProfit k a).2)=true from decide_eq_true incl,if_true,Rat.cast_add]
     change (p.1:ℝ)*Real.exp ((p.2:ℝ)*L)+A-((p.1:ℝ)+B)≤(p.1:ℝ)*(Real.exp ((p.2:ℝ)*L)-1)+Y
     calc (p.1:ℝ)*Real.exp ((p.2:ℝ)*L)+A-((p.1:ℝ)+B) = (p.1:ℝ)*(Real.exp ((p.2:ℝ)*L)-1)+(A-B):=by ring
          _ ≤ _ :=add_le_add le_rfl good
   · simp only [List.map_cons,List.filter_cons,show decide (theta≤(originalLowFusionProfit k a).2)=false from decide_eq_false incl,reduceCtorEq,if_false]
     change A-B≤(p.1:ℝ)*(Real.exp ((p.2:ℝ)*L)-1)+Y
     exact good.trans (by linarith only [nn])
theorem trueUnboundedKeptHermiteGain (m:ℕ)(hm:m≤11){L:ℝ}(lp:0≤L):
 let k:=m+3;let P:=hermitePermanentProfits k
 (P.map (fun t=>(t.1:ℝ)*Real.exp ((t.2:ℝ)*L))).sum-((P.map Prod.fst).sum:ℚ)≤wholeHermiteLastLobeGain k L:=by
 let k:=m+3
 have q:=authHermiteWindowMetadata ⟨m,by omega⟩;change authHermiteNumericGeometry k at q
 have h(j:ℕ)(hj:j∈List.range 64):0≤(originalLowFusionProfit k j).1 ∧ 0≤(originalLowFusionProfit k j).2:=by
   have a:=q.2.2.2.2.1 ⟨j,List.mem_range.mp hj⟩
   dsimp only [originalLowFusionProfit,originalGainWeightQ,wholeHermiteQScale]
   exact ⟨div_nonneg (by exact_mod_cast a.2.1) (by exact_mod_cast (Nat.zero_le lowRadialD)),div_nonneg (by exact_mod_cast a.1) (by norm_num)⟩
 have pk:=originalHermiteKeepOnlyPaidGains k L lp (physicalHermiteMaxRate k) (List.range 64) h
 apply pk.trans_eq
 rw [sumOfRealHermitePayments,wholeHermiteLastLobeGain];apply Finset.sum_congr rfl
 intro n hn
 dsimp only [originalLowFusionProfit];rw [realOriginalGainWeight,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat,mul_comm _ L];rfl
theorem actualInfiniteRayNoLongerCostsAnExponential(m:ℕ)(hm:m≤11){L:ℝ}(large:1≤L):
 let k:=m+3
 actualHermiteInfiniteWingBill k L ≤ 1/(lowUniformSin k:ℝ):=by
 let k:=m+3;have q:=authHermiteWindowMetadata ⟨m,by omega⟩;change authHermiteNumericGeometry k at q
 have dp:0<(lowUniformSin k:ℝ):=by exact_mod_cast q.2.1
 have zp:0≤L:=zero_le_one.trans large
 have t:(lowUniformCos k:ℝ)*(lowRealTailRMS k:ℝ)-8*(k:ℝ)*(lowUniformSin k:ℝ)≤0:=by
  have hh:(lowRealTailTilt k:ℝ)≤0:=by exact_mod_cast q.2.2.1
  simpa only [lowRealTailTilt,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast] using hh
 have num:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos zp t)
 have den: (lowUniformSin k:ℝ)≤L*(lowUniformSin k:ℝ):=by simpa only [one_mul] using mul_le_mul_of_nonneg_right large dp.le
 exact (div_le_div_of_nonneg_right num (dp.le.trans den)).trans (one_div_le_one_div_of_le dp den)
end Wick
end

open Set Real Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem trueUnboundedPhysicalWingExpenseNonnegative(k:ℕ)(L:ℝ):0≤trueNonconstantWingExpense k L:=by
 let W:=lowActualRateHistogram k
 have h(xs:List (ℤ×ℕ)):0≤(xs.map (fun q=>(q.2:ℝ)*Real.exp (L*(q.1:ℝ)/16))).sum:=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>simp only [List.map_cons,List.sum_cons];exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) ih
 exact h W
theorem actualPermanentOriginalHermiteDerivativeNonnegative (m:ℕ)(hm:m≤11)(V:dEulerData (m+3))
 (cert:truePhysicalCountCertificate (m+3))(book:physicalPermanentRayTicket (m+3))
 {L:ℝ}(hl:(wholeHermitePermanentStart (m+3):ℝ)≤L):
 let k:=m+3
 0≤(k:ℝ)*(V.G (R_conv k*L^k)-1):=by
 let k:=m+3;let c:=singleLowRealCut k
 let E:ℝ:=(trueLowPdfUpper k:ℝ);let a:ℝ:=((k-k%2:ℕ):ℝ);let b:ℝ:=((k%2:ℕ):ℝ)
 let d:ℝ:=(lowUniformSin k:ℝ);let P:=hermitePermanentProfits k
 let X:=∑j:Fin k,actualBillForEveryOriginalArm k j L;let W:=trueNonconstantWingExpense k L
 have large:(1:ℝ)≤L:=(show (1:ℝ)≤(wholeHermitePermanentStart k:ℝ) by exact_mod_cast book.1).trans hl
 have lp:(0:ℝ)<L:=zero_lt_one.trans_le large
 have geo:=authHermiteWindowMetadata ⟨m,by omega⟩;change authHermiteNumericGeometry k at geo
 have ep:0≤E:=by dsimp only [E];exact_mod_cast geo.2.2.2.1
 have dp:0<d:=by dsimp only [d];exact_mod_cast geo.2.1
 have ap:0≤a:=Nat.cast_nonneg _;have bp:0≤b:=Nat.cast_nonneg _
 have wp:0≤W:=trueUnboundedPhysicalWingExpenseNonnegative k L
 have ar:=entireOriginalWingBillAtPrice k cert L
 have s:=trueFiniteWingCountTwelve ⟨m,by omega⟩;change trueHermiteFiniteWingCount (List.range k) k=k%2 at s
 rw [s] at ar
 change X=W/2+b+((k:ℝ)-b)*actualHermiteInfiniteWingBill k L at ar
 have sub:(k:ℝ)-b=a:=by dsimp only [a,b];rw [Nat.cast_sub (Nat.mod_le _ _)]
 rw [sub] at ar
 have htail:=actualInfiniteRayNoLongerCostsAnExponential m hm large
 change actualHermiteInfiniteWingBill k L≤1/d at htail
 have paid:X≤W/2+b+a*(1/d):=by rw [ar];gcongr
 have ec:=originalLowCutDensityTicket k (trueAllTwelveDensityCharges ⟨m,by omega⟩)
 change gammaPDF c≤E at ec
 have eq:gammaPDF c*X≤E*(W/2+b+a*(1/d)):=(mul_le_mul_of_nonneg_left paid (gamma_nonneg c)).trans (mul_le_mul_of_nonneg_right ec (by positivity))
 have h:=paidOriginalHermiteRadiusFloor m hm lp V (originalCrudeHermiteCenterPaid m hm lp.le)
 have gain:=trueUnboundedKeptHermiteGain m hm lp.le
 change originalHermiteBookAt P L-((P.map Prod.fst).sum:ℚ)≤wholeHermiteLastLobeGain k L at gain
 have cash:=globalOriginalIntervalPrices k book hl
 have identity:=actualFrozenCostsOnTrueContours k L
 rw [identity] at cash
 change -originalCrudeHermiteCenter k L+((k+k%2:ℕ):ℝ)*E+a*E/d+((P.map Prod.fst).sum:ℚ)+(E/2)*W<originalHermiteBookAt P L at cash
 rw [Nat.cast_add] at cash
 change originalCrudeHermiteCenter k L+wholeHermiteLastLobeGain k L-gammaPDF c*X≤(k:ℝ)*(V.G (R_conv k*L^k)-1) at h
 have ke:0≤(k:ℝ)*E:=mul_nonneg (Nat.cast_nonneg _) ep
 change 0≤(k:ℝ)*(V.G (R_conv k*L^k)-1)
 let fee:ℝ:=E*(W/2+b+a*(1/d))
 let base:=originalCrudeHermiteCenter k L;let retained:=originalHermiteBookAt P L;let total:ℝ:=((P.map Prod.fst).sum:ℚ)
 let realGain:=wholeHermiteLastLobeGain k L;let realExpense:=gammaPDF c*X
 have cash2: -base+(k:ℝ)*E+fee+total<retained:=by
  calc -base+(k:ℝ)*E+fee+total = -base+((k:ℝ)+b)*E+a*E/d+total+(E/2)*W:=by dsimp only [fee];ring
       _ < _ :=cash
 change retained-total≤realGain at gain
 change realExpense≤fee at eq
 change base+realGain-realExpense ≤ (k:ℝ)*(V.G (R_conv k*L^k)-1) at h
 have paid2:0 ≤ base+(retained-total)-fee:=by linarith only [cash2,ke]
 exact (paid2.trans (sub_le_sub (add_le_add le_rfl gain) eq)).trans h
end Wick
end

open Set Real Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem allActualOriginalHermiteRadii (m:ℕ)(hm:m≤11)(h:truePhysicalCountCertificate (m+3))(t:physicalPermanentRayTicket (m+3))
 (b:∀j:Fin (genuineHermitePaidCount (m+3)),allPhysicalCostsAtAWindow (m+3) j.val)(V:dEulerData (m+3))(y:ℝ)(hy:1≤y):0<V.f y:=by
 let k:=m+3;let N:=genuineHermitePaidCount k
 have hh:=trueTwelveRadialEndpoints ⟨m,by omega⟩
 change 0<N ∧ hermiteWindowLeft k N=(if k≤9 then 4 else 3) ∧ 0≤hermiteWindowCredit k N ∧ _ at hh
 have floor(j:Fin N)(L:ℝ)(w:L∈Icc (hermiteWindowLeft k j.val:ℝ) ((hermiteWindowEntry k j.val).right:ℝ)):
     (completeOriginalEulerCash k (hermiteWindowLeft k j.val) (hermiteWindowEntry k j.val).right:ℝ)≤(k:ℝ)*(V.G (R_conv k*L^k)-1):=by
   have p:0<(hermiteWindowLeft k j.val:ℝ):=by exact_mod_cast (b j).1
   exact trueUncutEulerPriceCoversRealInterval m hm V h _ _ p w.1 w.2
 have entire:=integrateEveryAuthenticatedOriginalHermiteWindow m hm V b floor
 let T:=hermiteWindowLeft k N
 have endT:T=wholeHermitePermanentStart k:=hh.2.1
 have val:(1:ℝ)≤(T:ℝ):=by rw [endT];exact_mod_cast t.1
 by_cases bounded:y≤(T:ℝ)^k
 · exact entire.2 y ⟨hy,bounded⟩
 · apply trueHermiteBeyondLastCell k (by dsimp only [k];omega) V (zero_lt_one.trans_le val) ((by exact_mod_cast hh.2.2.1 : (0:ℝ)≤(hermiteWindowCredit k N:ℝ)).trans entire.1) _ y (le_of_not_ge bounded)
   intro L hL;rw [endT] at hL
   exact actualPermanentOriginalHermiteDerivativeNonnegative m hm V h t hL
end Wick
end

open Set Real Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem registeredHermiteLowFromLiteralClosedArithmetic
 (multiplicity:∀m:ℕ,m≤11 → truePhysicalCountCertificate (m+3))
 (permanent:∀m:ℕ,m≤11 → physicalPermanentRayTicket (m+3))
 (windows:∀m:ℕ,m≤11 → ∀j:Fin (genuineHermitePaidCount (m+3)),allPhysicalCostsAtAWindow (m+3) j.val):
 OMA.R_mo_507347_R1_H2_R1_H2_R2.H2:=by
 intro k hk ku R S sa sm f h1 _ slope y hy
 let V:dEulerData k:=⟨S,f,sa,sm,h1,slope⟩
 obtain ⟨m,hm,rfl⟩:∃m:ℕ,m≤11 ∧ k=m+3:=⟨k-3,by omega,by omega⟩
 exact (allActualOriginalHermiteRadii m hm (multiplicity m hm) (permanent m hm) (windows m hm) V y hy).le
end Wick
end

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_14_0:∀j:Fin 8,allPhysicalCostsAtAWindow 14 (j.val+0):=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_3_0:∀j:Fin 8,allPhysicalCostsAtAWindow 3 (j.val+0):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_3_8:∀j:Fin 8,allPhysicalCostsAtAWindow 3 (j.val+8):=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_4_0:∀j:Fin 8,allPhysicalCostsAtAWindow 4 (j.val+0):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_4_8:∀j:Fin 7,allPhysicalCostsAtAWindow 4 (j.val+8):=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_14_8:∀j:Fin 8,allPhysicalCostsAtAWindow 14 (j.val+8):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_14_16:∀j:Fin 8,allPhysicalCostsAtAWindow 14 (j.val+16):=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_3_16:∀j:Fin 8,allPhysicalCostsAtAWindow 3 (j.val+16):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_3_24:∀j:Fin 8,allPhysicalCostsAtAWindow 3 (j.val+24):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_3_32:∀j:Fin 8,allPhysicalCostsAtAWindow 3 (j.val+32):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_3_40:∀j:Fin 8,allPhysicalCostsAtAWindow 3 (j.val+40):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_3_48:∀j:Fin 8,allPhysicalCostsAtAWindow 3 (j.val+48):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_3_56:∀j:Fin 8,allPhysicalCostsAtAWindow 3 (j.val+56):=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_3_64:∀j:Fin 8,allPhysicalCostsAtAWindow 3 (j.val+64):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_3_72:∀j:Fin 8,allPhysicalCostsAtAWindow 3 (j.val+72):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_3_80:∀j:Fin 8,allPhysicalCostsAtAWindow 3 (j.val+80):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_3_88:∀j:Fin 8,allPhysicalCostsAtAWindow 3 (j.val+88):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_3_96:∀j:Fin 8,allPhysicalCostsAtAWindow 3 (j.val+96):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_3_104:∀j:Fin 8,allPhysicalCostsAtAWindow 3 (j.val+104):=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_5_0:∀j:Fin 8,allPhysicalCostsAtAWindow 5 (j.val+0):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_5_8:∀j:Fin 8,allPhysicalCostsAtAWindow 5 (j.val+8):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_5_16:∀j:Fin 5,allPhysicalCostsAtAWindow 5 (j.val+16):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_6_0:∀j:Fin 8,allPhysicalCostsAtAWindow 6 (j.val+0):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_6_8:∀j:Fin 6,allPhysicalCostsAtAWindow 6 (j.val+8):=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_7_0:∀j:Fin 8,allPhysicalCostsAtAWindow 7 (j.val+0):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_7_8:∀j:Fin 4,allPhysicalCostsAtAWindow 7 (j.val+8):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_8_0:∀j:Fin 8,allPhysicalCostsAtAWindow 8 (j.val+0):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_8_8:∀j:Fin 4,allPhysicalCostsAtAWindow 8 (j.val+8):=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_9_0:∀j:Fin 8,allPhysicalCostsAtAWindow 9 (j.val+0):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_9_8:∀j:Fin 6,allPhysicalCostsAtAWindow 9 (j.val+8):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_10_0:∀j:Fin 8,allPhysicalCostsAtAWindow 10 (j.val+0):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_10_8:∀j:Fin 6,allPhysicalCostsAtAWindow 10 (j.val+8):=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_11_0:∀j:Fin 8,allPhysicalCostsAtAWindow 11 (j.val+0):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_11_8:∀j:Fin 8,allPhysicalCostsAtAWindow 11 (j.val+8):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_12_0:∀j:Fin 8,allPhysicalCostsAtAWindow 12 (j.val+0):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_12_8:∀j:Fin 8,allPhysicalCostsAtAWindow 12 (j.val+8):=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_12_16:∀j:Fin 7,allPhysicalCostsAtAWindow 12 (j.val+16):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_13_0:∀j:Fin 8,allPhysicalCostsAtAWindow 13 (j.val+0):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_13_8:∀j:Fin 8,allPhysicalCostsAtAWindow 13 (j.val+8):=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_13_16:∀j:Fin 8,allPhysicalCostsAtAWindow 13 (j.val+16):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_13_24:∀j:Fin 8,allPhysicalCostsAtAWindow 13 (j.val+24):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_13_32:∀j:Fin 3,allPhysicalCostsAtAWindow 13 (j.val+32):=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_14_24:∀j:Fin 8,allPhysicalCostsAtAWindow 14 (j.val+24):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_14_32:∀j:Fin 8,allPhysicalCostsAtAWindow 14 (j.val+32):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_14_40:∀j:Fin 8,allPhysicalCostsAtAWindow 14 (j.val+40):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_14_48:∀j:Fin 8,allPhysicalCostsAtAWindow 14 (j.val+48):=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_14_56:∀j:Fin 8,allPhysicalCostsAtAWindow 14 (j.val+56):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_14_64:∀j:Fin 8,allPhysicalCostsAtAWindow 14 (j.val+64):=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueOriginalCashWindow_14_72:∀j:Fin 5,allPhysicalCostsAtAWindow 14 (j.val+72):=by decide +kernel
end Wick

namespace Wick
theorem allFinancialWindows3(j:Fin (genuineHermitePaidCount 3)):allPhysicalCostsAtAWindow 3 j.val:=by
 have hj:j.val<112:=j.isLt
 by_cases h0:j.val<8
 · have p:=trueOriginalCashWindow_3_0 ⟨j.val-0,by omega⟩
   change allPhysicalCostsAtAWindow 3 (j.val-0+0) at p
   rw [Nat.sub_add_cancel (by omega : 0≤j.val)] at p;exact p
 by_cases h8:j.val<16
 · have p:=trueOriginalCashWindow_3_8 ⟨j.val-8,by omega⟩
   change allPhysicalCostsAtAWindow 3 (j.val-8+8) at p
   rw [Nat.sub_add_cancel (by omega : 8≤j.val)] at p;exact p
 by_cases h16:j.val<24
 · have p:=trueOriginalCashWindow_3_16 ⟨j.val-16,by omega⟩
   change allPhysicalCostsAtAWindow 3 (j.val-16+16) at p
   rw [Nat.sub_add_cancel (by omega : 16≤j.val)] at p;exact p
 by_cases h24:j.val<32
 · have p:=trueOriginalCashWindow_3_24 ⟨j.val-24,by omega⟩
   change allPhysicalCostsAtAWindow 3 (j.val-24+24) at p
   rw [Nat.sub_add_cancel (by omega : 24≤j.val)] at p;exact p
 by_cases h32:j.val<40
 · have p:=trueOriginalCashWindow_3_32 ⟨j.val-32,by omega⟩
   change allPhysicalCostsAtAWindow 3 (j.val-32+32) at p
   rw [Nat.sub_add_cancel (by omega : 32≤j.val)] at p;exact p
 by_cases h40:j.val<48
 · have p:=trueOriginalCashWindow_3_40 ⟨j.val-40,by omega⟩
   change allPhysicalCostsAtAWindow 3 (j.val-40+40) at p
   rw [Nat.sub_add_cancel (by omega : 40≤j.val)] at p;exact p
 by_cases h48:j.val<56
 · have p:=trueOriginalCashWindow_3_48 ⟨j.val-48,by omega⟩
   change allPhysicalCostsAtAWindow 3 (j.val-48+48) at p
   rw [Nat.sub_add_cancel (by omega : 48≤j.val)] at p;exact p
 by_cases h56:j.val<64
 · have p:=trueOriginalCashWindow_3_56 ⟨j.val-56,by omega⟩
   change allPhysicalCostsAtAWindow 3 (j.val-56+56) at p
   rw [Nat.sub_add_cancel (by omega : 56≤j.val)] at p;exact p
 by_cases h64:j.val<72
 · have p:=trueOriginalCashWindow_3_64 ⟨j.val-64,by omega⟩
   change allPhysicalCostsAtAWindow 3 (j.val-64+64) at p
   rw [Nat.sub_add_cancel (by omega : 64≤j.val)] at p;exact p
 by_cases h72:j.val<80
 · have p:=trueOriginalCashWindow_3_72 ⟨j.val-72,by omega⟩
   change allPhysicalCostsAtAWindow 3 (j.val-72+72) at p
   rw [Nat.sub_add_cancel (by omega : 72≤j.val)] at p;exact p
 by_cases h80:j.val<88
 · have p:=trueOriginalCashWindow_3_80 ⟨j.val-80,by omega⟩
   change allPhysicalCostsAtAWindow 3 (j.val-80+80) at p
   rw [Nat.sub_add_cancel (by omega : 80≤j.val)] at p;exact p
 by_cases h88:j.val<96
 · have p:=trueOriginalCashWindow_3_88 ⟨j.val-88,by omega⟩
   change allPhysicalCostsAtAWindow 3 (j.val-88+88) at p
   rw [Nat.sub_add_cancel (by omega : 88≤j.val)] at p;exact p
 by_cases h96:j.val<104
 · have p:=trueOriginalCashWindow_3_96 ⟨j.val-96,by omega⟩
   change allPhysicalCostsAtAWindow 3 (j.val-96+96) at p
   rw [Nat.sub_add_cancel (by omega : 96≤j.val)] at p;exact p
 have p:=trueOriginalCashWindow_3_104 ⟨j.val-104,by omega⟩
 change allPhysicalCostsAtAWindow 3 (j.val-104+104) at p
 rw [Nat.sub_add_cancel (by omega : 104≤j.val)] at p;exact p
theorem allFinancialWindows4(j:Fin (genuineHermitePaidCount 4)):allPhysicalCostsAtAWindow 4 j.val:=by
 have hj:j.val<15:=j.isLt
 by_cases h0:j.val<8
 · have p:=trueOriginalCashWindow_4_0 ⟨j.val-0,by omega⟩
   change allPhysicalCostsAtAWindow 4 (j.val-0+0) at p
   rw [Nat.sub_add_cancel (by omega : 0≤j.val)] at p;exact p
 have p:=trueOriginalCashWindow_4_8 ⟨j.val-8,by omega⟩
 change allPhysicalCostsAtAWindow 4 (j.val-8+8) at p
 rw [Nat.sub_add_cancel (by omega : 8≤j.val)] at p;exact p
theorem allFinancialWindows5(j:Fin (genuineHermitePaidCount 5)):allPhysicalCostsAtAWindow 5 j.val:=by
 have hj:j.val<21:=j.isLt
 by_cases h0:j.val<8
 · have p:=trueOriginalCashWindow_5_0 ⟨j.val-0,by omega⟩
   change allPhysicalCostsAtAWindow 5 (j.val-0+0) at p
   rw [Nat.sub_add_cancel (by omega : 0≤j.val)] at p;exact p
 by_cases h8:j.val<16
 · have p:=trueOriginalCashWindow_5_8 ⟨j.val-8,by omega⟩
   change allPhysicalCostsAtAWindow 5 (j.val-8+8) at p
   rw [Nat.sub_add_cancel (by omega : 8≤j.val)] at p;exact p
 have p:=trueOriginalCashWindow_5_16 ⟨j.val-16,by omega⟩
 change allPhysicalCostsAtAWindow 5 (j.val-16+16) at p
 rw [Nat.sub_add_cancel (by omega : 16≤j.val)] at p;exact p
theorem allFinancialWindows6(j:Fin (genuineHermitePaidCount 6)):allPhysicalCostsAtAWindow 6 j.val:=by
 have hj:j.val<14:=j.isLt
 by_cases h0:j.val<8
 · have p:=trueOriginalCashWindow_6_0 ⟨j.val-0,by omega⟩
   change allPhysicalCostsAtAWindow 6 (j.val-0+0) at p
   rw [Nat.sub_add_cancel (by omega : 0≤j.val)] at p;exact p
 have p:=trueOriginalCashWindow_6_8 ⟨j.val-8,by omega⟩
 change allPhysicalCostsAtAWindow 6 (j.val-8+8) at p
 rw [Nat.sub_add_cancel (by omega : 8≤j.val)] at p;exact p
theorem allFinancialWindows7(j:Fin (genuineHermitePaidCount 7)):allPhysicalCostsAtAWindow 7 j.val:=by
 have hj:j.val<12:=j.isLt
 by_cases h0:j.val<8
 · have p:=trueOriginalCashWindow_7_0 ⟨j.val-0,by omega⟩
   change allPhysicalCostsAtAWindow 7 (j.val-0+0) at p
   rw [Nat.sub_add_cancel (by omega : 0≤j.val)] at p;exact p
 have p:=trueOriginalCashWindow_7_8 ⟨j.val-8,by omega⟩
 change allPhysicalCostsAtAWindow 7 (j.val-8+8) at p
 rw [Nat.sub_add_cancel (by omega : 8≤j.val)] at p;exact p
theorem allFinancialWindows8(j:Fin (genuineHermitePaidCount 8)):allPhysicalCostsAtAWindow 8 j.val:=by
 have hj:j.val<12:=j.isLt
 by_cases h0:j.val<8
 · have p:=trueOriginalCashWindow_8_0 ⟨j.val-0,by omega⟩
   change allPhysicalCostsAtAWindow 8 (j.val-0+0) at p
   rw [Nat.sub_add_cancel (by omega : 0≤j.val)] at p;exact p
 have p:=trueOriginalCashWindow_8_8 ⟨j.val-8,by omega⟩
 change allPhysicalCostsAtAWindow 8 (j.val-8+8) at p
 rw [Nat.sub_add_cancel (by omega : 8≤j.val)] at p;exact p
theorem allFinancialWindows9(j:Fin (genuineHermitePaidCount 9)):allPhysicalCostsAtAWindow 9 j.val:=by
 have hj:j.val<14:=j.isLt
 by_cases h0:j.val<8
 · have p:=trueOriginalCashWindow_9_0 ⟨j.val-0,by omega⟩
   change allPhysicalCostsAtAWindow 9 (j.val-0+0) at p
   rw [Nat.sub_add_cancel (by omega : 0≤j.val)] at p;exact p
 have p:=trueOriginalCashWindow_9_8 ⟨j.val-8,by omega⟩
 change allPhysicalCostsAtAWindow 9 (j.val-8+8) at p
 rw [Nat.sub_add_cancel (by omega : 8≤j.val)] at p;exact p
theorem allFinancialWindows10(j:Fin (genuineHermitePaidCount 10)):allPhysicalCostsAtAWindow 10 j.val:=by
 have hj:j.val<14:=j.isLt
 by_cases h0:j.val<8
 · have p:=trueOriginalCashWindow_10_0 ⟨j.val-0,by omega⟩
   change allPhysicalCostsAtAWindow 10 (j.val-0+0) at p
   rw [Nat.sub_add_cancel (by omega : 0≤j.val)] at p;exact p
 have p:=trueOriginalCashWindow_10_8 ⟨j.val-8,by omega⟩
 change allPhysicalCostsAtAWindow 10 (j.val-8+8) at p
 rw [Nat.sub_add_cancel (by omega : 8≤j.val)] at p;exact p
theorem allFinancialWindows11(j:Fin (genuineHermitePaidCount 11)):allPhysicalCostsAtAWindow 11 j.val:=by
 have hj:j.val<16:=j.isLt
 by_cases h0:j.val<8
 · have p:=trueOriginalCashWindow_11_0 ⟨j.val-0,by omega⟩
   change allPhysicalCostsAtAWindow 11 (j.val-0+0) at p
   rw [Nat.sub_add_cancel (by omega : 0≤j.val)] at p;exact p
 have p:=trueOriginalCashWindow_11_8 ⟨j.val-8,by omega⟩
 change allPhysicalCostsAtAWindow 11 (j.val-8+8) at p
 rw [Nat.sub_add_cancel (by omega : 8≤j.val)] at p;exact p
theorem allFinancialWindows12(j:Fin (genuineHermitePaidCount 12)):allPhysicalCostsAtAWindow 12 j.val:=by
 have hj:j.val<23:=j.isLt
 by_cases h0:j.val<8
 · have p:=trueOriginalCashWindow_12_0 ⟨j.val-0,by omega⟩
   change allPhysicalCostsAtAWindow 12 (j.val-0+0) at p
   rw [Nat.sub_add_cancel (by omega : 0≤j.val)] at p;exact p
 by_cases h8:j.val<16
 · have p:=trueOriginalCashWindow_12_8 ⟨j.val-8,by omega⟩
   change allPhysicalCostsAtAWindow 12 (j.val-8+8) at p
   rw [Nat.sub_add_cancel (by omega : 8≤j.val)] at p;exact p
 have p:=trueOriginalCashWindow_12_16 ⟨j.val-16,by omega⟩
 change allPhysicalCostsAtAWindow 12 (j.val-16+16) at p
 rw [Nat.sub_add_cancel (by omega : 16≤j.val)] at p;exact p
theorem allFinancialWindows13(j:Fin (genuineHermitePaidCount 13)):allPhysicalCostsAtAWindow 13 j.val:=by
 have hj:j.val<35:=j.isLt
 by_cases h0:j.val<8
 · have p:=trueOriginalCashWindow_13_0 ⟨j.val-0,by omega⟩
   change allPhysicalCostsAtAWindow 13 (j.val-0+0) at p
   rw [Nat.sub_add_cancel (by omega : 0≤j.val)] at p;exact p
 by_cases h8:j.val<16
 · have p:=trueOriginalCashWindow_13_8 ⟨j.val-8,by omega⟩
   change allPhysicalCostsAtAWindow 13 (j.val-8+8) at p
   rw [Nat.sub_add_cancel (by omega : 8≤j.val)] at p;exact p
 by_cases h16:j.val<24
 · have p:=trueOriginalCashWindow_13_16 ⟨j.val-16,by omega⟩
   change allPhysicalCostsAtAWindow 13 (j.val-16+16) at p
   rw [Nat.sub_add_cancel (by omega : 16≤j.val)] at p;exact p
 by_cases h24:j.val<32
 · have p:=trueOriginalCashWindow_13_24 ⟨j.val-24,by omega⟩
   change allPhysicalCostsAtAWindow 13 (j.val-24+24) at p
   rw [Nat.sub_add_cancel (by omega : 24≤j.val)] at p;exact p
 have p:=trueOriginalCashWindow_13_32 ⟨j.val-32,by omega⟩
 change allPhysicalCostsAtAWindow 13 (j.val-32+32) at p
 rw [Nat.sub_add_cancel (by omega : 32≤j.val)] at p;exact p
theorem allFinancialWindows14(j:Fin (genuineHermitePaidCount 14)):allPhysicalCostsAtAWindow 14 j.val:=by
 have hj:j.val<77:=j.isLt
 by_cases h0:j.val<8
 · have p:=trueOriginalCashWindow_14_0 ⟨j.val-0,by omega⟩
   change allPhysicalCostsAtAWindow 14 (j.val-0+0) at p
   rw [Nat.sub_add_cancel (by omega : 0≤j.val)] at p;exact p
 by_cases h8:j.val<16
 · have p:=trueOriginalCashWindow_14_8 ⟨j.val-8,by omega⟩
   change allPhysicalCostsAtAWindow 14 (j.val-8+8) at p
   rw [Nat.sub_add_cancel (by omega : 8≤j.val)] at p;exact p
 by_cases h16:j.val<24
 · have p:=trueOriginalCashWindow_14_16 ⟨j.val-16,by omega⟩
   change allPhysicalCostsAtAWindow 14 (j.val-16+16) at p
   rw [Nat.sub_add_cancel (by omega : 16≤j.val)] at p;exact p
 by_cases h24:j.val<32
 · have p:=trueOriginalCashWindow_14_24 ⟨j.val-24,by omega⟩
   change allPhysicalCostsAtAWindow 14 (j.val-24+24) at p
   rw [Nat.sub_add_cancel (by omega : 24≤j.val)] at p;exact p
 by_cases h32:j.val<40
 · have p:=trueOriginalCashWindow_14_32 ⟨j.val-32,by omega⟩
   change allPhysicalCostsAtAWindow 14 (j.val-32+32) at p
   rw [Nat.sub_add_cancel (by omega : 32≤j.val)] at p;exact p
 by_cases h40:j.val<48
 · have p:=trueOriginalCashWindow_14_40 ⟨j.val-40,by omega⟩
   change allPhysicalCostsAtAWindow 14 (j.val-40+40) at p
   rw [Nat.sub_add_cancel (by omega : 40≤j.val)] at p;exact p
 by_cases h48:j.val<56
 · have p:=trueOriginalCashWindow_14_48 ⟨j.val-48,by omega⟩
   change allPhysicalCostsAtAWindow 14 (j.val-48+48) at p
   rw [Nat.sub_add_cancel (by omega : 48≤j.val)] at p;exact p
 by_cases h56:j.val<64
 · have p:=trueOriginalCashWindow_14_56 ⟨j.val-56,by omega⟩
   change allPhysicalCostsAtAWindow 14 (j.val-56+56) at p
   rw [Nat.sub_add_cancel (by omega : 56≤j.val)] at p;exact p
 by_cases h64:j.val<72
 · have p:=trueOriginalCashWindow_14_64 ⟨j.val-64,by omega⟩
   change allPhysicalCostsAtAWindow 14 (j.val-64+64) at p
   rw [Nat.sub_add_cancel (by omega : 64≤j.val)] at p;exact p
 have p:=trueOriginalCashWindow_14_72 ⟨j.val-72,by omega⟩
 change allPhysicalCostsAtAWindow 14 (j.val-72+72) at p
 rw [Nat.sub_add_cancel (by omega : 72≤j.val)] at p;exact p
theorem allTrueOriginalRadialWindows (m:ℕ)(hm:m≤11)(j:Fin (genuineHermitePaidCount (m+3))):allPhysicalCostsAtAWindow (m+3) j.val:=by
 interval_cases m
 · exact allFinancialWindows3 j
 · exact allFinancialWindows4 j
 · exact allFinancialWindows5 j
 · exact allFinancialWindows6 j
 · exact allFinancialWindows7 j
 · exact allFinancialWindows8 j
 · exact allFinancialWindows9 j
 · exact allFinancialWindows10 j
 · exact allFinancialWindows11 j
 · exact allFinancialWindows12 j
 · exact allFinancialWindows13 j
 · exact allFinancialWindows14 j
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueAllSignedWingMultiplicity3:truePhysicalCountCertificate 3:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueAllSignedWingMultiplicity4:truePhysicalCountCertificate 4:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueAllSignedWingMultiplicity5:truePhysicalCountCertificate 5:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueAllSignedWingMultiplicity6:truePhysicalCountCertificate 6:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueAllSignedWingMultiplicity7:truePhysicalCountCertificate 7:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueAllSignedWingMultiplicity8:truePhysicalCountCertificate 8:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueAllSignedWingMultiplicity9:truePhysicalCountCertificate 9:=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueAllSignedWingMultiplicity10:truePhysicalCountCertificate 10:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueAllSignedWingMultiplicity11:truePhysicalCountCertificate 11:=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueAllSignedWingMultiplicity12:truePhysicalCountCertificate 12:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem trueAllSignedWingMultiplicity13:truePhysicalCountCertificate 13:=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem trueAllSignedWingMultiplicity14:truePhysicalCountCertificate 14:=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem truePermanentHermiteRadialAccount3:physicalPermanentRayTicket 3:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePermanentHermiteRadialAccount4:physicalPermanentRayTicket 4:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePermanentHermiteRadialAccount5:physicalPermanentRayTicket 5:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePermanentHermiteRadialAccount6:physicalPermanentRayTicket 6:=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem truePermanentHermiteRadialAccount7:physicalPermanentRayTicket 7:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePermanentHermiteRadialAccount8:physicalPermanentRayTicket 8:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePermanentHermiteRadialAccount9:physicalPermanentRayTicket 9:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePermanentHermiteRadialAccount10:physicalPermanentRayTicket 10:=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem truePermanentHermiteRadialAccount11:physicalPermanentRayTicket 11:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePermanentHermiteRadialAccount12:physicalPermanentRayTicket 12:=by decide +kernel
end Wick

namespace Wick
set_option maxHeartbeats 1500000 in
theorem truePermanentHermiteRadialAccount13:physicalPermanentRayTicket 13:=by decide +kernel
set_option maxHeartbeats 1500000 in
theorem truePermanentHermiteRadialAccount14:physicalPermanentRayTicket 14:=by decide +kernel
end Wick

open Set Real Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem actualAllOriginalPriceMultiplicities(m:ℕ)(hm:m≤11):truePhysicalCountCertificate (m+3):=by
 interval_cases m
 · exact trueAllSignedWingMultiplicity3
 · exact trueAllSignedWingMultiplicity4
 · exact trueAllSignedWingMultiplicity5
 · exact trueAllSignedWingMultiplicity6
 · exact trueAllSignedWingMultiplicity7
 · exact trueAllSignedWingMultiplicity8
 · exact trueAllSignedWingMultiplicity9
 · exact trueAllSignedWingMultiplicity10
 · exact trueAllSignedWingMultiplicity11
 · exact trueAllSignedWingMultiplicity12
 · exact trueAllSignedWingMultiplicity13
 · exact trueAllSignedWingMultiplicity14
theorem actualAllOriginalPermanentPrices(m:ℕ)(hm:m≤11):physicalPermanentRayTicket (m+3):=by
 interval_cases m
 · exact truePermanentHermiteRadialAccount3
 · exact truePermanentHermiteRadialAccount4
 · exact truePermanentHermiteRadialAccount5
 · exact truePermanentHermiteRadialAccount6
 · exact truePermanentHermiteRadialAccount7
 · exact truePermanentHermiteRadialAccount8
 · exact truePermanentHermiteRadialAccount9
 · exact truePermanentHermiteRadialAccount10
 · exact truePermanentHermiteRadialAccount11
 · exact truePermanentHermiteRadialAccount12
 · exact truePermanentHermiteRadialAccount13
 · exact truePermanentHermiteRadialAccount14
theorem trueFullOriginalLowHermiteScalar : OMA.R_mo_507347_R1_H2_R1_H2_R2.H2 :=
 registeredHermiteLowFromLiteralClosedArithmetic actualAllOriginalPriceMultiplicities actualAllOriginalPermanentPrices allTrueOriginalRadialWindows
end Wick
end

theorem OMA.solution : OMA.R_mo_507347_R1_H2_R1_H2_R2.H2 := Wick.trueFullOriginalLowHermiteScalar
