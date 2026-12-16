import OMAReductions.R_mo_514194_R1
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Chow IV: the 16807 / π² identity (mo-514194.R1.H3)

This is a Lean formalization of a known result, not a claim of priority.
The question is Timothy Chow's fourth display, the third identity in the
catalogued conjunction: https://mathoverflow.net/questions/514194
The explicit sphere map, Fourier idea and analytic construction are due
to Ceruicis, Chow IV by sphere degree (AI-assisted research draft):
https://github.com/Ceruicis/pi-series-notes/blob/main/sphere-series/papers/c16807.tex

Instead of invoking a degree theorem, we evaluate a closed form using
Stokes on rectangular boxes. We localize the integral at eight zeros by
rescaling, dominate the remainder and evaluate the limiting radial
integral. Two cubic averages then sparsify the determinant. A convergent
Laurent expansion, multinomial orthogonality and falling-factorial
cancellations identify its integral with the required series.

## Closed form and periodic rectangular homotopies
-/
namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

abbrev V := Fin 6 → ℂ
abbrev E (n : ℕ) := Fin n → ℝ
abbrev F5C := V [⋀^Fin 5]→L[ℂ] ℂ
abbrev F5R := V [⋀^Fin 5]→L[ℝ] ℂ

def basis {𝕜 : Type*} [Field 𝕜] {n : ℕ} (i : Fin n) : Fin n → 𝕜 :=
  Pi.single i 1

@[simp] theorem basis_apply_same {𝕜 : Type*} [Field 𝕜] {n : ℕ} (i : Fin n) :
    (basis (𝕜 := 𝕜) i) i = 1 := Pi.single_eq_same i 1

theorem basis_apply_ne {𝕜 : Type*} [Field 𝕜] {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    basis (𝕜 := 𝕜) i j = 0 := Pi.single_eq_of_ne h 1

def quad (z : V) : ℂ := z 0*z 2 + z 1*z 3 + z 4^2 + z 5^2

def rho : Fin 6 → ℂ := ![0,2,2,0,1,1]

def omegaSix : V [⋀^Fin 6]→L[ℂ] ℂ :=
  { Matrix.detRowAlternating with
    toContinuousMultilinearMap :=
      ⟨Matrix.detRowAlternating.toMultilinearMap, by
        change Continuous (fun z : Matrix (Fin 6) (Fin 6) ℂ => Matrix.det z)
        exact continuous_id.matrix_det⟩ }

@[simp] theorem omegaSix_apply (z : Fin 6 → V) : omegaSix z = Matrix.det z := rfl

def weighted : V →L[ℂ] V :=
  ContinuousLinearMap.pi fun i => rho i • (ContinuousLinearMap.proj i)

@[simp] theorem weighted_apply (z : V) (i : Fin 6) : weighted z i = rho i*z i := rfl

def curryWeighted : V →L[ℂ] F5C := omegaSix.curryLeft.comp weighted

def omegaC (z : V) : F5C := (quad z ^ 3)⁻¹ • curryWeighted z
def omegaR (z : V) : F5R := (omegaC z).restrictScalars ℝ

set_option maxRecDepth 4096 in
theorem omegaC_apply (z : V) (v : Fin 5 → V) :
    omegaC z v = (Matrix.det (Matrix.vecCons (weighted z) v)) / quad z^3 := by
  simp [omegaC,curryWeighted,ContinuousAlternatingMap.curryLeft_apply_apply,div_eq_mul_inv,mul_comm]

set_option maxRecDepth 4096 in
theorem omegaR_apply (z : V) (v : Fin 5 → V) :
    omegaR z v = (Matrix.det (Matrix.vecCons (weighted z) v)) / quad z^3 :=
  omegaC_apply z v

set_option maxRecDepth 4096 in
theorem quad_contDiff {n : WithTop ℕ∞} : ContDiff ℂ n quad := by
  unfold quad
  fun_prop

set_option maxRecDepth 4096 in
theorem quad_contDiff_real {n : WithTop ℕ∞} : ContDiff ℝ n quad := by
  unfold quad
  fun_prop

set_option maxRecDepth 4096 in
theorem omegaC_diff {z : V} (hz : quad z ≠ 0) : DifferentiableAt ℂ omegaC z := by
  have hP : DifferentiableAt ℂ (fun x : V => quad x ^ (3:ℕ)) z :=
    (((quad_contDiff (n := 1)).contDiffAt).differentiableAt_one).pow 3
  have hI := (hasFDerivAt_inv (pow_ne_zero 3 hz)).comp z hP.hasFDerivAt
  have hB : DifferentiableAt ℂ (fun x : V => curryWeighted x) z := curryWeighted.differentiableAt
  have hI' : DifferentiableAt ℂ (fun x : V => (quad x ^ (3:ℕ))⁻¹) z := hI.differentiableAt
  unfold omegaC
  exact hI'.fun_smul hB

set_option maxRecDepth 4096 in
theorem omegaR_diff {z : V} (hz : quad z ≠ 0) :
    DifferentiableAt ℝ omegaR z := by
  let T : F5C →L[ℝ] F5R := (ContinuousAlternatingMap.restrictScalarsLI ℝ).toContinuousLinearMap
  have hT : DifferentiableAt ℝ (fun x : F5C => T x) (omegaC z) := T.differentiableAt
  have h : DifferentiableAt ℝ (fun y : V => T (omegaC y)) z :=
    hT.comp z ((omegaC_diff hz).restrictScalars ℝ)
  have e : omegaR = fun y : V => T (omegaC y) := rfl
  rwa [e]

set_option maxRecDepth 4096 in
private theorem det_basis_insertion (z : V) (i : Fin 6) :
    Matrix.det (Matrix.vecCons z (i.removeNth (basis (𝕜 := ℂ)))) = (-1)^i.val * z i := by
  let Z : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of (Matrix.vecCons z (i.removeNth (basis (𝕜 := ℂ))))
  change Z.det = _
  rw [Matrix.det_succ_row_zero (n := 5), Finset.sum_eq_single i]
  · have hm : Z.submatrix
        Fin.succ i.succAbove = (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
      ext k l
      simp [Z,Fin.removeNth,basis,Matrix.one_apply,Pi.single_apply,eq_comm]
    rw [hm,Matrix.det_one]
    simp [Z]
  · intro j _ hj
    have H := Fin.exists_succAbove_eq hj
    obtain ⟨k,hk⟩ := H
    have hzero (l : Fin 5) : Z.submatrix
        Fin.succ j.succAbove k l = 0 := by
      simp [Z,Fin.removeNth,basis,hk,Pi.single_apply,Fin.succAbove_ne]
    rw [Matrix.det_eq_zero_of_row_eq_zero k hzero,mul_zero]
  · simp

set_option maxRecDepth 4096 in
private theorem omegaC_basis_remove (z : V) (i : Fin 6) :
    omegaC z (i.removeNth (basis (𝕜 := ℂ))) =
      ((-1 : ℂ)^i.val)*(rho i * z i / quad z^3) := by
  rw [omegaC_apply,det_basis_insertion,weighted_apply]
  ring

private def dquad (x : V) : V →L[ℂ] ℂ :=
  (x 2) • ContinuousLinearMap.proj 0 + (x 0) • ContinuousLinearMap.proj 2 +
  ((x 3) • ContinuousLinearMap.proj 1 + (x 1) • ContinuousLinearMap.proj 3) +
  ((2*x 4) • ContinuousLinearMap.proj 4) + ((2*x 5) • ContinuousLinearMap.proj 5)

set_option maxRecDepth 4096 in
private theorem hasFDerivAt_quad (x : V) : HasFDerivAt quad (dquad x) x := by
  let p (i : Fin 6) : V →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hp (i : Fin 6) : HasFDerivAt (fun y : V => y i) (p i) x := (p i).hasFDerivAt
  have h := ((((hp 0).mul (hp 2)).add ((hp 1).mul (hp 3))).add ((hp 4).pow 2)).add ((hp 5).pow 2)
  change HasFDerivAt (fun y : V => y 0*y 2+y 1*y 3+y 4^2+y 5^2) (dquad x) x
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  simp [dquad,p]
  ring

set_option maxRecDepth 4096 in
private theorem eval_div_diff (x : V) (i : Fin 6) (hx : quad x ≠ 0) :
    fderiv ℂ (fun y => rho i * y i / quad y^3) x (basis i) =
      rho i / quad x^3 - 3 * rho i * x i * dquad x (basis i) / quad x^4 := by
  let p : V →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hp : HasFDerivAt (fun y : V => y i) p x := p.hasFDerivAt
  have hi := (hasFDerivAt_inv (pow_ne_zero 3 hx)).comp x ((hasFDerivAt_quad x).pow 3)
  have h := (hp.const_mul (rho i)).mul hi
  have hEq : (fun y : V => rho i * y i * (quad y ^ (3:ℕ))⁻¹) =
      ((fun y : V => rho i * y i) * ((fun x : ℂ => x⁻¹) ∘ fun x : V => quad x ^ (3:ℕ))) := rfl
  simp only [div_eq_mul_inv]
  rw [hEq,h.fderiv]
  simp [p,basis]
  field_simp [hx]
  ring

set_option maxRecDepth 4096 in
private theorem extDeriv_on_basis (x : V) (hx : quad x ≠ 0) :
    extDeriv omegaC x (basis (𝕜 := ℂ)) = 0 := by
  rw [extDeriv_apply (omegaC_diff hx)]
  conv_lhs =>
    enter [2,i]
    rw [show (fun y => omegaC y (i.removeNth (basis (𝕜 := ℂ)))) =
        fun y => (-1:ℂ)^i.val * (rho i * y i / quad y^3) by
      funext y; exact omegaC_basis_remove y i]
  have hw (i : Fin 6) :
      (-1 : ℤ)^i.val • fderiv ℂ (fun y => (-1:ℂ)^i.val * (rho i * y i / quad y^3)) x
        (basis (𝕜 := ℂ) i) =
      rho i / quad x^3 - 3 * rho i * x i * dquad x (basis i) / quad x^4 := by
    have hn : (-1:ℂ)^i.val * (-1:ℂ)^i.val = 1 := by rw [← mul_pow]; norm_num
    have hf : DifferentiableAt ℂ (fun y : V => rho i * y i / quad y^3) x := by
      have ha : DifferentiableAt ℂ (fun y : V => rho i * y i) x := by fun_prop
      have hb : DifferentiableAt ℂ (fun y : V => quad y ^ (3:ℕ)) x :=
        (hasFDerivAt_quad x).differentiableAt.pow 3
      have hi := (hasFDerivAt_inv (pow_ne_zero 3 hx)).comp x hb.hasFDerivAt
      simpa only [Function.comp_def,div_eq_mul_inv] using
        (ha.hasFDerivAt.fun_mul hi).differentiableAt
    have hF := hf.hasFDerivAt.const_mul ((-1:ℂ)^i.val)
    rw [hF.fderiv]
    simp only [smul_apply,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      smul_eq_mul,← mul_assoc,hn,one_mul]
    exact eval_div_diff x i hx
  simp_rw [hw]
  rw [Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_div]
  have hsum : ∑ i : Fin 6, rho i = 6 := by norm_num [Fin.sum_univ_succ,rho]
  have hd : ∑ i : Fin 6, 3 * rho i * x i * dquad x (basis i) = 6 * quad x := by
    simp [Fin.sum_univ_succ,dquad,quad,rho,basis]
    ring
  rw [hsum,hd]
  field_simp [hx]
  ring

set_option maxRecDepth 4096 in
theorem extDeriv_omegaC (x : V) (hx : quad x ≠ 0) : extDeriv omegaC x = 0 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply (Pi.basisFun ℂ (Fin 6)).ext_alternating
  intro v hv
  let p : Equiv.Perm (Fin 6) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
  simp only [Pi.basisFun_apply,ContinuousAlternatingMap.toAlternatingMap_zero,
    AlternatingMap.zero_apply]
  rw [show (fun i => Pi.single (v i) (1:ℂ)) = basis (𝕜 := ℂ) ∘ p from rfl,
    AlternatingMap.map_perm]
  change Equiv.Perm.sign p • (extDeriv omegaC x (basis (𝕜 := ℂ))) = 0
  rw [extDeriv_on_basis x hx,smul_zero]

set_option maxRecDepth 4096 in
theorem extDeriv_omegaR (x : V) (hx : quad x ≠ 0) : extDeriv omegaR x = 0 := by
  ext v
  rw [extDeriv_apply (omegaR_diff hx)]
  have hc := congrArg (fun u : V [⋀^Fin 6]→L[ℂ] ℂ => u v) (extDeriv_omegaC x hx)
  change extDeriv omegaC x v = 0 at hc
  rw [extDeriv_apply (omegaC_diff hx)] at hc
  change (∑ i : Fin 6, (-1 : ℤ)^i.val •
    fderiv ℝ (fun y => omegaC y (i.removeNth v)) x (v i)) = 0
  have hi (i : Fin 6) : DifferentiableAt ℂ (fun y : V => omegaC y (i.removeNth v)) x :=
    (omegaC_diff hx).continuousAlternatingMap_apply_const _
  simp_rw [fun i => (hi i).fderiv_restrictScalars ℝ]
  exact hc

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def pull (Z : E 6 → V) (x : E 6) : (E 6) [⋀^Fin 5]→L[ℝ] ℂ :=
  (omegaR (Z x)).compContinuousLinearMap (fderiv ℝ Z x)

def flux (Z : E 6 → V) (i : Fin 6) (x : E 6) : ℂ :=
  (-1 : ℤ)^i.val • (pull Z x) (i.removeNth (basis (𝕜 := ℝ)))

set_option maxRecDepth 4096 in
theorem pull_diffAt {Z : E 6 → V} (hZ : ContDiff ℝ ⊤ Z)
    {x : E 6} (hx : quad (Z x) ≠ 0) : DifferentiableAt ℝ (pull Z) x := by
  have hdZ : DifferentiableAt ℝ Z x := hZ.differentiable (by simp) x
  have hdf : DifferentiableAt ℝ (fderiv ℝ Z) x :=
    (hZ.fderiv_right (m := 1) (by simp)).contDiffAt.differentiableAt_one
  have hdω : DifferentiableAt ℝ omegaR (Z x) :=
    omegaR_diff hx
  exact (hdω.comp x hdZ).continuousAlternatingMapCompContinuousLinearMap hdf

set_option maxRecDepth 4096 in
theorem flux_diffAt {Z : E 6 → V} (hZ : ContDiff ℝ ⊤ Z)
    {x : E 6} (hx : quad (Z x) ≠ 0) (i : Fin 6) : DifferentiableAt ℝ (flux Z i) x := by
  exact (((pull_diffAt hZ hx).continuousAlternatingMap_apply_const
    (i.removeNth (basis (𝕜 := ℝ))))).const_smul _

set_option maxRecDepth 4096 in
theorem pull_closed {Z : E 6 → V} (hZ : ContDiff ℝ ⊤ Z)
    {x : E 6} (hx : quad (Z x) ≠ 0) : extDeriv (pull Z) x = 0 := by
  unfold pull
  rw [extDeriv_pullback (omegaR_diff hx)
    hZ.contDiffAt (by simp),extDeriv_omegaR (Z x) hx]
  ext v
  rfl

set_option maxRecDepth 4096 in
theorem flux_divergence_zero {Z : E 6 → V} (hZ : ContDiff ℝ ⊤ Z)
    {x : E 6} (hx : quad (Z x) ≠ 0) :
    ∑ i : Fin 6, fderiv ℝ (flux Z i) x (basis i) = 0 := by
  have H := congrArg (fun u : (E 6) [⋀^Fin 6]→L[ℝ] ℂ => u (basis (𝕜 := ℝ)))
    (pull_closed hZ hx)
  change extDeriv (pull Z) x (basis (𝕜 := ℝ)) = 0 at H
  rw [extDeriv_apply (pull_diffAt hZ hx)] at H
  convert H using 1
  apply Finset.sum_congr rfl
  intro i _
  have h := (pull_diffAt hZ hx).continuousAlternatingMap_apply_const
    (i.removeNth (basis (𝕜 := ℝ)))
  have hh : HasFDerivAt (flux Z i)
      (((-1 : ℤ)^i.val) • fderiv ℝ (fun y => (pull Z y) (i.removeNth (basis (𝕜 := ℝ)))) x) x :=
    h.hasFDerivAt.const_smul ((-1 : ℤ)^i.val)
  change (fderiv ℝ (flux Z i) x) (basis i) = _
  rw [hh.fderiv]
  simp only [smul_apply]

set_option maxRecDepth 4096 in
theorem flux_periodic {Z : E 6 → V} {d : E 6}
    (h : ∀ x, Z (x+d) = Z x) (i : Fin 6) (x : E 6) :
    flux Z i (x+d) = flux Z i x := by
  have hh : (fun y : E 6 => Z (y+d)) = Z := funext h
  have hh' : fderiv ℝ Z (x+d) = fderiv ℝ Z x := by
    rw [← fderiv_comp_add_right,hh]
  simp only [flux,pull,h x,hh']

set_option maxRecDepth 4096 in
theorem flux_integral_at_two_faces
    {Z : E 6 → V} (hZ : ContDiff ℝ ⊤ Z)
    {a b : E 6} (hab : a ≤ b)
    (hL : ∀ x ∈ Icc a b, quad (Z x) ≠ 0)
    (hper : ∀ i : Fin 6, i ≠ 0 → ∀ x : E 6,
      Z (x + (b i - a i) • (basis (𝕜 := ℝ) i)) = Z x) :
    (∫ x in Icc (a ∘ Fin.succ) (b ∘ Fin.succ),
      flux Z 0 (Fin.cons (b 0) x)) =
    ∫ x in Icc (a ∘ Fin.succ) (b ∘ Fin.succ), flux Z 0 (Fin.cons (a 0) x) := by
  have hzero (x : E 6) (hx : x ∈ Icc a b) :
      ∑ i : Fin 6, fderiv ℝ (flux Z i) x (Pi.single i 1) = 0 :=
    flux_divergence_zero hZ (hL x hx)
  have hc (i : Fin 6) : ContinuousOn (flux Z i) (Icc a b) :=
    fun x hx => (flux_diffAt hZ (hL x hx) i).continuousAt.continuousWithinAt
  have hd (x : E 6) (hx : x ∈ ((Set.pi univ (fun i => Ioo (a i) (b i))) \ (∅ : Set (E 6)))) (i : Fin 6) :
      HasFDerivAt (flux Z i) (fderiv ℝ (flux Z i) x) x := by
    have hxi : ∀ j, x j ∈ Ioo (a j) (b j) := by simpa [Set.mem_pi] using hx.1
    have hxx : x ∈ Icc a b := ⟨fun j => (hxi j).1.le,fun j => (hxi j).2.le⟩
    exact (flux_diffAt hZ (hL x hxx) i).hasFDerivAt
  have hz : (fun x : E 6 => ∑ i, fderiv ℝ (flux Z i) x (Pi.single i 1)) =ᵐ[volume.restrict (Icc a b)] 0 :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hx => hzero x hx
  have hi : IntegrableOn (fun x : E 6 => ∑ i, fderiv ℝ (flux Z i) x (Pi.single i 1)) (Icc a b) :=
    (integrable_zero _ _ _).congr hz.symm
  have he := integral_divergence_of_hasFDerivAt_off_countable' a b hab (flux Z)
    (fun i x => fderiv ℝ (flux Z i) x) ∅ countable_empty hc hd hi
  rw [integral_congr_ae hz] at he
  simp only [Pi.zero_apply,integral_zero] at he
  rw [Finset.sum_eq_single (0 : Fin 6)] at he
  · simpa only [Fin.zero_succAbove,Fin.insertNth_zero',Function.comp_def] using (sub_eq_zero.mp he.symm)
  · intro i _ hne
    suffices h : (fun x : E 5 => flux Z i (Fin.insertNth i (b i) x)) =
        fun x : E 5 => flux Z i (Fin.insertNth i (a i) x) by rw [h,sub_self]
    funext x
    have hshift : Fin.insertNth i (b i) x =
        Fin.insertNth i (a i) x + (b i-a i) • (basis (𝕜 := ℝ) i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
        simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,basis_apply_ne,Fin.succAbove_ne]
    rw [hshift]
    exact flux_periodic (hper i hne) i _
  · simp

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section

def period : ℝ := 2*Real.pi

theorem period_pos : 0 < period := by unfold period; positivity

def angleBox {n : ℕ} (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Icc a (fun i => a i + period)

def wave (m : ℤ) (x : ℝ) : ℂ := Complex.exp ((m:ℂ)*(x:ℂ)*Complex.I)

def mode {n : ℕ} (k : Fin n → ℤ) (x : Fin n → ℝ) : ℂ :=
  ∏ i, wave (k i) (x i)

theorem wave_add_index (m n : ℤ) (x : ℝ) : wave (m+n) x = wave m x * wave n x := by
  unfold wave
  rw [Int.cast_add,add_mul,add_mul,Complex.exp_add]

theorem wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]

theorem wave_shift (m : ℤ) (x : ℝ) : wave m (x+period) = wave m x := by
  unfold wave period
  rw [Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
  have h : (m:ℂ)*((2*Real.pi:ℝ):ℂ)*Complex.I = (m:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  rw [h,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem wave_cont (m : ℤ) : Continuous (wave m) := by unfold wave;fun_prop

theorem norm_wave (m : ℤ) (x : ℝ) : ‖wave m x‖ = 1 := by
  rw [wave,Complex.norm_exp,show (m:ℂ)*(x:ℂ)*Complex.I = ((m:ℝ)*x:ℝ)*Complex.I by push_cast;ring]
  simp [Complex.mul_re]

theorem mode_cont {n : ℕ} (k : Fin n → ℤ) : Continuous (mode k) := by
  unfold mode
  exact continuous_finsetProd _ fun i _ => (wave_cont _).comp (continuous_apply i)

theorem mode_zero {n : ℕ} (x : Fin n → ℝ) : mode 0 x = 1 := by simp [mode,wave_zero]

theorem mode_add {n : ℕ} (p q : Fin n → ℤ) (x : Fin n → ℝ) :
    mode (p+q) x = mode p x * mode q x := by simp [mode,wave_add_index,Finset.prod_mul_distrib]

theorem norm_mode {n : ℕ} (k : Fin n → ℤ) (x : Fin n → ℝ) : ‖mode k x‖ = 1 := by
  simp [mode,norm_wave,norm_prod]

theorem integral_wave (k : ℤ) (a : ℝ) :
    (∫ x in Icc a (a+period), wave k x) = if k=0 then (period:ℂ) else 0 := by
  have ha : a ≤ a+period := by linarith [period_pos]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha]
  by_cases hk : k=0
  · simp [hk,wave_zero]
  · simp only [hk,if_false]
    let c : ℂ := (k:ℂ)*Complex.I
    have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have hd (x : ℝ) : HasDerivAt (fun x : ℝ => wave k x / c) (wave k x) x := by
      have hh := ((((hasDerivAt_id' (x : ℂ)).const_mul c).cexp).div_const c).comp_ofReal
      convert hh using 1
      · funext t
        unfold wave
        congr 2
        dsimp [c]
        ring
      · dsimp [wave,c]
        ring_nf
        field_simp [hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((wave_cont k).intervalIntegrable a (a+period)), wave_shift, sub_self]

theorem angleBox_eq_pi {n : ℕ} (a : Fin n → ℝ) :
    angleBox a = Set.univ.pi (fun i => Icc (a i) (a i+period)) := by
  ext x
  simp only [angleBox,mem_Icc,Set.mem_pi,Set.mem_univ,forall_const]
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

theorem integral_mode {n : ℕ} (k : Fin n → ℤ) (a : Fin n → ℝ) :
    (∫ x in angleBox a, mode k x) = if k=0 then (period:ℂ)^n else 0 := by
  rw [angleBox_eq_pi, volume_pi,Measure.restrict_pi_pi]
  unfold mode
  rw [integral_fin_nat_prod_eq_prod]
  simp_rw [integral_wave]
  by_cases hk : k=0
  · simp [hk]
  · rw [if_neg hk]
    have hne : ∃ i, k i ≠ 0 := by
      by_contra! h
      exact hk (funext h)
    obtain ⟨i,hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem mode_scale {n : ℕ} (k : Fin n → ℤ) (m : ℕ) (x : Fin n → ℝ) :
    mode (m • k) x = mode k x ^ m := by
  induction m with
  | zero => simp [mode_zero]
  | succ m hm => rw [succ_nsmul,mode_add,hm,pow_succ]

theorem mode_sum {n : ℕ} {ι : Type*} (s : Finset ι) (k : ι → Fin n → ℤ) (x : Fin n → ℝ) :
    mode (∑ i ∈ s,k i) x = ∏ i ∈ s,mode (k i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mode_zero]
  | insert j s hj h => simp [hj,mode_add,h]

end
end ChowFour

/-!
Explicit map for Chow IV, following Ceruicis' analytic construction.
Our evaluation of its integral uses an elementary weighted-form homotopy
and local linear rescaling, not a manifold degree assumption.
-/
namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

abbrev X4 := E 4
abbrev X5 := E 5

def xCos (p : X4) := Real.cos (p 0)
def yCos (p : X4) := Real.cos (p 1)
def sines (p : X4) := Real.sin (p 0) * Real.sin (p 1)

def H (x : ℝ) : ℝ := 4*x^3-3*x

def uPhase (p : X4) : ℂ := (1/2) * wave 1 (p 2)
def vPhase (p : X4) : ℂ := wave 1 (p 3)
def rPhase (t : ℝ) : ℂ := (Real.sqrt 2 : ℝ) * wave 1 t
def zPhase (t : ℝ) : ℂ := rPhase t^2

def aval (p : X4) (t : ℝ) : ℂ := (H (xCos p):ℂ)/(uPhase p*vPhase p*zPhase t)
def bval (p : X4) : ℂ := uPhase p*(H (yCos p):ℂ)
def traceTerms (p : X4) (t : ℝ) : ℂ :=
  2*aval p t + 2*bval p + vPhase p + zPhase t
def Lval (p : X4) (t : ℝ) : ℂ := 7-traceTerms p t

def fOne (p : X4) : ℂ :=
  (xCos p:ℂ)+2*uPhase p*(yCos p:ℂ)*((xCos p:ℂ)+(yCos p:ℂ))

def fTwo (p : X4) : ℂ :=
  vPhase p+2*bval p+4*(xCos p:ℂ)*(yCos p:ℂ)-3

def cTerm (p : X4) : ℂ :=
  4*(xCos p:ℂ)^2-3+2*uPhase p*((xCos p:ℂ)+(yCos p:ℂ))*(4*(yCos p:ℂ)^2-3)

def gOne (p : X4) (t : ℝ) : ℂ := -2*cTerm p/(uPhase p*vPhase p*zPhase t)
def gTwo (p : X4) (t : ℝ) : ℂ :=
  4*((xCos p:ℂ)+(yCos p:ℂ))^2/(vPhase p*zPhase t)-1

def hTerm (p : X4) : ℂ := 2*(1+(xCos p:ℂ)*(yCos p:ℂ))
def uLast (p : X4) (t : ℝ) : ℂ := 2*(sines p:ℂ)/rPhase t
def vLast (p : X4) (t : ℝ) : ℂ := (zPhase t-hTerm p)/(Complex.I*rPhase t)

def castStar (z : ℂ) : ℂ := starRingEnd ℂ z

def slots (s : ℝ) (p : X4) (t : ℝ) : V :=
  ![fOne p,fTwo p,gOne p t+(s:ℂ)*castStar (fOne p),gTwo p t+(s:ℂ)*castStar (fTwo p),
    uLast p t,vLast p t]

def baseProj (w : X5) : X4 := fun i => w i.castSucc
def paramProj (w : X5) : ℝ := w 4
def homZ (w : E 6) : V :=
  slots (w 0) (baseProj fun i => w i.succ) (paramProj fun i => w i.succ)

def freal (p : X4) : X4 := ![(fOne p).re,(fOne p).im,(fTwo p).re,(fTwo p).im]
def normFourSq (p : X4) : ℝ := ∑ i, p i^2

@[simp] theorem norm_u (p : X4) : ‖uPhase p‖ = 1/2 := by
  simp [uPhase,norm_wave]

@[simp] theorem norm_v (p : X4) : ‖vPhase p‖ = 1 := norm_wave 1 _

theorem norm_r (t : ℝ) : ‖rPhase t‖ = Real.sqrt 2 := by
  simp [rPhase,norm_wave,Real.sqrt_nonneg]

@[simp] theorem norm_z (t : ℝ) : ‖zPhase t‖ = 2 := by
  rw [zPhase,norm_pow,norm_r,Real.sq_sqrt]
  norm_num

theorem u_ne (p : X4) : uPhase p ≠ 0 := by
  intro h; have hn := norm_u p; rw [h,norm_zero] at hn; norm_num at hn

theorem v_ne (p : X4) : vPhase p ≠ 0 := by
  intro h; have hn := norm_v p; rw [h,norm_zero] at hn; norm_num at hn

theorem r_ne (t : ℝ) : rPhase t ≠ 0 := by
  intro h; have hn := norm_r t; rw [h,norm_zero] at hn
  have hp := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)
  linarith

theorem z_ne (t : ℝ) : zPhase t ≠ 0 := pow_ne_zero _ (r_ne t)

theorem Hcos (a : ℝ) : H (Real.cos a) = Real.cos (3*a) := by
  rw [H,Real.cos_three_mul]

theorem Hx_le (p : X4) : |H (xCos p)| ≤ 1 := by rw [xCos,Hcos]; exact Real.abs_cos_le_one _

theorem Hy_le (p : X4) : |H (yCos p)| ≤ 1 := by rw [yCos,Hcos]; exact Real.abs_cos_le_one _

theorem norm_aval (p : X4) (t : ℝ) : ‖aval p t‖ ≤ 1 := by
  unfold aval
  rw [norm_div,norm_mul,norm_mul,norm_u,norm_v,norm_z,Complex.norm_real,Real.norm_eq_abs]
  simpa using Hx_le p

theorem norm_bval (p : X4) : ‖bval p‖ ≤ 1/2 := by
  unfold bval
  rw [norm_mul,norm_u,Complex.norm_real,Real.norm_eq_abs]
  linarith [Hy_le p]

theorem norm_traceTerms (p : X4) (t : ℝ) : ‖traceTerms p t‖ ≤ 6 := by
  unfold traceTerms
  calc
    ‖2*aval p t+2*bval p+vPhase p+zPhase t‖ ≤
        ‖2*aval p t‖+‖2*bval p‖+‖vPhase p‖+‖zPhase t‖ := by
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ 6 := by
      rw [norm_mul,norm_mul,norm_v,norm_z]
      norm_num
      linarith [norm_aval p t,norm_bval p]

theorem Lval_re (p : X4) (t : ℝ) : 1 ≤ (Lval p t).re := by
  have h := (Complex.re_le_norm (traceTerms p t)).trans (norm_traceTerms p t)
  simp [Lval,Complex.sub_re]
  linarith

private theorem torus_sin_sq (p : X4) :
    (sines p:ℂ)^2 = (1-(xCos p:ℂ)^2)*(1-(yCos p:ℂ)^2) := by
  have h (a : ℝ) : Real.sin a^2 = 1-Real.cos a^2 := by
    linarith [Real.sin_sq_add_cos_sq a]
  exact_mod_cast (show sines p ^ 2 = (1 - xCos p^2)*(1-yCos p^2) from by
    rw [sines,mul_pow,h,h,xCos,yCos])

theorem last_square (p : X4) (t : ℝ) :
    uLast p t^2 + vLast p t^2 =
      2*hTerm p-zPhase t-4*((xCos p:ℂ)+(yCos p:ℂ))^2 / zPhase t := by
  have h := torus_sin_sq p
  rw [uLast,vLast,div_pow,div_pow,mul_pow Complex.I,Complex.I_sq,zPhase,neg_one_mul]
  change ((2*(sines p:ℂ))^2 / (rPhase t)^2 +
    (rPhase t^2-hTerm p)^2 / (-(rPhase t)^2)) = _
  rw [hTerm]
  field_simp [r_ne t]
  linear_combination 4*h

theorem quad_slots0 (p : X4) (t : ℝ) : quad (slots 0 p t) = Lval p t := by
  change fOne p*(gOne p t+(0:ℂ)*castStar (fOne p))+
    fTwo p*(gTwo p t+(0:ℂ)*castStar (fTwo p))+uLast p t^2+vLast p t^2=Lval p t
  simp only [zero_mul,add_zero]
  rw [add_assoc (fOne p*gOne p t+fTwo p*gTwo p t),last_square]
  unfold Lval traceTerms fOne fTwo gOne gTwo cTerm hTerm aval bval H
  push_cast
  field_simp [u_ne p,v_ne p,z_ne t]
  ring

theorem quad_slots (s : ℝ) (p : X4) (t : ℝ) :
    quad (slots s p t) = Lval p t + (s*normFourSq (freal p):ℝ) := by
  have h := quad_slots0 p t
  change fOne p*(gOne p t+(0:ℂ)*castStar (fOne p))+
    fTwo p*(gTwo p t+(0:ℂ)*castStar (fTwo p))+uLast p t^2+vLast p t^2=Lval p t at h
  change fOne p*(gOne p t+(s:ℂ)*castStar (fOne p))+
    fTwo p*(gTwo p t+(s:ℂ)*castStar (fTwo p))+uLast p t^2+vLast p t^2=
    Lval p t+(s*normFourSq (freal p):ℝ)
  simp only [zero_mul,add_zero] at h
  have he (z : ℂ) : z*castStar z=((z.re^2+z.im^2:ℝ):ℂ) := by
    rw [castStar,Complex.mul_conj,Complex.normSq_apply]; congr 1; ring
  have hs : normFourSq (freal p) =
      (fOne p).re^2+(fOne p).im^2+((fTwo p).re^2+(fTwo p).im^2) := by
    unfold normFourSq
    rw [Fin.sum_univ_four]
    change (fOne p).re^2+(fOne p).im^2+(fTwo p).re^2+(fTwo p).im^2=_
    ring
  rw [hs,Complex.ofReal_mul,Complex.ofReal_add,← he,← he]
  linear_combination h

theorem quad_hom_nonzero (w : E 6) (h : 0 ≤ w 0) :
    quad (homZ w) ≠ 0 := by
  let p := baseProj fun i => w i.succ
  let t := paramProj fun i => w i.succ
  have hp : 0 ≤ normFourSq (freal p) := by unfold normFourSq; positivity
  intro e
  have ee := congrArg Complex.re e
  change (quad (slots (w 0) p t)).re = 0 at ee
  rw [quad_slots,Complex.add_re,Complex.ofReal_re] at ee
  linarith [Lval_re p t,mul_nonneg h hp]

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def baseStart : ℝ := -(Real.pi / 6)
def baseBox : Set X4 := angleBox (fun _ => baseStart)
def longBox : Set X5 := angleBox (fun _ => baseStart)
def fifthInterval : Set ℝ := Icc baseStart (baseStart+period)

def angleFirst (uPos : Bool) : ℝ := if uPos then 2*Real.pi/3 else Real.pi/3
def anglePick (uPos flipped : Bool) : ℝ :=
  if flipped then period-angleFirst uPos else angleFirst uPos
def mark (i : Bool × Bool × Bool) : X4 :=
  ![anglePick i.1 i.2.1, anglePick i.1 i.2.2, if i.1 then 0 else Real.pi, 0]

theorem angleFirst_bounds (uPos : Bool) :
    Real.pi/3 ≤ angleFirst uPos ∧ angleFirst uPos ≤ 2*Real.pi/3 := by
  cases uPos <;> simp [angleFirst] <;> linarith [Real.pi_pos]

theorem angleFirst_cos (uPos : Bool) :
    Real.cos (angleFirst uPos) = if uPos then -(1/2:ℝ) else 1/2 := by
  cases uPos
  · simp [angleFirst,Real.cos_pi_div_three]
  · change Real.cos (2*Real.pi/3) = -(1/2:ℝ)
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]

theorem anglePick_cos (uPos flipped : Bool) :
    Real.cos (anglePick uPos flipped) = if uPos then -(1/2:ℝ) else 1/2 := by
  cases flipped
  · exact angleFirst_cos uPos
  · change Real.cos (period-angleFirst uPos) = _
    rw [period,Real.cos_two_pi_sub,angleFirst_cos]

theorem anglePick_bounds (uPos flipped : Bool) :
    baseStart < anglePick uPos flipped ∧ anglePick uPos flipped < baseStart+period := by
  have h := angleFirst_bounds uPos
  cases flipped <;> simp only [anglePick,Bool.false_eq_true,if_false,if_true,baseStart,period]
  all_goals constructor <;> linarith [h.1,h.2,Real.pi_pos]

theorem mark_interior (i : Bool × Bool × Bool) :
    ∀ j, baseStart < mark i j ∧ mark i j < baseStart+period := by
  intro j
  fin_cases j
  · exact anglePick_bounds _ _
  · exact anglePick_bounds _ _
  · cases h : i.1 <;> simp [mark,h,baseStart,period] <;> constructor <;> linarith [Real.pi_pos]
  · change baseStart < 0 ∧ 0 < baseStart+period
    unfold baseStart period
    constructor <;> linarith [Real.pi_pos]

private theorem Hneg (y : ℝ) : H (-y) = -H y := by unfold H; ring

private theorem positive_u_pair {x y v : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hv : |v| = 1)
    (h1 : x + y*(x+y)=0) (h2 : v + H y + 4*x*y-3=0) :
    x= -(1/2:ℝ) ∧ y= -(1/2:ℝ) ∧ v=1 := by
  have hyB := abs_le.mp hy
  have hyne : 1+y ≠ 0 := by
    intro he
    have e : y = -1 := by linarith
    rw [e] at h1
    nlinarith
  have hyl : 0 < 1+y := lt_of_le_of_ne (by linarith [hyB.1]) (Ne.symm hyne)
  have he : x*(1+y)= -y^2 := by linear_combination h1
  have hd : v*(1+y)=3*(1+y)^2-4*y^4 := by
    unfold H at h2
    linear_combination (1+y)*h2 -4*y*he
  by_cases hy0 : 0 ≤ y
  · have hy2 := mul_le_mul_of_nonneg_right hyB.2 hy0
    have hy4 := mul_le_mul_of_nonneg_right hy2 (sq_nonneg y)
    have hineq : 4*y^4 ≤ 3*y*(1+y) := by
      nlinarith [mul_le_mul_of_nonneg_right hy2 (by positivity : 0 ≤ y)]
    have hv3 : 3 ≤ v := by
      apply (le_of_mul_le_mul_right ?_ hyl)
      rw [hd];nlinarith
    linarith [(abs_le.mp (le_of_eq hv)).2]
  · have hhx : x^2 ≤ 1 := by nlinarith [abs_le.mp hx]
    have hfac : v=(1+y)*(3-4*x^2) := by
      apply mul_left_cancel₀ hyne
      calc
        (1+y)*v = 3*(1+y)^2 - 4*y^4 := by rw [mul_comm];exact hd
        _ = (1+y)*((1+y)*(3-4*x^2)) := by
          have he2 := congrArg (fun t : ℝ => t^2) he
          linear_combination 4*he2
    have hvgt : -1 < v := by
      rw [hfac]
      have hM := mul_le_mul_of_nonneg_left (show (-1:ℝ) ≤ 3-4*x^2 by linarith) hyl.le
      linarith
    have hv1 : v=1 := by
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 hv with h|h
      · exact h
      · linarith
    rw [hv1] at hd
    have hprod : (2*y+1)*(2*y^3-y^2-y-2)=0 := by linear_combination hd
    have hf : 2*y^3-y^2-y-2 ≠ 0 := by
      have hy3 : y^3 ≤ 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy0) (sq_nonneg y)]
      intro ez
      nlinarith [sq_nonneg y,hyB.1]
    have hy1 : y= -(1/2:ℝ) := by linarith [(mul_eq_zero.mp hprod).resolve_right hf]
    rw [hy1] at he
    exact ⟨by linarith,hy1,hv1⟩

private theorem zero_pair_real (p : X4) (h1 : fOne p = 0) (h2 : fTwo p = 0) :
    (uPhase p=(1/2:ℂ) ∧ xCos p= -(1/2:ℝ) ∧ yCos p= -(1/2:ℝ) ∧ vPhase p=1) ∨
    (uPhase p= -(1/2:ℂ) ∧ xCos p=1/2 ∧ yCos p=1/2 ∧ vPhase p=1) := by
  let x := xCos p
  let y := yCos p
  let u := uPhase p
  let v := vPhase p
  have hx : |x| ≤ 1 := Real.abs_cos_le_one _
  have hy : |y| ≤ 1 := Real.abs_cos_le_one _
  have e1 : (x:ℂ)+2*u*(y:ℂ)*((x:ℂ)+(y:ℂ))=0 := h1
  have e2 : v+2*u*(H y:ℂ)+4*(x:ℂ)*(y:ℂ)-3=0 := by
    change v+2*(u*(H y:ℂ))+4*(x:ℂ)*(y:ℂ)-3=0 at h2
    linear_combination h2
  have hf : y*(x+y) ≠ 0 := by
    intro h
    have h' : (y:ℂ)*((x:ℂ)+(y:ℂ))=0 := by exact_mod_cast h
    have hxC : (x:ℂ)=0 := by
      linear_combination e1 - 2*u*h'
    have hx0 : x=0 := by exact_mod_cast hxC
    have hy0 : y=0 := by
      rcases mul_eq_zero.mp h with h | h <;> linarith
    rw [hx0,hy0] at e2
    have hv3 : v=3 := by unfold H at e2; norm_num at e2 ⊢;linear_combination e2
    have hv := norm_v p
    change ‖v‖=1 at hv
    rw [hv3] at hv
    norm_num at hv
  have huim : u.im=0 := by
    have h := congrArg Complex.im e1
    simp [Complex.mul_im,Complex.mul_re,Complex.add_im] at h
    rcases h with (h|h)|h
    · exact h
    · exact (hf (by rw [h,zero_mul])).elim
    · exact (hf (by rw [h,mul_zero])).elim
  have hure : u=(u.re:ℂ) := by apply Complex.ext <;> simp [huim]
  let q := u.re
  have hq : |q|=1/2 := by
    have h := norm_u p
    change ‖u‖=1/2 at h
    rwa [hure,Complex.norm_real,Real.norm_eq_abs] at h
  have Hq : q=1/2 ∨ q= -(1/2:ℝ) := (abs_eq (by norm_num : (0:ℝ)≤1/2)).mp hq
  have hvC : v=((3-2*q*H y-4*x*y : ℝ):ℂ) := by
    rw [hure] at e2
    push_cast
    change v = (3:ℂ) - 2*(u.re:ℂ)*(H y:ℂ) - 4*(x:ℂ)*(y:ℂ)
    linear_combination e2
  let w : ℝ := 3-2*q*H y-4*x*y
  have hv : |w|=1 := by
    have h := norm_v p
    change ‖v‖=1 at h
    rwa [hvC,Complex.norm_real,Real.norm_eq_abs] at h
  have er : x+2*q*y*(x+y)=0 := by
    rw [hure] at e1
    exact_mod_cast e1
  have er2 : w+2*q*H y+4*x*y-3=0 := by dsimp [w];ring
  rcases Hq with hp | hn
  · simp only [hp] at er er2
    norm_num at er er2
    obtain ⟨xv,yv,wv⟩ := positive_u_pair hx hy hv er er2
    refine Or.inl ⟨?_,xv,yv,?_⟩
    · change u=(1/2:ℂ);rw [hure];change u.re=1/2 at hp;rw [hp];norm_num
    · change v=1;rw [hvC];exact_mod_cast wv
  · rw [hn] at er er2
    have e11 : -x+(-y)*(-x+-y)=0 := by linear_combination -er
    have e22 : w+H (-y)+4*(-x)*(-y)-3=0 := by
      rw [Hneg];linear_combination er2
    obtain ⟨xv,yv,wv⟩ := positive_u_pair (by rwa [abs_neg]) (by rwa [abs_neg]) hv e11 e22
    refine Or.inr ⟨?_,by change x=1/2;linarith,by change y=1/2;linarith,?_⟩
    · change u= -(1/2:ℂ);rw [hure];change u.re= -(1/2:ℝ) at hn;rw [hn];norm_num
    · change v=1;rw [hvC];exact_mod_cast wv

private theorem angleUnique_wave {a b : ℝ} (ha : a ∈ fifthInterval)
    (h0 : 0 ≤ b) (hπ : b ≤ Real.pi) (h : wave 1 a = wave 1 b) : a=b := by
  unfold wave at h
  have e := Complex.exp_eq_exp_iff_exists_int.mp h
  obtain ⟨k,hk⟩ := e
  have hr := congrArg Complex.im hk
  simp [Complex.mul_im,Complex.mul_re] at hr
  have hx : a/Real.pi = b/Real.pi + 2*(k:ℝ) := by
    field_simp [Real.pi_ne_zero]
    linear_combination hr
  have hA : -(1/6:ℝ) ≤ a/Real.pi := (le_div_iff₀ Real.pi_pos).2 (by
    have hA := ha.1;unfold baseStart at hA;linarith)
  have hB : a/Real.pi ≤ 11/6 := (div_le_iff₀ Real.pi_pos).2 (by
    have hB := ha.2;unfold baseStart period at hB;linarith)
  have hB0 : 0 ≤ b/Real.pi := by positivity
  have hB1 : b/Real.pi ≤ 1 := (div_le_iff₀ Real.pi_pos).2 (by simpa using hπ)
  have hk1 : (-1:ℝ) < k := by linarith
  have hk2 : (k:ℝ) < 1 := by linarith
  have hkI1 : (-1:ℤ) < k := by exact_mod_cast hk1
  have hkI2 : k < (1:ℤ) := by exact_mod_cast hk2
  have hk0 : k=0 := by omega
  rw [hk0] at hr
  simpa using hr

private theorem cos_angleChoices (uPos : Bool) {α : ℝ} (ha : α ∈ fifthInterval)
    (hc : Real.cos α = Real.cos (angleFirst uPos)) :
    ∃ b : Bool, α=anglePick uPos b := by
  obtain ⟨k,h|h⟩ := Real.cos_eq_cos_iff.mp hc.symm
  all_goals
    have hp := Real.pi_pos
    have hl := (angleFirst_bounds uPos).1
    have hu := (angleFirst_bounds uPos).2
    have hA : -(1/6:ℝ) ≤ α/Real.pi := (le_div_iff₀ hp).2 (by
      have hh := ha.1;unfold baseStart at hh;linarith)
    have hB : α/Real.pi ≤ 11/6 := (div_le_iff₀ hp).2 (by
      have hh := ha.2;unfold baseStart period at hh;linarith)
    have hL : (1/3:ℝ) ≤ angleFirst uPos/Real.pi := (le_div_iff₀ hp).2 (by linarith)
    have hU : angleFirst uPos/Real.pi ≤ 2/3 := (div_le_iff₀ hp).2 (by linarith)
  · have e : α/Real.pi = 2*(k:ℝ)+angleFirst uPos/Real.pi := by rw [h];field_simp
    have hkL : (-1:ℝ)<k := by linarith
    have hkU : (k:ℝ)<1 := by linarith
    have hki : (-1:ℤ)<k := by exact_mod_cast hkL
    have hkj : k<1 := by exact_mod_cast hkU
    have hk0 : k=0 := by omega
    exact ⟨false,by simpa [anglePick,hk0] using h⟩
  · have e : α/Real.pi = 2*(k:ℝ)-angleFirst uPos/Real.pi := by rw [h];field_simp
    have hkL : (0:ℝ)<k := by linarith
    have hkU : (k:ℝ)<2 := by linarith
    have hki : 0<k := by exact_mod_cast hkL
    have hkj : k<2 := by exact_mod_cast hkU
    have hk1 : k=1 := by omega
    exact ⟨true,by simpa [anglePick,hk1,period] using h⟩

theorem zeros_in_box {p : X4} (hp : p ∈ baseBox) (h1 : fOne p = 0) (h2 : fTwo p = 0) :
    ∃ i : Bool × Bool × Bool, p = mark i := by
  have hb (i : Fin 4) : p i ∈ fifthInterval := ⟨hp.1 i,hp.2 i⟩
  rcases zero_pair_real p h1 h2 with ⟨hu,hx,hy,hv⟩ | ⟨hu,hx,hy,hv⟩
  · have eqx : Real.cos (p 0)=Real.cos (angleFirst true) := by
      rw [angleFirst_cos];exact hx
    have eqy : Real.cos (p 1)=Real.cos (angleFirst true) := by
      rw [angleFirst_cos];exact hy
    obtain ⟨i,hi⟩ := cos_angleChoices true (hb 0) eqx
    obtain ⟨j,hj⟩ := cos_angleChoices true (hb 1) eqy
    have hu' : wave 1 (p 2)=wave 1 0 := by
      simp only [uPhase] at hu
      have hzero : wave 1 0=1 := by simp [wave]
      rw [hzero]
      linear_combination 2*hu
    have hv' : wave 1 (p 3)=wave 1 0 := by simpa [vPhase,wave] using hv
    have hφ := angleUnique_wave (hb 2) le_rfl Real.pi_pos.le hu'
    have hψ := angleUnique_wave (hb 3) le_rfl Real.pi_pos.le hv'
    refine ⟨(true,i,j),?_⟩
    funext k
    fin_cases k <;> simp [mark,hi,hj,hφ,hψ]
  · have eqx : Real.cos (p 0)=Real.cos (angleFirst false) := by
      rw [angleFirst_cos];exact hx
    have eqy : Real.cos (p 1)=Real.cos (angleFirst false) := by
      rw [angleFirst_cos];exact hy
    obtain ⟨i,hi⟩ := cos_angleChoices false (hb 0) eqx
    obtain ⟨j,hj⟩ := cos_angleChoices false (hb 1) eqy
    have hu' : wave 1 (p 2)=wave 1 Real.pi := by
      simp only [uPhase] at hu
      have hw : wave 1 Real.pi=-1 := by simp [wave,Complex.exp_pi_mul_I]
      rw [hw]
      linear_combination 2*hu
    have hv' : wave 1 (p 3)=wave 1 0 := by simpa [vPhase,wave] using hv
    have hφ := angleUnique_wave (hb 2) Real.pi_pos.le le_rfl hu'
    have hψ := angleUnique_wave (hb 3) le_rfl Real.pi_pos.le hv'
    refine ⟨(false,i,j),?_⟩
    funext k
    fin_cases k <;> simp [mark,hi,hj,hφ,hψ]

theorem mark_at_values (i : Bool × Bool × Bool) :
    xCos (mark i) = (if i.1 then -(1/2:ℝ) else 1/2) ∧
    yCos (mark i) = (if i.1 then -(1/2:ℝ) else 1/2) ∧
    uPhase (mark i) = (if i.1 then (1/2:ℂ) else -(1/2:ℂ)) ∧ vPhase (mark i)=1 := by
  refine ⟨anglePick_cos _ _,anglePick_cos _ _,?_,?_⟩
  · cases h : i.1 <;> simp [uPhase,mark,h,wave,Complex.exp_pi_mul_I]
  · simp [mark,vPhase,wave]

theorem zeros_at_marks (i : Bool × Bool × Bool) : freal (mark i)=0 := by
  obtain ⟨hx,hy,hu,hv⟩ := mark_at_values i
  have hf : fOne (mark i)=0 := by
    unfold fOne
    rw [hx,hy,hu]
    cases h:i.1 <;> norm_num [h]
  have hg : fTwo (mark i)=0 := by
    unfold fTwo bval
    rw [hx,hy,hu,hv]
    cases h:i.1 <;> norm_num [h,H]
  simp [freal,hf,hg]

theorem freal_eq_zero_iff (p : X4) :
    freal p = 0 ↔ fOne p=0 ∧ fTwo p=0 := by
  constructor
  · intro h
    constructor <;> apply Complex.ext
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
    · exact congrFun h 3
  · rintro ⟨hf,hg⟩
    simp [freal,hf,hg]

theorem anglePick_inj (a : Bool) : Function.Injective (anglePick a) := by
  intro b c e
  have hh := (angleFirst_bounds a).2
  cases b <;> cases c <;> try rfl
  · change angleFirst a=period-angleFirst a at e
    unfold period at e
    linarith [Real.pi_pos]
  · change period-angleFirst a=angleFirst a at e
    unfold period at e
    linarith [Real.pi_pos]

theorem mark_inj : Function.Injective mark := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ e
  have h : a=a' := by
    have hh := congrFun e 2
    change (if a then 0 else Real.pi)=(if a' then 0 else Real.pi) at hh
    cases a <;> cases a' <;> simp only [Bool.false_eq_true,if_false,if_true] at hh ⊢
    all_goals first | rfl | linarith [Real.pi_pos]
  subst a'
  have hb : b=b' := anglePick_inj a (congrFun e 0)
  have hc : c=c' := anglePick_inj a (congrFun e 1)
  simp [hb,hc]

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

private theorem coeReal_smooth : ContDiff ℝ ⊤ (fun x : ℝ => (x:ℂ)) :=
  Complex.ofRealCLM.contDiff

private theorem wave_smooth (m : ℤ) : ContDiff ℝ ⊤ (wave m) := by
  unfold wave
  exact ((contDiff_const.mul coeReal_smooth).mul contDiff_const).cexp

theorem xCos_smooth : ContDiff ℝ ⊤ xCos := by unfold xCos; fun_prop
theorem yCos_smooth : ContDiff ℝ ⊤ yCos := by unfold yCos; fun_prop

theorem uPhase_smooth : ContDiff ℝ ⊤ uPhase := by
  unfold uPhase
  exact contDiff_const.mul ((wave_smooth _).comp (ContinuousLinearMap.proj 2 : X4 →L[ℝ] ℝ).contDiff)

theorem vPhase_smooth : ContDiff ℝ ⊤ vPhase := by
  unfold vPhase
  exact (wave_smooth _).comp (ContinuousLinearMap.proj 3 : X4 →L[ℝ] ℝ).contDiff

theorem rPhase_smooth : ContDiff ℝ ⊤ rPhase := by
  unfold rPhase
  exact contDiff_const.mul (wave_smooth _)

theorem zPhase_smooth : ContDiff ℝ ⊤ zPhase := rPhase_smooth.pow _

theorem castStar_smooth : ContDiff ℝ ⊤ castStar :=
  Complex.conjCLE.toContinuousLinearMap.contDiff

theorem fOne_smooth : ContDiff ℝ ⊤ fOne := by
  unfold fOne
  have hx := coeReal_smooth.comp xCos_smooth
  have hy := coeReal_smooth.comp yCos_smooth
  exact hx.add ((((contDiff_const.mul uPhase_smooth).mul hy)).mul (hx.add hy))

theorem fTwo_smooth : ContDiff ℝ ⊤ fTwo := by
  unfold fTwo bval H
  have hx := coeReal_smooth.comp xCos_smooth
  have hy := coeReal_smooth.comp yCos_smooth
  have hY : ContDiff ℝ ⊤ fun p => (4*(yCos p)^3-3*yCos p:ℝ) :=
    (contDiff_const.mul (yCos_smooth.pow 3)).sub (contDiff_const.mul yCos_smooth)
  exact (((vPhase_smooth.add (contDiff_const.mul (uPhase_smooth.mul (coeReal_smooth.comp hY)))).add ((contDiff_const.mul hx).mul hy)).sub contDiff_const)

theorem freal_smooth : ContDiff ℝ ⊤ freal := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp fOne_smooth
  · exact Complex.imCLM.contDiff.comp fOne_smooth
  · exact Complex.reCLM.contDiff.comp fTwo_smooth
  · exact Complex.imCLM.contDiff.comp fTwo_smooth

theorem homZ_smooth : ContDiff ℝ ⊤ homZ := by
  let p : E 6 → X4 := fun w => baseProj fun i => w i.succ
  let t : E 6 → ℝ := fun w => paramProj fun i => w i.succ
  let s : E 6 → ℝ := fun w => w 0
  have hp : ContDiff ℝ ⊤ p := by
    rw [contDiff_pi]
    intro i
    exact (ContinuousLinearMap.proj i.castSucc.succ : E 6 →L[ℝ] ℝ).contDiff
  have ht : ContDiff ℝ ⊤ t := (ContinuousLinearMap.proj 5 : E 6 →L[ℝ] ℝ).contDiff
  have hs : ContDiff ℝ ⊤ s := (ContinuousLinearMap.proj 0 : E 6 →L[ℝ] ℝ).contDiff
  have hU := uPhase_smooth.comp hp
  have hV := vPhase_smooth.comp hp
  have hR := rPhase_smooth.comp ht
  have hZ := zPhase_smooth.comp ht
  have hx := coeReal_smooth.comp (xCos_smooth.comp hp)
  have hy := coeReal_smooth.comp (yCos_smooth.comp hp)
  have hc : ContDiff ℝ ⊤ fun w => cTerm (p w) :=
    ((contDiff_const.mul (hx.pow 2)).sub contDiff_const).add
      (((contDiff_const.mul hU).mul (hx.add hy)).mul ((contDiff_const.mul (hy.pow 2)).sub contDiff_const))
  have hh : ContDiff ℝ ⊤ fun w => hTerm (p w) :=
    contDiff_const.mul (contDiff_const.add (hx.mul hy))
  have hS : ContDiff ℝ ⊤ (fun w : E 6 => (sines (p w):ℂ)) := by
    apply coeReal_smooth.comp
    unfold sines
    exact (Real.contDiff_sin.comp ((ContinuousLinearMap.proj 0 : X4 →L[ℝ] ℝ).contDiff.comp hp)).mul
      (Real.contDiff_sin.comp ((ContinuousLinearMap.proj 1 : X4 →L[ℝ] ℝ).contDiff.comp hp))
  have hg1 : ContDiff ℝ ⊤ fun w => gOne (p w) (t w) := by
    simp only [gOne,div_eq_mul_inv]
    exact (contDiff_const.mul hc).mul (((hU.mul hV).mul hZ).inv fun w =>
      mul_ne_zero (mul_ne_zero (u_ne (p w)) (v_ne (p w))) (z_ne (t w)))
  have hg2 : ContDiff ℝ ⊤ fun w => gTwo (p w) (t w) := by
    simp only [gTwo,div_eq_mul_inv]
    exact ((contDiff_const.mul ((hx.add hy).pow 2)).mul ((hV.mul hZ).inv
      (fun w => mul_ne_zero (v_ne (p w)) (z_ne (t w))))).sub contDiff_const
  have hu : ContDiff ℝ ⊤ fun w => uLast (p w) (t w) := by
    simp only [uLast,div_eq_mul_inv]
    exact (contDiff_const.mul hS).mul (hR.inv fun w => r_ne (t w))
  have hv : ContDiff ℝ ⊤ fun w => vLast (p w) (t w) := by
    simp only [vLast,div_eq_mul_inv]
    exact (hZ.sub hh).mul ((contDiff_const.mul hR).inv fun w => mul_ne_zero Complex.I_ne_zero (r_ne (t w)))
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact fOne_smooth.comp hp
  · exact fTwo_smooth.comp hp
  · exact hg1.add ((coeReal_smooth.comp hs).mul ((castStar_smooth.comp fOne_smooth).comp hp))
  · exact hg2.add ((coeReal_smooth.comp hs).mul ((castStar_smooth.comp fTwo_smooth).comp hp))
  · exact hu
  · exact hv

theorem homZ_periodic (i : Fin 6) (hi : i ≠ 0) (w : E 6) :
    homZ (w + period • basis (𝕜 := ℝ) i) = homZ w := by
  have hw (k : ℤ) (x : ℝ) : wave k (x+2*Real.pi)=wave k x := wave_shift k x
  fin_cases i
  · exact (hi rfl).elim
  all_goals
    simp [homZ,slots,baseProj,paramProj,fOne,fTwo,gOne,gTwo,hTerm,uLast,vLast,cTerm,
      bval,xCos,yCos,sines,uPhase,vPhase,zPhase,rPhase,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      basis,Real.cos_add_two_pi,Real.sin_add_two_pi,hw,period]

def highFace (s : ℝ) (a : E 5) : E 6 := Fin.cons s (fun i => a i+period)
def lowFace (a : E 5) : E 6 := Fin.cons 0 a

theorem homZ_same_faces {s : ℝ} (hs : 0 ≤ s) (a : E 5) :
    (∫ w in angleBox a, flux homZ 0 (Fin.cons s w)) =
    ∫ w in angleBox a, flux homZ 0 (Fin.cons 0 w) := by
  have hab : lowFace a ≤ highFace s a := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hs
    · change a j ≤ a j+period
      linarith [period_pos]
  have hL : ∀ x ∈ Icc (lowFace a) (highFace s a), quad (homZ x) ≠ 0 :=
    fun x hx => quad_hom_nonzero x (hx.1 0)
  have hper (i : Fin 6) (hi : i ≠ 0) (w : E 6) :
      homZ (w + (highFace s a i-lowFace a i) • basis (𝕜 := ℝ) i)=homZ w := by
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    have e : highFace s a j.succ-lowFace a j.succ=period := by
      change a j+period-a j=period
      ring
    rw [e]
    exact homZ_periodic j.succ (Fin.succ_ne_zero _) w
  exact flux_integral_at_two_faces homZ_smooth hab hL hper

def jForm (s : ℝ) (x : E 5) : ℂ :=
  Matrix.det (Matrix.vecCons (weighted (homZ (Fin.cons s x))) fun i =>
    (fderiv ℝ homZ (Fin.cons s x)) (basis (𝕜 := ℝ) i.succ))/4

theorem flux_eq_jForm (s : ℝ) (x : E 5) :
    flux homZ 0 (Fin.cons s x) =
    4 * (jForm s x / (Lval (baseProj x) (paramProj x)+(s*normFourSq (freal (baseProj x)):ℝ))^3) := by
  unfold flux pull jForm
  simp only [Fin.val_zero, pow_zero,one_smul,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    omegaR_apply]
  have h (i : Fin 5) : (0 : Fin 6).removeNth (basis (𝕜 := ℝ)) i = basis i.succ := by
    rw [Fin.removeNth,Fin.zero_succAbove]
  simp only [Function.comp_def,h]
  change _ / (quad (slots s (baseProj x) (paramProj x)))^3 = _
  rw [quad_slots]
  ring

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def along {n : ℕ} (p h : E n) (t : ℝ) : E n := p+t • h

theorem along_zero {n : ℕ} (p h : E n) : along p h 0=p := by simp [along]

theorem path_deriv {n : ℕ} (p h : E n) :
    HasDerivAt (along p h) h 0 := by
  change HasDerivAt (fun t : ℝ => p+t • h) h 0
  exact (((hasDerivAt_id (0:ℝ)).smul_const h).const_add p).congr_deriv (one_smul ℝ h)

theorem path_deriv_eq {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E n → Y} {p : E n} (hf : DifferentiableAt ℝ f p) (h : E n) :
    deriv (fun t => f (along p h t)) 0 = fderiv ℝ f p h := by
  exact ((hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (path_deriv p h) (along_zero p h).symm).deriv)

theorem wave_derivative (k : ℤ) (x : ℝ) :
    HasDerivAt (wave k) ((k:ℂ)*Complex.I*wave k x) x := by
  let c : ℂ := (k:ℂ)*Complex.I
  have E := ((((hasDerivAt_id' (x:ℂ)).const_mul c).cexp).comp_ofReal)
  convert E using 1
  · funext y
    show Complex.exp ((k:ℂ)*(y:ℂ)*Complex.I) = Complex.exp (c*(y:ℂ))
    congr 1
    dsimp [c]; ring
  · unfold wave c
    rw [show (k:ℂ)*Complex.I*(x:ℂ) = (k:ℂ)*(x:ℂ)*Complex.I by ring]
    ring

private theorem lin_coordinate {n : ℕ} (p h : E n) (i : Fin n) :
    HasDerivAt (fun t => along p h t i) (h i) 0 := by
  simpa [along] using (((hasDerivAt_id (0:ℝ)).mul_const (h i)).const_add (p i))

private theorem dx (p h : X4) :
    HasDerivAt (fun t => (xCos (along p h t):ℂ))
      ((-Real.sin (p 0)*h 0:ℝ):ℂ) 0 := by
  have hh := (((Real.hasDerivAt_cos (p 0)).scomp_of_eq 0 (lin_coordinate p h 0) (by simp [along]))).ofReal_comp
  apply hh.congr_deriv
  simp [smul_eq_mul,mul_comm]

private theorem dy (p h : X4) :
    HasDerivAt (fun t => (yCos (along p h t):ℂ))
      ((-Real.sin (p 1)*h 1:ℝ):ℂ) 0 := by
  have hh := (((Real.hasDerivAt_cos (p 1)).scomp_of_eq 0 (lin_coordinate p h 1) (by simp [along]))).ofReal_comp
  apply hh.congr_deriv
  simp [smul_eq_mul,mul_comm]

private theorem du (p h : X4) :
    HasDerivAt (fun t => uPhase (along p h t)) ((h 2:ℂ)*Complex.I*uPhase p) 0 := by
  have hh := ((wave_derivative 1 (p 2)).scomp_of_eq 0 (lin_coordinate p h 2) (by simp [along]))
  apply (hh.const_mul (1/2:ℂ)).congr_deriv
  norm_num [uPhase,Complex.real_smul]
  ring

private theorem dv (p h : X4) :
    HasDerivAt (fun t => vPhase (along p h t)) ((h 3:ℂ)*Complex.I*vPhase p) 0 := by
  have hh := ((wave_derivative 1 (p 3)).scomp_of_eq 0 (lin_coordinate p h 3) (by simp [along]))
  apply hh.congr_deriv
  norm_num [vPhase,Complex.real_smul]
  ring

private theorem dH (p h : X4) :
    HasDerivAt (fun t => (H (yCos (along p h t)):ℂ))
      ((12*(yCos p:ℂ)^2-3)*((-Real.sin (p 1)*h 1:ℝ):ℂ)) 0 := by
  have hd := (((dy p h).pow 3).const_mul 4).sub ((dy p h).const_mul 3)
  have e : (fun t : ℝ => (H (yCos (along p h t)):ℂ)) =
      (fun t : ℝ => 4*(yCos (along p h t):ℂ)^3-3*(yCos (along p h t):ℂ)) := by
    funext t
    unfold H
    push_cast
    ring
  rw [e]
  apply hd.congr_deriv
  rw [along_zero]
  norm_num
  ring

def qmark (i : Bool × Bool × Bool) : ℝ := if i.1 then 1/2 else -1/2

theorem mark_values_q (i : Bool × Bool × Bool) :
    xCos (mark i) = -qmark i ∧ yCos (mark i) = -qmark i ∧
    uPhase (mark i)=(qmark i:ℂ) ∧ vPhase (mark i)=1 := by
  have h := mark_at_values i
  cases hi : i.1 <;> norm_num [qmark,hi] at h ⊢ <;> exact h

theorem qmark_sq (i : Bool × Bool × Bool) : qmark i^2=(1/4:ℝ) := by
  cases hi : i.1 <;> norm_num [qmark,hi]

theorem dF1_mark (i : Bool × Bool × Bool) (h : X4) :
    HasDerivAt (fun t => fOne (along (mark i) h t))
      ((-(Real.sin (mark i 0))*h 0/2+(3/2)*Real.sin (mark i 1)*h 1:ℝ) +
        ((qmark i*h 2:ℝ):ℂ)*Complex.I) 0 := by
  set p := mark i
  have A := dx p h
  have B := dy p h
  have U := du p h
  have C := A.add ((((U.const_mul 2).mul B)).mul (A.add B))
  have hq := mark_values_q i
  change xCos p = -qmark i ∧ yCos p = -qmark i ∧
    uPhase p=(qmark i:ℂ) ∧ vPhase p=1 at hq
  apply C.congr_deriv
  simp only [Pi.mul_apply,Pi.add_apply,along_zero,hq.1,hq.2.1,hq.2.2.1]
  cases hi:i.1 <;> norm_num [qmark,hi] <;> ring

theorem dF2_mark (i : Bool × Bool × Bool) (h : X4) :
    HasDerivAt (fun t => fTwo (along (mark i) h t))
      (((4*qmark i*(Real.sin (mark i 0)*h 0+Real.sin (mark i 1)*h 1):ℝ):ℂ) +
        ((h 2+h 3:ℝ):ℂ)*Complex.I) 0 := by
  set p := mark i
  have A := dx p h
  have B := dy p h
  have U := du p h
  have V := dv p h
  have Y := dH p h
  have C := ((V.add ((U.mul Y).const_mul 2)).add ((A.mul B).const_mul 4)).sub_const 3
  have hq := mark_values_q i
  change xCos p = -qmark i ∧ yCos p = -qmark i ∧
    uPhase p=(qmark i:ℂ) ∧ vPhase p=1 at hq
  have e : (fun t : ℝ => fTwo (along p h t)) =
      (fun t : ℝ => vPhase (along p h t)+2*(uPhase (along p h t)*(H (yCos (along p h t)):ℂ))+
        4*((xCos (along p h t):ℂ)*(yCos (along p h t):ℂ))-3) := by
    funext t
    unfold fTwo bval
    ring
  rw [e]
  apply C.congr_deriv
  simp only [along_zero,hq.1,hq.2.1,hq.2.2.1,hq.2.2.2]
  cases hi:i.1 <;> norm_num [qmark,hi,H] <;> ring

def jac (i : Bool × Bool × Bool) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-Real.sin (mark i 0)/2,3*Real.sin (mark i 1)/2,0,0;
    0,0,qmark i,0; 4*qmark i*Real.sin (mark i 0),4*qmark i*Real.sin (mark i 1),0,0;
    0,0,1,1]

private theorem fderiv_freal_project (p h : X4) (a : Fin 4) :
    fderiv ℝ freal p h a = deriv (fun t => freal (along p h t) a) 0 := by
  have H' := (((freal_smooth.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (path_deriv p h) (along_zero p h).symm))
  exact (((ContinuousLinearMap.proj a : X4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 H').deriv).symm

theorem fderiv_freal_matrix (i : Bool × Bool × Bool) :
    LinearMap.toMatrix' (fderiv ℝ freal (mark i)).toLinearMap = jac i := by
  ext a b
  rw [LinearMap.toMatrix'_apply]
  change fderiv ℝ freal (mark i) (basis b) a = _
  rw [fderiv_freal_project]
  have hsin (t : ℝ) : (Complex.sin (t:ℂ)).re = Real.sin t := by rw [← Complex.ofReal_sin,Complex.ofReal_re]
  let h : X4 := basis b
  have d1 := dF1_mark i h
  have d2 := dF2_mark i h
  fin_cases a
  · change deriv (⇑Complex.reCLM ∘ fun t => fOne (along (mark i) h t)) 0 = jac i 0 b
    rw [(Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 d1).deriv]
    fin_cases b <;> simp [h,basis,jac,Complex.mul_re,hsin,div_mul_eq_mul_div]
  · change deriv (⇑Complex.imCLM ∘ fun t => fOne (along (mark i) h t)) 0 = jac i 1 b
    rw [(Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 d1).deriv]
    fin_cases b <;> simp [h,basis,jac,Complex.mul_im]
  · change deriv (⇑Complex.reCLM ∘ fun t => fTwo (along (mark i) h t)) 0 = jac i 2 b
    rw [(Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 d2).deriv]
    fin_cases b <;> simp [h,basis,jac,Complex.mul_re,hsin]
  · change deriv (⇑Complex.imCLM ∘ fun t => fTwo (along (mark i) h t)) 0 = jac i 3 b
    rw [(Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 d2).deriv]
    fin_cases b <;> simp [h,basis,jac,Complex.mul_im]

theorem det_freal_mark (i : Bool × Bool × Bool) :
    LinearMap.det (fderiv ℝ freal (mark i)).toLinearMap = 2*sines (mark i) := by
  rw [← LinearMap.det_toMatrix' (fderiv ℝ freal (mark i)).toLinearMap, fderiv_freal_matrix]
  rw [Matrix.det_succ_row (jac i) (1 : Fin 4),Finset.sum_eq_single (2 : Fin 4)]
  · let A := Real.sin (mark i 0)
    let B := Real.sin (mark i 1)
    let q := qmark i
    have e : (jac i).submatrix (1 : Fin 4).succAbove (2 : Fin 4).succAbove =
        !![-A/2,3*B/2,0;4*q*A,4*q*B,0;0,0,(1:ℝ)] := by
      ext k l
      fin_cases k <;> fin_cases l <;> rfl
    rw [e,Matrix.det_fin_three]
    change (-1:ℝ)^3*q*((-A/2)*(4*q*B)*1-(-A/2)*0*0
      -(3*B/2)*(4*q*A)*1+(3*B/2)*0*0+0*(4*q*A)*0-0*(4*q*B)*0)=2*(A*B)
    have h : q^2=1/4 := qmark_sq i
    linear_combination 8*A*B*h
  · intro j _ hj
    have h : jac i (1 : Fin 4) j=0 := by
      fin_cases j <;> first | rfl | exact (hj rfl).elim
    rw [h,mul_zero,zero_mul]
  · simp

theorem sines_sq_mark (i : Bool × Bool × Bool) : sines (mark i)^2=(3/4:ℝ)^2 := by
  have h := mark_values_q i
  have hA := Real.sin_sq_add_cos_sq (mark i 0)
  have hB := Real.sin_sq_add_cos_sq (mark i 1)
  change Real.sin (mark i 0)^2+xCos (mark i)^2=1 at hA
  change Real.sin (mark i 1)^2+yCos (mark i)^2=1 at hB
  rw [h.1,neg_sq,qmark_sq] at hA
  rw [h.2.1,neg_sq,qmark_sq] at hB
  have hA' : Real.sin (mark i 0)^2=(3/4:ℝ) := by linarith
  have hB' : Real.sin (mark i 1)^2=(3/4:ℝ) := by linarith
  rw [sines,mul_pow,hA',hB',pow_two]

theorem sines_mark (i : Bool × Bool × Bool) :
    sines (mark i)=(3/4:ℝ) ∨ sines (mark i)= -(3/4:ℝ) := by
  have h := sines_sq_mark i
  rw [← sq_eq_sq_iff_eq_or_eq_neg]
  exact h

theorem det_freal_mark_ne (i : Bool × Bool × Bool) :
    LinearMap.det (fderiv ℝ freal (mark i)).toLinearMap ≠ 0 := by
  rw [det_freal_mark]
  rcases sines_mark i with h|h <;> rw [h] <;> norm_num

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

abbrev K4 := Fin 4 → ℝ

def sqSum (p : K4) : ℝ := ∑ i,p i^2

theorem sqSum_nonneg (p : K4) : 0 ≤ sqSum p := by unfold sqSum; positivity

theorem sqSum_le_four_norm (p : K4) : sqSum p ≤ 4*‖p‖^2 := by
  unfold sqSum
  calc
    (∑ i : Fin 4,p i^2) ≤ ∑ _i : Fin 4, ‖p‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := norm_le_pi_norm p i
      rw [show (p i)^2=‖p i‖^2 by rw [Real.norm_eq_abs,sq_abs]]
      exact pow_le_pow_left₀ (norm_nonneg (p i)) h 2
    _ = _ := by simp

theorem norm_sq_le_sqSum (p : K4) : ‖p‖^2 ≤ sqSum p := by
  have hn : ‖p‖ ≤ Real.sqrt (sqSum p) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum (f := fun i : Fin 4 => p i^2) (fun _ _ => sq_nonneg _) (by simp)
  have hn' := pow_le_pow_left₀ (norm_nonneg p) hn 2
  rwa [Real.sq_sqrt (sqSum_nonneg p)] at hn'

private theorem gauss_four (t : ℝ) (ht : 0 < t) :
    (∫ p : K4, Real.exp (-t*sqSum p)) = Real.pi^2/t^2 := by
  simp only [sqSum,Finset.mul_sum,Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (fun (_ : Fin 4) (z : ℝ) => Real.exp (-t * z^2))]
  simp only [integral_gaussian,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [show (4:ℕ)=2*2 by norm_num, pow_mul,Real.sq_sqrt (by positivity)]
  ring

private theorem gauss_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fun p : K4 => Real.exp (-t*sqSum p)) := by
  by_contra hf
  have hh := gauss_four t ht
  rw [integral_undef hf] at hh
  exact (ne_of_lt (by positivity : 0 < Real.pi^2/t^2)) hh

private theorem laplace_zero (c : ℝ) (hc : 0 < c) :
    (∫ t : ℝ in Ioi 0, Real.exp (-(c*t))) = 1/c := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := c) (by norm_num) hc
  norm_num [Real.Gamma_one] at h ⊢
  exact h

private theorem laplace_two (c : ℝ) (hc : 0 < c) :
    (∫ t : ℝ in Ioi 0, t^2 * Real.exp (-(c*t))) = 2/c^3 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (3:ℕ)) (r := c) (by norm_num) hc
  rw [show ((3:ℕ):ℝ)-1=((2:ℕ):ℝ) by norm_num] at h
  simp_rw [Real.rpow_natCast] at h
  change (∫ t in Ioi 0, t^(2:ℕ) * Real.exp (-(c*t))) = (1/c)^3 * Real.Gamma 3 at h
  have hG : Real.Gamma 3 = 2 := by simp
  rw [hG] at h
  calc
    _ = (1/c)^3*2 := h
    _ = _ := by ring

theorem radial_kernel_integral (c : ℝ) (hc : 0 < c) :
    (∫ p : K4, 1/(c+sqSum p)^3) = Real.pi^2/(2*c) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f (t : ℝ) (p : K4) := t^2 * Real.exp (-(t*(c+sqSum p)))
  have fact (t : ℝ) (p : K4) :
      f t p = (t^2*Real.exp (-(c*t))) * Real.exp (-t*sqSum p) := by
    dsimp [f]
    rw [show -(t*(c+sqSum p)) = -(c*t)+(-t*sqSum p) by ring,Real.exp_add]
    ring
  have houter (t : ℝ) (ht : 0 < t) :
      (∫ p : K4, f t p) = Real.pi^2 * Real.exp (-(c*t)) := by
    simp_rw [fact t]
    rw [integral_const_mul,gauss_four t ht]
    field_simp [ht.ne']
  have hex : Integrable (fun t : ℝ => Real.exp (-(c*t))) μ := by
    by_contra h
    have hh := laplace_zero c hc
    change (∫ t : ℝ, Real.exp (-(c*t)) ∂μ) = 1/c at hh
    rw [integral_undef h] at hh
    exact (ne_of_lt (by positivity : 0<(1/c:ℝ))) hh
  have hprod : Integrable (Function.uncurry f) (μ.prod (volume : Measure K4)) := by
    have hcont : Continuous (Function.uncurry f) := by unfold f Function.uncurry sqSum; fun_prop
    apply (integrable_prod_iff hcont.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      have hfEq : (fun p : K4 => f t p) = (fun p => (t^2*Real.exp (-(c*t))) * Real.exp (-t*sqSum p)) := funext (fact t)
      change Integrable (fun p : K4 => f t p)
      rw [hfEq]
      exact (gauss_integrable t ht).const_mul _
    · apply (hex.const_mul (Real.pi^2)).congr
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      rw [← houter t ht]
      apply integral_congr_ae
      filter_upwards [] with p
      exact (Real.norm_of_nonneg (by dsimp [f];positivity)).symm
  have hin (p : K4) : (∫ t, f t p ∂μ) = 2/(c+sqSum p)^3 := by
    change (∫ t in Ioi 0, t^2 * Real.exp (-(t*(c+sqSum p)))) = _
    rw [show (fun t : ℝ => t^2 * Real.exp (-(t*(c+sqSum p)))) =
      (fun t : ℝ => t^2 * Real.exp (-((c+sqSum p)*t))) by
        funext t;rw [mul_comm t]]
    exact laplace_two (c+sqSum p) (by linarith [sqSum_nonneg p])
  have hs := integral_integral_swap hprod
  simp_rw [hin] at hs
  have ho : (fun t : ℝ => ∫ p : K4, f t p) =ᵐ[μ]
      fun t => Real.pi^2 * Real.exp (-(c*t)) :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono houter
  rw [integral_congr_ae ho,integral_const_mul,laplace_zero c hc] at hs
  have h2 : (∫ p : K4, 2/(c+sqSum p)^3) =
      2 * ∫ p : K4, 1/(c+sqSum p)^3 := by simp [← div_eq_mul_inv,← integral_const_mul]
  have hX : (∫ p : K4, 2/(c+sqSum p)^3) = Real.pi^2 * (1/c:ℝ) := hs.symm
  rw [h2] at hX
  have hE : 2*(Real.pi^2/(2*c)) = Real.pi^2*(1/c:ℝ) := by field_simp [hc.ne']
  linarith

theorem radial_kernel_integrable (c : ℝ) (hc : 0 < c) :
    Integrable (fun p : K4 => 1/(c+sqSum p)^3) := by
  by_contra hf
  have hh := radial_kernel_integral c hc
  rw [integral_undef hf] at hh
  exact (ne_of_lt (by positivity : 0 < Real.pi^2/(2*c))) hh

theorem peak_bound_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : K4 => 1/(a+b*‖p‖^2)^3) := by
  let e := b/4
  have he : 0 < e := by dsimp [e];positivity
  have hM : Integrable (fun p : K4 => (e^3)⁻¹*(1/(a/e+sqSum p)^3)) :=
    (radial_kernel_integrable (a/e) (by positivity)).const_mul _
  have hc : Continuous (fun p : K4 => a+b*‖p‖^2) := by fun_prop
  have hd : Continuous (fun p : K4 => 1/(a+b*‖p‖^2)^3) :=
    continuous_const.div (hc.pow 3) (fun _ => by positivity)
  refine hM.mono' hd.aestronglyMeasurable ?_
  filter_upwards [] with p
  have hpos : 0 < a+b*‖p‖^2 := by positivity
  have hx : a/e+sqSum p > 0 := by linarith [sqSum_nonneg p,show 0<a/e by positivity]
  rw [Real.norm_of_nonneg (by positivity)]
  have heq : (e^3)⁻¹ * (1/(a/e+sqSum p)^3) = 1/(a+e*sqSum p)^3 := by
    field_simp [he.ne',hx.ne',(show a+e*sqSum p ≠ 0 by linarith [mul_nonneg he.le (sqSum_nonneg p)])]

  rw [heq]
  have hn : 0 < a+e*sqSum p := by linarith [mul_nonneg he.le (sqSum_nonneg p)]
  apply one_div_le_one_div_of_le (pow_pos hn _)
  have hx' := mul_le_mul_of_nonneg_left (sqSum_le_four_norm p) he.le
  apply pow_le_pow_left₀ hn.le
  dsimp [e] at hx' ⊢
  linarith

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def eps (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem eps_pos (n : ℕ) : 0<eps n := by unfold eps; positivity

theorem eps_le_one (n : ℕ) : eps n≤1 := by
  unfold eps
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem eps_lim_right : Tendsto eps atTop (𝓝[>]0) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨eps_lim,Eventually.of_forall eps_pos⟩

theorem zoom_lim (a h : K4) :
    Tendsto (fun n => a+eps n • h) atTop (𝓝 a) := by
  simpa only [zero_smul,add_zero] using tendsto_const_nhds.add (eps_lim.smul_const h)

theorem scaled_value_lim {F : K4 → K4} {a : K4} {A : K4 →L[ℝ] K4}
    (hF : HasFDerivAt F A a) (ha : F a=0) (y : K4) :
    Tendsto (fun n => (eps n)⁻¹ • F (a+eps n • y)) atTop (𝓝 (A y)) := by
  have h := (hF.hasLineDerivAt (v := y)).tendsto_slope_zero_right
  simpa only [ha,sub_zero,Function.comp_def] using h.comp eps_lim_right

theorem derivative_lower_bound {F : K4 → K4} {a : K4} {A : K4 →L[ℝ] K4}
    (hF : HasFDerivAt F A a) (ha : F a=0) (hA : A.det ≠ 0) :
    ∃ c r : ℝ, 0<c ∧ 0<r ∧ ∀ x ∈ Metric.ball a r, c*‖x-a‖ ≤ ‖F x‖ := by
  let e := A.toContinuousLinearEquivOfDetNeZero hA
  let B : K4 →L[ℝ] K4 := e.symm
  let c : ℝ := 1/(2*(1+‖B‖))
  have hc : 0<c := by unfold c; positivity
  have hB (x : K4) : B (A x)=x := e.symm_apply_apply x
  have lin (x : K4) : (2*c)*‖x‖ ≤ ‖A x‖ := by
    have hu := B.le_opNorm (A x)
    rw [hB] at hu
    have hh : ‖x‖ ≤ (1+‖B‖)*‖A x‖ := by nlinarith [norm_nonneg (A x)]
    have he : 2*c=1/(1+‖B‖) := by unfold c; field_simp [show 1+‖B‖ ≠ 0 by positivity]
    rw [he,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    simpa [mul_comm] using hh
  have hsmall := hF.isLittleO.bound hc
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨c,r,hc,hr,?_⟩
  intro x hx
  have hh := hR hx
  simp only [Set.mem_ofPred_eq,ha,sub_zero] at hh
  have ht := norm_add_le (F x) (-(F x-A (x-a)))
  rw [norm_neg,show F x+-(F x-A (x-a))=A (x-a) by abel] at ht
  linarith [lin (x-a)]

theorem radial_linear_integral (A : K4 →L[ℝ] K4) (hA : A.det ≠ 0)
    (c : ℝ) (hc : 0<c) :
    (∫ y : K4, 1/(c+sqSum (A y))^3) = |A.det⁻¹| * (Real.pi^2/(2*c)) := by
  let g : K4 → ℝ := fun y => 1/(c+sqSum y)^3
  have hg : Continuous g := continuous_const.div (by unfold sqSum; fun_prop) (fun y =>
    pow_ne_zero 3 (by linarith [sqSum_nonneg y]))
  change (∫ y, g (A y)) = _
  rw [← integral_map A.continuous.measurable.aemeasurable hg.aestronglyMeasurable]
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure K4) hA
  change Measure.map A volume=ENNReal.ofReal |A.det⁻¹| • volume at hmap
  rw [hmap,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]
  congr 1
  exact radial_kernel_integral c hc

def volumeOn (S : Set ℝ) : Measure (K4 × ℝ) :=
  (volume : Measure K4).prod ((volume : Measure ℝ).restrict S)

theorem zoom_change (S : Set ℝ) (a : K4) (u : ℝ) (hu : 0<u)
    {g : K4 × ℝ → ℂ} (hg : StronglyMeasurable g) :
    (∫ z, g (a+u • z.1, z.2) ∂(volumeOn S)) = ((u^4)⁻¹:ℝ) • ∫ z, g z ∂(volumeOn S) := by
  let f : K4 → K4 := fun y => a+u • y
  let ν := (volume : Measure ℝ).restrict S
  have hf : Continuous f := by unfold f;fun_prop
  have hmap : Measure.map f volume = ENNReal.ofReal ((u^4)⁻¹:ℝ) • (volume : Measure K4) := by
    change Measure.map ((fun y : K4 => a+y) ∘ fun y => u • y) volume = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),Measure.map_addHaar_smul volume hu.ne',
      Measure.map_smul,map_add_left_eq_self]
    simp [abs_of_pos hu]
  have hprod :
      Measure.map (Prod.map f (id : ℝ → ℝ)) ((volume : Measure K4).prod ν) =
        ENNReal.ofReal ((u^4)⁻¹:ℝ) • (volume : Measure K4).prod ν := by
    rw [← Measure.map_prod_map _ _ hf.measurable measurable_id,Measure.map_id,hmap,
      Measure.prod_smul_left]
  change (∫ z, g (Prod.map f id z) ∂(volumeOn S)) = _
  rw [← integral_map (hf.measurable.prodMap measurable_id).aemeasurable hg.aestronglyMeasurable]
  change (∫ z, g z ∂(Measure.map (Prod.map f id) ((volume : Measure K4).prod ν))) = _
  rw [hprod,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem cast_re_ne {z : ℂ} (h : 0<z.re) : z≠0 := by
  intro e
  simp [e] at h

theorem integral_radial_complex (A : K4 →L[ℝ] K4) (hA : A.det ≠0)
    (c : ℝ) (hc : 0<c) (d : ℂ) :
    (∫ y : K4, d/((c:ℂ)+(sqSum (A y):ℂ))^3) =
       d * ((|A.det⁻¹| * (Real.pi^2/(2*c)):ℝ):ℂ) := by
  have e (y : K4) : d/((c:ℂ)+(sqSum (A y):ℂ))^3 =
      d*((1/(c+sqSum (A y))^3:ℝ):ℂ) := by
    push_cast
    ring
  simp_rw [e,integral_const_mul,integral_complex_ofReal,radial_linear_integral A hA c hc]

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def pointRatio (F : K4 → K4) (L P0 P1 P2 : K4 × ℝ → ℂ) (s : ℝ) (z : K4 × ℝ) : ℂ :=
  (P2 z*(s:ℂ)^2+P1 z*(s:ℂ)+P0 z)/(L z+(s*sqSum (F z.1):ℝ))^3

def rescaledRatio (F : K4 → K4) (L P0 P1 P2 : K4 × ℝ → ℂ)
    (a : K4) (u : ℝ) (z : K4 × ℝ) : ℂ :=
  let w := (a+u • z.1,z.2)
  (P2 w+(u:ℂ)^2*P1 w+(u:ℂ)^4*P0 w)/(L w+(sqSum (u⁻¹ • F w.1):ℝ))^3

def ratioLimit (A : K4 →L[ℝ] K4) (L P2 : K4 × ℝ → ℂ)
    (a : K4) (z : K4 × ℝ) : ℂ :=
  P2 (a,z.2)/(L (a,z.2)+(sqSum (A z.1):ℝ))^3

theorem sqSum_smul' (u : ℝ) (y : K4) : sqSum (u • y)=u^2*sqSum y := by
  simp only [sqSum,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

private theorem ratio_eq_scaled (F : K4 → K4) (L P0 P1 P2 : K4 × ℝ → ℂ)
    (a : K4) {u : ℝ} (hu : 0<u) (z : K4 × ℝ) :
    rescaledRatio F L P0 P1 P2 a u z =
      u^4 • pointRatio F L P0 P1 P2 ((u⁻¹)^2) (a+u • z.1,z.2) := by
  simp only [rescaledRatio,pointRatio,sqSum_smul',Complex.real_smul,Complex.ofReal_pow,
    Complex.ofReal_inv]
  rw [← mul_div_assoc]
  have hC : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  congr 1
  field_simp [hC]

theorem ratio_nonzero_of_re_ge_one {Z : ℂ} (hZ : 1≤Z.re) (r : ℝ) (hr : 0≤r) :
    Z+(r:ℂ) ≠ 0 := by
  apply cast_re_ne
  rw [Complex.add_re,Complex.ofReal_re]
  linarith

theorem pointRatio_cont {F : K4 → K4} {L P0 P1 P2 : K4 × ℝ → ℂ}
    (hF : Continuous F) (hL : Continuous L) (h0 : Continuous P0)
    (h1 : Continuous P1) (h2 : Continuous P2) (hpos : ∀ z, 1 ≤ (L z).re)
    {s : ℝ} (hs : 0 ≤ s) : Continuous (pointRatio F L P0 P1 P2 s) := by
  have hsQ : Continuous fun z : K4 × ℝ => s*sqSum (F z.1) := by unfold sqSum; fun_prop
  have hD : Continuous fun z : K4 × ℝ => (L z+(s*sqSum (F z.1):ℝ))^3 :=
    (hL.add (Complex.continuous_ofReal.comp hsQ)).pow 3
  have hN : Continuous fun z : K4 × ℝ => P2 z*(s:ℂ)^2+P1 z*(s:ℂ)+P0 z := by fun_prop
  exact hN.div hD (fun z => pow_ne_zero 3 (ratio_nonzero_of_re_ge_one
    (hpos z) _ (mul_nonneg hs (sqSum_nonneg _))))

theorem ratio_dom {L : ℂ} (hL : 1≤L.re) {s b : ℝ} (hb : 0≤b) (hbs : b≤s) {N : ℂ}
    {M : ℝ} (hM : ‖N‖ ≤ M) :
    ‖N/(L+(s:ℂ))^3‖ ≤ M*(1/(1+b)^3) := by
  have hD : 1+b ≤ ‖L+(s:ℂ)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.ofReal_re]
    linarith
  have hpos : 0<(1+b)^3 := by positivity
  have hn := pow_le_pow_left₀ (by linarith : 0≤1+b) hD 3
  rw [norm_div,norm_pow,div_eq_mul_inv]
  have hI : (‖L+(s:ℂ)‖^3)⁻¹ ≤ ((1+b)^3)⁻¹ := inv_anti₀ hpos hn
  rw [one_div]
  exact mul_le_mul hM hI (by positivity) ((norm_nonneg _).trans hM)

theorem localRatio_tendsto
    {F : K4 → K4} {L P0 P1 P2 : K4 × ℝ → ℂ} {a : K4} {A : K4 →L[ℝ] K4}
    {r c : ℝ} {S : Set ℝ}
    (hF : Continuous F) (hD : HasFDerivAt F A a) (ha : F a = 0)
    (hL : Continuous L) (h0 : Continuous P0) (h1 : Continuous P1) (h2 : Continuous P2)
    (hPos : ∀ z, 1≤(L z).re)
    (hS : IsCompact S) (hr : 0<r) (hc : 0<c)
    (hB : ∀ x ∈ Metric.ball a r, c*‖x-a‖≤‖F x‖) :
    Tendsto (fun n : ℕ => ∫ z in Metric.ball a r ×ˢ (univ : Set ℝ),
      pointRatio F L P0 P1 P2 ((eps n)⁻¹^2) z ∂(volumeOn S)) atTop
      (𝓝 (∫ z, ratioLimit A L P2 a z ∂(volumeOn S))) := by
  classical
  let B : Set (K4 × ℝ) := Metric.ball a r ×ˢ univ
  let μ := volumeOn S
  let w (n : ℕ) (z : K4 × ℝ) : K4 × ℝ := (a+eps n • z.1,z.2)
  -- The cutoff is at the original, not the rescaled, location.
  let R (n : ℕ) (z : K4 × ℝ) :=
    if w n z ∈ B then rescaledRatio F L P0 P1 P2 a (eps n) z else 0
  have hMeasB : MeasurableSet B := Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ
  have hR (n : ℕ) : ∀ z, R n z =
      (eps n)^4 • (B.indicator (pointRatio F L P0 P1 P2 ((eps n)⁻¹^2))) (w n z) := by
    intro z
    by_cases hz : w n z ∈ B
    · simp only [R,hz,if_true,Set.indicator_of_mem hz]
      exact ratio_eq_scaled F L P0 P1 P2 a (eps_pos n) z
    · simp [R,hz]
  have hw (n : ℕ) : Continuous (w n) := by unfold w;fun_prop
  have hm (n : ℕ) : StronglyMeasurable (B.indicator
      (pointRatio F L P0 P1 P2 ((eps n)⁻¹^2))) :=
    (pointRatio_cont hF hL h0 h1 h2 hPos (sq_nonneg _)).stronglyMeasurable.indicator hMeasB
  have hI (n : ℕ) : (∫ z, R n z ∂μ) =
      ∫ z in B, pointRatio F L P0 P1 P2 ((eps n)⁻¹^2) z ∂μ := by
    simp_rw [hR n]
    rw [integral_smul]
    have h := zoom_change S a (eps n) (eps_pos n) (hm n)
    change (eps n)^4 • (∫ z, (B.indicator (pointRatio F L P0 P1 P2 ((eps n)⁻¹^2))) (w n z) ∂μ) = _
    rw [h,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ (eps_pos n).ne'),one_smul,
      integral_indicator hMeasB]
  have hSumCont : Continuous (fun z : K4 × ℝ => ‖P0 z‖+‖P1 z‖+‖P2 z‖) := by fun_prop
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (x := a) (r := r)).prod hS).bddAbove_image
    hSumCont.continuousOn
  let M' := max 0 M
  have hBound (z : K4 × ℝ) (hz : z ∈ Metric.closedBall a r ×ˢ S) :
      ‖P0 z‖+‖P1 z‖+‖P2 z‖ ≤ M' :=
    (hM (mem_image_of_mem _ hz)).trans (le_max_right _ _)
  let D (z : K4 × ℝ) := M'*(1/(1+c^2*‖z.1‖^2)^3)
  have hDint : Integrable D μ := by
    let d (x : K4) := M'*(1/(1+c^2*‖x‖^2)^3)
    have hd : Integrable d := (peak_bound_integrable (by norm_num) (sq_pos_of_pos hc)).const_mul _
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict S) :=
      ⟨by simpa using hS.measure_lt_top (μ := (volume : Measure ℝ))⟩
    exact hd.comp_fst ((volume : Measure ℝ).restrict S)
  have hKey (n : ℕ) (z : K4 × ℝ) (hz : z.2 ∈ S) : ‖R n z‖≤D z := by
    by_cases hzB : w n z ∈ B
    · have hBr : w n z ∈ Metric.closedBall a r ×ˢ S :=
        ⟨Metric.ball_subset_closedBall hzB.1,hz⟩
      have hN : ‖P2 (w n z)+(eps n:ℂ)^2*P1 (w n z)+(eps n:ℂ)^4*P0 (w n z)‖ ≤ M' := by
        have hN₁ : ‖P2 (w n z)+(eps n:ℂ)^2*P1 (w n z)+(eps n:ℂ)^4*P0 (w n z)‖ ≤
            ‖P2 (w n z)‖+‖(eps n:ℂ)^2*P1 (w n z)‖+‖(eps n:ℂ)^4*P0 (w n z)‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        have hsq : eps n^2≤1 := (pow_le_pow_left₀ (eps_pos n).le (eps_le_one n) 2).trans_eq (one_pow _)
        have hf : eps n^4≤1 := (pow_le_pow_left₀ (eps_pos n).le (eps_le_one n) 4).trans_eq (one_pow _)
        refine hN₁.trans ?_
        rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg (eps_pos n).le]
        exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hsq (norm_nonneg (P1 (w n z))),
          mul_le_mul_of_nonneg_right hf (norm_nonneg (P0 (w n z)))]) (hBound (w n z) hBr)
      have hLBound := hB (w n z).1 hzB.1
      have hLin : c*‖z.1‖≤‖(eps n)⁻¹ • F (w n z).1‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (eps_pos n))]
        apply (le_inv_mul_iff₀ (eps_pos n)).2
        change c*‖a+eps n • z.1-a‖≤‖F (w n z).1‖ at hLBound
        rwa [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (eps_pos n).le,mul_left_comm] at hLBound
      have hq : c^2*‖z.1‖^2≤sqSum ((eps n)⁻¹ • F (w n z).1) := by
        rw [← mul_pow]
        exact (pow_le_pow_left₀ (by positivity) hLin 2).trans (norm_sq_le_sqSum _)
      simp only [R,hzB,if_true,rescaledRatio]
      exact ratio_dom (hPos (w n z)) (by positivity) hq hN
    · simp only [R,hzB,if_false,norm_zero]
      exact mul_nonneg (le_max_left _ _) (by positivity)
  have haes : ∀ᵐ z ∂μ, z.2 ∈ S := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_snd hS.measurableSet)).mpr
    exact Eventually.of_forall fun _ => ae_restrict_mem hS.measurableSet
  have hwLim (z : K4 × ℝ) : Tendsto (fun n => w n z) atTop (𝓝 (a,z.2)) :=
    (zoom_lim a z.1).prodMk_nhds tendsto_const_nhds
  have hLim (z : K4 × ℝ) : Tendsto (fun n => R n z) atTop (𝓝 (ratioLimit A L P2 a z)) := by
    have hmem : ∀ᶠ n in atTop, w n z ∈ B :=
      (hwLim z).eventually ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨Metric.mem_ball_self hr,mem_univ _⟩)
    have hepsC : Tendsto (fun n => (eps n:ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp eps_lim
    have hsQc : Continuous (fun x : K4 => (sqSum x:ℂ)) := by unfold sqSum;fun_prop
    have hs := hsQc.continuousAt.tendsto.comp (scaled_value_lim hD ha z.1)
    have hLx := hL.continuousAt.tendsto.comp (hwLim z)
    have hDen := (hLx.add hs).pow 3
    have hNum := ((h2.continuousAt.tendsto.comp (hwLim z)).add
      ((hepsC.pow 2).mul (h1.continuousAt.tendsto.comp (hwLim z)))).add
      ((hepsC.pow 4).mul (h0.continuousAt.tendsto.comp (hwLim z)))
    have hh := hNum.div hDen
      (pow_ne_zero 3 (ratio_nonzero_of_re_ge_one (hPos (a,z.2)) _ (sqSum_nonneg _)))
    have hh' : Tendsto (fun n => rescaledRatio F L P0 P1 P2 a (eps n) z)
        atTop (𝓝 (ratioLimit A L P2 a z)) := by
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_pow (by decide : (4:ℕ) ≠ 0),zero_mul,add_zero] at hh
      exact hh
    exact hh'.congr' (hmem.mono fun n hn => by simp [R,hn])
  have hmR (n : ℕ) : AEStronglyMeasurable (R n) μ := by
    rw [funext (hR n)]
    exact (((hm n).comp_measurable (hw n).measurable).const_smul ((eps n)^4:ℝ)).aestronglyMeasurable
  have hd := tendsto_integral_filter_of_dominated_convergence D (Eventually.of_forall hmR)
    (Eventually.of_forall fun n => haes.mono (hKey n)) hDint (Eventually.of_forall hLim)
  exact hd.congr' (Eventually.of_forall hI)

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology Function
noncomputable section

theorem volumeOn_restrict (K : Set K4) (hK : MeasurableSet K) (S : Set ℝ) :
    (volumeOn S).restrict (K ×ˢ (univ : Set ℝ)) =
      (volume : Measure (K4 × ℝ)).restrict (K ×ˢ S) := by
  unfold volumeOn
  rw [← Measure.restrict_univ (μ := (volume : Measure K4)),Measure.prod_restrict,
    Measure.restrict_restrict (hK.prod MeasurableSet.univ)]
  congr 1
  ext z
  simp [and_comm]

private theorem ratio_eq_scaled_away (F : K4 → K4) (L P0 P1 P2 : K4 × ℝ → ℂ)
    {u : ℝ} (hu : 0<u) (z : K4 × ℝ) :
    pointRatio F L P0 P1 P2 ((u⁻¹)^2) z =
      ((u:ℂ)^2*(P2 z+(u:ℂ)^2*P1 z+(u:ℂ)^4*P0 z))/
        ((u:ℂ)^2*L z+(sqSum (F z.1):ℝ))^3 := by
  have H : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  simp only [pointRatio,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv]
  rw [show (u:ℂ)^2*L z+(sqSum (F z.1):ℝ) =
    (u:ℂ)^2*(L z+(u:ℂ)⁻¹^2*(sqSum (F z.1):ℝ)) by field_simp [H],mul_pow]
  rw [← div_div]
  congr 1
  field_simp [H]

theorem ratioAway_tendsto
    {F : K4 → K4} {L P0 P1 P2 : K4 × ℝ → ℂ} {K : Set K4} {S : Set ℝ}
    (hF : Continuous F) (hL : Continuous L) (h0 : Continuous P0)
    (h1 : Continuous P1) (h2 : Continuous P2) (hPos : ∀ z, 1≤(L z).re)
    (hK : IsCompact K) (hS : IsCompact S) (hN : ∀ x ∈ K, F x ≠ 0) :
    Tendsto (fun n : ℕ => ∫ z in K ×ˢ (univ : Set ℝ),
      pointRatio F L P0 P1 P2 ((eps n)⁻¹^2) z ∂(volumeOn S)) atTop (𝓝 0) := by
  by_cases hNe : K.Nonempty
  · have hc : Continuous (sqSum ∘ F) := by
      change Continuous (fun x => sqSum (F x))
      unfold sqSum
      fun_prop
    obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hNe hc.continuousOn
    let d := sqSum (F x)
    have hd : 0<d := lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr (hN x hx))) (norm_sq_le_sqSum _)
    have hdmin (y : K4) (hy : y ∈ K) : d≤sqSum (F y) := hmin hy
    let μ := (volume : Measure (K4 × ℝ)).restrict (K ×ˢ S)
    have hMeas : (volume : Measure (K4 × ℝ)) (K ×ˢ S)<⊤ := (hK.prod hS).measure_lt_top
    have : IsFiniteMeasure μ := ⟨by simpa [μ] using hMeas⟩
    rw [show (fun n : ℕ => ∫ z in K ×ˢ (univ : Set ℝ),
      pointRatio F L P0 P1 P2 ((eps n)⁻¹^2) z ∂(volumeOn S)) =
      (fun n => ∫ z, pointRatio F L P0 P1 P2 ((eps n)⁻¹^2) z ∂μ) by
        funext n;rw [volumeOn_restrict K hK.measurableSet S]]
    have hCont : Continuous (fun z : K4 × ℝ => ‖P0 z‖+‖P1 z‖+‖P2 z‖) := by fun_prop
    obtain ⟨M,hM⟩ := (hK.prod hS).bddAbove_image hCont.continuousOn
    let M' := max 0 M
    have hMB (z : K4 × ℝ) (hz : z ∈ K ×ˢ S) : ‖P0 z‖+‖P1 z‖+‖P2 z‖ ≤ M' :=
      (hM (mem_image_of_mem _ hz)).trans (le_max_right _ _)
    have hh (n : ℕ) (z : K4 × ℝ) (hz : z ∈ K ×ˢ S) :
        ‖pointRatio F L P0 P1 P2 ((eps n)⁻¹^2) z‖ ≤ M'/d^3 := by
      rw [ratio_eq_scaled_away F L P0 P1 P2 (eps_pos n)]
      let u := eps n
      let S2 := (u : ℂ)^2
      have hU : 0<u := eps_pos n
      have hsq : u^2≤1 := (pow_le_pow_left₀ hU.le (eps_le_one n) 2).trans_eq (one_pow _)
      have hfour : u^4≤1 := (pow_le_pow_left₀ hU.le (eps_le_one n) 4).trans_eq (one_pow _)
      have hD : d≤‖S2*L z+(sqSum (F z.1):ℝ)‖ := by
        refine le_trans ?_ (Complex.re_le_norm _)
        rw [show S2=((u^2:ℝ):ℂ) by simp [S2],Complex.add_re,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
        nlinarith [hdmin z.1 hz.1,mul_nonneg (sq_nonneg u) (show 0≤(L z).re by linarith [hPos z])]
      have hn : ‖S2*(P2 z+S2*P1 z+(u:ℂ)^4*P0 z)‖≤M' := by
        have hNb : ‖P2 z+S2*P1 z+(u:ℂ)^4*P0 z‖ ≤
            ‖P2 z‖+‖S2*P1 z‖+‖(u:ℂ)^4*P0 z‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        have hinner : ‖P2 z+S2*P1 z+(u:ℂ)^4*P0 z‖≤M' := by
          refine hNb.trans ?_
          simp only [S2,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hU.le]
          exact (show _ ≤ ‖P0 z‖+‖P1 z‖+‖P2 z‖ by
            nlinarith [mul_le_mul_of_nonneg_right hsq (norm_nonneg (P1 z)),
              mul_le_mul_of_nonneg_right hfour (norm_nonneg (P0 z))]).trans (hMB z hz)
        rw [norm_mul,show ‖S2‖=u^2 by simp [S2,Real.norm_of_nonneg hU.le]]
        exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans (by simpa using hinner)
      rw [norm_div,norm_pow]
      exact div_le_div₀ ((norm_nonneg _).trans hn) hn (pow_pos hd 3)
        (pow_le_pow_left₀ hd.le hD 3)
    have hpt (z : K4 × ℝ) (hz : z ∈ K ×ˢ S) :
        Tendsto (fun n => pointRatio F L P0 P1 P2 ((eps n)⁻¹^2) z) atTop (𝓝 0) := by
      simp_rw [ratio_eq_scaled_away F L P0 P1 P2 (eps_pos _)]
      have hε : Tendsto (fun n => (eps n:ℂ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp eps_lim
      have hNum := (hε.pow 2).mul
        ((tendsto_const_nhds (x := P2 z)).add ((hε.pow 2).mul_const (P1 z)) |>.add
          ((hε.pow 4).mul_const (P0 z)))
      have hDen := (((hε.pow 2).mul_const (L z)).add_const (sqSum (F z.1):ℂ)).pow 3
      have hn : ((0:ℂ)^2*L z+(sqSum (F z.1):ℝ))^3 ≠ 0 := by
        simp only [zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_add,ne_eq,pow_eq_zero_iff,
          Complex.ofReal_eq_zero,OfNat.ofNat_ne_zero,not_false_eq_true]
        exact (hd.trans_le (hdmin _ hz.1)).ne'
      have h := hNum.div hDen hn
      simp only [zero_pow (by decide : (2:ℕ)≠0),zero_pow (by decide : (4:ℕ)≠0),
        zero_mul,zero_add,add_zero,zero_div] at h
      exact h
    have hAe : ∀ᵐ z ∂μ, z ∈ K ×ˢ S := ae_restrict_mem (hK.measurableSet.prod hS.measurableSet)
    have h := tendsto_integral_filter_of_dominated_convergence (fun _ => M'/d^3)
      (Eventually.of_forall fun n => (pointRatio_cont hF hL h0 h1 h2 hPos (sq_nonneg _)).aestronglyMeasurable)
      (Eventually.of_forall fun n => hAe.mono (hh n)) (integrable_const _) (hAe.mono hpt)
    simpa only [integral_zero] using h
  · have hEmpty : K=∅ := not_nonempty_iff_eq_empty.mp hNe
    simp [hEmpty]

theorem finite_localization {ι : Type*} [Fintype ι]
    {F : K4 → K4} {L P0 P1 P2 : K4 × ℝ → ℂ} {K : Set K4} {S : Set ℝ}
    (mark : ι → K4) (hMark : Function.Injective mark) (hIn : ∀ i, mark i ∈ interior K)
    (hZero : ∀ i, F (mark i)=0) (hAll : ∀ x ∈ K, F x=0 → ∃ i, x=mark i)
    (A : ι → K4 →L[ℝ] K4) (hA : ∀ i, HasFDerivAt F (A i) (mark i))
    (hDet : ∀ i, (A i).det ≠ 0)
    (hF : Continuous F) (hL : Continuous L) (h0 : Continuous P0) (h1 : Continuous P1)
    (h2 : Continuous P2) (hPos : ∀ z, 1≤(L z).re) (hK : IsCompact K) (hS : IsCompact S) :
    Tendsto (fun n : ℕ => ∫ z in K ×ˢ (univ : Set ℝ),
      pointRatio F L P0 P1 P2 ((eps n)⁻¹^2) z ∂(volumeOn S)) atTop
      (𝓝 (∑ i, ∫ z, ratioLimit (A i) L P2 (mark i) z ∂(volumeOn S))) := by
  classical
  choose c r hc hr hLow using fun i => derivative_lower_bound (hA i) (hZero i) (hDet i)
  choose d hd hb using fun i => Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hIn i))
  have hre : ∀ᶠ u in 𝓝 (0:ℝ), ∀ i, u<r i ∧ u<d i := by
    refine eventually_all.mpr fun i => ?_
    have hri : ∀ᶠ u in 𝓝 (0:ℝ), u<r i := Iio_mem_nhds (hr i)
    have hdi : ∀ᶠ u in 𝓝 (0:ℝ), u<d i := Iio_mem_nhds (hd i)
    exact hri.and hdi
  have hde : ∀ᶠ u in 𝓝 (0:ℝ), ∀ i j, i ≠ j → 2*u<dist (mark i) (mark j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i=j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · have hdist : 0<dist (mark i) (mark j) := dist_pos.mpr (fun e => hij (hMark e))
      have he : ∀ᶠ u in 𝓝 (0:ℝ), u<dist (mark i) (mark j)/2 :=
        Iio_mem_nhds (by positivity)
      exact he.mono fun u hu _ => by linarith
  obtain ⟨δ, ⟨hδr,hδdist⟩, hδpos⟩ := (((hre.and hde).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : (Ioi (0:ℝ)) ∈ 𝓝[>]0)).exists
  let B (i : ι) := Metric.ball (mark i) δ
  let U := ⋃ i, B i
  have hU : IsOpen U := isOpen_iUnion (fun _ => Metric.isOpen_ball)
  have hBK (i : ι) : B i ⊆ K := (Metric.ball_subset_ball (hδr i).2.le).trans (hb i)
  have hUK : U ⊆ K := iUnion_subset hBK
  have hPair : Pairwise (Disjoint on B) := by
    intro i j hij
    change Disjoint (Metric.ball (mark i) δ) (Metric.ball (mark j) δ)
    exact Metric.ball_disjoint_ball (by linarith [hδdist i j hij])
  let C : Set K4 := SDiff.sdiff K U
  have hC : IsCompact C := hK.diff hU
  have hNZ (x : K4) (hx : x ∈ C) : F x ≠ 0 := by
    intro hz
    obtain ⟨i,rfl⟩ := hAll x hx.1 hz
    exact hx.2 (mem_iUnion_of_mem i (Metric.mem_ball_self hδpos))
  have hC' := ratioAway_tendsto hF hL h0 h1 h2 hPos hC hS hNZ
  have hL' (i : ι) := localRatio_tendsto hF (hA i) (hZero i) hL h0 h1 h2 hPos hS hδpos
    (hc i) (fun x hx => hLow i x (Metric.ball_subset_ball (hδr i).1.le hx))
  let μ := volumeOn S
  let D (n : ℕ) := pointRatio F L P0 P1 P2 ((eps n)⁻¹^2)
  have hInt (n : ℕ) : IntegrableOn (D n) (K ×ˢ (univ : Set ℝ)) μ := by
    unfold IntegrableOn
    rw [show μ.restrict (K ×ˢ (univ : Set ℝ)) =
      (volume : Measure (K4 × ℝ)).restrict (K ×ˢ S) from volumeOn_restrict K hK.measurableSet S]
    exact (pointRatio_cont hF hL h0 h1 h2 hPos (sq_nonneg _)).continuousOn.integrableOn_compact
      (hK.prod hS)
  have hSplit (n : ℕ) : (∑ i, ∫ z in B i ×ˢ (univ : Set ℝ), D n z ∂μ) +
      (∫ z in C ×ˢ (univ : Set ℝ), D n z ∂μ) =
      ∫ z in K ×ˢ (univ : Set ℝ), D n z ∂μ := by
    have hu := integral_inter_add_sdiff (μ := μ)
      (hU.measurableSet.prod (MeasurableSet.univ : MeasurableSet (univ : Set ℝ))) (hInt n)
    have e1 : (K ×ˢ (univ : Set ℝ)) ∩ (U ×ˢ univ) = ⋃ i, B i ×ˢ univ := by
      ext z
      simp only [mem_inter_iff,mem_prod,mem_univ,and_true,mem_iUnion]
      constructor
      · intro hz
        exact mem_iUnion.mp hz.2
      · rintro ⟨i,hi⟩
        exact ⟨hBK i hi,mem_iUnion_of_mem i hi⟩
    have e2 : SDiff.sdiff (K ×ˢ (univ : Set ℝ)) (U ×ˢ univ) = C ×ˢ univ := by ext z; simp [C]
    rw [e1,e2,integral_iUnion_fintype] at hu
    · exact hu
    · intro i
      exact Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ
    · intro i j hij
      refine Set.disjoint_left.mpr fun z hi hj => ?_
      exact (Set.disjoint_left.mp (hPair hij)) hi.1 hj.1
    · intro i
      exact (hInt n).mono_set (prod_mono (hBK i) subset_rfl)
  have hT := (tendsto_finsetSum Finset.univ (fun i _ => hL' i)).add hC'
  rw [add_zero] at hT
  exact hT.congr' (Eventually.of_forall hSplit)

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem wave_pow_nat (k : ℤ) (n : ℕ) (t : ℝ) :
    wave k t ^ n = wave ((n:ℤ)*k) t := by
  induction n with
  | zero => simp [wave_zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,wave_add_index]

theorem wave_conj (k : ℤ) (t : ℝ) : starRingEnd ℂ (wave k t) = wave (-k) t := by
  unfold wave
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul]

theorem zPhase_wave (t : ℝ) : zPhase t = 2*wave 2 t := by
  rw [zPhase,rPhase,mul_pow,wave_pow_nat]
  norm_num [← Complex.ofReal_pow,Real.sq_sqrt]

theorem zPhase_inv_wave (t : ℝ) : 4/zPhase t = 2*wave (-2) t := by
  apply (div_eq_iff (z_ne t)).2
  rw [zPhase_wave,show (2*wave (-2) t)*(2*wave 2 t) =
    4*(wave (-2) t*wave 2 t) by ring,← wave_add_index]
  norm_num [wave_zero]

theorem Lval_at_mark (i : Bool × Bool × Bool) (t : ℝ) :
    Lval (mark i) t = 5-zPhase t-4/zPhase t := by
  have h := mark_values_q i
  have hy : H (yCos (mark i))=2*qmark i := by
    rw [h.2.1]
    cases hi : i.1 <;> norm_num [qmark,hi,H]
  have hx : H (xCos (mark i))=2*qmark i := by rw [h.1,← h.2.1,hy]
  have haq : (qmark i:ℂ) ≠ 0 := by cases hi : i.1 <;> norm_num [qmark,hi]
  unfold Lval traceTerms aval bval
  rw [hy,hx,h.2.2.1,h.2.2.2]
  push_cast
  field_simp [haq,z_ne t]
  have hsq : (qmark i:ℂ)^2=(1/4:ℂ) := by cases hi:i.1 <;> norm_num [qmark,hi]
  linear_combination -4*(zPhase t)*hsq

theorem Lval_mark_real (i : Bool × Bool × Bool) (t : ℝ) :
    Lval (mark i) t = ((Lval (mark i) t).re:ℂ) := by
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im,Lval_at_mark,zPhase_inv_wave,zPhase_wave,← wave_conj]
    simp [Complex.sub_im,Complex.mul_im]

theorem Hterm_mark (i : Bool × Bool × Bool) : hTerm (mark i)=(5/2:ℂ) := by
  have h := mark_values_q i
  rw [hTerm,h.1,h.2.1]
  cases hi:i.1 <;> norm_num [qmark,hi]

theorem rPhase_deriv (t : ℝ) : HasDerivAt rPhase (Complex.I*rPhase t) t := by
  apply ((wave_derivative 1 t).const_mul ((Real.sqrt 2:ℝ):ℂ)).congr_deriv
  norm_num [rPhase]
  ring

theorem zPhase_deriv (t : ℝ) : HasDerivAt zPhase (2*Complex.I*zPhase t) t := by
  apply ((rPhase_deriv t).pow 2).congr_deriv
  norm_num [zPhase]
  ring

theorem uLast_deriv (p : X4) (t : ℝ) :
    HasDerivAt (uLast p) (-(Complex.I*uLast p t)) t := by
  have h := (hasDerivAt_const t (2*(sines p:ℂ))).div (rPhase_deriv t) (r_ne t)
  apply h.congr_deriv
  unfold uLast
  field_simp [r_ne t]
  ring

theorem vLast_deriv (p : X4) (t : ℝ) :
    HasDerivAt (vLast p) ((zPhase t+hTerm p)/rPhase t) t := by
  have h := ((zPhase_deriv t).sub_const (hTerm p)).div
    ((rPhase_deriv t).const_mul Complex.I) (mul_ne_zero Complex.I_ne_zero (r_ne t))
  apply h.congr_deriv
  field_simp [r_ne t,Complex.I_ne_zero]
  ring

theorem rotation_det (p : X4) (t : ℝ) :
    uLast p t * deriv (vLast p) t - vLast p t * deriv (uLast p) t = 4*(sines p:ℂ) := by
  rw [(vLast_deriv p t).deriv,(uLast_deriv p t).deriv]
  unfold uLast vLast zPhase
  field_simp [r_ne t,Complex.I_ne_zero]
  ring

private theorem integral_geometric_wave {k : ℤ} (hk : k ≠ 0) (a : ℝ) :
    (∫ t in Icc a (a+period), (1-(1/2:ℂ)*wave k t)⁻¹) = (period:ℂ) := by
  let μ : Measure ℝ := volume.restrict (Icc a (a+period))
  let f (n : ℕ) (t : ℝ) := ((1/2:ℂ)*wave k t)^n
  have hn (n : ℕ) (t : ℝ) : ‖f n t‖ = (1/2:ℝ)^n := by
    norm_num [f,norm_pow,norm_mul,norm_wave]
  have hPt (t : ℝ) : HasSum (fun n => f n t) ((1-(1/2:ℂ)*wave k t)⁻¹) :=
    hasSum_geometric_of_norm_lt_one (by norm_num [norm_mul,norm_wave])
  obtain ⟨C,hC⟩ : ∃ c : ℝ, HasSum (fun n : ℕ => (1/2:ℝ)^n) c :=
    summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩
  have h := hasSum_integral_of_dominated_convergence (μ := μ) (fun n _ => (1/2:ℝ)^n)
    (F := f) (fun n => ((continuous_const.mul (wave_cont k)).pow n).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun t => (hn n t).le)
    (Eventually.of_forall fun _ => hC.summable)
    (by simpa only [hC.tsum_eq] using (integrable_const C : Integrable (fun _ : ℝ => C) μ))
    (Eventually.of_forall hPt)
  have he (n : ℕ) : (∫ t, f n t ∂μ) = if n=0 then (period:ℂ) else 0 := by
    simp_rw [f,mul_pow,wave_pow_nat]
    rw [integral_const_mul]
    change (1/2:ℂ)^n*(∫ t in Icc a (a+period), wave ((n:ℤ)*k) t)=_
    rw [integral_wave]
    by_cases hz : n=0
    · simp [hz]
    · have hp : (n:ℤ)*k ≠ 0 := mul_ne_zero (by exact_mod_cast hz) hk
      simp [hz,hp]
  simp_rw [he] at h
  have h' : HasSum (fun n : ℕ => if n=0 then (period:ℂ) else 0) (period:ℂ) := by
    apply hasSum_single 0
    intro n hn
    simp [hn]
  exact h.unique h'

theorem integral_invLval_mark (i : Bool × Bool × Bool) (a : ℝ) :
    (∫ t in Icc a (a+period), (Lval (mark i) t)⁻¹) = (period:ℂ)/3 := by
  let f (t : ℝ) := (1-(1/2:ℂ)*wave 2 t)⁻¹
  let g (t : ℝ) := (1-(1/2:ℂ)*wave (-2) t)⁻¹
  have hn (k : ℤ) (t : ℝ) : 1-(1/2:ℂ)*wave k t ≠ 0 := by
    intro e
    have hh := congrArg norm (sub_eq_zero.mp e)
    norm_num [norm_mul,norm_wave] at hh
  have he (t : ℝ) : (Lval (mark i) t)⁻¹ = (1/3:ℂ)*(f t+g t-1) := by
    have hL : Lval (mark i) t≠0 := cast_re_ne (by linarith [Lval_re (mark i) t])
    rw [Lval_at_mark,zPhase_inv_wave,zPhase_wave] at hL ⊢
    unfold f g
    have h' (k : ℤ) : 2-wave k t≠0 := by
      intro e
      exact hn k t (by linear_combination e/2)
    rw [show 1-(1/2:ℂ)*wave 2 t=(2-wave 2 t)/2 by ring,
      show 1-(1/2:ℂ)*wave (-2) t=(2-wave (-2) t)/2 by ring]
    field_simp [hL,h']
    have hm : wave 2 t*wave (-2) t=1 := by rw [← wave_add_index]; norm_num [wave_zero]
    linear_combination (8-2*wave 2 t-2*wave (-2) t)*hm
  have hf : Continuous f := (continuous_const.sub (continuous_const.mul (wave_cont 2))).inv₀ (hn 2)
  have hg : Continuous g := (continuous_const.sub (continuous_const.mul (wave_cont (-2)))).inv₀ (hn (-2))
  have hfI : IntegrableOn f (Icc a (a+period)) := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hgI : IntegrableOn g (Icc a (a+period)) := hg.continuousOn.integrableOn_compact isCompact_Icc
  have hh : IntegrableOn (fun _ : ℝ => (1:ℂ)) (Icc a (a+period)) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  simp_rw [he]
  rw [integral_const_mul]
  change (1/3:ℂ)*(∫ t in Icc a (a+period), (f+g) t-(fun _ : ℝ => (1:ℂ)) t)=_
  rw [integral_sub (hfI.add hgI) hh]
  change (1/3:ℂ)*((∫ t in Icc a (a+period), f t+g t)-(∫ t in Icc a (a+period), (1:ℂ)))=_
  rw [integral_add hfI hgI]
  change (1/3:ℂ)*((∫ t in Icc a (a+period), (1-(1/2:ℂ)*wave 2 t)⁻¹)+
     (∫ t in Icc a (a+period), (1-(1/2:ℂ)*wave (-2) t)⁻¹)-(∫ t in Icc a (a+period), (1:ℂ)))=_
  rw [integral_geometric_wave (by decide : (2:ℤ)≠0),integral_geometric_wave (by decide : (-2:ℤ)≠0)]
  have hV : ((volume : Measure ℝ).restrict (Icc a (a+period))).real univ = period := by
    simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal,period_pos.le]
  rw [integral_const,hV]
  simp [Complex.real_smul]
  ring

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def chart (s : ℝ) (x : X5) : V := slots s (baseProj x) (paramProj x)

theorem cons_smooth (s : ℝ) : ContDiff ℝ ⊤ (fun x : X5 => (Fin.cons (α := fun _ => ℝ) s x : E 6)) := by
  rw [contDiff_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiff_const
  · exact (ContinuousLinearMap.proj j : X5 →L[ℝ] ℝ).contDiff

theorem chart_smooth (s : ℝ) : ContDiff ℝ ⊤ (chart s) := by
  have hh := homZ_smooth.comp (cons_smooth s)
  simp only [Function.comp_def, homZ, Fin.cons_zero, Fin.cons_succ] at hh
  exact hh

theorem projBase_smooth : ContDiff ℝ ⊤ baseProj := by
  rw [contDiff_pi]
  intro i
  exact (ContinuousLinearMap.proj i.castSucc : X5 →L[ℝ] ℝ).contDiff

def matRow (j : Fin 6) (f : X5 → ℂ) (x : X5) : Fin 6 → ℂ :=
  Fin.cons (rho j*f x) (fun i => fderiv ℝ f x (basis i))

def chartMat (s : ℝ) (x : X5) : Matrix (Fin 6) (Fin 6) ℂ :=
  fun j => matRow j (fun y => chart s y j) x

theorem matRow_cont (j : Fin 6) {f : X5 → ℂ} (h : ContDiff ℝ ⊤ f) :
    Continuous (matRow j f) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · exact continuous_const.mul h.continuous
  · have H := (h.fderiv_right (m := 0) (by simp)).continuous
    exact H.clm_apply continuous_const

theorem chartMat_cont (s : ℝ) : Continuous (chartMat s) :=
  continuous_pi fun j => matRow_cont j
    ((ContinuousLinearMap.proj j : V →L[ℝ] ℂ).contDiff.comp (chart_smooth s))

theorem jForm_chartMat (s : ℝ) (x : X5) : jForm s x = (chartMat s x).det/4 := by
  unfold jForm
  congr 1
  rw [← Matrix.det_transpose (chartMat s x)]
  congr 1
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · have H₂ := path_deriv_eq
      (((ContinuousLinearMap.proj j : V →L[ℝ] ℂ).contDiff.comp (chart_smooth s)).differentiable (by simp) x)
      (basis (𝕜 := ℝ) k)
    have hPath (t : ℝ) : along (Fin.cons s x) (basis (𝕜 := ℝ) k.succ) t =
        Fin.cons s (along x (basis (𝕜 := ℝ) k) t) := by
      funext a
      refine Fin.cases ?_ (fun b => ?_) a
      · change s+t * basis (𝕜 := ℝ) k.succ 0=s
        rw [basis_apply_ne (Fin.succ_ne_zero _).symm,mul_zero,add_zero]
      · change x b+t*basis (𝕜 := ℝ) k.succ b.succ=x b+t*basis (𝕜 := ℝ) k b
        simp [basis,Pi.single_apply]
    have HH : deriv (fun t => homZ (along (Fin.cons s x) (basis (𝕜 := ℝ) k.succ) t) j) 0 =
        (fderiv ℝ homZ (Fin.cons s x) (basis (𝕜 := ℝ) k.succ)) j := by
      have hh := ((homZ_smooth.differentiable (by simp) (Fin.cons s x)).hasFDerivAt).comp_hasDerivAt_of_eq
        0 (path_deriv (Fin.cons s x) (basis k.succ)) (along_zero _ _).symm
      exact (((ContinuousLinearMap.proj j : V →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hh).deriv)
    change (fderiv ℝ homZ (Fin.cons s x) (basis (𝕜 := ℝ) k.succ)) j =
      fderiv ℝ (fun y => chart s y j) x (basis (𝕜 := ℝ) k)
    change deriv (fun t => chart s (along x (basis (𝕜 := ℝ) k) t) j) 0 =
      (fderiv ℝ (fun y => chart s y j) x) (basis (𝕜 := ℝ) k) at H₂
    rw [← HH,← H₂]
    simp_rw [hPath]
    rfl

def conjRow2 (x : X5) : Fin 6 → ℂ := matRow 2 (castStar ∘ fOne ∘ baseProj) x
def conjRow3 (x : X5) : Fin 6 → ℂ := matRow 3 (castStar ∘ fTwo ∘ baseProj) x

theorem conjRow2_cont : Continuous conjRow2 :=
  matRow_cont _ (castStar_smooth.comp (fOne_smooth.comp projBase_smooth))

theorem conjRow3_cont : Continuous conjRow3 :=
  matRow_cont _ (castStar_smooth.comp (fTwo_smooth.comp projBase_smooth))

private theorem matRow_affine {f g : X5 → ℂ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (j : Fin 6) (s : ℂ) (x : X5) :
    matRow j (fun y => f y+s*g y) x = matRow j f x+s • matRow j g x := by
  have H := ((hf x).hasFDerivAt.add (((hg x).hasFDerivAt).const_smul s)).fderiv
  change fderiv ℝ (fun y => f y+s*g y) x=fderiv ℝ f x+s • fderiv ℝ g x at H
  unfold matRow
  rw [H]
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · change rho j*(f x+s*g x)=rho j*f x+s*(rho j*g x)
    ring
  · rfl

theorem chartMat_linear_rows (s : ℝ) (x : X5) :
    chartMat s x = ((chartMat 0 x).updateRow 2 (chartMat 0 x 2+(s:ℂ) • conjRow2 x)).updateRow
      3 (chartMat 0 x 3+(s:ℂ) • conjRow3 x) := by
  have H (j : Fin 6) : ContDiff ℝ ⊤ (fun y : X5 => chart 0 y j) :=
    (ContinuousLinearMap.proj j : V →L[ℝ] ℂ).contDiff.comp (chart_smooth 0)
  have hc1 : ContDiff ℝ ⊤ (castStar ∘ fOne ∘ baseProj) :=
    castStar_smooth.comp (fOne_smooth.comp projBase_smooth)
  have hc2 : ContDiff ℝ ⊤ (castStar ∘ fTwo ∘ baseProj) :=
    castStar_smooth.comp (fTwo_smooth.comp projBase_smooth)
  ext j k
  fin_cases j
  · rfl
  · rfl
  · change chartMat s x 2 k = ((chartMat 0 x).updateRow 2
      (chartMat 0 x 2+(s:ℂ) • conjRow2 x)).updateRow 3 (chartMat 0 x 3+(s:ℂ) • conjRow3 x) 2 k
    rw [Matrix.updateRow_ne (by decide : (2:Fin 6)≠3),Matrix.updateRow_self]
    have e : (fun y : X5 => chart s y 2) =
        (fun y => chart 0 y 2+(s:ℂ)*(castStar ∘ fOne ∘ baseProj) y) := by
      funext y
      change gOne (baseProj y) (paramProj y)+(s:ℂ)*castStar (fOne (baseProj y)) =
        gOne (baseProj y) (paramProj y)+((0:ℝ):ℂ)*castStar (fOne (baseProj y))+
          (s:ℂ)*castStar (fOne (baseProj y))
      simp
    unfold chartMat conjRow2
    rw [e,matRow_affine ((H 2).differentiable (by simp)) (hc1.differentiable (by simp))]
  · change chartMat s x 3 k = ((chartMat 0 x).updateRow 2
      (chartMat 0 x 2+(s:ℂ) • conjRow2 x)).updateRow 3 (chartMat 0 x 3+(s:ℂ) • conjRow3 x) 3 k
    rw [Matrix.updateRow_self]
    have e : (fun y : X5 => chart s y 3) =
        (fun y => chart 0 y 3+(s:ℂ)*(castStar ∘ fTwo ∘ baseProj) y) := by
      funext y
      change gTwo (baseProj y) (paramProj y)+(s:ℂ)*castStar (fTwo (baseProj y)) =
        gTwo (baseProj y) (paramProj y)+((0:ℝ):ℂ)*castStar (fTwo (baseProj y))+
          (s:ℂ)*castStar (fTwo (baseProj y))
      simp
    unfold chartMat conjRow3
    rw [e,matRow_affine ((H 3).differentiable (by simp)) (hc2.differentiable (by simp))]
  · rfl
  · rfl

def coeff0 (x : X5) : ℂ := (chartMat 0 x).det/4
def coeff1 (x : X5) : ℂ := (((chartMat 0 x).updateRow 2 (conjRow2 x)).det+
  ((chartMat 0 x).updateRow 3 (conjRow3 x)).det)/4
def coeff2 (x : X5) : ℂ :=
  (((chartMat 0 x).updateRow 2 (conjRow2 x)).updateRow 3 (conjRow3 x)).det/4

private theorem update_cont {A : X5 → Matrix (Fin 6) (Fin 6) ℂ} (hA : Continuous A)
    {r : X5 → Fin 6 → ℂ} (hr : Continuous r) (j : Fin 6) :
    Continuous (fun x => (A x).updateRow j (r x)) := by
  apply continuous_pi
  intro k
  by_cases hk:k=j
  · subst k
    simpa only [Matrix.updateRow_self] using hr
  · simp only [Matrix.updateRow_ne hk]
    exact (continuous_apply k).comp hA

theorem coeff0_cont : Continuous coeff0 :=
  (chartMat_cont 0).matrix_det.div_const _

theorem coeff1_cont : Continuous coeff1 :=
  (((update_cont (chartMat_cont 0) conjRow2_cont 2).matrix_det).add
    ((update_cont (chartMat_cont 0) conjRow3_cont 3).matrix_det)).div_const _

theorem coeff2_cont : Continuous coeff2 :=
  ((update_cont (update_cont (chartMat_cont 0) conjRow2_cont 2) conjRow3_cont 3).matrix_det).div_const _

theorem jForm_expansion (s : ℝ) (x : X5) :
    jForm s x = coeff2 x*(s:ℂ)^2+coeff1 x*(s:ℂ)+coeff0 x := by
  rw [jForm_chartMat,chartMat_linear_rows]
  unfold coeff0 coeff1 coeff2
  let M := chartMat 0 x
  let q := conjRow2 x
  let r := conjRow3 x
  let L : ℂ := s
  change (((M.updateRow 2 (M 2+L • q)).updateRow 3 (M 3+L • r)).det)/4=_
  rw [Matrix.det_updateRow_add,Matrix.det_updateRow_smul]
  have hA : (M.updateRow 2 (M 2+L • q)).updateRow 3 (M 3) =
      M.updateRow 2 (M 2+L • q) := by
    conv_lhs => rw [← Matrix.updateRow_ne (by decide : (3:Fin 6)≠2) (M := M) (b := M 2+L • q)]
    rw [Matrix.updateRow_eq_self]
  rw [hA,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self,
    Matrix.updateRow_comm M (by decide : (2:Fin 6)≠3),Matrix.det_updateRow_add,Matrix.det_updateRow_smul]
  rw [show (M.updateRow 3 r).updateRow 2 (M 2)=M.updateRow 3 r by
    conv_lhs => rw [← Matrix.updateRow_ne (by decide : (2:Fin 6)≠3) (M := M) (b := r)]
    rw [Matrix.updateRow_eq_self]]
  rw [Matrix.updateRow_comm M (by decide : (3:Fin 6)≠2)]
  ring

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def pack (p : X4) (t : ℝ) : X5 := Fin.snoc p t
@[simp] theorem basePack (p : X4) (t : ℝ) : baseProj (pack p t)=p := by
  funext k
  exact Fin.snoc_castSucc (α := fun _ => ℝ) t p k

@[simp] theorem paramPack (p : X4) (t : ℝ) : paramProj (pack p t)=t := Fin.snoc_last (α := fun _ => ℝ) t p

theorem basePack_along (p : X4) (t u : ℝ) (k : Fin 4) :
    baseProj (along (pack p t) (basis (𝕜 := ℝ) k.castSucc) u) =
      along p (basis (𝕜 := ℝ) k) u := by
  funext j
  change pack p t j.castSucc+u*basis (𝕜 := ℝ) k.castSucc j.castSucc=p j+u*basis (𝕜 := ℝ) k j
  simp [pack,basis,Pi.single_apply]

theorem basePack_along_last (p : X4) (t u : ℝ) :
    baseProj (along (pack p t) (basis (𝕜 := ℝ) (Fin.last 4)) u) = p := by
  funext j
  change pack p t j.castSucc+u*basis (𝕜 := ℝ) (Fin.last 4) j.castSucc=p j
  rw [basis_apply_ne (Fin.ne_of_lt j.castSucc_lt_last)]
  simp [pack]

theorem paramPack_along_last (p : X4) (t u : ℝ) :
    paramProj (along (pack p t) (basis (𝕜 := ℝ) (Fin.last 4)) u) = t+u := by
  change pack p t (Fin.last 4)+u*basis (𝕜 := ℝ) (Fin.last 4) (Fin.last 4)=t+u
  rw [show pack p t (Fin.last 4)=t from paramPack p t]
  simp

private theorem rowBase {g : X4 → ℂ} (hg : ContDiff ℝ ⊤ g) (p : X4) (t : ℝ) (k : Fin 4) :
    fderiv ℝ (g ∘ baseProj) (pack p t) (basis (𝕜 := ℝ) k.castSucc) =
      deriv (fun u => g (along p (basis (𝕜 := ℝ) k) u)) 0 := by
  rw [← path_deriv_eq ((hg.comp projBase_smooth).differentiable (by simp) (pack p t))]
  congr 1
  funext u
  exact congrArg g (basePack_along p t u k)

private theorem rowBaseLast {g : X4 → ℂ} (hg : ContDiff ℝ ⊤ g) (p : X4) (t : ℝ) :
    fderiv ℝ (g ∘ baseProj) (pack p t) (basis (𝕜 := ℝ) (Fin.last 4))=0 := by
  rw [← path_deriv_eq ((hg.comp projBase_smooth).differentiable (by simp) (pack p t))]
  simp only [Function.comp_def,basePack_along_last]
  simp

private theorem rowTheta {g : X4 → ℝ → ℂ}
    (hg : Differentiable ℝ fun x : X5 => g (baseProj x) (paramProj x))
    (p : X4) (t : ℝ) (a : ℂ) (ha : HasDerivAt (g p) a t) :
    fderiv ℝ (fun x : X5 => g (baseProj x) (paramProj x)) (pack p t)
      (basis (𝕜 := ℝ) (Fin.last 4))=a := by
  rw [← path_deriv_eq (hg (pack p t))]
  simp only [basePack_along_last,paramPack_along_last]
  have h := ha.scomp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add t) (by simp)
  have he : deriv (fun u : ℝ => g p (t+u)) 0 = (1:ℝ) • a := h.deriv
  rwa [one_smul] at he

def atLeading (x : X5) : Matrix (Fin 6) (Fin 6) ℂ :=
  ((chartMat 0 x).updateRow 2 (conjRow2 x)).updateRow 3 (conjRow3 x)

def smallBlock (M : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  M.submatrix (fun j => j.castSucc.castSucc) (fun j => j.castSucc.succ)

private theorem det_sparse6 (M : Matrix (Fin 6) (Fin 6) ℂ)
    (h0 : ∀ i : Fin 4, M i.castSucc.castSucc 0=0)
    (h5 : ∀ i : Fin 4, M i.castSucc.castSucc 5=0) :
    M.det = (smallBlock M).det*(M 4 0*M 5 5-M 5 0*M 4 5) := by
  have hn4 : (M.submatrix (4 : Fin 6).succAbove Fin.succ).det =
        M 5 5*(smallBlock M).det := by
    rw [Matrix.det_succ_column _ (4 : Fin 5),Finset.sum_eq_single (4 : Fin 5)]
    · have he : ((M.submatrix (4 : Fin 6).succAbove Fin.succ).submatrix
            (4 : Fin 5).succAbove (4 : Fin 5).succAbove) = smallBlock M := by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      rw [he]
      change (-1:ℂ)^8*M 5 5*(smallBlock M).det=_
      norm_num
    · intro i _ hi
      have hz : (M.submatrix (4 : Fin 6).succAbove Fin.succ) i 4=0 := by
        fin_cases i
        · exact h5 0
        · exact h5 1
        · exact h5 2
        · exact h5 3
        · exact (hi rfl).elim
      rw [hz,mul_zero,zero_mul]
    · simp
  have hn5 : (M.submatrix (5 : Fin 6).succAbove Fin.succ).det =
        M 4 5*(smallBlock M).det := by
    rw [Matrix.det_succ_column _ (4 : Fin 5),Finset.sum_eq_single (4 : Fin 5)]
    · have he : ((M.submatrix (5 : Fin 6).succAbove Fin.succ).submatrix
            (4 : Fin 5).succAbove (4 : Fin 5).succAbove) = smallBlock M := by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      rw [he]
      change (-1:ℂ)^8*M 4 5*(smallBlock M).det=_
      norm_num
    · intro i _ hi
      have hz : (M.submatrix (5 : Fin 6).succAbove Fin.succ) i 4=0 := by
        fin_cases i
        · exact h5 0
        · exact h5 1
        · exact h5 2
        · exact h5 3
        · exact (hi rfl).elim
      rw [hz,mul_zero,zero_mul]
    · simp
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_six,show M 0 0=0 from h0 0,
    show M 1 0=0 from h0 1,show M 2 0=0 from h0 2,show M 3 0=0 from h0 3,hn4,hn5]
  norm_num
  ring

def mixMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,Complex.I,0,0; 0,0,1,Complex.I; 1,-Complex.I,0,0; 0,0,1,-Complex.I]

theorem mixMatrix_det : mixMatrix.det = 4 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  have d0 : (mixMatrix.submatrix Fin.succ (0:Fin 4).succAbove).det=2 := by
    rw [Matrix.det_fin_three]
    let I := Complex.I
    change 0*0*(-I)-0*0*1-1*(-I)*(-I)+1*0*0+I*(-I)*1-I*0*0=2
    linear_combination -2 * Complex.I_sq
  have d1 : (mixMatrix.submatrix Fin.succ (1:Fin 4).succAbove).det=2*Complex.I := by
    rw [Matrix.det_fin_three]
    let I := Complex.I
    change 0*0*(-I)-0*0*1-1*1*(-I)+1*0*0+I*1*1-I*0*0=2*I
    ring
  rw [d0,d1,show mixMatrix 0 0 = 1 from rfl,show mixMatrix 0 1 = Complex.I from rfl,
    show mixMatrix 0 2 = 0 from rfl,show mixMatrix 0 3 = 0 from rfl]
  norm_num
  linear_combination -2 * Complex.I_sq

private theorem leading_rows0 (i : Bool × Bool × Bool) (t : ℝ) (j : Fin 4) :
    atLeading (pack (mark i) t) j.castSucc.castSucc 0=0 := by
  obtain ⟨h1,h2⟩ := (freal_eq_zero_iff _).1 (zeros_at_marks i)
  fin_cases j
  · change (0:ℂ)*fOne (baseProj (pack (mark i) t))=0
    rw [zero_mul]
  · change (2:ℂ)*fTwo (baseProj (pack (mark i) t))=0
    rw [basePack,h2,mul_zero]
  · change (2:ℂ)*castStar (fOne (baseProj (pack (mark i) t)))=0
    simp [castStar,h1]
  · change (0:ℂ)*castStar (fTwo (baseProj (pack (mark i) t)))=0
    rw [zero_mul]

private theorem leading_rows5 (i : Bool × Bool × Bool) (t : ℝ) (j : Fin 4) :
    atLeading (pack (mark i) t) j.castSucc.castSucc 5=0 := by
  have h1 := rowBaseLast fOne_smooth (mark i) t
  have h2 := rowBaseLast fTwo_smooth (mark i) t
  have h3 := rowBaseLast (castStar_smooth.comp fOne_smooth) (mark i) t
  have h4 := rowBaseLast (castStar_smooth.comp fTwo_smooth) (mark i) t
  fin_cases j
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private theorem leadingLast (i : Bool × Bool × Bool) (t : ℝ) :
    atLeading (pack (mark i) t) 4 5 = deriv (uLast (mark i)) t ∧
    atLeading (pack (mark i) t) 5 5 = deriv (vLast (mark i)) t := by
  constructor
  · rw [(uLast_deriv (mark i) t).deriv]
    have h : Differentiable ℝ fun x : X5 => uLast (baseProj x) (paramProj x) :=
      (((ContinuousLinearMap.proj 4 : V →L[ℝ] ℂ).contDiff.comp (chart_smooth 0)).differentiable (by simp))
    exact rowTheta h (mark i) t _ (uLast_deriv (mark i) t)
  · rw [(vLast_deriv (mark i) t).deriv]
    have h : Differentiable ℝ fun x : X5 => vLast (baseProj x) (paramProj x) :=
      (((ContinuousLinearMap.proj 5 : V →L[ℝ] ℂ).contDiff.comp (chart_smooth 0)).differentiable (by simp))
    exact rowTheta h (mark i) t _ (vLast_deriv (mark i) t)

private theorem leadingBlock (i : Bool × Bool × Bool) (t : ℝ) :
    smallBlock (atLeading (pack (mark i) t)) = mixMatrix * Complex.ofRealHom.mapMatrix (jac i) := by
  ext j k
  let p := mark i
  let h : X4 := basis k
  have d1 := dF1_mark i h
  have d2 := dF2_mark i h
  have c1 := castStar_smooth.comp fOne_smooth
  have c2 := castStar_smooth.comp fTwo_smooth
  have dc1 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d1).deriv
  have dc2 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d2).deriv
  fin_cases j
  · change fderiv ℝ (fOne ∘ baseProj) (pack p t) (basis (𝕜 := ℝ) k.castSucc) = _
    rw [rowBase fOne_smooth,d1.deriv]
    fin_cases k <;> simp [h,basis,-Complex.ofReal_sin,mixMatrix,jac,Matrix.mul_apply,Fin.sum_univ_four,div_mul_eq_mul_div]; ring
  · change fderiv ℝ (fTwo ∘ baseProj) (pack p t) (basis (𝕜 := ℝ) k.castSucc) = _
    rw [rowBase fTwo_smooth,d2.deriv]
    fin_cases k <;> simp [h,basis,-Complex.ofReal_sin,mixMatrix,jac,Matrix.mul_apply,Fin.sum_univ_four]
  · change fderiv ℝ ((castStar ∘ fOne) ∘ baseProj) (pack p t) (basis (𝕜 := ℝ) k.castSucc) = _
    rw [rowBase c1]
    change deriv (⇑Complex.conjCLE.toContinuousLinearMap ∘ fun u => fOne (along p h u)) 0 = _
    rw [dc1]
    simp only [ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    fin_cases k <;> simp [h,basis,-Complex.ofReal_sin,mixMatrix,jac,Matrix.mul_apply,Fin.sum_univ_four,div_mul_eq_mul_div]; ring
  · change fderiv ℝ ((castStar ∘ fTwo) ∘ baseProj) (pack p t) (basis (𝕜 := ℝ) k.castSucc) = _
    rw [rowBase c2]
    change deriv (⇑Complex.conjCLE.toContinuousLinearMap ∘ fun u => fTwo (along p h u)) 0 = _
    rw [dc2]
    simp only [ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    fin_cases k <;> simp [h,basis,-Complex.ofReal_sin,mixMatrix,jac,Matrix.mul_apply,Fin.sum_univ_four]

theorem coeff2_mark (i : Bool × Bool × Bool) (t : ℝ) :
    coeff2 (pack (mark i) t) = 8*(sines (mark i):ℂ)^2 := by
  let M := atLeading (pack (mark i) t)
  change M.det/4=_
  rw [det_sparse6 M (leading_rows0 i t) (leading_rows5 i t),leadingBlock,Matrix.det_mul,
    mixMatrix_det,← Complex.ofRealHom.map_det,← fderiv_freal_matrix,
    LinearMap.det_toMatrix',det_freal_mark]
  obtain ⟨hu,hv⟩ := leadingLast i t
  change M 4 5 = _ at hu
  change M 5 5 = _ at hv
  have h4 : M 4 0 = uLast (mark i) t := by
    change (1:ℂ)*uLast (baseProj (pack (mark i) t)) (paramProj (pack (mark i) t))=_
    simp
  have h5 : M 5 0 = vLast (mark i) t := by
    change (1:ℂ)*vLast (baseProj (pack (mark i) t)) (paramProj (pack (mark i) t))=_
    simp
  rw [h4,h5,hu,hv,rotation_det]
  simp only [Complex.ofRealHom_eq_coe,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def packAng (z : K4 × ℝ) : X5 := pack z.1 z.2
def splitL (z : K4 × ℝ) := Lval z.1 z.2
def phi (s : ℝ) := pointRatio freal splitL (coeff0 ∘ packAng) (coeff1 ∘ packAng) (coeff2 ∘ packAng) s
def Ader (i : Bool × Bool × Bool) : K4 →L[ℝ] K4 := fderiv ℝ freal (mark i)

theorem packAng_cont : Continuous packAng := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [packAng,pack,Fin.snoc_last]
    exact continuous_snd
  · simp only [packAng,pack,Fin.snoc_castSucc]
    exact (continuous_apply j).comp continuous_fst

theorem packAng_inv (x : X5) : packAng (baseProj x,paramProj x)=x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact paramPack _ _
  · exact congrFun (basePack (baseProj x) (paramProj x)) j

theorem splitL_cont : Continuous splitL := by
  have hc : Continuous (quad ∘ chart 0 ∘ packAng) :=
    (quad_contDiff_real (n:=0)).continuous.comp ((chart_smooth 0).continuous.comp packAng_cont)
  have he : quad ∘ chart 0 ∘ packAng = splitL := by
    funext z
    simp only [Function.comp_def,packAng,chart,basePack,paramPack,splitL,quad_slots0]
  rwa [he] at hc

theorem integrate_pack (f : X5 → ℂ) :
    (∫ x in longBox,f x) = ∫ z in baseBox ×ˢ (univ : Set ℝ), f (packAng z) ∂(volumeOn fifthInterval) := by
  let e : X5 ≃ᵐ ℝ × K4 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) (Fin.last 4)
  have he (x : X5) : e x = (paramProj x,baseProj x) := by
    refine Prod.ext rfl ?_
    funext j
    change x ((Fin.last 4).succAbove j)=x j.castSucc
    rw [Fin.succAbove_last_apply]
  have hP : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ (Fin.last 4)
  have hb : e ⁻¹' (fifthInterval ×ˢ baseBox) = longBox := by
    ext x
    rw [mem_preimage,he]
    change (paramProj x ∈ fifthInterval ∧ baseProj x ∈ baseBox) ↔ x ∈ longBox
    constructor
    · rintro ⟨hl,hm⟩
      have hh (i : Fin 5) : x i ∈ fifthInterval := by
        refine Fin.lastCases hl (fun j => ⟨hm.1 j,hm.2 j⟩) i
      exact ⟨fun i => (hh i).1,fun i => (hh i).2⟩
    · intro h
      exact ⟨⟨h.1 4,h.2 4⟩,⟨fun i => h.1 i.castSucc,fun i => h.2 i.castSucc⟩⟩
  have hr := hP.restrict_preimage (s := fifthInterval ×ˢ baseBox) (measurableSet_Icc.prod measurableSet_Icc)
  rw [hb] at hr
  have hi := hr.integral_comp e.measurableEmbedding (fun z => f (packAng z.swap))
  simp only [he, Prod.swap_prod_mk,packAng_inv] at hi
  rw [hi,volumeOn_restrict baseBox measurableSet_Icc fifthInterval]
  exact setIntegral_prod_swap baseBox fifthInterval (fun z => f (packAng z))

theorem mark_interior' (i : Bool × Bool × Bool) : mark i ∈ interior baseBox := by
  rw [mem_interior_iff_mem_nhds]
  have h : ∀ᶠ p in 𝓝 (mark i), ∀ j, p j ∈ fifthInterval := by
    refine eventually_all.mpr fun j => ?_
    exact ((continuous_apply j).continuousAt.tendsto).eventually (Icc_mem_nhds
      (mark_interior i j).1 (mark_interior i j).2)
  exact h.mono (fun _ hp => ⟨fun i => (hp i).1,fun i => (hp i).2⟩)

theorem phi_integral (s : ℝ) :
    (∫ x in longBox,flux homZ 0 (Fin.cons s x)) =
      4*(∫ z in baseBox ×ˢ (univ : Set ℝ), phi s z ∂(volumeOn fifthInterval)) := by
  rw [integrate_pack]
  simp only [flux_eq_jForm,jForm_expansion,packAng,basePack,paramPack]
  rw [integral_const_mul]
  rfl

theorem phi_invariant (s : ℝ) (hs : 0≤s) :
    (∫ z in baseBox ×ˢ (univ : Set ℝ),phi s z ∂(volumeOn fifthInterval)) =
      ∫ z in baseBox ×ˢ (univ : Set ℝ),phi 0 z ∂(volumeOn fifthInterval) := by
  apply mul_left_cancel₀ (show (4:ℂ)≠0 by norm_num)
  rw [← phi_integral,← phi_integral]
  exact homZ_same_faces hs (fun _=>baseStart)

theorem Ader_det_ne (i : Bool × Bool × Bool) : (Ader i).det ≠ 0 := det_freal_mark_ne i

theorem limit_mark_point (i : Bool × Bool × Bool) (t : ℝ) :
    (∫ y : K4, ratioLimit (Ader i) splitL (coeff2 ∘ packAng) (mark i) (y,t)) =
      (3*(Real.pi:ℂ)^2/2)*(Lval (mark i) t)⁻¹ := by
  have hpos : 0 < (Lval (mark i) t).re := by linarith [Lval_re (mark i) t]
  have d : |(Ader i).det⁻¹| = 2/3 := by
    change |(LinearMap.det (fderiv ℝ freal (mark i)).toLinearMap)⁻¹|=_
    rw [det_freal_mark]
    rcases sines_mark i with h|h <;> rw [h] <;> norm_num
  have sq : (sines (mark i):ℂ)^2=(3/4:ℂ)^2 := by
    rw [← Complex.ofReal_pow,sines_sq_mark]; push_cast; rfl
  simp only [ratioLimit,Function.comp_def,packAng,coeff2_mark,splitL]
  have hh := integral_radial_complex (Ader i) (Ader_det_ne i) _ hpos (8*(sines (mark i):ℂ)^2)
  rw [← Lval_mark_real,d] at hh
  rw [hh,sq]
  push_cast
  rw [← Lval_mark_real]
  ring

theorem limit_mark_integrable (i : Bool × Bool × Bool) :
    Integrable (ratioLimit (Ader i) splitL (coeff2 ∘ packAng) (mark i)) (volumeOn fifthInterval) := by
  let A := Ader i
  have hA := Ader_det_ne i
  have hr : Integrable (fun y : K4 => 1/(1+sqSum (A y))^3) := by
    by_contra hn
    have hh := radial_linear_integral A hA 1 (by norm_num)
    rw [integral_undef hn] at hh
    have hne : A.det ≠ 0 := hA
    exact (ne_of_lt (by positivity : 0 < |A.det⁻¹| * (Real.pi^2/(2*1)))) hh
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict fifthInterval) :=
    ⟨by simp [fifthInterval,Real.volume_Icc]⟩
  have hn := (hr.const_mul (9/2:ℝ)).comp_fst ((volume : Measure ℝ).restrict fifthInterval)
  have hc : Continuous (ratioLimit (Ader i) splitL (coeff2 ∘ packAng) (mark i)) := by
    have he : Continuous (fun z : K4 × ℝ => (mark i,z.2)) := by fun_prop
    have hs : Continuous (fun z : K4 × ℝ => (sqSum (Ader i z.1):ℂ)) := by unfold sqSum; fun_prop
    exact ((coeff2_cont.comp packAng_cont).comp he).div (((splitL_cont.comp he).add hs).pow 3)
      (fun z => pow_ne_zero 3 (ratio_nonzero_of_re_ge_one (Lval_re (mark i) z.2) _ (sqSum_nonneg _)))
  refine hn.mono' hc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  refine ratio_dom (Lval_re (mark i) z.2) (sqSum_nonneg (A z.1)) le_rfl ?_
  change ‖coeff2 (pack (mark i) z.2)‖ ≤ _
  rw [coeff2_mark,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sines_sq_mark]
  norm_num

theorem limit_mark (i : Bool × Bool × Bool) :
    (∫ z, ratioLimit (Ader i) splitL (coeff2 ∘ packAng) (mark i) z ∂(volumeOn fifthInterval)) =
      (Real.pi:ℂ)^3 := by
  unfold volumeOn
  rw [integral_prod_symm _ (limit_mark_integrable i)]
  simp_rw [limit_mark_point]
  rw [integral_const_mul,fifthInterval,integral_invLval_mark i baseStart]
  unfold period
  push_cast
  ring

theorem integral_jForm : (∫ x in longBox, coeff0 x / Lval (baseProj x) (paramProj x)^3) =
    8*(Real.pi:ℂ)^3 := by
  have h := finite_localization (F:=freal) (L:=splitL) (P0:=coeff0 ∘ packAng)
      (P1:=coeff1 ∘ packAng) (P2:=coeff2 ∘ packAng) (K:=baseBox) (S:=fifthInterval)
    mark mark_inj mark_interior' zeros_at_marks
    (fun p hp he => (freal_eq_zero_iff p).mp he |>.elim (zeros_in_box hp)) Ader
    (fun i => (freal_smooth.differentiable (by simp) _).hasFDerivAt)
    Ader_det_ne freal_smooth.continuous splitL_cont
    (coeff0_cont.comp packAng_cont) (coeff1_cont.comp packAng_cont) (coeff2_cont.comp packAng_cont)
    (fun z => Lval_re z.1 z.2) isCompact_Icc isCompact_Icc
  simp only [limit_mark,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,
    nsmul_eq_mul] at h
  have h' := (h.congr' (Eventually.of_forall fun n => phi_invariant ((eps n)⁻¹^2) (sq_nonneg _)))
  have he := tendsto_nhds_unique tendsto_const_nhds h'
  rw [integrate_pack]
  simpa [phi,pointRatio,packAng,splitL] using he

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def x₀ (w : X5) := (Real.cos (w 0):ℂ)
def y₀ (w : X5) := (Real.cos (w 1):ℂ)
def a₀ (w : X5) := (Real.sin (w 0):ℂ)
def b₀ (w : X5) := (Real.sin (w 1):ℂ)
def u₀ (w : X5) := uPhase (baseProj w)
def v₀ (w : X5) := vPhase (baseProj w)
def r₀ (w : X5) := rPhase (paramProj w)
def z₀ (w : X5) := zPhase (paramProj w)

theorem u₀ne (w : X5) : u₀ w ≠ 0 := u_ne _
theorem v₀ne (w : X5) : v₀ w ≠ 0 := v_ne _
theorem r₀ne (w : X5) : r₀ w ≠ 0 := r_ne _
theorem z₀ne (w : X5) : z₀ w ≠ 0 := z_ne _

def cSec (x y u : ℂ) := 4*x^2-3+2*u*(x+y)*(4*y^2-3)
def Hc (x : ℂ) := 4*x^3-3*x
def secondSec (x y u v : ℂ) := v+2*(u*Hc y)+4*x*y-3

def rawM (x y a b u v z : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0, -a*(1+2*u*y), -b*2*u*(x+2*y), 2*u*y*(x+y), 0, 0;
    2*z*secondSec x y u v, -4*a*z*y, -b*z*(2*u*(12*y^2-3)+4*x), 2*u*z*Hc y,
      z*v, 2*z*secondSec x y u v;
    -4*cSec x y u, 2*a*(8*x+2*u*(4*y^2-3)), 2*b*(2*u*(4*y^2-3+8*y*(x+y))),
      2*(4*x^2-3), 2*cSec x y u, 0;
    0, -8*a*(x+y), -8*b*(x+y), 0, -4*(x+y)^2, -8*(x+y)^2;
    2*a*b, 2*x*b, 2*a*y, 0, 0, 0;
    z-2*(1+x*y), 2*a*y, 2*b*x, 0, 0, 2*z]

def raw (w : X5) := rawM (x₀ w) (y₀ w) (a₀ w) (b₀ w) (u₀ w) (v₀ w) (z₀ w)

def rowS (w : X5) : Fin 6 → ℂ :=
  ![1,z₀ w,u₀ w*v₀ w*z₀ w,v₀ w*z₀ w,r₀ w,Complex.I*r₀ w]

def colS : Fin 6 → ℂ := ![1,1,1,-Complex.I,-Complex.I,-Complex.I]

def und (f : X5 → ℂ) (w h : X5) := deriv (fun t => f (along w h t)) 0
def JD (w h : X5) (j : Fin 6) (f : X5 → ℂ) : Prop :=
  rowS w j*(und f w h+Complex.I*(h 4:ℂ)*rho j*f w) =
    raw w j 1*(h 0:ℂ)+raw w j 2*(h 1:ℂ)+Complex.I*
      (raw w j 3*(h 2:ℂ)+raw w j 4*(h 3:ℂ)+raw w j 5*(h 4:ℂ))

theorem coordD (w h : X5) (k : Fin 5) : HasDerivAt (fun t => along w h t k) (h k) 0 := by
  simpa [along] using (((hasDerivAt_id (0:ℝ)).mul_const (h k)).const_add (w k))

theorem xD (w h : X5) : HasDerivAt (fun t => x₀ (along w h t)) (-a₀ w*(h 0:ℂ)) 0 := by
  apply (((Real.hasDerivAt_cos (w 0)).scomp_of_eq 0 (coordD w h 0) (by simp [along]))).ofReal_comp.congr_deriv
  simp [a₀,smul_eq_mul,mul_comm]

theorem yD (w h : X5) : HasDerivAt (fun t => y₀ (along w h t)) (-b₀ w*(h 1:ℂ)) 0 := by
  apply (((Real.hasDerivAt_cos (w 1)).scomp_of_eq 0 (coordD w h 1) (by simp [along]))).ofReal_comp.congr_deriv
  simp [b₀,smul_eq_mul,mul_comm]

theorem aD (w h : X5) : HasDerivAt (fun t => a₀ (along w h t)) (x₀ w*(h 0:ℂ)) 0 := by
  apply (((Real.hasDerivAt_sin (w 0)).scomp_of_eq 0 (coordD w h 0) (by simp [along]))).ofReal_comp.congr_deriv
  simp [x₀,smul_eq_mul,mul_comm]

theorem bD (w h : X5) : HasDerivAt (fun t => b₀ (along w h t)) (y₀ w*(h 1:ℂ)) 0 := by
  apply (((Real.hasDerivAt_sin (w 1)).scomp_of_eq 0 (coordD w h 1) (by simp [along]))).ofReal_comp.congr_deriv
  simp [y₀,smul_eq_mul,mul_comm]

theorem uD (w h : X5) : HasDerivAt (fun t => u₀ (along w h t)) ((h 2:ℂ)*Complex.I*u₀ w) 0 := by
  have hh := ((wave_derivative 1 (w 2)).scomp_of_eq 0 (coordD w h 2) (by simp [along]))
  apply (hh.const_mul (1/2:ℂ)).congr_deriv
  change _=(h 2:ℂ)*Complex.I*((1/2:ℂ)*wave 1 (w 2))
  norm_num [Complex.real_smul]
  ring

theorem vD (w h : X5) : HasDerivAt (fun t => v₀ (along w h t)) ((h 3:ℂ)*Complex.I*v₀ w) 0 := by
  apply ((wave_derivative 1 (w 3)).scomp_of_eq 0 (coordD w h 3) (by simp [along])).congr_deriv
  change _=(h 3:ℂ)*Complex.I*wave 1 (w 3)
  norm_num [Complex.real_smul]
  ring

theorem rD (w h : X5) : HasDerivAt (fun t => r₀ (along w h t)) ((h 4:ℂ)*Complex.I*r₀ w) 0 := by
  apply ((rPhase_deriv (w 4)).scomp_of_eq 0 (coordD w h 4) (by simp [along])).congr_deriv
  change _=(h 4:ℂ)*Complex.I*rPhase (w 4)
  simp [Complex.real_smul,mul_assoc]

theorem zD (w h : X5) : HasDerivAt (fun t => z₀ (along w h t)) (2*(h 4:ℂ)*Complex.I*z₀ w) 0 := by
  apply ((zPhase_deriv (w 4)).scomp_of_eq 0 (coordD w h 4) (by simp [along])).congr_deriv
  change _=2*(h 4:ℂ)*Complex.I*zPhase (w 4)
  rw [Complex.real_smul]
  ring

theorem yHD (w h : X5) : HasDerivAt (fun t => Hc (y₀ (along w h t)))
    ((12*(y₀ w)^2-3)*(-b₀ w*(h 1:ℂ))) 0 := by
  apply ((((yD w h).pow 3).const_mul 4).sub ((yD w h).const_mul 3)).congr_deriv
  rw [along_zero]
  norm_num
  ring

theorem Hc_y (w : X5) : Hc (y₀ w)=(H (yCos (baseProj w)):ℂ) := by
  unfold H Hc
  push_cast
  rfl

theorem chart0A (w : X5) :
    chart 0 w 0 = x₀ w+2*u₀ w*y₀ w*(x₀ w+y₀ w) := rfl
theorem chart0B (w : X5) :
    chart 0 w 1 = secondSec (x₀ w) (y₀ w) (u₀ w) (v₀ w) := by rw [secondSec,Hc_y]; rfl
theorem chart0C (w : X5) :
    chart 0 w 2 = -2*cSec (x₀ w) (y₀ w) (u₀ w)/(u₀ w*v₀ w*z₀ w) := by
  change gOne (baseProj w) (paramProj w)+((0:ℝ):ℂ)*castStar (fOne (baseProj w))=_
  rw [Complex.ofReal_zero,zero_mul,add_zero]
  rfl
theorem chart0D (w : X5) :
    chart 0 w 3 = 4*(x₀ w+y₀ w)^2/(v₀ w*z₀ w)-1 := by
  change gTwo (baseProj w) (paramProj w)+((0:ℝ):ℂ)*castStar (fTwo (baseProj w))=_
  rw [Complex.ofReal_zero,zero_mul,add_zero]
  rfl
theorem chart0E (w : X5) :
    chart 0 w 4 = 2*(a₀ w*b₀ w)/r₀ w := by
  change 2*(sines (baseProj w):ℂ)/r₀ w=_
  rw [sines,Complex.ofReal_mul]
  rfl
theorem chart0F (w : X5) :
    chart 0 w 5 = (z₀ w-2*(1+x₀ w*y₀ w))/(Complex.I*r₀ w) := rfl

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

private theorem JD0 (w h : X5) : JD w h 0 (fun y => chart 0 y 0) := by
  have H := (xD w h).add ((((uD w h).const_mul 2).mul (yD w h)).mul ((xD w h).add (yD w h)))
  unfold JD und
  simp_rw [chart0A]
  erw [H.deriv]
  simp [rowS,raw,rawM,rho,along_zero]
  ring

private theorem JD1 (w h : X5) : JD w h 1 (fun y => chart 0 y 1) := by
  have H := (((vD w h).add (((uD w h).mul (yHD w h)).const_mul 2)).add
    (((xD w h).const_mul 4).mul (yD w h))).sub_const 3
  unfold JD und
  simp_rw [chart0B,secondSec]
  erw [H.deriv]
  simp [rowS,raw,rawM,rho,along_zero,secondSec]
  ring

private theorem JD2 (w h : X5) : JD w h 2 (fun y => chart 0 y 2) := by
  have C := ((((xD w h).pow 2).const_mul 4).sub_const 3).add
    ((((uD w h).const_mul 2).mul ((xD w h).add (yD w h))).mul
      ((((yD w h).pow 2).const_mul 4).sub_const 3))
  have H := (C.const_mul (-2)).div (((uD w h).mul (vD w h)).mul (zD w h))
    (by simp only [Pi.mul_apply,along_zero];exact mul_ne_zero (mul_ne_zero (u₀ne w) (v₀ne w)) (z₀ne w))
  unfold JD und
  simp_rw [chart0C,cSec]
  erw [H.deriv]
  simp [rowS,raw,rawM,rho,along_zero,cSec]
  field_simp [u₀ne w,v₀ne w,z₀ne w]
  ring

private theorem JD3 (w h : X5) : JD w h 3 (fun y => chart 0 y 3) := by
  have H := (((((xD w h).add (yD w h)).pow 2).const_mul 4).div
    ((vD w h).mul (zD w h)) (by simp only [Pi.mul_apply,along_zero];exact mul_ne_zero (v₀ne w) (z₀ne w))).sub_const 1
  unfold JD und
  simp_rw [chart0D]
  erw [H.deriv]
  simp [rowS,raw,rawM,rho,along_zero]
  field_simp [v₀ne w,z₀ne w]
  ring

private theorem JD4 (w h : X5) : JD w h 4 (fun y => chart 0 y 4) := by
  have H := (((aD w h).mul (bD w h)).const_mul 2).div (rD w h)
    (by rw [along_zero];exact r₀ne w)
  unfold JD und
  simp_rw [chart0E]
  erw [H.deriv]
  simp [rowS,raw,rawM,rho,along_zero]
  field_simp [r₀ne w]
  ring

private theorem JD5 (w h : X5) : JD w h 5 (fun y => chart 0 y 5) := by
  have H := ((zD w h).sub ((((xD w h).mul (yD w h)).const_add 1).const_mul 2)).div
    ((rD w h).const_mul Complex.I) (by rw [along_zero];exact mul_ne_zero Complex.I_ne_zero (r₀ne w))
  unfold JD und
  simp_rw [chart0F]
  erw [H.deriv]
  simp [rowS,raw,rawM,rho,along_zero]
  field_simp [r₀ne w,Complex.I_ne_zero]
  ring

theorem chartD (w h : X5) (j : Fin 6) :
    rowS w j*(fderiv ℝ (fun y => chart 0 y j) w h+Complex.I*(h 4:ℂ)*rho j*chart 0 w j) =
    raw w j 1*(h 0:ℂ)+raw w j 2*(h 1:ℂ)+Complex.I*
      (raw w j 3*(h 2:ℂ)+raw w j 4*(h 3:ℂ)+raw w j 5*(h 4:ℂ)) := by
  have hc : ContDiff ℝ ⊤ (fun y => chart 0 y j) :=
    (ContinuousLinearMap.proj j : V →L[ℝ] ℂ).contDiff.comp (chart_smooth 0)
  rw [← path_deriv_eq (hc.differentiable (by simp) w)]
  change JD w h j (fun y => chart 0 y j)
  fin_cases j
  · exact JD0 w h
  · exact JD1 w h
  · exact JD2 w h
  · exact JD3 w h
  · exact JD4 w h
  · exact JD5 w h

theorem chartR (w : X5) (j : Fin 6) : rowS w j*(rho j*chart 0 w j) = raw w j 0 := by
  fin_cases j
  · change 1*((0:ℂ)*chart 0 w 0)=0
    rw [zero_mul,mul_zero]
  · change z₀ w*(2*chart 0 w 1)=2*z₀ w*secondSec (x₀ w) (y₀ w) (u₀ w) (v₀ w)
    rw [chart0B]; ring
  · change u₀ w*v₀ w*z₀ w*(2*chart 0 w 2) = -4*cSec (x₀ w) (y₀ w) (u₀ w)
    rw [chart0C]
    field_simp [u₀ne w,v₀ne w,z₀ne w]
    ring
  · change v₀ w*z₀ w*((0:ℂ)*chart 0 w 3)=0
    rw [zero_mul,mul_zero]
  · change r₀ w*(1*chart 0 w 4)=2*a₀ w*b₀ w
    rw [chart0E]
    field_simp [r₀ne w]
  · change Complex.I*r₀ w*(1*chart 0 w 5)=z₀ w-2*(1+x₀ w*y₀ w)
    rw [chart0F]
    field_simp [r₀ne w,Complex.I_ne_zero]

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def shear (M : Matrix (Fin 6) (Fin 6) ℂ) :=
  M.updateCol 5 fun j => M j 5+Complex.I • M j 0

theorem det_shear (M : Matrix (Fin 6) (Fin 6) ℂ) : (shear M).det=M.det :=
  Matrix.det_updateCol_add_smul_self M (by decide : (5:Fin 6)≠0) Complex.I

private theorem i_mul_right (a b : ℂ) (h : a=Complex.I*b) : a*(-Complex.I)=b := by
  rw [h]
  linear_combination -b*Complex.I_sq

theorem raw_eq (w : X5) :
    raw w = Matrix.diagonal (rowS w) * shear (chartMat 0 w) * Matrix.diagonal colS := by
  ext j k
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  unfold shear
  symm
  let f : X5 → ℂ := fun y => chart 0 y j
  fin_cases k
  · change rowS w j*(rho j*chart 0 w j)*1=_
    rw [mul_one]
    exact chartR w j
  · change rowS w j*(fderiv ℝ f w (basis (𝕜 := ℝ) 0))*1=_
    rw [mul_one]
    simpa [basis,Pi.single_apply] using chartD w (basis (𝕜 := ℝ) 0) j
  · change rowS w j*(fderiv ℝ f w (basis (𝕜 := ℝ) 1))*1=_
    rw [mul_one]
    simpa [basis,Pi.single_apply] using chartD w (basis (𝕜 := ℝ) 1) j
  · change rowS w j*(fderiv ℝ f w (basis (𝕜 := ℝ) 2))*(-Complex.I)=_
    apply i_mul_right
    simpa [basis,Pi.single_apply] using chartD w (basis (𝕜 := ℝ) 2) j
  · change rowS w j*(fderiv ℝ f w (basis (𝕜 := ℝ) 3))*(-Complex.I)=_
    apply i_mul_right
    simpa [basis,Pi.single_apply] using chartD w (basis (𝕜 := ℝ) 3) j
  · change rowS w j*(fderiv ℝ f w (basis (𝕜 := ℝ) 4)+Complex.I*(rho j*chart 0 w j))*(-Complex.I)=_
    apply i_mul_right
    simpa [basis,Pi.single_apply,mul_assoc] using chartD w (basis (𝕜 := ℝ) 4) j

theorem raw_det (w : X5) :
    (raw w).det = -4*u₀ w*v₀ w^2*z₀ w^4*coeff0 w := by
  rw [raw_eq,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,det_shear,
    Fin.prod_univ_six,Fin.prod_univ_six]
  change 1*z₀ w*(u₀ w*v₀ w*z₀ w)*(v₀ w*z₀ w)*r₀ w*(Complex.I*r₀ w)*(chartMat 0 w).det*
    (1*1*1*(-Complex.I)*(-Complex.I)*(-Complex.I))=_
  have h : z₀ w=r₀ w^2 := rfl
  have hc : 1*1*1*(-Complex.I)*(-Complex.I)*(-Complex.I)=Complex.I := by
    linear_combination -Complex.I*Complex.I_sq
  rw [hc,h,coeff0]
  linear_combination u₀ w*v₀ w^2*r₀ w^8*(chartMat 0 w).det*Complex.I_sq

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

private def small3 (M : Matrix (Fin 6) (Fin 6) ℂ) (a b c : Fin 6) : ℂ :=
  (M.submatrix ![a,b,c] ![0,1,2]).det

private theorem expand3 (M : Matrix (Fin 6) (Fin 6) ℂ) (a b c : Fin 6) : small3 M a b c =
    M a 0*M b 1*M c 2-M a 0*M b 2*M c 1-M a 1*M b 0*M c 2+
    M a 1*M b 2*M c 0+M a 2*M b 0*M c 1-M a 2*M b 1*M c 0 := by
  rw [small3,Matrix.det_fin_three]
  rfl

private def small4 (M : Matrix (Fin 6) (Fin 6) ℂ) (a b c d : Fin 6) : ℂ :=
  (M.submatrix ![a,b,c,d] ![0,1,2,3]).det

private theorem expand4 (M : Matrix (Fin 6) (Fin 6) ℂ) (a b c d : Fin 6) : small4 M a b c d =
    (-1)^3*M a 3*small3 M b c d+
    (-1)^4*M b 3*small3 M a c d+
    (-1)^5*M c 3*small3 M a b d+
    (-1)^6*M d 3*small3 M a b c := by
  rw [small4,Matrix.det_succ_column _ (3:Fin 4),Fin.sum_univ_four]
  have h0 : (M.submatrix ![a,b,c,d] ![0,1,2,3]).submatrix (0:Fin 4).succAbove (3:Fin 4).succAbove =
      (M.submatrix ![b,c,d] ![0,1,2]) := by
    ext p q
    fin_cases p <;> fin_cases q <;> rfl
  have h1 : (M.submatrix ![a,b,c,d] ![0,1,2,3]).submatrix (1:Fin 4).succAbove (3:Fin 4).succAbove =
      (M.submatrix ![a,c,d] ![0,1,2]) := by
    ext p q
    fin_cases p <;> fin_cases q <;> rfl
  have h2 : (M.submatrix ![a,b,c,d] ![0,1,2,3]).submatrix (2:Fin 4).succAbove (3:Fin 4).succAbove =
      (M.submatrix ![a,b,d] ![0,1,2]) := by
    ext p q
    fin_cases p <;> fin_cases q <;> rfl
  have h3 : (M.submatrix ![a,b,c,d] ![0,1,2,3]).submatrix (3:Fin 4).succAbove (3:Fin 4).succAbove =
      (M.submatrix ![a,b,c] ![0,1,2]) := by
    ext p q
    fin_cases p <;> fin_cases q <;> rfl
  rw [h0,h1,h2,h3]
  rfl

private def small5 (M : Matrix (Fin 6) (Fin 6) ℂ) (a b c d e : Fin 6) : ℂ :=
  (M.submatrix ![a,b,c,d,e] ![0,1,2,3,4]).det

private theorem expand5 (M : Matrix (Fin 6) (Fin 6) ℂ) (a b c d e : Fin 6) : small5 M a b c d e =
    (-1)^4*M a 4*small4 M b c d e+
    (-1)^5*M b 4*small4 M a c d e+
    (-1)^6*M c 4*small4 M a b d e+
    (-1)^7*M d 4*small4 M a b c e+
    (-1)^8*M e 4*small4 M a b c d := by
  rw [small5,Matrix.det_succ_column _ (4:Fin 5),Fin.sum_univ_five]
  have h0 : (M.submatrix ![a,b,c,d,e] ![0,1,2,3,4]).submatrix (0:Fin 5).succAbove (4:Fin 5).succAbove =
      (M.submatrix ![b,c,d,e] ![0,1,2,3]) := by
    ext p q
    fin_cases p <;> fin_cases q <;> rfl
  have h1 : (M.submatrix ![a,b,c,d,e] ![0,1,2,3,4]).submatrix (1:Fin 5).succAbove (4:Fin 5).succAbove =
      (M.submatrix ![a,c,d,e] ![0,1,2,3]) := by
    ext p q
    fin_cases p <;> fin_cases q <;> rfl
  have h2 : (M.submatrix ![a,b,c,d,e] ![0,1,2,3,4]).submatrix (2:Fin 5).succAbove (4:Fin 5).succAbove =
      (M.submatrix ![a,b,d,e] ![0,1,2,3]) := by
    ext p q
    fin_cases p <;> fin_cases q <;> rfl
  have h3 : (M.submatrix ![a,b,c,d,e] ![0,1,2,3,4]).submatrix (3:Fin 5).succAbove (4:Fin 5).succAbove =
      (M.submatrix ![a,b,c,e] ![0,1,2,3]) := by
    ext p q
    fin_cases p <;> fin_cases q <;> rfl
  have h4 : (M.submatrix ![a,b,c,d,e] ![0,1,2,3,4]).submatrix (4:Fin 5).succAbove (4:Fin 5).succAbove =
      (M.submatrix ![a,b,c,d] ![0,1,2,3]) := by
    ext p q
    fin_cases p <;> fin_cases q <;> rfl
  rw [h0,h1,h2,h3,h4]
  rfl

private theorem expand6 (M : Matrix (Fin 6) (Fin 6) ℂ) : M.det =
    (-1)^5*M 0 5*small5 M 1 2 3 4 5+
    (-1)^6*M 1 5*small5 M 0 2 3 4 5+
    (-1)^7*M 2 5*small5 M 0 1 3 4 5+
    (-1)^8*M 3 5*small5 M 0 1 2 4 5+
    (-1)^9*M 4 5*small5 M 0 1 2 3 5+
    (-1)^10*M 5 5*small5 M 0 1 2 3 4 := by
  rw [Matrix.det_succ_column _ (5:Fin 6),Fin.sum_univ_six]
  have h0 : M.submatrix (0:Fin 6).succAbove (5:Fin 6).succAbove =
      (M.submatrix ![1,2,3,4,5] ![0,1,2,3,4]) := by
    ext p q
    fin_cases p <;> fin_cases q <;> rfl
  have h1 : M.submatrix (1:Fin 6).succAbove (5:Fin 6).succAbove =
      (M.submatrix ![0,2,3,4,5] ![0,1,2,3,4]) := by
    ext p q
    fin_cases p <;> fin_cases q <;> rfl
  have h2 : M.submatrix (2:Fin 6).succAbove (5:Fin 6).succAbove =
      (M.submatrix ![0,1,3,4,5] ![0,1,2,3,4]) := by
    ext p q
    fin_cases p <;> fin_cases q <;> rfl
  have h3 : M.submatrix (3:Fin 6).succAbove (5:Fin 6).succAbove =
      (M.submatrix ![0,1,2,4,5] ![0,1,2,3,4]) := by
    ext p q
    fin_cases p <;> fin_cases q <;> rfl
  have h4 : M.submatrix (4:Fin 6).succAbove (5:Fin 6).succAbove =
      (M.submatrix ![0,1,2,3,5] ![0,1,2,3,4]) := by
    ext p q
    fin_cases p <;> fin_cases q <;> rfl
  have h5 : M.submatrix (5:Fin 6).succAbove (5:Fin 6).succAbove =
      (M.submatrix ![0,1,2,3,4] ![0,1,2,3,4]) := by
    ext p q
    fin_cases p <;> fin_cases q <;> rfl
  rw [h0,h1,h2,h3,h4,h5]
  rfl

private def rawP22 (x y u v z : ℂ) : ℂ :=
  8*(x + y)*(-32*u^2*v*x^3*y^3 + 24*u^2*v*x^3*y - 32*u^2*v*x^2*y^4 - 32*u^2*v*x^2*y^2*z +
    24*u^2*v*x^2*y^2 + 32*u^2*v*x*y^5 - 64*u^2*v*x*y^3*z - 24*u^2*v*x*y^3 + 32*u^2*v*y^6 -
    32*u^2*v*y^4*z - 24*u^2*v*y^4 - 16*u*v*x^4*y - 8*u*v*x^3*z + 16*u*v*x^2*y^3 + 8*u*v*x^2*y*z
    + 12*u*v*x^2*y + 16*u*v*x*y^2*z + 6*u*v*x*z - 12*u*v*y^3 + 6*u*v*y*z + 128*u*x^4*y^3 -
    48*u*x^4*y + 128*u*x^3*y^4 + 80*u*x^3*y^2*z - 48*u*x^3*y^2 - 12*u*x^3*z + 48*u*x^2*y^3*z -
    48*u*x^2*y^3 + 36*u*x^2*y*z - 48*u*x*y^4 - 12*u*x*y^2*z + 9*u*x*z - 12*u*y^3*z - 9*u*y*z +
    4*v*x^2*z - 3*v*z + 16*x^5*y + 16*x^4*y^2 + 8*x^4*z - 12*x^4 + 8*x^3*y*z - 24*x^3*y -
    12*x^2*y^2 - 6*x^2*z + 9*x^2 - 6*x*y*z + 9*x*y)

private def rawP20 (x y u v z : ℂ) : ℂ :=
  4*y*(x + y)^2*(64*u^2*v*x*y^5 - 64*u^2*v*x*y^3*z - 112*u^2*v*x*y^3 + 48*u^2*v*x*y*z +
    48*u^2*v*x*y + 64*u^2*v*y^6 - 64*u^2*v*y^4*z - 112*u^2*v*y^4 + 48*u^2*v*y^2*z + 48*u^2*v*y^2
    + 32*u*v*x^2*y^3 - 32*u*v*x^2*y + 32*u*v*x*y^2*z - 24*u*v*y^3 + 24*u*v*y*z + 24*u*v*y +
    192*u*x^3*y^4 - 144*u*x^3*y^2 + 96*u*x^2*y^3*z + 192*u*x^2*y^3 - 72*u*x^2*y*z - 144*u*x^2*y
    - 48*u*x*y^4 + 36*u*x*y^2 - 24*u*y^3*z - 48*u*y^3 + 18*u*y*z + 36*u*y + 8*v*x^2*z - 6*v*z +
    32*x^4*y^2 + 16*x^3*y*z + 8*x^3*y - 24*x^2*y^2 - 12*x^2*z - 24*x^2 - 12*x*y*z - 6*x*y + 9*z
    + 18)

private def rawP02 (x y u v z : ℂ) : ℂ :=
  8*u*x*(x + y)^2*(-32*u*v*x^3*y^3 + 24*u*v*x^3*y - 32*u*v*x^2*y^4 - 32*u*v*x^2*y^2*z +
    24*u*v*x^2*y^2 - 32*u*v*x*y^3*z + 32*u*v*x*y^3 - 24*u*v*x*y*z - 24*u*v*x*y + 32*u*v*y^4 -
    24*u*v*y^2*z - 24*u*v*y^2 - 16*v*x^4*y - 8*v*x^3*z + 8*v*x^2*y*z + 28*v*x^2*y + 6*v*x*z -
    6*v*y*z - 12*v*y + 32*x^4*y^3 + 24*x^4*y + 16*x^3*y^2*z + 32*x^3*y^2 + 12*x^3*z + 24*x^3 -
    24*x^2*y^3 - 18*x^2*y - 12*x*y^2*z - 24*x*y^2 - 9*x*z - 18*x)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
def originalP (x y u v z : ℂ) : ℂ :=
  256*u^2*v*x^5*y^4*z - 192*u^2*v*x^5*y^2*z + 768*u^2*v*x^4*y^5*z - 384*u^2*v*x^4*y^3*z -
    192*u^2*v*x^4*y*z + 768*u^2*v*x^3*y^6*z - 640*u^2*v*x^3*y^2*z + 256*u^2*v*x^2*y^7*z +
    384*u^2*v*x^2*y^5*z - 768*u^2*v*x^2*y^3*z + 192*u^2*v*x*y^6*z - 384*u^2*v*x*y^4*z -
    64*u^2*v*y^5*z - 64*u*v*x^5*y^3*z - 64*u*v*x^5*y*z - 128*u*v*x^4*y^4*z - 160*u*v*x^4*y^2*z -
    64*u*v*x^4*z - 64*u*v*x^3*y^5*z - 80*u*v*x^3*y^3*z - 48*u*v*x^3*y*z + 64*u*v*x^2*y^4*z +
    144*u*v*x^2*y^2*z + 48*u*v*x^2*z + 48*u*v*x*y^5*z + 176*u*v*x*y^3*z + 96*u*v*x*y*z +
    48*u*v*y^4*z + 48*u*v*y^2*z - 768*u*x^7*y^3 + 576*u*x^7*y + 128*u*x^6*y^4*z - 2560*u*x^6*y^4
    - 416*u*x^6*y^2*z + 1792*u*x^6*y^2 + 192*u*x^6*z + 192*u*x^6 - 3072*u*x^5*y^5 -
    192*u*x^5*y^3*z + 2880*u*x^5*y^3 - 144*u*x^5*y - 128*u*x^4*y^6*z - 1536*u*x^4*y^6 +
    64*u*x^4*y^4*z + 3840*u*x^4*y^4 + 328*u*x^4*y^2*z - 1632*u*x^4*y^2 - 240*u*x^4*z - 144*u*x^4
    - 256*u*x^3*y^7 - 64*u*x^3*y^5*z + 3520*u*x^3*y^5 + 256*u*x^3*y^3*z - 2304*u*x^3*y^3 +
    48*u*x^3*y*z - 288*u*x^3*y + 96*u*x^2*y^6*z + 1536*u*x^2*y^6 - 264*u*x^2*y^4*z -
    1440*u*x^2*y^4 + 192*u*x^2*y^2*z + 72*u*x^2*z + 192*u*x*y^7 - 624*u*x*y^5 - 48*u*x*y^3*z +
    288*u*x*y^3 - 192*u*y^6 + 48*u*y^4*z + 144*u*y^4 - 72*u*y^2*z - 32*v*x^6*y*z -
    32*v*x^5*y^2*z - 32*v*x^5*z + 24*v*x^4*y*z + 56*v*x^3*y^2*z + 56*v*x^3*z + 32*v*x^2*y*z -
    24*v*x*y^2*z - 24*v*x*z - 24*v*y*z - 128*x^8*y - 384*x^7*y^2 - 64*x^7*z + 96*x^7 -
    384*x^6*y^3 - 80*x^6*y*z + 512*x^6*y - 128*x^5*y^4 + 32*x^5*y^2*z + 960*x^5*y^2 + 112*x^5*z
    - 168*x^5 + 48*x^4*y^3*z + 768*x^4*y^3 + 140*x^4*y*z - 600*x^4*y + 224*x^3*y^4 -
    56*x^3*y^2*z - 792*x^3*y^2 - 48*x^3*z + 72*x^3 - 84*x^2*y^3*z - 456*x^2*y^3 - 60*x^2*y*z +
    216*x^2*y - 96*x*y^4 + 24*x*y^2*z + 216*x*y^2 + 36*y^3*z + 72*y^3


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem raw_expand (x y a b u v z : ℂ) :
    (rawM x y a b u v z).det =
      -8*z*(a^2*b^2*rawP22 x y u v z + a^2*rawP20 x y u v z + b^2*rawP02 x y u v z) := by
  let M := rawM x y a b u v z
  have h05 : M 0 5 = 0 := rfl
  have h25 : M 2 5 = 0 := rfl
  have h45 : M 4 5 = 0 := rfl
  have h04 : M 0 4 = 0 := rfl
  have h44 : M 4 4 = 0 := rfl
  have h54 : M 5 4 = 0 := rfl
  have h33 : M 3 3 = 0 := rfl
  have h43 : M 4 3 = 0 := rfl
  have h53 : M 5 3 = 0 := rfl
  change M.det = _
  rw [expand6]
  simp only [h05,h25,h45,mul_zero,zero_mul,zero_add,add_zero]
  simp only [expand5,h04,h44,h54,mul_zero,zero_mul,zero_add,add_zero]
  simp only [expand4,h33,h43,h53,mul_zero,zero_mul,add_zero]
  simp only [expand3]
  simp [M,rawM,cSec,secondSec,Hc,rawP22,rawP20,rawP02]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem raw_sine_expand (x y a b u v z : ℂ) (ha : a^2=1-x^2) (hb : b^2=1-y^2) :
    (rawM x y a b u v z).det = -8*z*(originalP x y u v z) := by
  rw [raw_expand,ha,hb]
  unfold rawP22 rawP20 rawP02 originalP
  ring

theorem a₀_sq (w : X5) : a₀ w^2=1-x₀ w^2 := by
  have h : Real.sin (w 0)^2=1-Real.cos (w 0)^2 := by linarith [Real.sin_sq_add_cos_sq (w 0)]
  unfold a₀ x₀
  exact_mod_cast h

theorem b₀_sq (w : X5) : b₀ w^2=1-y₀ w^2 := by
  have h : Real.sin (w 1)^2=1-Real.cos (w 1)^2 := by linarith [Real.sin_sq_add_cos_sq (w 1)]
  unfold b₀ y₀
  exact_mod_cast h

theorem coeff0_formula (w : X5) :
    coeff0 w = 2*originalP (x₀ w) (y₀ w) (u₀ w) (v₀ w) (z₀ w)/(u₀ w*v₀ w^2*z₀ w^3) := by
  have he := raw_det w
  unfold raw at he
  rw [raw_sine_expand _ _ _ _ _ _ _ (a₀_sq w) (b₀_sq w)] at he
  apply (eq_div_iff (by exact mul_ne_zero (mul_ne_zero (u₀ne w) (pow_ne_zero _ (v₀ne w))) (pow_ne_zero _ (z₀ne w)))).mpr
  apply mul_left_cancel₀ (z₀ne w)
  linear_combination he/4

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def slide (i : Fin 5) (d : ℝ) (x : X5) := x+d • basis (𝕜 := ℝ) i

theorem slide_cont (i : Fin 5) (d : ℝ) : Continuous (slide i d) := by unfold slide; fun_prop

theorem slide_self (i : Fin 5) (d : ℝ) (x : X5) : slide i d x i = x i + d := by
  simp [slide]

theorem slide_ne {j i : Fin 5} (h : j ≠ i) (d : ℝ) (x : X5) : slide i d x j = x j := by
  simp [slide,basis_apply_ne h]

theorem slide_integral (i : Fin 5) (d : ℝ) {f : X5 → ℂ} (hc : Continuous f)
    (hp : ∀ x, f (slide i period x) = f x) :
    (∫ x in longBox, f (slide i d x)) = ∫ x in longBox, f x := by
  let e : X5 ≃ᵐ ℝ × K4 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) i
  have he (x : X5) : e x = (x i,fun k => x (i.succAbove k)) := rfl
  have hP : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ i
  have hb : e ⁻¹' (fifthInterval ×ˢ baseBox) = longBox := by
    ext x
    rw [mem_preimage,he]
    change (x i ∈ fifthInterval ∧ (fun k => x (i.succAbove k)) ∈ baseBox) ↔ x ∈ longBox
    constructor
    · rintro ⟨hl,hm⟩
      have hh : ∀ j, x j ∈ fifthInterval :=
        (i.forall_iff_succAbove).mpr ⟨hl,fun j => ⟨hm.1 j,hm.2 j⟩⟩
      exact ⟨fun j => (hh j).1,fun j => (hh j).2⟩
    · intro h
      exact ⟨⟨h.1 i,h.2 i⟩,⟨fun j => h.1 (i.succAbove j),fun j => h.2 (i.succAbove j)⟩⟩
  have hr := hP.restrict_preimage (s := fifthInterval ×ˢ baseBox) (measurableSet_Icc.prod measurableSet_Icc)
  rw [hb] at hr
  have split (g : X5 → ℂ) (hg : Continuous g) :
      (∫ x in longBox,g x) = ∫ y in baseBox, ∫ t in fifthInterval,g (e.symm (t,y)) := by
    have hg' : Integrable g (volume.restrict longBox) := hg.continuousOn.integrableOn_compact isCompact_Icc
    have hh := hr.integral_comp e.measurableEmbedding (g ∘ e.symm)
    have hI := (hr.integrable_comp_emb e.measurableEmbedding (g:=g ∘ e.symm)).mp
      (by simpa only [Function.comp_def,MeasurableEquiv.symm_apply_apply] using hg')
    simp only [Function.comp_def,MeasurableEquiv.symm_apply_apply] at hh
    rw [hh]
    have hV : (volume : Measure (ℝ × K4)).restrict (fifthInterval ×ˢ baseBox) =
        (volume.restrict fifthInterval).prod (volume.restrict baseBox) :=
      (Measure.prod_restrict _ _).symm
    rw [hV] at hI ⊢
    exact integral_prod_symm (g ∘ e.symm) hI
  have hAdd (t a : ℝ) (y : K4) : e.symm (t+a,y) = slide i a (e.symm (t,y)) := by
    apply e.injective
    rw [e.apply_symm_apply,he,slide_self]
    have hi := e.apply_symm_apply (t,y)
    rw [he] at hi
    have hj (k : Fin 4) : slide i a (e.symm (t,y)) (i.succAbove k) =
        e.symm (t,y) (i.succAbove k) := slide_ne (Fin.succAbove_ne i k) _ _
    simp only [hj]
    have hs := congrArg Prod.snd hi.symm
    exact Prod.ext (congrArg (· + a) (congrArg Prod.fst hi.symm)) hs
  change (∫ x in longBox, (f ∘ slide i d) x) = _
  rw [split (f ∘ slide i d) (hc.comp (slide_cont i d)),split f hc]
  apply integral_congr_ae
  filter_upwards [] with y
  let g (t : ℝ) := f (e.symm (t,y))
  have hg : Function.Periodic g period := by intro t; unfold g; rw [hAdd,hp]
  have hB : baseStart≤baseStart+period := by linarith [period_pos]
  change (∫ t in fifthInterval, f (slide i d (e.symm (t,y)))) = ∫ t in fifthInterval,g t
  simp_rw [← hAdd]
  change (∫ t in fifthInterval, g (t+d)) = ∫ t in fifthInterval,g t
  rw [fifthInterval,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hB,← intervalIntegral.integral_of_le hB,
    intervalIntegral.integral_comp_add_right,add_right_comm, hg.intervalIntegral_add_eq _ baseStart]

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def projectedP (X Y u v z : ℂ) : ℂ :=
  -6*X^2*Y + 2*X^2*u*z + 8*X^2*u + 12*X*Y^2*u^2*v*z - 15*X*Y*u*v*z - 4*X*Y*u*z - 28*X*Y*u -
    26*X*u^2*v*z + 6*X*v*z - 9*X + 40*Y*u^2*v*z + 3*Y*z + 6*Y + 42*u*v*z + 6*u*z

def cubicTriple (x p q X : ℂ) : Prop :=
  Hc x=X ∧ Hc p=X ∧ Hc q=X ∧ x+p+q=0 ∧ x^2+p^2+q^2=3/2

private abbrev Op8 := ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ
private def eval8 (x c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℂ) : ℂ :=
  c0+c1*x+c2*x^2+c3*x^3+c4*x^4+c5*x^5+c6*x^6+c7*x^7+c8*x^8
private def avg8 (X c0 _c1 c2 c3 c4 c5 c6 c7 c8 : ℂ) : ℂ :=
  c0+c2*(1/2)+
    c3*(X/4)+
    c4*(3/8)+
    c5*(5*X/16)+
    c6*(X^2/16 + 9/32)+
    c7*(21*X/64)+
    c8*(X^2/8 + 27/128)

set_option maxHeartbeats 850000 in
private theorem average8 (x p q X c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℂ)
    (ht : cubicTriple x p q X) :
    eval8 x c0 c1 c2 c3 c4 c5 c6 c7 c8 +
    eval8 p c0 c1 c2 c3 c4 c5 c6 c7 c8 +
    eval8 q c0 c1 c2 c3 c4 c5 c6 c7 c8 =
    3*avg8 X c0 c1 c2 c3 c4 c5 c6 c7 c8 := by
  obtain ⟨hx,hp,hq,h1,h2⟩ := ht
  unfold Hc at hx hp hq
  have h3 : x^3+p^3+q^3=3*(X/4) := by
    linear_combination (hx+hp+hq+3*h1)/4
  have h4 : x^4+p^4+q^4=3*(3/8) := by
    linear_combination (x^1*hx+p^1*hp+q^1*hq+3*h2+X*h1)/4
  have h5 : x^5+p^5+q^5=3*(5*X/16) := by
    linear_combination (x^2*hx+p^2*hp+q^2*hq+3*h3+X*h2)/4
  have h6 : x^6+p^6+q^6=3*(X^2/16 + 9/32) := by
    linear_combination (x^3*hx+p^3*hp+q^3*hq+3*h4+X*h3)/4
  have h7 : x^7+p^7+q^7=3*(21*X/64) := by
    linear_combination (x^4*hx+p^4*hp+q^4*hq+3*h5+X*h4)/4
  have h8 : x^8+p^8+q^8=3*(X^2/8 + 27/128) := by
    linear_combination (x^5*hx+p^5*hp+q^5*hq+3*h6+X*h5)/4
  unfold eval8 avg8
  linear_combination c1*h1+c2*h2+c3*h3+c4*h4+c5*h5+c6*h6+c7*h7+c8*h8

set_option maxHeartbeats 750000 in
private def split0 (op : Op8) (x y u v z : ℂ) :=
  op x
    (-4*y*(16*u^2*v*y^4*z - 12*u*v*y^3*z - 12*u*v*y*z + 48*u*y^5 - 12*u*y^3*z - 36*u*y^3 + 18*u*y*z
    + 6*v*z - 9*y^2*z - 18*y^2))
    (8*(24*u^2*v*y^6*z - 48*u^2*v*y^4*z + 6*u*v*y^5*z + 22*u*v*y^3*z + 12*u*v*y*z + 24*u*y^7 -
    78*u*y^5 - 6*u*y^3*z + 36*u*y^3 - 3*v*y^2*z - 3*v*z - 12*y^4 + 3*y^2*z + 27*y^2))
    (4*(64*u^2*v*y^7*z + 96*u^2*v*y^5*z - 192*u^2*v*y^3*z + 16*u*v*y^4*z + 36*u*v*y^2*z + 12*u*v*z
    + 24*u*y^6*z + 384*u*y^6 - 66*u*y^4*z - 360*u*y^4 + 48*u*y^2*z + 18*u*z + 8*v*y*z - 21*y^3*z
    - 114*y^3 - 15*y*z + 54*y))
    (-8*(-96*u^2*v*y^6*z + 80*u^2*v*y^2*z + 8*u*v*y^5*z + 10*u*v*y^3*z + 6*u*v*y*z + 32*u*y^7 +
    8*u*y^5*z - 440*u*y^5 - 32*u*y^3*z + 288*u*y^3 - 6*u*y*z + 36*u*y - 7*v*y^2*z - 7*v*z -
    28*y^4 + 7*y^2*z + 99*y^2 + 6*z - 9))
    (-4*(-192*u^2*v*y^5*z + 96*u^2*v*y^3*z + 48*u^2*v*y*z + 32*u*v*y^4*z + 40*u*v*y^2*z + 16*u*v*z
    + 32*u*y^6*z + 384*u*y^6 - 16*u*y^4*z - 960*u*y^4 - 82*u*y^2*z + 408*u*y^2 + 60*u*z + 36*u -
    6*v*y*z - 12*y^3*z - 192*y^3 - 35*y*z + 150*y))
    (-8*(-32*u^2*v*y^4*z + 24*u^2*v*y^2*z + 8*u*v*y^3*z + 8*u*v*y*z + 384*u*y^5 + 24*u*y^3*z -
    360*u*y^3 + 18*u*y + 4*v*y^2*z + 4*v*z + 16*y^4 - 4*y^2*z - 120*y^2 - 14*z + 21))
    (16*(8*u*y^4*z - 160*u*y^4 - 26*u*y^2*z + 112*u*y^2 + 12*u*z + 12*u - 2*v*y*z - 24*y^3 - 5*y*z
    + 32*y))
    (-32*(24*u*y^3 - 18*u*y + 12*y^2 + 2*z - 3))
    (-128*y)
set_option maxHeartbeats 750000 in
private def split1 (op : Op8) (X y u v z : ℂ) :=
  op y
    (X*(12*X*u*z + 12*X*u + 4*v*z + 2*z - 3))
    (-2*X^2*v*z - 5*X^2*z + 16*X^2 - 32*X*u*v*z + 12*X*u*z + 72*X*u - 72*u^2*v*z - 8*v*z)
    (-2*(13*X^2*u*z - 56*X^2*u + 110*X*u^2*v*z - 2*X*v*z + 2*X*z + 12*X - 30*u*v*z - 15*u*z + 54*u))
    (-4*(6*X^2 + 10*X*u*v*z - X*u*z - 18*X*u + 132*u^2*v*z - 3*z - 6))
    (8*(X^2*u*z - 20*X^2*u + 10*X*u^2*v*z + 2*X + 4*u*v*z - 3*u*z + 18*u))
    (16*u*(-X*v*z - X*z - 5*X + 26*u*v*z))
    (192*X*u^2*v*z)
    (64*u*(-X + 2*u*v*z))
    (0)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
private theorem originalP_split (x y u v z : ℂ) :
    originalP x y u v z = split0 eval8 x y u v z := by
  unfold originalP split0 eval8
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
private theorem intermediateP_split (X y u v z : ℂ) :
    split0 avg8 X y u v z = split1 eval8 X y u v z := by
  unfold split0 avg8 split1 eval8
  ring

set_option maxHeartbeats 1000000 in
private theorem projectedP_split (X Y u v z : ℂ) :
    split1 avg8 X Y u v z = projectedP X Y u v z := by
  unfold split1 avg8 projectedP
  ring

def midP (X y u v z : ℂ) := split1 eval8 X y u v z

theorem average_x (x p q X y u v z : ℂ) (h : cubicTriple x p q X) :
    originalP x y u v z + originalP p y u v z + originalP q y u v z = 3*midP X y u v z := by
  rw [originalP_split,originalP_split,originalP_split,midP,← intermediateP_split]
  exact average8 x p q X _ _ _ _ _ _ _ _ _ h

theorem average_y (X y p q Y u v z : ℂ) (h : cubicTriple y p q Y) :
    midP X y u v z + midP X p u v z + midP X q u v z = 3*projectedP X Y u v z := by
  rw [← projectedP_split]
  exact average8 y p q Y _ _ _ _ _ _ _ _ _ h

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def thirdTurn : ℝ := period/3

def orbitSum (i : Fin 5) (f : X5 → ℂ) (w : X5) :=
  f w + f (slide i thirdTurn w) + f (slide i (-thirdTurn) w)

theorem orbit_cont (i : Fin 5) {f : X5 → ℂ} (hc : Continuous f) :
    Continuous (orbitSum i f) :=
  (hc.add (hc.comp (slide_cont i _))).add (hc.comp (slide_cont i _))

theorem orbit_integral (i : Fin 5) {f : X5 → ℂ} (hc : Continuous f)
    (hp : ∀ w, f (slide i period w)=f w) :
    (∫ w in longBox, orbitSum i f w) = 3*∫ w in longBox, f w := by
  have hI : IntegrableOn f longBox := hc.continuousOn.integrableOn_compact isCompact_Icc
  have hS (d : ℝ) : IntegrableOn (fun w => f (slide i d w)) longBox :=
    (hc.comp (slide_cont i d)).continuousOn.integrableOn_compact isCompact_Icc
  unfold orbitSum
  have hG : IntegrableOn (fun w => f w+f (slide i thirdTurn w)) longBox := hI.add (hS thirdTurn)
  rw [integral_add hG (hS (-thirdTurn)),integral_add hI (hS thirdTurn),
    slide_integral _ _ hc hp,slide_integral _ _ hc hp]
  ring

theorem orbit_per (j i : Fin 5) {f : X5 → ℂ} (hp : ∀ w, f (slide i period w)=f w)
    (w : X5) : orbitSum j f (slide i period w)=orbitSum j f w := by
  have hslide (d : ℝ) : slide j d (slide i period w) = slide i period (slide j d w) := by
    unfold slide
    rw [add_right_comm]
  unfold orbitSum
  rw [hslide,hslide,hp,hp,hp]

theorem Hc_cos (t : ℝ) : Hc (Real.cos t)=(Real.cos (3*t):ℂ) := by
  rw [← Hcos,H,Hc]
  push_cast
  rfl

theorem cos_triple (t : ℝ) :
    cubicTriple (Real.cos t) (Real.cos (t+thirdTurn)) (Real.cos (t+(-thirdTurn))) (Hc (Real.cos t)) := by
  have hc : Real.cos thirdTurn= -(1/2:ℝ) := angleFirst_cos true
  have hs : Real.sin thirdTurn^2=3/4 := by
    have hh := Real.sin_sq_add_cos_sq thirdTurn
    rw [hc] at hh
    linarith
  refine ⟨rfl,?_,?_,?_,?_⟩
  · rw [Hc_cos,Hc_cos,show 3*(t+thirdTurn) = 3*t+2*Real.pi by unfold thirdTurn period;ring,
      Real.cos_add_two_pi]
  · rw [Hc_cos,Hc_cos,show 3*(t+(-thirdTurn)) = 3*t-2*Real.pi by unfold thirdTurn period;ring,
      Real.cos_sub_two_pi]
  · rw [Real.cos_add,Real.cos_add,Real.cos_neg,Real.sin_neg,hc]
    push_cast
    ring
  · have hh : Real.cos t^2+Real.cos (t+thirdTurn)^2+Real.cos (t+(-thirdTurn))^2=3/2 := by
      rw [Real.cos_add,Real.cos_add,Real.cos_neg,Real.sin_neg,hc]
      linear_combination 2*Real.sin t^2*hs+3/2*Real.sin_sq_add_cos_sq t
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add,
      ← Complex.ofReal_add,hh]
    push_cast
    rfl

def traceW (w : X5) := traceTerms (baseProj w) (paramProj w)
def denW (w : X5) := Lval (baseProj w) (paramProj w)
def phiW (w : X5) := coeff0 w / denW w^3
def tripleX (w : X5) := Hc (x₀ w)
def tripleY (w : X5) := Hc (y₀ w)
def factorW (w : X5) := 2/(u₀ w*v₀ w^2*z₀ w^3)/denW w^3
def kernelP (w : X5) := projectedP (tripleX w) (tripleY w) (u₀ w) (v₀ w) (z₀ w) /
  (u₀ w*v₀ w^2*z₀ w^3)

theorem denW_ne (w : X5) : denW w ≠ 0 :=
  cast_re_ne (show 0<(denW w).re by unfold denW; linarith [Lval_re (baseProj w) (paramProj w)])

theorem denW_cont : Continuous denW := by
  have h : quad ∘ chart 0 = denW := by funext w; exact quad_slots0 _ _
  rw [← h]
  exact (quad_contDiff_real (n:=0)).continuous.comp (chart_smooth 0).continuous

theorem phiW_cont : Continuous phiW := coeff0_cont.div (denW_cont.pow 3)
  (fun w => pow_ne_zero _ (denW_ne w))

theorem factor_formula (w : X5) :
    phiW w = factorW w * originalP (x₀ w) (y₀ w) (u₀ w) (v₀ w) (z₀ w) := by
  rw [phiW,coeff0_formula,factorW]
  ring

theorem traceW_eq (w : X5) :
    traceW w = 2*(tripleX w/(u₀ w*v₀ w*z₀ w)) + 2*(u₀ w*tripleY w)+v₀ w+z₀ w := by
  have hx : tripleX w=(H (xCos (baseProj w)):ℂ) := by
    unfold tripleX H Hc
    push_cast
    rfl
  have hy : tripleY w=(H (yCos (baseProj w)):ℂ) := Hc_y _
  rw [hx,hy]
  rfl

theorem denW_eq (w : X5) : denW w=7-traceW w := rfl

theorem x_turn (w : X5) :
    cubicTriple (x₀ w) (x₀ (slide 0 thirdTurn w)) (x₀ (slide 0 (-thirdTurn) w)) (tripleX w) := by
  unfold x₀
  rw [slide_self,slide_self]
  exact cos_triple _

theorem y_turn (w : X5) :
    cubicTriple (y₀ w) (y₀ (slide 1 thirdTurn w)) (y₀ (slide 1 (-thirdTurn) w)) (tripleY w) := by
  unfold y₀
  rw [slide_self,slide_self]
  exact cos_triple _

private theorem fixed_phase (i : Fin 5) (hi : i=0 ∨ i=1) (t : ℝ) (w : X5) :
    u₀ (slide i t w)=u₀ w ∧ v₀ (slide i t w)=v₀ w ∧ z₀ (slide i t w)=z₀ w := by
  change (1/2:ℂ)*wave 1 (slide i t w 2)=(1/2:ℂ)*wave 1 (w 2) ∧
    wave 1 (slide i t w 3)=wave 1 (w 3) ∧ zPhase (slide i t w 4)=zPhase (w 4)
  have h2 : (2:Fin 5)≠i := by rcases hi with rfl|rfl <;> decide
  have h3 : (3:Fin 5)≠i := by rcases hi with rfl|rfl <;> decide
  have h4 : (4:Fin 5)≠i := by rcases hi with rfl|rfl <;> decide
  rw [slide_ne h2,slide_ne h3,slide_ne h4]
  simp

private theorem fixed_factor (i : Fin 5) (hi : i=0 ∨ i=1) (t : ℝ) (w : X5)
    (hX : tripleX (slide i t w)=tripleX w) (hY : tripleY (slide i t w)=tripleY w) :
    factorW (slide i t w)=factorW w := by
  obtain ⟨hu,hv,hz⟩ := fixed_phase i hi t w
  simp only [factorW,denW_eq,traceW_eq,hu,hv,hz,hX,hY]

theorem phi_per (i : Fin 5) (hi : i=0 ∨ i=1) (w : X5) :
    phiW (slide i period w)=phiW w := by
  obtain ⟨hu,hv,hz⟩ := fixed_phase i hi period w
  have hx : x₀ (slide i period w)=x₀ w := by
    rcases hi with rfl|rfl <;> simp [x₀,slide,period,basis,Real.cos_add_two_pi]
  have hy : y₀ (slide i period w)=y₀ w := by
    rcases hi with rfl|rfl <;> simp [y₀,slide,period,basis,Real.cos_add_two_pi]
  rw [factor_formula,factor_formula,
    fixed_factor i hi _ w (congrArg Hc hx) (congrArg Hc hy),hu,hv,hz,hx,hy]

theorem orbit_A (w : X5) :
    orbitSum 0 phiW w = 3*factorW w*midP (tripleX w) (y₀ w) (u₀ w) (v₀ w) (z₀ w) := by
  have hh (t : ℝ) : y₀ (slide 0 t w)=y₀ w := by unfold y₀; rw [slide_ne (by decide : (1:Fin 5)≠0)]
  have he (t : ℝ) (hx : tripleX (slide 0 t w)=tripleX w) :
      phiW (slide 0 t w) = factorW w*originalP (x₀ (slide 0 t w)) (y₀ w) (u₀ w) (v₀ w) (z₀ w) := by
    obtain ⟨hu,hv,hz⟩ := fixed_phase 0 (.inl rfl) t w
    rw [factor_formula,fixed_factor 0 (.inl rfl) _ w hx (congrArg Hc (hh t)),hu,hv,hz,hh]
  have h := x_turn w
  rw [orbitSum,he thirdTurn h.2.1,he (-thirdTurn) h.2.2.1,factor_formula,← mul_add,← mul_add,
    average_x _ _ _ _ _ _ _ _ h]
  ring

theorem orbit_B (w : X5) :
    orbitSum 1 (orbitSum 0 phiW) w = 18 * (kernelP w/denW w^3) := by
  have hh (t : ℝ) : tripleX (slide 1 t w)=tripleX w := by
    unfold tripleX x₀
    rw [slide_ne (by decide : (0:Fin 5)≠1)]
  have he (t : ℝ) (hy : tripleY (slide 1 t w)=tripleY w) :
      orbitSum 0 phiW (slide 1 t w) =
        3*factorW w*midP (tripleX w) (y₀ (slide 1 t w)) (u₀ w) (v₀ w) (z₀ w) := by
    obtain ⟨hu,hv,hz⟩ := fixed_phase 1 (.inr rfl) t w
    rw [orbit_A,fixed_factor 1 (.inr rfl) _ w (hh t) hy,hu,hv,hz,hh]
  have h := y_turn w
  rw [orbitSum,he thirdTurn h.2.1,he (-thirdTurn) h.2.2.1,orbit_A,← mul_add,← mul_add,
    average_y _ _ _ _ _ _ _ _ h]
  unfold factorW kernelP
  ring

theorem kernelP_integral :
    (∫ w in longBox, kernelP w / denW w^3) = 4*(Real.pi:ℂ)^3 := by
  have h := orbit_integral 1 (orbit_cont 0 phiW_cont)
    (orbit_per 0 1 (phi_per 1 (.inr rfl)))
  have hs : (∫ w in longBox,phiW w) = 8*(Real.pi:ℂ)^3 := integral_jForm
  simp_rw [orbit_B] at h
  rw [integral_const_mul,orbit_integral 0 phiW_cont (phi_per 0 (.inl rfl)),hs] at h
  linear_combination h/18

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

abbrev Counts := Fin 6 → ℕ
abbrev Freq := Fin 5 → ℤ

def freq : Fin 6 → Freq :=
  ![![3,0,-1,-1,-2],![-3,0,-1,-1,-2],![0,3,1,0,0],![0,-3,1,0,0],
    ![0,0,0,1,0],![0,0,0,0,2]]
def rad : Fin 6 → ℂ := ![1,1,1/2,1/2,1,2]
def W (j : Fin 6) (w : X5) := rad j * mode (freq j) w
def baseFreq : Freq := ![0,0,0,1,4]
def allFreq (m : Counts) : Freq := (∑ j, m j • freq j) - baseFreq
def amp (m : Counts) : ℂ := (∏ j, rad j ^ m j)/4
def sumC (m : Counts) := ∑ j, m j
def T (n : ℕ) : Counts := ![n,n,n,n,2*n+1,2*n+2]
def mon (m : Counts) (w : X5) := (∏ j, W j w^m j)/(v₀ w*z₀ w^2)

theorem wave_neg_index (k : ℤ) (t : ℝ) : wave (-k) t=(wave k t)⁻¹ := by
  unfold wave
  rw [Int.cast_neg,neg_mul,neg_mul,Complex.exp_neg]

theorem wave_ne (k : ℤ) (t : ℝ) : wave k t ≠ 0 := Complex.exp_ne_zero _

theorem mode_ne (k : Freq) (w : X5) : mode k w ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => wave_ne _ _)

theorem mode_sub (k l : Freq) (w : X5) : mode (k-l) w=mode k w/mode l w := by
  apply (eq_div_iff (mode_ne l w)).mpr
  rw [← mode_add,sub_add_cancel]

theorem u₀wave (w : X5) : u₀ w=(1/2:ℂ)*wave 1 (w 2) := rfl
theorem v₀wave (w : X5) : v₀ w=wave 1 (w 3) := rfl
theorem z₀wave (w : X5) : z₀ w=2*wave 2 (w 4) := zPhase_wave _

theorem w0 (w : X5) : W 0 w = wave 3 (w 0)/(u₀ w*v₀ w*z₀ w) := by
  rw [u₀wave,v₀wave,z₀wave]
  simp [W,rad,mode,freq,Fin.prod_univ_five,wave_zero,wave_neg_index]
  field_simp [wave_ne]

theorem w1 (w : X5) : W 1 w = wave (-3) (w 0)/(u₀ w*v₀ w*z₀ w) := by
  rw [u₀wave,v₀wave,z₀wave]
  simp [W,rad,mode,freq,Fin.prod_univ_five,wave_zero,wave_neg_index]
  field_simp [wave_ne]

theorem w2 (w : X5) : W 2 w = u₀ w*wave 3 (w 1) := by
  rw [u₀wave]
  simp [W,rad,mode,freq,Fin.prod_univ_five,wave_zero]
  ring

theorem w3 (w : X5) : W 3 w = u₀ w*wave (-3) (w 1) := by
  rw [u₀wave]
  simp [W,rad,mode,freq,Fin.prod_univ_five,wave_zero]
  ring

theorem w4 (w : X5) : W 4 w = v₀ w := by
  simp [W,rad,mode,freq,Fin.prod_univ_five,wave_zero,v₀wave]

theorem w5 (w : X5) : W 5 w = z₀ w := by
  simp [W,rad,mode,freq,Fin.prod_univ_five,wave_zero,z₀wave]

theorem wave_pair (t : ℝ) :
    wave 3 t+wave (-3) t = 2*Hc (Real.cos t) := by
  rw [Hc_cos]
  unfold wave
  rw [Complex.exp_mul_I,Complex.exp_mul_I]
  norm_num [Complex.ofReal_cos]
  ring

theorem WpairA (w : X5) : W 0 w+W 1 w=2*(tripleX w/(u₀ w*v₀ w*z₀ w)) := by
  rw [w0,w1,← add_div,wave_pair,mul_div_assoc]
  rfl

theorem WpairB (w : X5) : W 2 w+W 3 w=2*(u₀ w*tripleY w) := by
  rw [w2,w3,← mul_add,wave_pair,mul_left_comm]
  rfl

theorem WproductA (w : X5) : W 0 w*W 1 w=1/(u₀ w*v₀ w*z₀ w)^2 := by
  rw [w0,w1,div_mul_div_comm,← wave_add_index]
  norm_num [wave_zero,pow_two]

theorem WproductB (w : X5) : W 2 w*W 3 w=u₀ w^2 := by
  rw [w2,w3,mul_mul_mul_comm,← wave_add_index]
  norm_num [wave_zero,pow_two]

theorem traceW_sum (w : X5) : traceW w=∑ j, W j w := by
  rw [traceW_eq,Fin.sum_univ_six,WpairA,w4,w5,add_assoc _ (W 2 w),WpairB]

theorem W_cont (j : Fin 6) : Continuous (W j) := continuous_const.mul (mode_cont _)

theorem traceW_cont : Continuous traceW := by
  simp_rw [funext traceW_sum]
  exact continuous_finsetSum _ (fun j _ => W_cont j)

theorem bottom_mode (w : X5) : v₀ w*z₀ w^2 = 4*mode baseFreq w := by
  rw [v₀wave,z₀wave,mul_pow,wave_pow_nat]
  simp [mode,baseFreq,Fin.prod_univ_five,wave_zero]
  norm_num
  ring

theorem mon_mode (m : Counts) (w : X5) : mon m w = amp m * mode (allFreq m) w := by
  rw [mon,amp,allFreq,bottom_mode,mode_sub,mode_sum]
  simp only [W,mul_pow,Finset.prod_mul_distrib,mode_scale]
  ring

theorem mon_cont (m : Counts) : Continuous (mon m) := by
  rw [show mon m=(fun w => amp m*mode (allFreq m) w) from funext (mon_mode m)]
  exact continuous_const.mul (mode_cont _)

theorem mon_norm (m : Counts) (w : X5) : ‖mon m w‖=‖amp m‖ := by rw [mon_mode,norm_mul,norm_mode,mul_one]

theorem mon_mul (m e : Counts) (w : X5) : mon m w * (∏ i, W i w ^ e i) = mon (m+e) w := by
  simp only [mon,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  ring

theorem sumC_T (n : ℕ) : sumC (T n)=8*n+3 := by simp [sumC,T,Fin.sum_univ_six];omega

theorem allFreq_zero (m : Counts) : allFreq m=0 ↔ ∃ n, m=T n := by
  have he (j : Fin 5) : allFreq m j =
      (m 0:ℤ)*freq 0 j+(m 1:ℤ)*freq 1 j+(m 2:ℤ)*freq 2 j+
      (m 3:ℤ)*freq 3 j+(m 4:ℤ)*freq 4 j+(m 5:ℤ)*freq 5 j-baseFreq j := by
    simp [allFreq,Fin.sum_univ_six,nsmul_eq_mul]
  constructor
  · intro hm
    have hh (j : Fin 5) := (he j).symm.trans (congrFun hm j)
    have h0 := hh 0
    have h1 := hh 1
    have h2 := hh 2
    have h3 := hh 3
    have h4 := hh 4
    simp [freq,baseFreq] at h0 h1 h2 h3 h4
    refine ⟨m 0,?_⟩
    funext j
    fin_cases j <;> simp [T] <;> omega
  · rintro ⟨n,rfl⟩
    funext j
    rw [he]
    fin_cases j <;> simp [freq,T,baseFreq] <;> ring

theorem amp_T (n : ℕ) : amp (T n)=1 := by
  rw [amp,Fin.prod_univ_six]
  change 1^n*1^n*(1/2:ℂ)^n*(1/2)^n*1^(2*n+1)*2^(2*n+2)/4=1
  simp only [one_pow,one_mul,mul_one,one_div,inv_pow,two_mul,pow_add]
  field_simp
  norm_num

theorem mon_integral_hit (m : Counts) (n : ℕ) (h : m=T n) :
    (∫ w in longBox, mon m w) = (period:ℂ)^5 := by
  subst m
  simp_rw [mon_mode,amp_T,one_mul,(allFreq_zero (T n)).mpr ⟨n,rfl⟩]
  exact (integral_mode 0 (fun _ : Fin 5 => baseStart)).trans (if_pos rfl)

theorem mon_integral_miss (m : Counts) (h : ¬∃ n,m=T n) :
    (∫ w in longBox, mon m w) = 0 := by
  simp_rw [mon_mode]
  rw [integral_const_mul,longBox,integral_mode,if_neg (mt (allFreq_zero m).mp h),mul_zero]

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def triC (n : ℕ) : ℂ := ((n:ℂ)+1)*((n:ℂ)+2)/2
def invCoeff (n : ℕ) : ℂ := triC n / 7^(n+3)

private theorem tri_summable {z : ℂ} (hz : ‖z‖<1) :
    Summable fun n : ℕ => triC n * z^n := by
  have ha := summable_pow_mul_geometric_of_norm_lt_one 1 hz
  have hb := summable_pow_mul_geometric_of_norm_lt_one 2 hz
  have hg := summable_geometric_of_norm_lt_one hz
  refine (((hb.add (ha.mul_left 3)).add (hg.mul_left 2)).mul_left (1/2:ℂ)).congr ?_
  intro n
  unfold triC
  ring

theorem tri_series {z : ℂ} (hz : ‖z‖<1) :
    HasSum (fun n : ℕ => triC n*z^n) ((1-z)⁻¹^3) := by
  have hn : 1-z ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he,norm_one] at hz
    exact (lt_irrefl _ hz)
  have hg := hasSum_geometric_of_norm_lt_one hz
  obtain ⟨L,hL⟩ : ∃ L, HasSum (fun n : ℕ => ((n:ℂ)+1)*z^n) L := by
    have h := (summable_pow_mul_geometric_of_norm_lt_one 1 hz).add hg.summable
    exact h.congr (by intro n; ring)
  obtain ⟨T,hT⟩ := tri_summable hz
  have hg' := (hasSum_nat_add_iff' 1).mpr hg
  have hL' := (hasSum_nat_add_iff' 1).mpr hL
  have hT' := (hasSum_nat_add_iff' 1).mpr hT
  have hLL := ((hL'.sub (hL.mul_left z)).congr_fun
    (g := fun n : ℕ => z^(n+1)) (by intro n; rw [Nat.cast_add,Nat.cast_one,pow_succ];ring)).unique hg'
  have hTT := ((hT'.sub (hT.mul_left z)).congr_fun
    (g := fun n : ℕ => (((n+1:ℕ):ℂ)+1)*z^(n+1)) (by
      intro n; unfold triC; rw [Nat.cast_add,Nat.cast_one,pow_succ];ring)).unique hL'
  norm_num [Finset.sum_range_one,triC] at hLL hTT
  have h₁ : L*(1-z)=(1-z)⁻¹ := by linear_combination hLL
  have h₂ : T*(1-z)=L := by linear_combination hTT
  have he : T=(1-z)⁻¹^3 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [show T*(1-z)^2=L*(1-z) by rw [pow_two,← mul_assoc,h₂],h₁]
    field_simp [hn]
  rwa [← he]

theorem traceW_div_norm (w : X5) : ‖traceW w/7‖ ≤ 6/7 := by
  rw [norm_div]
  norm_num
  have ht : ‖traceW w‖≤6 := norm_traceTerms _ _
  linarith

theorem inverse_series (m : Counts) (w : X5) :
    HasSum (fun n => invCoeff n * (mon m w * traceW w^n)) (mon m w/denW w^3) := by
  have h := (tri_series (lt_of_le_of_lt (traceW_div_norm w) (by norm_num))).mul_left (mon m w/7^3)
  have he : mon m w/7^3 * (1-traceW w/7)⁻¹^3=mon m w/denW w^3 := by
    rw [show 1-traceW w/7=denW w/7 by rw [denW_eq];ring]
    rw [inv_pow,div_pow,inv_div]
    ring
  rw [he] at h
  refine h.congr_fun ?_
  intro n
  rw [invCoeff,div_pow,pow_add]
  ring

def monInt (m : Counts) (n : ℕ) : ℂ := ∫ w in longBox, mon m w * traceW w^n

theorem mon_series (m : Counts) :
    HasSum (fun n => invCoeff n * monInt m n) (∫ w in longBox, mon m w/denW w^3) := by
  let M := ‖amp m‖/7^3
  let B (n : ℕ) := M * ‖triC n * (6/7:ℂ)^n‖
  let F (n : ℕ) (w : X5) := invCoeff n * (mon m w * traceW w^n)
  have hb (n : ℕ) (w : X5) : ‖F n w‖ ≤ B n := by
    have he : F n w = (mon m w/7^3)*(triC n*(traceW w/7)^n) := by
      unfold F; rw [invCoeff,div_pow,pow_add];ring
    unfold B
    rw [he,norm_mul,norm_div,norm_pow,mon_norm,norm_mul,norm_pow,norm_mul,norm_pow]
    have hn : ‖(6/7:ℂ)‖=6/7 := by norm_num
    have h7 : ‖(7:ℂ)‖=7 := by norm_num
    rw [h7,hn]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (traceW_div_norm w) n) (norm_nonneg _))
      (by positivity)
  have hB : Summable B := (tri_summable (by norm_num : ‖(6/7:ℂ)‖<1)).norm.mul_left M
  let μ : Measure X5 := volume.restrict longBox
  have : IsFiniteMeasure μ := ⟨by
    simpa [μ,longBox,angleBox] using (isCompact_Icc : IsCompact longBox).measure_lt_top (μ := (volume : Measure X5))⟩
  have h := hasSum_integral_of_dominated_convergence (μ:=μ) (F:=F) (fun n _ => B n)
    (fun n => (continuous_const.mul ((mon_cont m).mul (traceW_cont.pow n))).aestronglyMeasurable)
    (fun n => Eventually.of_forall (hb n))
    (Eventually.of_forall fun _ => hB)
    (integrable_const _) (Eventually.of_forall (inverse_series m))
  exact h.congr_fun (fun n => by unfold monInt F; rw [integral_const_mul])

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology Classical
noncomputable section

def many (e : Counts) : ℂ := Nat.multinomial Finset.univ e

def facProd (e : Counts) : ℂ := ∏ j, ((e j).factorial : ℂ)

theorem cfact_ne (k : ℕ) : (k.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k

theorem facProd_ne (e : Counts) : facProd e ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => cfact_ne _

theorem many_expr (e : Counts) : many e=((sumC e).factorial:ℂ)/facProd e := by
  apply (eq_div_iff (facProd_ne e)).mpr
  rw [mul_comm]
  unfold facProd many sumC
  exact_mod_cast Nat.multinomial_spec Finset.univ e

theorem sumC_add (m e : Counts) : sumC (m+e)=sumC m+sumC e := by
  simp [sumC,Finset.sum_add_distrib]

theorem add_diffC {m : Counts} {n : ℕ} (hm : m≤T n) : m+(T n-m)=T n := by
  funext j
  exact Nat.add_sub_of_le (hm j)

theorem sub_addC (m e : Counts) : m+e-m=e := by
  funext j
  exact Nat.add_sub_cancel_left _ _

theorem sumC_diff {m : Counts} {n : ℕ} (hm : m≤T n) : sumC (T n-m)=8*n+3-sumC m := by
  have h := sumC_add m (T n-m)
  rw [add_diffC hm,sumC_T] at h
  omega

theorem monInt_expand (m : Counts) (d : ℕ) :
    monInt m d = ∑ e ∈ (Finset.univ : Finset (Fin 6)).piAntidiag d,
      many e * ∫ w in longBox, mon (m+e) w := by
  let s := (Finset.univ : Finset (Fin 6)).piAntidiag d
  have he (w : X5) :
      mon m w*traceW w^d = ∑ e ∈ s, many e*mon (m+e) w := by
    rw [traceW_sum,Finset.sum_pow_eq_sum_piAntidiag,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [← mon_mul,mul_left_comm]
    rfl
  unfold monInt
  simp_rw [he]
  have hi (e : Counts) (_ : e∈s) :
      Integrable (fun w => many e*mon (m+e) w) ((volume : Measure X5).restrict longBox) :=
    (continuous_const.mul (mon_cont _)).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_finsetSum s hi]
  simp_rw [integral_const_mul]
  rfl

theorem monInt_miss (m : Counts) (d : ℕ)
    (h : ∀ n : ℕ, sumC m+d=8*n+3 → m≤T n → False) : monInt m d=0 := by
  rw [monInt_expand]
  apply Finset.sum_eq_zero
  intro e he
  have hs : sumC e = d := (Finset.mem_piAntidiag.mp he).1
  have hn : ¬∃ n,m+e=T n := by
    rintro ⟨n,hE⟩
    refine h n ?_ (by rw [← hE];exact le_self_add)
    rw [← hs, ← sumC_add,hE,sumC_T]
  rw [mon_integral_miss _ hn,mul_zero]

theorem monInt_hit (m : Counts) (n : ℕ) (hm : m≤T n) :
    monInt m (8*n+3-sumC m) = many (T n-m)*(period:ℂ)^5 := by
  have hs := sumC_diff hm
  have hb : sumC m + sumC (T n-m) = 8*n+3 := by
    rw [← sumC_add,add_diffC hm,sumC_T]
  rw [monInt_expand,Finset.sum_eq_single (T n-m)]
  · rw [mon_integral_hit _ n (add_diffC hm)]
  · intro e he hne
    have hse : sumC e=8*n+3-sumC m := (Finset.mem_piAntidiag.mp he).1
    have hn : ¬∃ k,m+e=T k := by
      rintro ⟨k,hE⟩
      have hh := congrArg sumC hE
      rw [sumC_add,sumC_T] at hh
      have hk : k=n := by omega
      subst k
      exact hne (by rw [← hE,sub_addC])
    rw [mon_integral_miss _ hn,mul_zero]
  · intro he
    exact (he (Finset.mem_piAntidiag.mpr ⟨hs, fun i _ => Finset.mem_univ i⟩)).elim

def padded (m : Counts) (k : ℕ) : ℂ :=
  if sumC m ≤ k then invCoeff (k-sumC m) * monInt m (k-sumC m) else 0

theorem padded_sum (m : Counts) :
    HasSum (fun n => padded m (8*n+3)) (∫ w in longBox, mon m w/denW w^3) := by
  have hi : Function.Injective (fun n : ℕ => n+sumC m) := by intro a b h;dsimp only at h;omega
  have hz : ∀ k ∉ Set.range (fun n : ℕ => n+sumC m), padded m k=0 := by
    intro k hk
    have hn : ¬sumC m≤k := by intro h; exact hk ⟨k-sumC m,Nat.sub_add_cancel h⟩
    simp [padded,hn]
  have hS : HasSum (padded m) (∫ w in longBox, mon m w/denW w^3) := by
    apply (hi.hasSum_iff hz).mp
    exact (mon_series m).congr_fun (fun n => by simp [padded])
  have hi' : Function.Injective (fun n : ℕ => 8*n+3) := by intro a b h;dsimp only at h;omega
  have hz' : ∀ k ∉ Set.range (fun n : ℕ => 8*n+3),padded m k=0 := by
    intro k hk
    unfold padded
    split
    · rename_i h
      rw [monInt_miss,mul_zero]
      intro n hn _
      exact hk ⟨n,by dsimp only;omega⟩
    · rfl
  exact (hi'.hasSum_iff hz').mpr hS

def normC : ℂ := 8*7^5/(period:ℂ)^5
def weight (m : Counts) (n : ℕ) : ℂ :=
  if m≤T n then
    (4*7^(sumC m)*((8*n+5-sumC m).factorial:ℂ)) / (7*7^(8*n)*facProd (T n-m))
  else 0

theorem shiftedCoeff (d r e : ℕ) (h : d+r=e+3) (f : ℂ) :
    normC * (invCoeff d * (((d.factorial:ℂ)/f)*(period:ℂ)^5)) =
      (4*7^r*((d+2).factorial:ℂ))/(7*7^e*f) := by
  have hp : (period:ℂ)≠0 := by exact_mod_cast period_pos.ne'
  have hg : (7:ℂ)^d * 7^r = (7:ℂ)^e*7^3 := by rw [← pow_add,h,pow_add]
  rw [normC,invCoeff,triC,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  by_cases hf : f=0
  · simp [hf]
  rw [pow_add]
  field_simp [hf,hp]
  linear_combination -8*(d+2:ℂ)*(d.factorial:ℂ)*hg

theorem weighted_padded (m : Counts) (n : ℕ) :
    weight m n = normC * padded m (8*n+3) := by
  by_cases hm : m≤T n
  · have hb : sumC m + sumC (T n-m) = 8*n+3 := by
      rw [← sumC_add,add_diffC hm,sumC_T]
    have hs : sumC m≤8*n+3 := by omega
    rw [weight,if_pos hm,padded,if_pos hs,monInt_hit m n hm,many_expr,sumC_diff hm,
      shiftedCoeff _ (sumC m) (8*n) (by omega),show 8*n+3-sumC m+2=8*n+5-sumC m by omega]
  · rw [weight,if_neg hm,padded]
    split
    · rename_i h
      rw [monInt_miss,mul_zero,mul_zero]
      intro k he hk
      have e : k=n := by omega
      exact hm (e ▸ hk)
    · rw [mul_zero]

theorem weight_sum (m : Counts) :
    HasSum (weight m) (normC * ∫ w in longBox, mon m w / denW w^3) :=
  ((padded_sum m).mul_left normC).congr_fun (weighted_padded m)

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology Classical
noncomputable section

def fallC (N k : ℕ) : ℂ := N.descFactorial k
def descProd (n : ℕ) (m : Counts) : ℂ := ∏ j, fallC (T n j) (m j)
def baseC (n : ℕ) : ℂ :=
  (4*((8*n+5).factorial:ℂ)) / (7*7^(8*n)*facProd (T n))
def shiftedD (n k : ℕ) := fallC (8*n+5) k

theorem fallC_succ (n k : ℕ) : fallC n (k+1) = ((n:ℂ)-k)*fallC n k := by
  unfold fallC
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  by_cases hk : k≤n
  · rw [Nat.cast_sub hk]
  · rw [Nat.descFactorial_of_lt (by omega : n<k),Nat.cast_zero,mul_zero,mul_zero]

theorem fallC_zero (n : ℕ) : fallC n 0 = 1 := by simp [fallC]
theorem fallC_one (n : ℕ) : fallC n 1 = (n:ℂ) := by simp [fallC]
theorem fallC_two (n : ℕ) : fallC n 2 = ((n:ℂ)-1)*(n:ℂ) := by
  rw [show (2:ℕ) = 1+1 by rfl,fallC_succ,fallC_one,Nat.cast_one]

theorem fac_fallC {k N : ℕ} (h : k≤N) : ((N-k).factorial:ℂ)*fallC N k = (N.factorial:ℂ) := by
  unfold fallC
  exact_mod_cast Nat.factorial_mul_descFactorial h

theorem fac_descProd {m : Counts} {n : ℕ} (h : m≤T n) :
    facProd (T n-m)*descProd n m=facProd (T n) := by
  rw [facProd,descProd,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => fac_fallC (h j)

theorem weight_formula (m : Counts) (n : ℕ) :
    weight m n = baseC n * (7^(sumC m)*descProd n m) / shiftedD n (sumC m) := by
  by_cases hm : m≤T n
  · have hb : sumC m + sumC (T n-m) = 8*n+3 := by
      rw [← sumC_add,add_diffC hm,sumC_T]
    have h : sumC m≤8*n+5 := by omega
    have hd : shiftedD n (sumC m) ≠ 0 := by
      unfold shiftedD fallC
      exact_mod_cast (Nat.descFactorial_pos.mpr h).ne'
    have hm' : descProd n m ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      unfold fallC
      exact_mod_cast (Nat.descFactorial_pos.mpr (hm j)).ne'
    rw [weight,if_pos hm,baseC,← fac_descProd hm,← fac_fallC h]
    unfold shiftedD at *
    field_simp [hd,hm',facProd_ne]
  · have h : ∃ j,m j > T n j := by
      by_contra! h
      exact hm h
    obtain ⟨j,hj⟩ := h
    have hz : descProd n m=0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [fallC,Nat.descFactorial_of_lt hj]
    rw [weight,if_neg hm,hz,mul_zero,mul_zero,zero_div]

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def transfer (f : X5 → ℂ) (b : ℕ → ℂ) : Prop :=
  Continuous f ∧ HasSum b (normC * ∫ w in longBox, f w / denW w^3)

theorem transfer_mon (m : Counts) : transfer (mon m) (weight m) := ⟨mon_cont m,weight_sum m⟩

theorem transfer_add {f g : X5 → ℂ} {b c : ℕ → ℂ}
    (h : transfer f b) (h' : transfer g c) :
    transfer (fun w => f w+g w) (fun n => b n+c n) := by
  have hi {p : X5 → ℂ} (hp : Continuous p) :
      Integrable (fun w => p w/denW w^3) ((volume : Measure X5).restrict longBox) :=
    (hp.div (denW_cont.pow 3) (fun w => pow_ne_zero _ (denW_ne w))).continuousOn.integrableOn_compact
      isCompact_Icc
  refine ⟨h.1.add h'.1,?_⟩
  simp_rw [add_div]
  rw [integral_add (hi h.1) (hi h'.1),mul_add]
  exact h.2.add h'.2

theorem transfer_smul (q : ℂ) {f : X5 → ℂ} {b : ℕ → ℂ}
    (h : transfer f b) : transfer (fun w => q*f w) (fun n => q*b n) := by
  refine ⟨continuous_const.mul h.1,?_⟩
  simp_rw [mul_div_assoc]
  rw [integral_const_mul,mul_left_comm]
  exact h.2.mul_left _

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

/- The Laurent polynomial left after averaging, grouped by total degree. -/
def blend0 (f : Counts → ℂ) : ℂ :=
  (42) * f ![0,0,0,0,0,0]

def blend1 (f : Counts → ℂ) : ℂ :=
  (-9/2) * f ![1,0,0,0,0,0] +
  (-9/2) * f ![0,1,0,0,0,0] +
  (20) * f ![0,0,1,0,0,0] +
  (20) * f ![0,0,0,1,0,0]

def blend2 (f : Counts → ℂ) : ℂ :=
  (-7) * f ![1,0,1,0,0,0] +
  (-7) * f ![1,0,0,1,0,0] +
  (-7) * f ![0,1,1,0,0,0] +
  (-7) * f ![0,1,0,1,0,0]

def blend3 (f : Counts → ℂ) : ℂ :=
  (-1) * f ![1,0,1,0,0,1] +
  (-1) * f ![1,0,0,1,0,1] +
  (3) * f ![1,0,0,0,1,1] +
  (-1) * f ![0,1,1,0,0,1] +
  (-1) * f ![0,1,0,1,0,1] +
  (3) * f ![0,1,0,0,1,1]

def blend4 (f : Counts → ℂ) : ℂ :=
  (-15/4) * f ![1,0,1,0,1,1] +
  (-15/4) * f ![1,0,0,1,1,1] +
  (-15/4) * f ![0,1,1,0,1,1] +
  (-15/4) * f ![0,1,0,1,1,1]

def blend5 (f : Counts → ℂ) : ℂ :=
  (-3/4) * f ![2,0,1,0,1,1] +
  (-3/4) * f ![2,0,0,1,1,1] +
  (3/2) * f ![1,1,1,0,1,1] +
  (3/2) * f ![1,1,0,1,1,1] +
  (3/2) * f ![1,0,2,0,1,1] +
  (-10) * f ![1,0,1,1,1,1] +
  (3/2) * f ![1,0,0,2,1,1] +
  (-3/4) * f ![0,2,1,0,1,1] +
  (-3/4) * f ![0,2,0,1,1,1] +
  (3/2) * f ![0,1,2,0,1,1] +
  (-10) * f ![0,1,1,1,1,1] +
  (3/2) * f ![0,1,0,2,1,1]

def blend6 (f : Counts → ℂ) : ℂ :=
  (2) * f ![2,0,1,1,1,1] +
  (4) * f ![1,1,1,1,1,1] +
  (3/2) * f ![1,1,1,0,1,2] +
  (3/2) * f ![1,1,0,1,1,2] +
  (2) * f ![0,2,1,1,1,1]

def blend7 (f : Counts → ℂ) : ℂ :=
  (1/2) * f ![2,0,1,1,1,2] +
  (7) * f ![1,1,1,1,1,2] +
  (1/2) * f ![0,2,1,1,1,2]

def blend (f : Counts → ℂ) : ℂ :=
  blend0 f+blend1 f+blend2 f+blend3 f+blend4 f+blend5 f+blend6 f+blend7 f

theorem transfer_blend0 : transfer (fun w => blend0 (fun m => mon m w))
    (fun n => blend0 (fun m => weight m n)) := by
  unfold blend0
  repeat' first | apply transfer_add | apply transfer_smul | apply transfer_mon

theorem transfer_blend1 : transfer (fun w => blend1 (fun m => mon m w))
    (fun n => blend1 (fun m => weight m n)) := by
  unfold blend1
  repeat' first | apply transfer_add | apply transfer_smul | apply transfer_mon

theorem transfer_blend2 : transfer (fun w => blend2 (fun m => mon m w))
    (fun n => blend2 (fun m => weight m n)) := by
  unfold blend2
  repeat' first | apply transfer_add | apply transfer_smul | apply transfer_mon

theorem transfer_blend3 : transfer (fun w => blend3 (fun m => mon m w))
    (fun n => blend3 (fun m => weight m n)) := by
  unfold blend3
  repeat' first | apply transfer_add | apply transfer_smul | apply transfer_mon

theorem transfer_blend4 : transfer (fun w => blend4 (fun m => mon m w))
    (fun n => blend4 (fun m => weight m n)) := by
  unfold blend4
  repeat' first | apply transfer_add | apply transfer_smul | apply transfer_mon

theorem transfer_blend5 : transfer (fun w => blend5 (fun m => mon m w))
    (fun n => blend5 (fun m => weight m n)) := by
  unfold blend5
  repeat' first | apply transfer_add | apply transfer_smul | apply transfer_mon

theorem transfer_blend6 : transfer (fun w => blend6 (fun m => mon m w))
    (fun n => blend6 (fun m => weight m n)) := by
  unfold blend6
  repeat' first | apply transfer_add | apply transfer_smul | apply transfer_mon

theorem transfer_blend7 : transfer (fun w => blend7 (fun m => mon m w))
    (fun n => blend7 (fun m => weight m n)) := by
  unfold blend7
  repeat' first | apply transfer_add | apply transfer_smul | apply transfer_mon

theorem transfer_blend : transfer (fun w => blend (fun m => mon m w))
    (fun n => blend (fun m => weight m n)) := by
  unfold blend
  iterate 7 apply transfer_add
  · exact transfer_blend0
  · exact transfer_blend1
  · exact transfer_blend2
  · exact transfer_blend3
  · exact transfer_blend4
  · exact transfer_blend5
  · exact transfer_blend6
  · exact transfer_blend7

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def symbolK (a b A B v z : ℂ) : ℂ :=
  42+40*b-9*a-28*a*b-4*a*b*z+
  (6*a-15*a*b+6*b*A-26*a*B-6*a^2*b+12*a*b^2+8*a^2*B)*v*z+
  (3*b*A+6*A*B+2*a^2*B)*v*z^2

set_option maxHeartbeats 2400000 in
theorem symbol_expansion (w : X5) :
    blend (fun m => mon m w) = symbolK ((W 0 w+W 1 w)/2) ((W 2 w+W 3 w)/2)
      (W 0 w*W 1 w) (W 2 w*W 3 w) (W 4 w) (W 5 w) / (v₀ w*z₀ w^2) := by
  simp [blend,blend0,blend1,blend2,blend3,blend4,blend5,blend6,blend7,
    mon,Fin.prod_univ_six,symbolK]
  ring

set_option maxHeartbeats 1400000 in
theorem kernelP_expansion (w : X5) :
    blend (fun m => mon m w) = kernelP w := by
  rw [symbol_expansion,WpairA,WpairB,WproductA,WproductB,w4,w5]
  unfold kernelP projectedP symbolK
  field_simp [u₀ne w,v₀ne w,z₀ne w]
  ring

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

/- Evaluate the same linear combination on falling factorials. -/
def polyW0 (_x : ℂ) : ℂ := 42
def polyW1 (x : ℂ) : ℂ := 31*x
def polyW2 (x : ℂ) : ℂ := -28*x^2
def polyW3 (x : ℂ) : ℂ := 4*x*(x + 1)*(4*x + 3)
def polyW4 (x : ℂ) : ℂ := -30*x^2*(x + 1)*(2*x + 1)
def polyW5 (x : ℂ) : ℂ := -2*x^2*(x + 1)*(2*x + 1)*(14*x + 3)
def polyW6 (x : ℂ) : ℂ := 2*x^3*(x + 1)*(2*x + 1)*(14*x - 1)
def polyW7 (x : ℂ) : ℂ := 2*x^3*(x + 1)*(2*x + 1)^2*(8*x - 1)

set_option maxHeartbeats 1200000 in
theorem eval_blend0 (n : ℕ) :
    blend0 (fun m => weight m n) = baseC n * (7^0 * polyW0 n) / shiftedD n 0 := by
  simp only [blend0,weight_formula]
  simp [sumC,descProd,T,Fin.sum_univ_six,Fin.prod_univ_six,fallC_zero,polyW0]
  ring

set_option maxHeartbeats 1200000 in
theorem eval_blend1 (n : ℕ) :
    blend1 (fun m => weight m n) = baseC n * (7^1 * polyW1 n) / shiftedD n 1 := by
  simp only [blend1,weight_formula]
  simp [sumC,descProd,T,Fin.sum_univ_six,Fin.prod_univ_six,fallC_zero,fallC_one,polyW1]
  ring

set_option maxHeartbeats 1200000 in
theorem eval_blend2 (n : ℕ) :
    blend2 (fun m => weight m n) = baseC n * (7^2 * polyW2 n) / shiftedD n 2 := by
  simp only [blend2,weight_formula]
  simp [sumC,descProd,T,Fin.sum_univ_six,Fin.prod_univ_six,fallC_zero,fallC_one,polyW2]
  ring

set_option maxHeartbeats 1200000 in
theorem eval_blend3 (n : ℕ) :
    blend3 (fun m => weight m n) = baseC n * (7^3 * polyW3 n) / shiftedD n 3 := by
  simp only [blend3,weight_formula]
  simp [sumC,descProd,T,Fin.sum_univ_six,Fin.prod_univ_six,fallC_zero,fallC_one,polyW3]
  ring

set_option maxHeartbeats 1200000 in
theorem eval_blend4 (n : ℕ) :
    blend4 (fun m => weight m n) = baseC n * (7^4 * polyW4 n) / shiftedD n 4 := by
  simp only [blend4,weight_formula]
  simp [sumC,descProd,T,Fin.sum_univ_six,Fin.prod_univ_six,fallC_zero,fallC_one,polyW4]
  ring

set_option maxHeartbeats 1200000 in
theorem eval_blend5 (n : ℕ) :
    blend5 (fun m => weight m n) = baseC n * (7^5 * polyW5 n) / shiftedD n 5 := by
  simp only [blend5,weight_formula]
  simp [sumC,descProd,T,Fin.sum_univ_six,Fin.prod_univ_six,fallC_zero,fallC_one,fallC_two,polyW5]
  ring

set_option maxHeartbeats 1200000 in
theorem eval_blend6 (n : ℕ) :
    blend6 (fun m => weight m n) = baseC n * (7^6 * polyW6 n) / shiftedD n 6 := by
  simp only [blend6,weight_formula]
  simp [sumC,descProd,T,Fin.sum_univ_six,Fin.prod_univ_six,fallC_zero,fallC_one,fallC_two,polyW6]
  ring

set_option maxHeartbeats 1200000 in
theorem eval_blend7 (n : ℕ) :
    blend7 (fun m => weight m n) = baseC n * (7^7 * polyW7 n) / shiftedD n 7 := by
  simp only [blend7,weight_formula]
  simp [sumC,descProd,T,Fin.sum_univ_six,Fin.prod_univ_six,fallC_zero,fallC_one,fallC_two,polyW7]
  ring

def averageW (n : ℕ) :=
  (7^0 * polyW0 n / shiftedD n 0) +
  (7^1 * polyW1 n / shiftedD n 1) +
  (7^2 * polyW2 n / shiftedD n 2) +
  (7^3 * polyW3 n / shiftedD n 3) +
  (7^4 * polyW4 n / shiftedD n 4) +
  (7^5 * polyW5 n / shiftedD n 5) +
  (7^6 * polyW6 n / shiftedD n 6) +
  (7^7 * polyW7 n / shiftedD n 7)

theorem eval_blend (n : ℕ) : blend (fun m => weight m n) = baseC n * averageW n := by
  rw [blend,eval_blend0,eval_blend1,eval_blend2,eval_blend3,
    eval_blend4,eval_blend5,eval_blend6,eval_blend7,averageW]
  ring

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def leading (x : ℂ) : ℂ := (8*x+1)*(8*x+2)*(8*x+3)*(8*x+4)*(8*x+5)
def trailing (x : ℂ) : ℂ := (2*x+1)^2*(2*x+2)
def prefC (n : ℕ) : ℂ :=
  ((8*n).factorial : ℂ) / (7^(8*n)*((2*n).factorial : ℂ)^2*(n.factorial:ℂ)^4)
def numC (x : ℂ) : ℂ := 209610*x^3+149637*x^2+25824*x+1440

theorem fac_leading (n : ℕ) :
    ((8*n+5).factorial:ℂ) = ((8*n).factorial:ℂ)*leading n := by
  rw [Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ,
    Nat.factorial_succ]
  push_cast
  unfold leading
  ring

theorem fac_trailing (n : ℕ) :
    facProd (T n) = ((2*n).factorial:ℂ)^2 * (n.factorial:ℂ)^4 * trailing n := by
  simp [facProd,T,Fin.prod_univ_six]
  rw [Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  unfold trailing
  ring

theorem baseC_norm (n : ℕ) :
    baseC n = prefC n * (4/7) * leading n / trailing n := by
  rw [baseC,fac_leading,fac_trailing,prefC]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem shiftedD_0 (n : ℕ) : shiftedD n 0 = 1 := fallC_zero _

theorem shiftedD_1 (n : ℕ) :
    shiftedD n 1 = (8*(n:ℂ)+5)*shiftedD n 0 := by
  unfold shiftedD
  rw [fallC_succ]
  push_cast
  ring

theorem shiftedD_2 (n : ℕ) :
    shiftedD n 2 = (8*(n:ℂ)+4)*shiftedD n 1 := by
  unfold shiftedD
  rw [fallC_succ]
  push_cast
  ring

theorem shiftedD_3 (n : ℕ) :
    shiftedD n 3 = (8*(n:ℂ)+3)*shiftedD n 2 := by
  unfold shiftedD
  rw [fallC_succ]
  push_cast
  ring

theorem shiftedD_4 (n : ℕ) :
    shiftedD n 4 = (8*(n:ℂ)+2)*shiftedD n 3 := by
  unfold shiftedD
  rw [fallC_succ]
  push_cast
  ring

theorem shiftedD_5 (n : ℕ) :
    shiftedD n 5 = (8*(n:ℂ)+1)*shiftedD n 4 := by
  unfold shiftedD
  rw [fallC_succ]
  push_cast
  ring

theorem shiftedD_6 (n : ℕ) :
    shiftedD n 6 = (8*(n:ℂ))*shiftedD n 5 := by
  unfold shiftedD
  rw [fallC_succ]
  push_cast
  ring

theorem shiftedD_7 (n : ℕ) :
    shiftedD n 7 = (8*(n:ℂ)-1)*shiftedD n 6 := by
  unfold shiftedD
  rw [fallC_succ]
  push_cast
  ring

set_option maxHeartbeats 2400000 in
theorem fraction_norm (n : ℕ) :
    (4/7) * leading n / trailing n * averageW n = numC n / (2*(n:ℂ)+1) := by
  rw [leading,trailing,numC,averageW,shiftedD_7,shiftedD_6,shiftedD_5,shiftedD_4,
    shiftedD_3,shiftedD_2,shiftedD_1,shiftedD_0]
  by_cases hn : n=0
  · subst n
    norm_num [polyW0,polyW1,polyW2,polyW3,polyW4,polyW5,polyW6,polyW7]
  have h0 : (n:ℂ)≠0 := by exact_mod_cast hn
  have hm : 8*(n:ℂ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (show 8*n≠1 by omega))
  have h81 : 8*(n:ℂ)+1≠0 := by exact_mod_cast (show 8*n+1≠0 by omega)
  have h82 : 8*(n:ℂ)+2≠0 := by exact_mod_cast (show 8*n+2≠0 by omega)
  have h83 : 8*(n:ℂ)+3≠0 := by exact_mod_cast (show 8*n+3≠0 by omega)
  have h84 : 8*(n:ℂ)+4≠0 := by exact_mod_cast (show 8*n+4≠0 by omega)
  have h85 : 8*(n:ℂ)+5≠0 := by exact_mod_cast (show 8*n+5≠0 by omega)
  have h21 : 2*(n:ℂ)+1≠0 := by exact_mod_cast (show 2*n+1≠0 by omega)
  have h22 : 2*(n:ℂ)+2≠0 := by exact_mod_cast (show 2*n+2≠0 by omega)
  field_simp [h0,hm,h81,h82,h83,h84,h85,h21,h22]
  have h21' : (n:ℂ)*2+1≠0 := by rw [mul_comm];exact h21
  rw [div_eq_div_iff (pow_ne_zero 2 h21') h21']
  unfold polyW0 polyW1 polyW2 polyW3 polyW4 polyW5 polyW6 polyW7
  ring

theorem final_coefficient (n : ℕ) :
    blend (fun m => weight m n) = prefC n * numC n / (2*(n:ℂ)+1) := by
  rw [eval_blend,baseC_norm,mul_div_assoc (prefC n) (numC n) _,← fraction_norm]
  ring

end
end ChowFour

namespace ChowFour
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem normC_value :
    normC * (4*(Real.pi:ℂ)^3) = 16807 / (Real.pi:ℂ)^2 := by
  rw [normC,period]
  push_cast
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp [hp]
  norm_num

theorem chowIV :
    HasSum (fun n : ℕ => prefC n * numC n / (2*(n:ℂ)+1)) (16807 / (Real.pi:ℂ)^2) := by
  have h := transfer_blend.2
  simp_rw [kernelP_expansion,final_coefficient] at h
  rw [kernelP_integral,normC_value] at h
  exact h

end
end ChowFour

open ChowFour in
theorem OMA.solution : OMA.R_mo_514194_R1.H3 := by
  unfold OMA.R_mo_514194_R1.H3 OMA.S_mo_514194.SeriesEquals
  apply HasSum.tendsto_sum_nat
  apply Complex.hasSum_ofReal.mp
  push_cast
  exact chowIV
