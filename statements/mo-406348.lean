import Mathlib

/-!
# An analytic metric with uniformly distributed scalar curvature

Source: https://mathoverflow.net/questions/406348, Ali Taghavi.
The higher-dimensional existence question, including analyticity (dimension 3).
This is not the separate Gaussian curvature question for surfaces.
Credit: @damred

We ask for a metric on the compact unit 3-sphere, given by restriction
of a real analytic positive definite symmetric bilinear field. In particular
the tensor is defined also on the two exceptional circles in Hopf coordinates.
On their complement we use t = |z₁|² and the two angles, and ask for a
diagonal pullback depending only on t. We compute the scalar curvature by
the Christoffel formula and ask for its analytic extension to the sphere.

Riemannian volume in these coordinates has density √det(g). The two omitted
circles have zero 3-volume for every smooth metric, as do angular seams;
the angle intervals cover each regular point exactly once. Uniformity is
the normalized volume identity for every Borel set, with a nontrivial interval.
-/

namespace OMA.S_mo_406348

noncomputable section

open Set Real MeasureTheory

abbrev V := (ℝ × ℝ) × (ℝ × ℝ)
abbrev Tensor := V → V → V → ℝ
abbrev Diag := Fin 3 → ℝ → ℝ

def radiusSq (x : V) := x.1.1^2 + x.1.2^2

def sphere3 : Set V := {x | radiusSq x + (x.2.1^2 + x.2.2^2) = 1}

def AnalyticMetric (g : Tensor) : Prop :=
  AnalyticOnNhd ℝ (fun p : V × V × V => g p.1 p.2.1 p.2.2) univ ∧
  ∀ x ∈ sphere3, (∀ v w, g x v w = g x w v) ∧
    (∀ v w u, g x (v+w) u = g x v u + g x w u) ∧
    (∀ (a : ℝ) v w, g x (a • v) w = a * g x v w) ∧
    ∀ v, v ≠ 0 → 0 < g x v v

def hopf (t a b : ℝ) : V :=
  ((√t * cos a, √t * sin a), (√(1-t) * cos b, √(1-t) * sin b))

def coords := Ioo (0:ℝ) 1 ×ˢ (Ioc (-π) π ×ˢ Ioc (-π) π)

def regular := {x ∈ sphere3 | radiusSq x ∈ Ioo (0:ℝ) 1}

def basis (t a b : ℝ) : Fin 3 → V :=
  ![deriv (fun s => hopf s a b) t, deriv (fun s => hopf t s b) a,
    deriv (fun s => hopf t a s) b]

def DiagonalChart (g : Tensor) (d : Diag) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) 1, (∀ i, 0 < d i t) ∧
    ∀ a b i j, g (hopf t a b) (basis t a b i) (basis t a b j) =
      if i = j then d i t else 0

/-- Coordinate partials for functions depending only on the radial variable. -/
def part (i : Fin 3) (f : ℝ → ℝ) (t : ℝ) := if i = 0 then deriv f t else 0

def gamma (d : Diag) (k i j : Fin 3) (t : ℝ) : ℝ :=
  ((if k = j then part i (d k) t else 0) +
   (if k = i then part j (d k) t else 0) -
   (if i = j then part k (d i) t else 0)) / (2 * d k t)

/-- Scalar curvature: the inverse-metric trace of Ricci for this diagonal chart. -/
def scalar (d : Diag) (t : ℝ) : ℝ :=
  ∑ i, (∑ k, (part k (gamma d k i i) t - part i (gamma d k k i) t +
    ∑ j, (gamma d k k j t * gamma d j i i t -
      gamma d k i j t * gamma d j k i t))) / d i t

def vol (d : Diag) (A : Set V) : ℝ :=
  ∫ t in Ioo (0:ℝ) 1, ∫ a in Ioc (-π) π, ∫ b in Ioc (-π) π,
    A.indicator (fun _ => √(d 0 t * d 1 t * d 2 t)) (hopf t a b)

theorem main : IsCompact sphere3 ∧
    BijOn (fun p : ℝ × ℝ × ℝ => hopf p.1 p.2.1 p.2.2) coords regular ∧
    ∃ (g : Tensor) (d : Diag) (R : V → ℝ) (l u : ℝ),
      AnalyticMetric g ∧ DiagonalChart g d ∧ AnalyticOnNhd ℝ R sphere3 ∧
      (∀ x ∈ regular, R x = scalar d (radiusSq x)) ∧
      l < u ∧ 0 < vol d sphere3 ∧
      ∀ S : Set ℝ, MeasurableSet S →
        vol d (R ⁻¹' S) / vol d sphere3 = volume.real (Ioo l u ∩ S) / (u-l) := by
  sorry

end

end OMA.S_mo_406348
