import Mathlib

/-!
# Maximizers of average centralness at fixed area and diameter

Source: https://mathoverflow.net/questions/414317
Nandakumar R and K Sheshadri, question (2)(a), maximization.
This is the centralness question, not the separate depth question.
Credit: @damred

We use compact convex regions of unit Lebesgue area; the diameter parameter
is Euclidean (specified by its square). For an interior point p, a number
t ∈ [0,1] bounds every shorter-to-longer chord ratio from below exactly
when p + t • (p - q) belongs to K for all q ∈ K: take q to be the farther
endpoint on each chord. This gives the usual zero value on the boundary.
We use the layer-cake formula for the average: integrate the areas of the
superlevel sets over [0,1]. There is no area denominator since the area is one.
-/

namespace OMA.S_mo_414317

open Set MeasureTheory

abbrev Plane := ℝ × ℝ

def sqDist (p q : Plane) : ℝ := (p.1 - q.1)^2 + (p.2 - q.2)^2

def Feasible (D : ℝ) (K : Set Plane) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ volume.real K = 1 ∧
  (∀ p ∈ K, ∀ q ∈ K, sqDist p q ≤ D) ∧ ∃ p ∈ K, ∃ q ∈ K, sqDist p q = D

def centralRegion (K : Set Plane) (t : ℝ) : Set Plane :=
  {p ∈ K | ∀ q ∈ K, (1+t) • p - t • q ∈ K}

noncomputable def average (K : Set Plane) : ℝ :=
  ∫ t in Ioc (0 : ℝ) 1, volume.real (centralRegion K t)

def SymmetricAbout (K : Set Plane) (c : Plane) : Prop :=
  ∀ p ∈ K, (2 : ℝ) • c - p ∈ K

theorem main : ∀ (D : ℝ) (K : Set Plane), Feasible D K →
    ((∀ L : Set Plane, Feasible D L → average L ≤ average K) ↔
      ∃ c : Plane, SymmetricAbout K c) := by
  sorry

end OMA.S_mo_414317
