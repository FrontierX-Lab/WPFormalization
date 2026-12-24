import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic

/-! Normal two-dimensional conformal data on an ALREADY given complex
manifold.  No filled carrier, complex structure or metric is constructed here.
The coefficient is the metric weight w=rho^2, so its Euclidean area density
is w, its speed factor is sqrt(w), and K=-Delta(log w)/(2w). -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace WP.V5.Geometry.ConformalNormal

variable (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]

structure CountableAtlas where
  chart : ℕ → OpenPartialHomeomorph M ℂ
  mem_atlas : ∀ i, chart i ∈ atlas ℂ M
  cover : ∀ p : M, ∃ i : ℕ, p ∈ (chart i).source

/-- These are coordinate functions and their exact change-of-coordinate
law, not independently specified area/curvature/injectivity predicates. -/
structure AtlasWeight (A : CountableAtlas M) where
  weight : ℕ → ℂ → ℝ
  positive : ∀ i z, z ∈ (A.chart i).target → 0 < weight i z
  continuous : ∀ i, ContinuousOn (weight i) (A.chart i).target
  transition : ∀ i j z, z ∈ ((A.chart i).symm.trans (A.chart j)).source →
    weight i z = weight j ((A.chart j) ((A.chart i).symm z)) *
      ‖deriv ((A.chart i).symm.trans (A.chart j)) z‖ ^ 2

/-- Smoothness is REAL C-infinity, not real-analytic and not complex
differentiability of a nonconstant real coefficient. -/
def SmoothWeight {A : CountableAtlas M} (w : AtlasWeight M A) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (w.weight i) (A.chart i).target

variable {M}

def chartIndex (A : CountableAtlas M) (p : M) : ℕ := by
  classical
  exact Nat.find (A.cover p)

theorem chartIndex_mem (A : CountableAtlas M) (p : M) :
    p ∈ (A.chart (chartIndex A p)).source := by
  classical
  exact Nat.find_spec (A.cover p)

def pointWeight {A : CountableAtlas M} (w : AtlasWeight M A) (p : M) : ℝ :=
  w.weight (chartIndex A p) ((A.chart (chartIndex A p)) p)

theorem pointWeight_pos {A : CountableAtlas M} (w : AtlasWeight M A) (p : M) :
    0 < pointWeight w p :=
  w.positive _ _ ((A.chart _).map_source (chartIndex_mem A p))

/-- The two actual real coordinate second derivatives on C=R^2. -/
def euclideanLaplacian (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fun q => fderiv ℝ f q (1 : ℂ)) z (1 : ℂ) +
  fderiv ℝ (fun q => fderiv ℝ f q Complex.I) z Complex.I

def localCurvature {A : CountableAtlas M} (w : AtlasWeight M A)
    (i : ℕ) (z : ℂ) : ℝ :=
  -euclideanLaplacian (fun q => Real.log (w.weight i q)) z / (2 * w.weight i z)

def gaussianCurvature {A : CountableAtlas M} (w : AtlasWeight M A) (p : M) : ℝ :=
  localCurvature w (chartIndex A p) ((A.chart (chartIndex A p)) p)

def coordinateInner {A : CountableAtlas M} (w : AtlasWeight M A)
    (i : ℕ) (z v u : ℂ) : ℝ := w.weight i z * inner ℝ v u

def coordinateSpeed {A : CountableAtlas M} (w : AtlasWeight M A)
    (i : ℕ) (z v : ℂ) : ℝ := Real.sqrt (w.weight i z) * ‖v‖

theorem coordinateInner_pos {A : CountableAtlas M} (w : AtlasWeight M A)
    (i : ℕ) (z v : ℂ) (hz : z ∈ (A.chart i).target) (hv : v ≠ 0) :
    0 < coordinateInner w i z v v := by
  unfold coordinateInner
  rw [real_inner_self_eq_norm_sq]
  exact mul_pos (w.positive i z hz) (sq_pos_of_pos (norm_pos_iff.mpr hv))

theorem coordinateSpeed_sq {A : CountableAtlas M} (w : AtlasWeight M A)
    (i : ℕ) (z v : ℂ) (hz : z ∈ (A.chart i).target) :
    coordinateSpeed w i z v ^ 2 = coordinateInner w i z v v := by
  unfold coordinateSpeed coordinateInner
  rw [mul_pow, Real.sq_sqrt (w.positive i z hz).le, real_inner_self_eq_norm_sq]

end WP.V5.Geometry.ConformalNormal
