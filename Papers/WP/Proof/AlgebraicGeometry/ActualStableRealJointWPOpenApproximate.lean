import Papers.WP.Proof.Analysis.Cohomology.ActualCompactModelTopStokes
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
/-! Local openness of an equidimensional differentiable map with discrete fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set MeasureTheory Module ContinuousLinearMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree

variable {r : ℕ}
local notation "E" => Fin r → ℝ


variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def bump (n : ℕ) : ContDiffBump (0 : E) :=
  let t := 1 / (n + 1 : ℝ)
  have ht : 0 < t := by unfold t; positivity
  ⟨t / 2,t,half_pos ht,half_lt_self ht⟩

def smooth (f : E → Y) (n : ℕ) : E → Y :=
  (bump n).normed volume ⋆[lsmul ℝ ℝ,volume] f

omit [CompleteSpace Y] in
theorem smooth_all {f : E → Y} (hf : Continuous f) (n : ℕ) :
    ContDiff ℝ ∞ (smooth f n) :=
  (bump n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (bump n).contDiff_normed hf.locallyIntegrable

theorem smooth_derivative {f : E → E} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (n : ℕ) (x : E) : fderiv ℝ (smooth f n) x = smooth (fderiv ℝ f) n x := by
  have hv : Continuous ((bump (r := r) n).normed volume) :=
    ((bump n).contDiff_normed (n := 1)).continuous
  exact (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hv.locallyIntegrable hf x).fderiv

theorem smooth_limit {f : E → Y} (hf : Continuous f) (x : E) :
    Tendsto (fun p : ℕ × E => smooth f p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
  have ht : Tendsto (fun n => (bump (r := r) n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact ContDiffBump.convolution_tendsto_right (μ := volume)
    (φ := fun p : ℕ × E => bump p.1) (g := fun _ => f) (k := Prod.snd)
    (ht.comp tendsto_fst) (Eventually.of_forall fun _ => hf.aestronglyMeasurable)
    ((hf.tendsto x).comp tendsto_snd) tendsto_snd

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree
