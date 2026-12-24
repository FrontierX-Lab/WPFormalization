import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutVariableOriginal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnContinuous

/-! Operations on a single circle correction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical


open ContinuousAlternatingMap
namespace Boundary


open Pieces Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves Physical.Liouville
open scoped Real

variable {hr} {i : Index (families hr)} {x : RealModel (WP.dimension g n)}
  {N : Scalar hr 0}
local notation "V" => RealModel (WP.dimension g n)
local notation "d₀" => WP.dimension g n
local notation "J" => SmoothCurves.rotation d₀

open Surgery




theorem turn_measurable (N : Scalar hr 0) (H : Height hr) (w : Cutoff (domains hr))
    {a : ℝ} {μ δ : V → ℝ} {θ : V → Alt d₀ 1} {A : V → Alt d₀ 2}
    (ht : ∀ x ∈ smoothPart hr w, BandActive a μ θ A x)
    (hp : ∀ x ∈ smoothPart hr w, 0 < δ x ∧ ContDiffAt ℝ ∞ δ x) :
    AEStronglyMeasurable (fun x => w.realWeight x *
      liouville (N.metrics.curvature 0 w.target x + turn a μ δ θ A x)) volume := by
  let G := N.metrics.gauge 0 H
  have hv : ContinuousOn (G.limit 0 w.target) (smoothPart hr w) := by
    intro x hx
    have hc := ((charts hr).C.smoothAt (smoothSlice hr 0).val w.target hx.2.1).continuousAt
    have hd := ((G.form_smooth w.target).contDiffAt
      ((smooth_open hr w.target).mem_nhds hx.2)).continuousAt_fderiv (by simp)
    have he : ContinuousAt (extDeriv (G.form w.target)) x :=
      (alternatizeUncurryFinCLM (n := 1) ℝ V ℝ).continuous.continuousAt.comp hd
    apply (hc.add he).continuousWithinAt.congr
    · exact fun _ hz => indicator_of_mem hz.2 _
    exact indicator_of_mem hx.2 _
  have hw : ContinuousOn (turn a μ δ θ A) (smoothPart hr w) := fun x hx =>
    ((ht x hx).continuous (hp x hx).2 (hp x hx).1).continuousWithinAt
  let f := fun x => w.realWeight x * liouville (G.limit 0 w.target x + turn a μ δ θ A x)
  have hf : ContinuousOn f (smoothPart hr w) :=
    w.smoothReal.continuous.continuousOn.mul
      ((liouville_continuous d₀).comp_continuousOn (hv.add hw))
  have hs := smooth_measurable hr w
  refine ((aestronglyMeasurable_indicator_iff hs).mpr
    (hf.aestronglyMeasurable hs)).congr ?_
  filter_upwards [smooth_full hr w] with x hx
  by_cases ht : x ∈ smoothPart hr w
  · rw [indicator_of_mem ht]
    unfold f G
    rw [N.metrics.limit_eq 0 H _ ht.2]
  have hz : w.realWeight x = 0 := by
    by_contra hn
    exact ht (hx (w.supportReal hn))
  rw [indicator_of_notMem ht, hz, zero_mul]


end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
