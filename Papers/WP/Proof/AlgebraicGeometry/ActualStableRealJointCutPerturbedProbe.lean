import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPerturbedArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryArea

/-! An L¹ bound with moving, merely measurable perturbations on the smooth chart. -/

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

theorem weighted_perturbation (N : Scalar hr 0) (H : Height hr) (w : Cutoff (domains hr))
    (h : UniformPerturbations N H w) (A : ℕ → V → Alt d₀ 2)
    (ha : ∀ n, AEStronglyMeasurable (A n) (volume.restrict (smoothPart hr w)))
    {R : ℝ} (hR : 0 ≤ R) (hab : ∀ n, ∀ x ∈ smoothPart hr w, ‖A n x‖ ≤ R) :
    let B := fun j => (regular hr 0 ((N.metrics.gauge 0 H).truncate j)).val.val w.target
    let f := fun j x => w.realWeight x * liouville (B j x + A j x)
    ∃ C : ℝ, ∀ j, Integrable (f j) ∧ ∫ x, ‖f j x‖ ≤ C := by
  intro B f
  obtain ⟨b, hb, hn, hv⟩ := h R hR
  obtain ⟨c, hc⟩ := w.compactReal.exists_bound_of_continuousOn w.smoothReal.continuous.continuousOn
  let t := smoothPart hr w
  refine ⟨∫ x, |c| * b x, fun j => ?_⟩
  have ht := smooth_measurable hr w
  have hm : AEStronglyMeasurable (f j) volume := by
    have hs : ContinuousOn (B j) t :=
      ((regular hr 0 ((N.metrics.gauge 0 H).truncate j)).val.property.1 w.target).continuousOn.mono
        fun _ hx => w.inside hx.1
    have hm : AEStronglyMeasurable (f j) (volume.restrict t) :=
      w.smoothReal.continuous.aestronglyMeasurable.mul
        ((liouville_continuous d₀).comp_aestronglyMeasurable
          ((hs.aestronglyMeasurable ht).add (ha j)))
    refine ((aestronglyMeasurable_indicator_iff ht).mpr hm).congr ?_
    filter_upwards [smooth_full hr w] with x hx
    by_cases h' : x ∈ t
    · exact indicator_of_mem h' _
    rw [indicator_of_notMem h', show f j x = 0 from ?_]
    have hz : w.realWeight x = 0 := by
      by_contra h'
      exact ‹x ∉ t› (hx (w.supportReal h'))
    exact mul_eq_zero_of_left hz _
  have hle : ∀ᵐ x, ‖f j x‖ ≤ |c| * b x := by
    filter_upwards [smooth_full hr w] with x hx
    by_cases h' : w.realWeight x = 0
    · simp only [f, h', zero_mul, norm_zero]
      exact mul_nonneg (abs_nonneg _) (hn _)
    have hx' := hx (w.supportReal h')
    unfold f
    rw [norm_mul]
    exact mul_le_mul ((hc _ (w.supportReal h')).trans (le_abs_self c))
      (hv x hx' j _ (hab j x hx')) (norm_nonneg _) (abs_nonneg _)
  have hi := (hb.const_mul |c|).mono' hm hle
  exact ⟨hi, integral_mono_ae hi.norm (hb.const_mul |c|) hle⟩

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
