import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricValue

/-! Controlling one actual disk via a possibly unbounded coordinate panel. -/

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

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary


local notation "O" => OpenPartialHomeomorph ℂ ℂ

def panel (δ : O) (f : ℂ → ℝ) :=
  δ.source.indicator (fun z => |(fderiv ℝ δ z).det| * ‖f (δ z)‖)

theorem panel_nonneg (δ : O) (f : ℂ → ℝ) (z : ℂ) :
    0 ≤ panel δ f z :=
  indicator_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)) z

theorem panel_integral (δ : O) {f : ℂ → ℝ} (hf : Measurable f)
    (hd : ∀ z ∈ δ.source, DifferentiableAt ℝ δ z)
    {b : ℂ → ℝ} (hb : Integrable b) (h : ∀ᵐ z, panel δ f z ≤ b z) :
    Integrable (panel δ f) ∧ Integrable (δ.target.indicator (fun z => ‖f z‖)) ∧
    (∫ z, δ.target.indicator (fun w => ‖f w‖) z) = ∫ z, panel δ f z := by
  have hs := δ.open_source.measurableSet
  have ht := δ.open_target.measurableSet
  have hm : Measurable (fun z => |(fderiv ℝ δ z).det|) :=
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ δ)).abs
  have hi : IntegrableOn (fun z => |(fderiv ℝ δ z).det| * ‖f (δ z)‖) δ.source := by
    refine hb.integrableOn.mono'
      (hm.aestronglyMeasurable.mul
        (hf.norm.comp_aemeasurable (δ.continuousOn.aemeasurable hs)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae h] with z hz he
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    rwa [panel, indicator_of_mem hz] at he
  have hg (z) (hz : z ∈ δ.source) := (hd z hz).hasFDerivAt.hasFDerivWithinAt
    (s := δ.source)
  refine ⟨(integrable_indicator_iff hs).mpr hi, (integrable_indicator_iff ht).mpr ?_, ?_⟩
  · rw [← δ.image_source_eq_target]
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hg δ.injOn
      (fun z => ‖f z‖)).mpr hi
  rw [panel, integral_indicator ht, integral_indicator hs, ← δ.image_source_eq_target]
  exact integral_image_eq_integral_abs_det_fderiv_smul volume hs hg δ.injOn (fun z => ‖f z‖)

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
