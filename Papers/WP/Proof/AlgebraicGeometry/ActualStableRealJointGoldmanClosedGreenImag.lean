import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedGreenReal

/-! The tangential derivative on a right half-plane has no boundary contribution. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
open Metric Function

open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
open Drop.PuncturedStokes
namespace Half

local notation "p" => Complex.measurableEquivRealProd.symm
set_option quotPrecheck false
local notation "Ω" => {z : ℂ | 0 < z.re}


theorem right_imaginary {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ z in Ω, fderiv ℝ f z Complex.I) = 0 := by
  let g (z : ℂ) := fderiv ℝ f z Complex.I
  have h := MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod
  have hi : Integrable (((Ω).indicator g) ∘ p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (h.integrable_comp_emb (p).measurableEmbedding).mpr
      ((Radial.partial_integral hf hc Complex.I).1.indicator measurable_right)
  rw [← integral_indicator measurable_right,← h.integral_comp (p).measurableEmbedding,
    Measure.volume_eq_prod]
  refine (integral_prod _ hi).trans ?_
  have hzero : (∫ _ : ℝ, (0 : ℝ)) = 0 := integral_zero _ _
  refine (integral_congr_ae ?_).trans hzero
  filter_upwards [(integrable_pair hf hc Complex.I).prod_right_ae] with x hx
  have he (y : ℝ) : p (x,y) ∈ Ω ↔ 0 < x := Iff.rfl
  simp only [Function.comp_apply,indicator_apply,he]
  by_cases hxp : 0 < x
  swap
  · simp [hxp]
  simp only [hxp,ite_true]
  have h₁ (t : ℝ) : HasDerivAt (fun s => f (p (x,s))) (g (p (x,t))) t :=
    ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (im_derivative x t))
  obtain ⟨a,ha⟩ := (show IsCompact (tsupport f) from hc).bddAbove_image
    Complex.continuous_im.continuousOn
  obtain ⟨b,hb⟩ := (show IsCompact (tsupport f) from hc).bddBelow_image
    Complex.continuous_im.continuousOn
  have ht : Tendsto (fun t => f (p (x,t))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop a] with t ht
    exact (notMem_tsupport_iff_eventuallyEq.mp
      (fun h => ht.not_ge (ha (mem_image_of_mem _ h))) |>.self_of_nhds).symm
  have hl : Tendsto (fun t => f (p (x,t))) atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot b] with t ht
    exact (notMem_tsupport_iff_eventuallyEq.mp
      (fun h => ht.not_ge (hb (mem_image_of_mem _ h))) |>.self_of_nhds).symm
  exact (integral_of_hasDerivAt_of_tendsto h₁ hx hl ht).trans (sub_zero _)

end Half
end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
