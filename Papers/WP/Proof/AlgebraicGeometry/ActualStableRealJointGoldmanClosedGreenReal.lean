import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedPrimitive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesCompact

/-! Compact scalar derivatives integrated over a right half-plane. -/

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

theorem measurable_right : MeasurableSet Ω :=
  measurableSet_lt measurable_const Complex.measurable_re

theorem re_derivative (x y : ℝ) :
    HasDerivAt (fun t => p (t,y)) (1 : ℂ) x := by
  have he : (fun t => p (t,y)) = fun t => Complex.ofRealCLM t + y * Complex.I := by
    funext t
    apply Complex.ext <;> simp
  rw [he]
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using
    (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (y * Complex.I)

theorem im_derivative (x y : ℝ) :
    HasDerivAt (fun t => p (x,t)) Complex.I y := by
  have he : (fun t => p (x,t)) = fun t => (x : ℂ) + Complex.ofRealCLM t * Complex.I := by
    funext t
    apply Complex.ext <;> simp
  rw [he]
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
    ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)

variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)

include hf hc in
theorem integrable_pair (v : ℂ) :
    Integrable ((fun z => fderiv ℝ f z v) ∘ p) (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  have h := MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod
  exact (h.integrable_comp_emb (p).measurableEmbedding).mpr (Radial.partial_integral hf hc v).1

include hf hc in
theorem right_real :
    (∫ z in Ω, fderiv ℝ f z 1) = -∫ y : ℝ, f (y * Complex.I) := by
  let g (z : ℂ) := fderiv ℝ f z 1
  have h := MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod
  have hi : Integrable (((Ω).indicator g) ∘ p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (h.integrable_comp_emb (p).measurableEmbedding).mpr
      ((Radial.partial_integral hf hc 1).1.indicator measurable_right)
  rw [← integral_indicator measurable_right,← h.integral_comp (p).measurableEmbedding,
    Measure.volume_eq_prod,← integral_neg]
  refine (integral_prod_symm _ hi).trans ?_
  apply integral_congr_ae
  filter_upwards [(integrable_pair hf hc 1).prod_left_ae] with y hy
  change (∫ x : ℝ, (Ioi 0).indicator (fun t => g (p (t,y))) x) = _
  rw [integral_indicator measurableSet_Ioi]
  have h₁ (t : ℝ) : HasDerivAt (fun s => f (p (s,y))) (g (p (t,y))) t :=
    ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (re_derivative t y))
  obtain ⟨a,ha⟩ := (show IsCompact (tsupport f) from hc).bddAbove_image
    Complex.continuous_re.continuousOn
  have ht : Tendsto (fun t => f (p (t,y))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop a] with t ht
    exact (notMem_tsupport_iff_eventuallyEq.mp
      (fun h => ht.not_ge (ha (mem_image_of_mem _ h))) |>.self_of_nhds).symm
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (h₁ 0).continuousAt.continuousWithinAt
    (fun t _ => h₁ t) hy.integrableOn ht,zero_sub]
  rw [show p (0,y) = (y : ℂ) * Complex.I by apply Complex.ext <;> simp]

end Half
end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
