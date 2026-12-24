import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistTransfer

/-! Comparison of the embedded cylinder energy with the full native trace. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Path

variable {g n : ℕ} {hr : 2 < 2 * g + n}
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable {i : Index (families hr)}
local notation "Y₀" u:max => Pieces.curve (domains hr) i (c₀ u)

local notation "Rₙ" => actualWPReference g n hr
local notation "Pₙ" => actualWPPeripheral g n hr
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains hr) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g n)}
    [Smooth ((domains hr).curve i (complexify (WP.dimension g n) x)).prestable.projection]
    (flow : MarkedFlow hr i x)


open Drop Drop.Genus Pieces.Moving Pieces.Moving.FibreIntegral Relative
open scoped Matrix.Norms.Elementwise

local notation "Jₙ" => Hermitian.J (WP.dimension g n)
local notation "Jv" v:max => SmoothCurves.rotation (WP.dimension g n) v
variable (S : System (Drop.forget hr) ((domains hr).curve i (complexify (WP.dimension g n) x)))
  (k : Fin S.size)
local notation "φ" => leafLog (markedMetric hr) (And.left (MarkedFlow.valid flow)) S k
local notation "R" => diskChart hr (Y₀ x) (S.disk k)

variable (hc : MarkedFlow.Control hr i flow) (v : RealModel (WP.dimension g n))
  {T : SL(2, ℝ)} {L : ℝ}

def MarkedFlow.waistPatch (T : SL₂) (L : ℝ) :=
  (waistRegion L ∩ flow.waistOpen S k T).indicator
    (fun w => flow.waistShare S k T w * flow.waistTrace hc T v w)

theorem MarkedFlow.waist_patch_bound (hi : InjOn (flow.waistFibre T) (waistRectangle L)) :
    Integrable (flow.waistPatch S k hc v T L) ∧
    (∫ z, flow.waistPatch S k hc v T L z) ≤ ∫ z, flow.waistPiece S k v z := by
  let U := waistRegion L ∩ flow.waistOpen S k T
  let e := flow.waistCoord S k T
  let F := flow.waistPiece S k v
  have hm : MeasurableSet U :=
    (waist_region_measurable L).inter (flow.waist_open S k T).measurableSet
  have hj : InjOn e U := flow.waist_coord_injective S k (flow.waist_region_injective hi)
  have hd (z : ℂ) (hz : z ∈ U) : HasFDerivWithinAt e (fderiv ℝ e z) U z :=
    ((flow.waist_coord_analytic S k hz.2).differentiableAt.restrictScalars ℝ).hasFDerivAt
      |>.hasFDerivWithinAt
  have he : EqOn (fun w => flow.waistShare S k T w * flow.waistTrace hc T v w)
      (fun w => |(fderiv ℝ e w).det| • F (e w)) U :=
    fun _ hz => flow.waist_transfer S k hc v hz.2
  have hf : Integrable F := flow.waist_piece_integrable S k v
  rw [waistPatch,integrable_indicator_iff hm,integral_indicator hm]
  constructor
  · have ht := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume hm hd hj F).mp hf.integrableOn
    exact ht.congr_fun he.symm hm
  · rw [setIntegral_congr_fun hm he,
      ← integral_image_eq_integral_abs_det_fderiv_smul volume hm hd hj F]
    exact setIntegral_le_integral hf (flow.waist_piece_nonneg S k v)

theorem MarkedFlow.waist_patch_sum (T : SL₂) (L : ℝ) (w : ℂ) :
    ∑ k, flow.waistPatch S k hc v T L w =
      (waistRegion L).indicator (flow.waistTrace hc T v) w := by
  by_cases h : w ∈ waistRegion L
  · rw [indicator_of_mem h]
    have he (j : Fin S.size) : flow.waistPatch S j hc v T L w =
        flow.waistShare S j T w * flow.waistTrace hc T v w := by
      by_cases hj : w ∈ flow.waistOpen S j T
      · rw [waistPatch,indicator_of_mem (show w ∈ _ ∩ _ from ⟨h,hj⟩)]
      have hz : (S.disk j).cutoff (flow.projection (waistChart T w)).point = 0 :=
        Classical.byContradiction fun hn =>
          hj (flow.waist_coord_active S j (waist_region_upper h) hn)
      rw [waistPatch, indicator_of_notMem (fun hh => hj hh.2),waistShare]
      simp only [hz,zero_div,zero_mul]
    simp_rw [he,← Finset.sum_mul,flow.waist_share_sum,one_mul]
  · rw [indicator_of_notMem h]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [waistPatch,indicator_of_notMem (fun hh => h hh.1)]

theorem MarkedFlow.waist_area_le_native (hi : InjOn (flow.waistFibre T) (waistRectangle L)) :
    (∫ p in waistRectangle L, flow.waistArea hc T v p) ≤
      nativeTrace flow.valid.1 S (c₀ v) (Jₙ (c₀ v)) := by
  have hsum := funext (flow.waist_patch_sum S hc v T L)
  rw [flow.waist_area_eq, ← integral_indicator (waist_region_measurable L),← hsum,
    integral_finsetSum _ (fun k _ => (flow.waist_patch_bound S k hc v hi).1)]
  exact Finset.sum_le_sum fun k _ => (flow.waist_patch_bound S k hc v hi).2

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
