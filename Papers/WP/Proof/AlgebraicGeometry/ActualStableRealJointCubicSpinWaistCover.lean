import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistPlane
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowTraceLog
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusPositive

/-! The physical waist in the original fibre atlas. -/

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

theorem MarkedFlow.waist_unmarked (w : ℂ) (j : Fin n) :
    (flow.projection w).point ≠ (Y₀ x).prestable.marks j := by
  have hh := (reference_range Pₙ flow.anchor (flow.projection w)).mpr
    ⟨flow.F.symm (diskLift flow.b.toSL2R w),rfl⟩ j
  rw [flow.source.1] at hh
  exact fun he => hh (Surface.ext he)

def MarkedFlow.waistCoord (T : SL₂) (w : ℂ) := R (flow.projection (waistChart T w))

def MarkedFlow.waistOpen (T : SL₂) := {w : ℂ | 0 < w.im ∧
  flow.projection (waistChart T w) ∈ (R).source ∧
  flow.waistCoord S k T w ∈ ball (0 : ℂ) (S.disk k).small.r}

variable {T : SL(2, ℝ)} {w : ℂ}

theorem MarkedFlow.waist_coord_analytic (hw : w ∈ flow.waistOpen S k T) :
    AnalyticAt ℂ (flow.waistCoord S k T) w := by
  have hk : AnalyticAt ℂ (waistChart T) w := waist_chart_analytic T ⟨w,hw.1⟩
  have hz : waistChart T w ∈ 𝔻₀ := diskRead_mem _ _
  have hd : AnalyticAt ℂ (R ∘ flow.projection) (waistChart T w) :=
    (plane_regular hr (Y₀ x) flow.b.toSL2R flow.source (S.disk k) hz hw.2.1).1
  exact hd.comp hk

theorem MarkedFlow.waist_open (T : SL₂) : IsOpen (flow.waistOpen S k T) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have hk : AnalyticAt ℂ (waistChart T) w := waist_chart_analytic T ⟨w,hw.1⟩
  have hz : waistChart T w ∈ 𝔻₀ := diskRead_mem _ _
  have hp := (flow.projection_smooth hz).continuousAt.comp hk.continuousAt
  have hq := (flow.waist_coord_analytic S k hw).continuousAt
  filter_upwards [Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hw.1),
    hp.eventually ((R).open_source.eventually_mem hw.2.1),
    hq.eventually (isOpen_ball.eventually_mem hw.2.2)] with y hy hy' hy''
  exact ⟨hy,hy',hy''⟩

theorem MarkedFlow.waist_coord_injective {D : Set ℂ}
    (hi : InjOn (flow.projection ∘ waistChart T) D) :
    InjOn (flow.waistCoord S k T) (D ∩ flow.waistOpen S k T) := by
  intro u hu v hv he
  exact hi hu.1 hv.1 ((R).injOn hu.2.2.1 hv.2.2.1 he)

theorem MarkedFlow.waist_coord_point (hw : w ∈ flow.waistOpen S k T) :
    (S.disk k).point (flow.waistCoord S k T w) = (flow.projection (waistChart T w)).point :=
  (coordinate_spec hr (S.disk k) hw.2.1).2

theorem MarkedFlow.waist_coord_active (hw : 0 < w.im)
    (h : (S.disk k).cutoff (flow.projection (waistChart T w)).point ≠ 0) :
    w ∈ flow.waistOpen S k T := by
  obtain ⟨z,hz,he⟩ := (S.disk k).cutoff_support h
  have hs := (S.disk k).half_small hz
  have hd := ball_subset_ball (S.disk k).small_lt.le hs
  have hm : flow.projection (waistChart T w) ∈ (R).source := ⟨z,hd,he⟩
  have he' : flow.waistCoord S k T w = z := by
    obtain ⟨hu,hu'⟩ := coordinate_spec hr (S.disk k) hm
    exact (S.disk k).inj (ball_subset_closedBall hu) (ball_subset_closedBall hd)
      (hu'.trans he.symm)
  exact ⟨hw,hm,he'.symm ▸ hs⟩

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
