import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistPhase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistTransfer
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowQuadraticHol

/-! The developing germ over a lifted fibre chart in the waist plane. -/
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

open Physical.Holonomy.Goldman.Periods.Reflection

local notation "t" => MarkedFlow.waistCoord flow S k
variable {A T : SL(2, ℝ)} {w : ℂ}
local notation "a₀" => c₀ x
local notation "i₀" => UpperHalfPlane.I

theorem MarkedFlow.waist_reads (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (hw : w ∈ flow.waistOpen S k T) :
    ∃ g : Y × ℂ → ℂ,
      (∀ᶠ p in 𝓝 (a₀, t T w), RegularMap g p) ∧
      (φ =ᶠ[𝓝 (a₀, t T w)] poincareLog g) ∧
      (∀ᶠ y in 𝓝 w, g (a₀, t T y) = (↑(A • UpperHalfPlane.ofComplex y) : ℂ)) ∧
      ∀ v, flow.Z hc v ∘ waistChart T =ᶠ[𝓝 w] markedCurrent Jₙ g a₀ (c₀ v) ∘ (t T) := by
  have hk : AnalyticAt ℂ (waistChart T) w := waist_chart_analytic T ⟨w,hw.1⟩
  have hz : waistChart T w ∈ 𝔻₀ := diskRead_mem _ _
  have hE := flow.waist_coord_analytic S k hw
  have he := flow.waist_coord_point S k hw
  have ho (j) : (S.disk k).point (t T w) ≠ (Y₀ x).prestable.marks j :=
    he.symm ▸ flow.waist_unmarked _ j
  obtain ⟨b,hb⟩ := flow.disk_reads hc S k hw.2.2 hz ((R).left_inv hw.2.1)
  obtain ⟨hb',_,hp⟩ := flow.base_lift S k hw.2.2 hb
  have hl : ∀ᶠ y in 𝓝 w, b (a₀, t T y) = waistChart T y := by
    obtain ⟨r,hr',hi⟩ := flow.projection_inj hz
    have hl₁ : Tendsto (fun y => b (a₀, t T y)) (𝓝 w) (𝓝 (waistChart T w)) := by
      rw [← hb.1.1]
      exact (hb'.comp hE).continuousAt.tendsto
    filter_upwards [(flow.waist_open S k T).eventually_mem hw,
      hE.continuousAt.eventually hp,hl₁.eventually (ball_mem_nhds _ hr'),
      hk.continuousAt.eventually (ball_mem_nhds _ hr')] with y hy hu hy₁ hy₂
    exact hi hy₁ hy₂ (hu.trans ((R).left_inv hy.2.1))
  refine ⟨flow.branch b,hb.2,flow.log_eq S k hw.2.2 ho hb,?_,fun v => ?_⟩
  · filter_upwards [hl] with y hy
    rw [MarkedFlow.branch,MarkedFlow.transit,ContinuousLinearEquiv.symm_apply_apply,
      hy,waistChart,ht]
  filter_upwards [hl,hE.continuousAt.eventually (flow.reads_near hb)] with y hy hy'
  change flow.Z hc v (waistChart T y) = _
  rw [← hy]
  exact flow.Z_at hc v hy'

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
