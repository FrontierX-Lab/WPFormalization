import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistJet

/-! Reading the actual fibre quadratic differential in a transported axial frame. -/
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

local notation "Z₀" => (ver (Model (WP.dimension g n)) 1, ver (Model (WP.dimension g n)) Complex.I)

def axisInput (B : SL₂) := (axisDenom B ^ 2)⁻¹ * Complex.I

def MarkedFlow.waistLocalQ (T : SL₂) (v : V) (z : ℂ) :=
  fibre_quadratic flow.valid.1 S k (c₀ v) (t T z) * deriv (t T) z ^ 2

theorem MarkedFlow.waist_local_read (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (B : SL₂) (hw : axisMap B Complex.I ∈ flow.waistOpen S k T) (v : V) (c : ℂ) :
    let z := axisMap B Complex.I
    trace (generator (A * B)) (fderiv ℝ (flow.Z hc v ∘ waistChart T) z (axisInput B * c)) =
      2 * (flow.waistLocalQ S k T v z * axisInput B ^ 2 * c).re := by
  intro z
  obtain ⟨g,hg,hφ,hp,hZ⟩ := flow.waist_reads S k hc ht hw
  have hq : g (a₀, t T z) = (↑((A * B) • i₀) : ℂ) := by
    rw [show z = axisMap B Complex.I from rfl,hp.self_of_nhds,axis_map_I,
      UpperHalfPlane.ofComplex_apply,mul_smul]
  have hE : AnalyticAt ℂ (t T) z := flow.waist_coord_analytic S k hw
  have hd := axis_map_jet A B (fun y => g (a₀, y)) (t T) hp
    hg.self_of_nhds.2.2.1 hE.differentiableAt
  have hμ : Physical.Liouville.tangent Jₙ φ (c₀ v) (a₀, t T z) =
      Physical.Liouville.tangent Jₙ (poincareLog g) (c₀ v) (a₀, t T z) :=
    (mu_germ (hφ.fun_comp Complex.ofReal) Z₀ (basePair Jₙ (c₀ v))).self_of_nhds
  have hs := (marked_current Jₙ hg).choose_spec (c₀ v)
  rw [(hZ v).fderiv_eq,fderiv_comp _ (hs.2.1.differentiableAt (by simp))
    (hE.differentiableAt.restrictScalars ℝ),ContinuousLinearMap.comp_apply,
    axis_fderiv hE,← mul_assoc,axisInput,marked_axis_trace Jₙ hg (c₀ v) (A * B) _ c hq hd]
  rw [waistLocalQ,fibre_quadratic,hμ,area_ofReal,area_ofReal,hφ.self_of_nhds]
  congr 2
  unfold z
  ring

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
