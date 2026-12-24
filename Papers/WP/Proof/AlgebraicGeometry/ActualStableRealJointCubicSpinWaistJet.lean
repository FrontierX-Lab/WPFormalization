import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistBranch

/-! The derivative of the normalized chart along a transported axial direction. -/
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

def axisMap (B : SL₂) (z : ℂ) := (↑(B • UpperHalfPlane.ofComplex z) : ℂ)

theorem axis_map_I (B : SL₂) : axisMap B Complex.I = (↑(B • i₀) : ℂ) := by
  change axisMap B (i₀ : ℂ) = _
  rw [axisMap,UpperHalfPlane.ofComplex_apply]

theorem axis_map_deriv (B : SL₂) :
    HasDerivAt (axisMap B) (axisDenom B ^ 2)⁻¹ Complex.I := by
  have h : (B : GL (Fin 2) ℝ).val.det = 1 := by simp
  have d := (UpperHalfPlane.hasStrictDerivAt_smul (show
    0 < (B : GL (Fin 2) ℝ).val.det from h.symm ▸ zero_lt_one) i₀).hasDerivAt
  rw [h,Complex.ofReal_one,one_div] at d
  exact d

theorem axis_map_jet (A B : SL₂) (a f : ℂ → ℂ) (h : a ∘ f =ᶠ[𝓝 (axisMap B Complex.I)]
    axisMap A) (ha : DifferentiableAt ℂ a (f (axisMap B Complex.I)))
    (hf : DifferentiableAt ℂ f (axisMap B Complex.I)) :
    deriv a (f (axisMap B Complex.I)) *
      (deriv f (axisMap B Complex.I) * ((axisDenom B ^ 2)⁻¹ * Complex.I)) =
        (axisDenom (A * B) ^ 2)⁻¹ * Complex.I := by
  have he : (a ∘ f) ∘ axisMap B =ᶠ[𝓝 Complex.I] axisMap (A * B) := by
    filter_upwards [(axis_map_deriv B).continuousAt.eventually h] with y hy
    rw [Function.comp_apply,hy,axisMap,axisMap,UpperHalfPlane.ofComplex_apply,axisMap,mul_smul]
  have hd := (ha.hasDerivAt.comp _ hf.hasDerivAt).comp Complex.I (axis_map_deriv B)
  rw [← mul_assoc,← mul_assoc,← hd.deriv,he.deriv_eq,(axis_map_deriv _).deriv]

theorem axis_fderiv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (v : ℂ) :
    fderiv ℝ f z v = deriv f z * v := by
  rw [(hf.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  change fderiv ℂ f z v = _
  conv_lhs => rw [← mul_one v,← smul_eq_mul,map_smul,smul_eq_mul,mul_comm]
  rfl

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
