import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistProduct
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowCentre

/-! Preserve the normalized physical axis and its actual period under a change of developing map. -/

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



open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

open WP.V5.Local.CoreMarking
local notation "q₀" => (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))

theorem waist_normal_conjugate (ρ : Raw) {a b a' b' : Wₙ} (M A : SL₂)
    (ha : ρ.val.hom a' = q₀ M * ρ.val.hom a * (q₀ M)⁻¹)
    (hb : ρ.val.hom b' = q₀ M * ρ.val.hom b * (q₀ M)⁻¹)
    (hA : NormalizesImageAxis ρ.val (b * a) A) :
    NormalizesImageAxis ρ.val (b' * a') (M * A) ∧
      physicalLength (ρ.val.hom (b' * a')) = physicalLength (ρ.val.hom (b * a)) := by
  have h : ρ.val.hom (b' * a') = q₀ M * ρ.val.hom (b * a) * (q₀ M)⁻¹ := by
    rw [map_mul, map_mul,ha,hb]
    group
  have hf : physicalLength (ρ.val.hom (b' * a')) = physicalLength (ρ.val.hom (b * a)) := by
    rw [h,physicalLength_conjugate]
  refine ⟨⟨hf.symm ▸ hA.1,?_⟩,hf⟩
  rw [hf,h]
  conv_lhs => rw [hA.2]
  change q₀ M * q₀ (A * Axial.diagonal _ * A⁻¹) * (q₀ M)⁻¹ =
    q₀ (M * A * Axial.diagonal _ * (M * A)⁻¹)
  rw [← map_inv,← map_mul,← map_mul]
  congr 1
  group

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
