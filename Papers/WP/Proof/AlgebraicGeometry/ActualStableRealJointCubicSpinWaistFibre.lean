import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistInjective
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistStrip
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableDeck

/-! The normalized period strip embeds in the original marked fibre. -/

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


def MarkedFlow.waistFibre (T : SL₂) (p : ℝ × ℝ) :=
  flow.projection (diskRead T (waistLift p))

theorem MarkedFlow.waist_fibre_injective (d : Wₙ) (A T : SL₂)
    (ha : NormalizesImageAxis (flow.f x).val d A)
    (hp : ∀ c : Wₙ, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d)
    (hs : physicalLength ((flow.f x).val.hom d) < 1/4)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u) :
    InjOn (flow.waistFibre T) (waistRectangle (physicalLength ((flow.f x).val.hom d))) := by
  let ρ := flow.f x
  let Γ := linearGroup (markedImage ρ)
  let γ := Realizable.lift ρ d
  let L := physicalLength ((flow.f x).val.hom d)
  have h₁ (b : Γ) (k : ℕ) (hk : 2 ≤ k) : b ^ k ≠ γ := by
    obtain ⟨a,rfl⟩ := (Realizable.lift ρ).surjective b
    exact fun hw => hp a k hk ((Realizable.lift ρ).injective ((map_pow _ _ _).trans hw))
  have h₂ (z : ℍ) : (γ : SL₂) • A • z = A • Axial.diagonal L • z := by
    rw [show γ = Realizable.lift (flow.f x) d from rfl, Realizable.lift_smul,ha.2]
    change (A * Axial.diagonal L * A⁻¹) • (A • z) = _
    rw [mul_smul,inv_smul_smul,mul_smul]
  intro p h₃ q h₄ he
  obtain ⟨a,ha'⟩ := (flow.projection_eq _ (diskRead_mem T (waistLift q))).mp he
  apply waist_rectangle_injective γ A ha.1 hs h₁ h₂ h₃ h₄ (Realizable.lift (flow.f x) a)
  rw [Realizable.lift_smul,← ht,← ht,← flow.equiv.self_of_nhds,← flow.reference_deck,ha']

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
