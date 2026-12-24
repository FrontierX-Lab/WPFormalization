import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereRebasedCocycle

/-! A global smooth affine-equivariant current for the four-point family. -/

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
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "V" => RealModel (WP.dimension 0 4)
local notation "c₀" => complexify (WP.dimension 0 4)
variable {i : Index (families h₄)}
local notation "Y₀" u:max => Pieces.curve (domains h₄) i (c₀ u)


local notation "R₄" => actualWPReference 0 4 h₄
local notation "P₄" => actualWPPeripheral 0 4 h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "SL₂" => SL(2, ℝ)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
local notation "F₄" => actualWPStableFN 0 4 h₄ 0 (fun _ => le_rfl)
local notation "X₄" => MarkedClass P₄ 0
local notation "C₄" => actualBorderedInversePrecompositionAction P₄ 0
  (actualGeometricMarkingGroup P₄)

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)



open MeasureTheory
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "Cₛ" => CompleteSurface (Subtype.val (R₄))
local notation "π₀" => referenceProjection (R₄)
local notation "U₄" => StableMarkedCurveFamily G₀ 0 4

open scoped Matrix.Norms.Elementwise
local notation "W₄" => Deck (Subtype.val (R₄))
variable {x : V} [Smooth ((domains h₄).curve i (c₀ x)).prestable.projection]
variable (flow : MarkedFlow i x)

open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "J₄" => Hermitian.J (WP.dimension 0 4)

variable {r : Y × ℂ → ℍ} {z : ℂ}

def MarkedFlow.Z (h : MarkedFlow.Control i flow) (v : V) (z : ℂ) : Mat := by
  classical
  exact if hz : z ∈ 𝔻₀ then
    flow.localZ (flow.branches h hz).choose v z else 0

theorem MarkedFlow.Z_at (h : MarkedFlow.Control i flow) (v : V)
    (hz : z ∈ 𝔻₀) (hr : flow.At r z) : flow.Z h v z = flow.localZ r v z := by
  rw [Z, dite_eq_left hz]
  exact flow.localZ_eq h v hz hr (flow.branches h hz).choose_spec.self_of_nhds

theorem MarkedFlow.Z_near (h : MarkedFlow.Control i flow) (v : V)
    (hz : z ∈ 𝔻₀) (hr : ∀ᶠ w in 𝓝 z, flow.At r w) :
    flow.Z h v =ᶠ[𝓝 z] markedCurrent J₄ (flow.branch r) (c₀ x) (c₀ v) ∘ flow.affineDisk := by
  filter_upwards [hr, isOpen_ball.eventually_mem hz] with w hw hw'
  exact flow.Z_at h v hw' hw

theorem MarkedFlow.Z_deck (h : MarkedFlow.Control i flow) (v : V) (a : W₄)
    {z : ℂ} (hz : z ∈ 𝔻₀) :
    flow.Z h v (flow.deck a z) =
      velocity flow.regular v a + act ((flow.f x).val.hom a) (flow.Z h v z) := by
  obtain ⟨r, hr⟩ := flow.branches h hz
  obtain ⟨s, hs⟩ := flow.branches h (flow.deck_mem a z)
  rw [flow.Z_at h v hz hr.self_of_nhds, flow.Z_at h v (flow.deck_mem a z) hs.self_of_nhds]
  exact flow.localZ_deck h v a hr.self_of_nhds hs.self_of_nhds

theorem MarkedFlow.Z_smooth (h : MarkedFlow.Control i flow) (v : V) :
    ContDiffOn ℝ ∞ (flow.Z h v) 𝔻₀ := by
  intro z hz
  obtain ⟨r, hr⟩ := flow.branches h hz
  obtain ⟨_, hc⟩ := marked_current J₄ (hr.self_of_nhds.2.2.mono fun _ hy => hy.1)
  have hb : ContDiffAt ℝ ∞ flow.affineDisk z :=
    (flow.affine_regular hz).1.contDiffAt.restrict_scalars ℝ
  exact (((hc (c₀ v)).2.1.comp z hb).congr_of_eventuallyEq (flow.Z_near h v hz hr))
    |>.contDiffWithinAt

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
