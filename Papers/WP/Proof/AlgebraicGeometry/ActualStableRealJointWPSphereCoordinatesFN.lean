import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereOrbitSamples
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTraceFN
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPointedJacobian

/-! Continuously differentiable FN coordinates of the actual four-pointed sphere. -/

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
variable (i : Index (families h₄))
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

theorem marked_traces (x : V) (hx : x ∈ smoothOpen h₄ i) :
    ∃ r : V → Raw,
      (∀ᶠ y in 𝓝 x, ∃ _ : Smooth (Y₀ y).prestable.projection, UniformizedBy h₄ (Y₀ y) (r y)) ∧
      ∀ (a : Deck (R₄).val) (A : V → SL₂),
        (∀ᶠ y in 𝓝 x, proj (A y) = (r y).val.hom a) →
          AnalyticAt ℝ (fun y => Matrix.trace (A y).val ^ 2) x := by
  obtain ⟨r, H, μ, d, hu, hμ, h₀, hd, hs, hH, ho⟩ := samples i x hx
  refine ⟨r, hu, ?_⟩
  intro a A hA
  by_cases ha : a = 1
  · subst a
    apply (analyticAt_const (v := (4 : ℝ))).congr
    filter_upwards [hA] with y hy using (trace_square_one (ρ := (r y).val) hy).symm
  obtain ⟨z, hz, hn, hg, hm⟩ := ho a A ha hA
  exact trace_disk hμ h₀ hd hs hH A z hz hn hg hm

theorem marked_coordinates (x : V) (hx : x ∈ smoothOpen h₄ i) :
    ∃ r : V → Raw, ∀ᶠ y in 𝓝 x,
      (∃ _ : Smooth (Y₀ y).prestable.projection, UniformizedBy h₄ (Y₀ y) (r y)) ∧
      ContDiffAt ℝ 1 (coords (intrinsicFN (F₄)) ∘ toMarkedClass ∘ r) y := by
  obtain ⟨r, hu, ht⟩ := marked_traces i x hx
  have h := coordinates_of_trace_lifts F₄ (v := r) ht
  exact ⟨r, hu.and (h.eventually (by simp))⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
