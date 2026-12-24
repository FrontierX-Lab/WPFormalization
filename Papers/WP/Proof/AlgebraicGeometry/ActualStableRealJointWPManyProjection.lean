import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorIdentification
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorPeripheral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPManyMirror
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMirrorClass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereAnnulusObstruction

/-! The marked, reflected comparison map on every stable punctured sphere. -/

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
open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Physical.Holonomy.Goldman.Periods.Filling.Developing.Mirror
open SmoothCurves
namespace Many

variable {n : ℕ} (h : 2 < 2 * 0 + n)
local notation "Rₙ" => actualWPReference 0 n h
local notation "Pₙ" => actualWPPeripheral 0 n h
local notation "Raw" => MarkedRepresentation (Pₙ) 0
local notation "Word" => Deck (Subtype.val (Rₙ))
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0
  (actualGeometricMarkingGroup (Pₙ))
local notation "Dₙ" => actualWPPants 0 n h
local notation "Fₙ" => actualWPStableFN 0 n h 0 (fun _ => le_rfl)

theorem reflected_projection :
    ∃ (e : MulAut (Word)) (κ : Raw → Raw) (J : Physical.Identification 0 (Cₙ)),
      Function.Involutive e ∧
      (∀ j, IsConj ((Pₙ).generator j) (e ((Pₙ).generator j)) ∨
        IsConj ((Pₙ).generator j)⁻¹ (e ((Pₙ).generator j))) ∧
      (∀ (u : Raw) (a : Word), (κ u).val.hom a = reflectingPSL (u.val.hom (e a))) ∧
      ∀ (Y : Physical.Object 0 n) (hy : Smooth Y.prestable.projection) (u : Raw),
        UniformizedBy h Y u → J.proj Y hy = toModuli (κ u) := by
  cases n with
  | zero => omega
  | succ m =>
    let _ := trinion_smooth
    obtain ⟨T, L, e, ht, hT, hi, hL, ho, hc⟩ :=
      Monodromy.many_mirror (actualWPPeripheral 0 (m+1) h) actualStableTrinionChart
        (actualWPPants 0 (m+1) h)
    have ht' := contracts L hc
    have he := labels (actualWPPeripheral 0 (m+1) h) L e hL ht' T hT ht
    let κ : MarkedRepresentation (actualWPPeripheral 0 (m+1) h) 0 →
        MarkedRepresentation (actualWPPeripheral 0 (m+1) h) 0 := fun u =>
      ⟨_, reflection_admissible (actualWPPeripheral 0 (m+1) h) L e hL ho ht' u⟩
    have hk (u : MarkedRepresentation (actualWPPeripheral 0 (m+1) h) 0) (a) : (κ u).val.hom a =
      reflectingPSL (u.val.hom (e a)) := rfl
    obtain ⟨J, hj⟩ := reflected_identification h e κ hi he hk
    exact ⟨e, κ, J, hi, he, hk, hj⟩

end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
