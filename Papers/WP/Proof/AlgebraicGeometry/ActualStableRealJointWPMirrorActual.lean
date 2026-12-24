import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorIdentification
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorPeripheral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianMirror
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMirrorClass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereAnnulusObstruction

/-! The actual four-puncture reflected identification and the original cuff condition. -/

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

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)


open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "I₄" => Index (families h₄)
local notation "H₄" => Identification 0 (C₄)
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Φ" => sectionFN (F₄) (zero_is_section (Fᵢ))

open Physical.Holonomy.Goldman.Periods.Filling.Developing.Mirror

theorem reflected_pullback :
    ∃ J : Identification 0 (C₄), CuffPullback (hr := h₄) (Φ) J (-intrinsic) := by
  let _ := trinion_smooth
  obtain ⟨T, L, e, ht, hT, hi, hL, ho, hc⟩ :=
    Monodromy.real_mirror (P₄) actualStableTrinionChart (D₄)
  have h := contracts L hc
  have he := labels (P₄) L e hL h T hT ht
  let κ : Raw → Raw := fun u => ⟨_, reflection_admissible (P₄) L e hL ho h u⟩
  have hk (u : Raw) (a) : (κ u).val.hom a = reflectingPSL (u.val.hom (e a)) := rfl
  obtain ⟨J, hj⟩ := reflected_identification h₄ e κ hi he hk
  exact ⟨J, mirror_pullback J e κ he hk hj⟩

theorem reflected_class (c : DegreeTwo h₄)
    (h : RepresentsCurrent h₄ c (-intrinsic)) : CuffClass h₄ c := by
  obtain ⟨J, hj⟩ := reflected_pullback
  exact ⟨_, zero_is_section (Fᵢ), J, -intrinsic, hj, h⟩

theorem reflected_class_of_current
    (h : RepresentsCurrent h₄ ((2 * Real.pi ^ 2) • logarithmic h₄) (-intrinsic)) :
    HasCuffClass h₄ (cohomologyData 0 4) := by
  rw [cohomologyData_stable h₄]
  exact stableData_cuff_class h₄ (reflected_class _ h)

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
