import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeSmooth

/-! Choose a deletion with smooth source and target over an actual stable fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (h : 2 < 2 * g + n)

local notation "h₁" => stable_succ h
local notation "P₀" => actualWPPeripheral g n h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "β" => Deck (Subtype.val (actualWPReference g (n + 1) h₁))
local notation "β₀" => Deck (Subtype.val (actualWPReference g n h))
local notation "S₁" => (Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl))
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
open Leading.Fixed.Trinion.Walk WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource

theorem smooth_deletion : ∃ (C : StableMarkedCurveFamily k₀ g n)
    (_ : Smooth C.prestable.projection) (B : Lift h C), Smooth B.source.prestable.projection := by
  obtain ⟨Y,hY⟩ := some_smooth h₁
  obtain ⟨i,z,hz,⟨q⟩⟩ := (Drop.source h).covers (atlas h₁) Y
  let B := (Drop.forget h).fixed i hz (𝟙 _)
  let _ : Smooth B.source.prestable.projection := Physical.smooth_transfer q hY
  let _ := smooth_contract_iso h B
  refine ⟨_,?_,B,inferInstance⟩
  have he := congrArg (fun d => inv B.contract ≫ d) B.over_base
  rw [IsIso.inv_hom_id_assoc] at he
  rw [he]
  infer_instance


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
