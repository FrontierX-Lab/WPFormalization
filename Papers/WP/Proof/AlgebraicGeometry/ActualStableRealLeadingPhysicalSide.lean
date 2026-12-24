import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingShoreTransfer

/-! Determine the actual physical side by the interior point of the marked chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable


open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}


namespace Trinion

open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial

open FreeGroup (of)

open WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Spectral.Classical

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w} {D : MulticurveCutData S.n r} {i : Fin S.n}

namespace MarkedAt

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
variable {e : Fin r} (M : MarkedAt K e)
variable (l : SL2Lift (Deck S.Source.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "κ" => prescribedNativeTuple S.Source.val l K.axis
local notation "H" => prescribedNativeTuple_simple_disjoint S.Source.val l K.axis K.simple
local notation "F" => orderedCut l.group κ

include l in
theorem physical (a : PSLAxis Γ) (ha : axisWall a = axisWall (K.axis e)) (D : CutSides a)
    (x : CutTree.componentStabilizer Γ K.axis M.v) :
    (M.z ∈ FN.componentRegion a D.left ∧ x.val ∈ FN.componentStabilizer a D.left) ∨
    (M.z ∈ FN.componentRegion a D.right ∧ x.val ∈ FN.componentStabilizer a D.right) := by
  classical
  obtain ⟨g,hg⟩ := exists_original_native_axisLift_eq_ordered Γ l K.axis e 1
  rw [wall_one] at hg
  have hc : κ e ∈ F := Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
  have ht : Classes.trace l.group (κ e) =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group '' range a.axis := by
    change _ = _ '' axisWall a
    rw [ha,prescribedNativeTuple,Classes.trace_classOf]
    rfl
  have hr := fine_native_incident_stabilizer_in_physical_side_at_lift Γ l a D F (κ e) hc ht
    g (hg.trans ha.symm) ((H).2.1 e) M.z (M.native_open l)
    (by rw [hg]; exact M.native_incidence l) _ (M.native_stabilizer l x)
  rw [l.equivalence.apply_symm_apply] at hr
  exact hr

def Left {w : S.Words} (a : PSLAxis Γ) (D : CutSides a) : Prop :=
  ∃ x y : FN.componentStabilizer a D.left, label x.val y.val = w

theorem right (a : PSLAxis Γ) (ha : axisWall a = axisWall (K.axis e)) (D : CutSides a)
    (hn : ¬ Left (S := S) (w := w) a D) : M.z ∈ FN.componentRegion a D.right := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  by_contra h
  have hL (u : CutTree.componentStabilizer Γ K.axis M.v) :
      u.val ∈ FN.componentStabilizer a D.left :=
    ((M.physical l a ha D u).resolve_right (fun t => h t.1)).2
  exact hn ⟨⟨_,hL M.x⟩,⟨_,hL M.y⟩,M.names⟩

end MarkedAt
end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
