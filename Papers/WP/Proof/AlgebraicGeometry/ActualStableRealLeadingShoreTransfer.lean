import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedShore

/-! Transfer the chamber and its stabilizer to the native fine cut. -/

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

theorem native_open : M.z ∈ FiniteCut.cutOpen l.group F := by
  rw [prescribedNativeTuple_cutOpen Γ l K.axis]
  exact M.inside.1

theorem native_incidence : axisWall (K.axis e) ⊆ frontier (pieceDomain l.group F M.z) := by
  rw [frontier,(pieceDomain_closed l.group F M.z).closure_eq,
    pieceDomain_interior_eq_component l.group F M.z (M.native_open l),
    pieceDomain,prescribedNativeTuple_chamber_eq Γ l K.axis M.v M.inside]
  have h := M.touches
  rw [frontier,(componentRegion_isOpen Γ K.axis M.v).interior_eq] at h
  exact h

theorem native_stabilizer (x : CutTree.componentStabilizer Γ K.axis M.v) :
    l.equivalence.symm x.val ∈ pieceStabilizer l.group F M.z := by
  let d := l.equivalence.symm x.val
  have h : (fun z : ℍ => (d : SL(2,ℝ)) • z) = fun z => (x.val : PSL2) • z := by
    funext z
    rw [← lift_action Γ l d z,l.equivalence.apply_symm_apply]
  change (fun z : ℍ => (d : SL(2,ℝ)) • z) '' cutComponent l.group F M.z =
    cutComponent l.group F M.z
  rw [h,prescribedNativeTuple_chamber_eq Γ l K.axis M.v M.inside]
  exact (mem_componentStabilizer_iff_region Γ K.axis M.v x.val).mp x.property

end MarkedAt
end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
