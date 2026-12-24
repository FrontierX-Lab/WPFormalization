import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPlanted

/-! The stock child inclusion lands in the exact original chamber group. -/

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
variable {S : Fixed} {w : S.Words} (l : SL2Lift (Deck S.Source.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {r : ℕ}
  (K : NeckCut S r w)
namespace Trinion

local notation "Γ" => S.Source.val
local notation "κ" => prescribedNativeTuple S.Source.val l K.axis
local notation "hκ" => prescribedNativeTuple_simple_disjoint S.Source.val l K.axis K.simple
local notation "hi" => (hκ).1
local notation "hs" => (hκ).2.1
local notation "hd" => (hκ).2.2
local notation "hf" => actual_reference_native_finite_area S.Source l
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "hsimple" => nativeReferencePSLAxes_simple Γ l κ hs hd
local notation "β" => peripheralCuspClassEquiv Γ l S.P
local notation "Q" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" c:max => FiniteCut.GlobalFactory.lift l.group F
  ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "G" c:max => cutSurface Γ l F (z c)
local notation "m₀" c:max => orderedNativeMixedLift S.Source l κ hi hs hd hf β c
local notation "Ω" c:max => FiniteCut.pieceGroup l.group F (z c)
local notation "hSub" c:max =>
  original_finite_cut_deck_inclusion S.Source l F (z c) (G c) (m₀ c) rfl

def anchor (c : Fin (Q).components) : Vertex Γ K.axis :=
  ConnectedComponents.mk ⟨z c,by
    rw [← prescribedNativeTuple_cutOpen Γ l K.axis]
    exact lift_mem l.group F _⟩

def anchorGroup (c : Fin (Q).components) :
    Ω c ≃* CutTree.componentStabilizer Γ K.axis (anchor l K c) :=
  originalNativePieceStabilizerEquiv Γ l K.axis (anchor l K c) (z c)
    (show z c ∈ CutTree.componentRegion Γ K.axis (anchor l K c) from ⟨_,rfl⟩)

def anchorDeck (c : Fin (Q).components) :
    Deck (G c) ≃* CutTree.componentStabilizer Γ K.axis (anchor l K c) :=
  (m₀ c).equivalence.symm.trans (anchorGroup l K c)

theorem anchorDeck_val (c : Fin (Q).components) (x : Deck (G c)) :
    (anchorDeck l K c x).val = Subgroup.inclusion (hSub c) x := by
  apply Subtype.ext
  change (l.equivalence (Subgroup.inclusion (FiniteCut.pieceGroup_le l.group F (z c))
    ((m₀ c).equivalence.symm x)) : PSL2) = (x : PSL2)
  rw [← l.projects]
  have h := (m₀ c).projects ((m₀ c).equivalence.symm x)
  rw [(m₀ c).equivalence.apply_symm_apply] at h
  exact h

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
