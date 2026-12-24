import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedCuspSide
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingAnchorOrbit

/-! Realize the chosen cusp by a free generator of its full chamber stabilizer. -/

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
variable {S : Fixed} (l : SL2Lift (Deck S.Source.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (K : Full S)
namespace Full
open Trinion WP.V5.Local.Statements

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

theorem anchor_label (c : Fin (Q).components) : K.locate l (anchor l K c) = c := by
  let J := componentEquiv l.group κ hi hs hd hf β
  let v := anchor l K c
  let N := originalNativeCutDownstairsVertexEquiv Γ l K.axis
  have hu := lift_mem l.group F (J.symm c)
  have hv : z c ∈ CutTree.componentRegion Γ K.axis v := ⟨_,rfl⟩
  have hN : N (factoryVertex l.group F (z c) hu) = downstairsComponent Γ K.axis v :=
    originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l K.axis v (z c) hv
  have hJ : factoryVertex l.group F (z c) hu = J.symm c := by
    apply (componentImage_iff l.group F (J.symm c) _).mp
    exact ⟨z c,FiniteCut.mem_cutComponent l.group F _ hu,rfl⟩
  change J (N.symm (downstairsComponent Γ K.axis v)) = c
  rw [← hN,N.symm_apply_apply,hJ,J.apply_symm_apply]

theorem anchor_orbit (c : Fin (Q).components) (v : Vertex Γ K.axis) (hv : K.locate l v = c) :
    ∃ d : Deck Γ, d • v = anchor l K c := by
  apply (Classical.downstairs_component_orbit Γ K.axis K.simple v (anchor l K c)).mp
  exact (originalNativeCutDownstairsVertexEquiv Γ l K.axis).symm.injective
    ((componentEquiv l.group κ hi hs hd hf β).injective
      (hv.trans (anchor_label l K c).symm))


theorem anchored_basis (i : Fin S.n) :
    let c := (Q).cuspVertex i
    ∃ B : FreeGroup Bool ≃* CutTree.componentStabilizer Γ K.axis (anchor l K c),
      pslConjugateOrInverse (S.P.generator i) (B (FreeGroup.of true)).val := by
  intro c
  obtain ⟨M⟩ := frame
  let t : (Q).Boundary c := .inl ⟨i,rfl⟩
  let u := Fintype.equivFin ((Q).Boundary c)
  have hn : (Q).boundaryCount c = Trinion.model.n := (K.trivalent l c).2
  let f := Fin.castOrderIso hn
  let e := f.toEquiv.trans (Equiv.swap (f (u t)) M.x)
  have hx : e (u t) = M.x := Equiv.swap_apply_left _ _
  obtain ⟨N⟩ := child_marking S.Source l κ hi hs hd hf S.P c Trinion.model
    (K.trivalent l c).1 e
  let U := N.equivalence.trans (anchorDeck l K c)
  refine ⟨M.B.trans U,(@pslConjugateOrInverse_equivalence Γ).trans ?_
    (signs_map (S := S) U M.first)⟩
  rw [← hx]
  dsimp only [U,MulEquiv.trans_apply]
  rw [anchorDeck_val]
  exact original_reference_marked_chamber_cusp_word_reindex S.Source l κ hi hs hd hf S.P
    c e Trinion.model.P N ⟨i,rfl⟩

end Full
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
