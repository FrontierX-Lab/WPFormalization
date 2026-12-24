import Papers.WP.Proof.Local.DisjointCarriers.PrescribedEmptyCutMarking
import Papers.WP.Proof.Local.DisjointCarriers.ReferenceNativeMarkedDescriptor
import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphMarkedGeometry
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceMixedSlice
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingSewnArea

/-! Realize a stable connected graph by a simple cut on the specified reference. -/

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

namespace Trinion.Sewn
open WP.V5.Local.Statements WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.Geometry.HyperbolicModel.Axial
variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

set_option maxHeartbeats 1450000 in
-- Form the cofinite parent from all child slices, then compare its full native cut.
theorem realize {g : ℕ} (H : ReferencePants R P g) (D : MulticurveCutData n r)
    (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (hc : D.ConnectedWithin Finset.univ)
    (he : (∑ c, D.genus c) + r + 1 = g + D.components) :
    ∃ (B : Fin r → PSLAxis R.val) (hB : IsSimpleCut R.val B),
      Nonempty ((data l P B hB).Isomorphism D) := by
  let x : PositiveLengths r := ⟨fun _ => 1, fun _ => zero_lt_one⟩
  let R₀ (c) := actualWPReference (D.genus c) (D.boundaryCount c) (st c)
  let P₀ (c) := actualWPPeripheral (D.genus c) (D.boundaryCount c) (st c)
  let H₀ (c) := actualWPPants (D.genus c) (D.boundaryCount c) (st c)
  have hL (c) (i) : 0 ≤ D.boundaryLengths x.val c i := by
    unfold MulticurveCutData.boundaryLengths
    split
    · exact le_rfl
    exact zero_le_one
  let μ (c) := (exists_actual_reference_mixed_slice (R₀ c) (P₀ c) (H₀ c)
    (D.boundaryLengths x.val c) (hL c)).some
  let F := actual_reference_pants_graph_frames D x P₀ μ (fun _ => 0)
  obtain ⟨root,_⟩ := hc.1
  obtain ⟨q,hq,hpaths⟩ := F.exists_placed_graph_identity_routes hc root
  have hAtlas := ReferencePantsGraphFrames.actual_childCuffAtlas (ρ := μ)
  obtain ⟨T,A,hDeck,hCore,_,hA,hCut,C,Q,hCh,hP⟩ :=
    F.actual_cofinite_parent_marked_geometry q hAtlas root hq hpaths
  let k := classicalLift (Deck T.val) T.val.property.2
  let _ : DiscreteTopology k.group := classicalLift_discrete (Deck T.val) T.val.property.2
  let _ : IsCancelSMul k.group ℍ := classicalLift_free (Deck T.val) T.val.property.2
  have hf := actual_reference_native_finite_area T k
  have hκ := prescribedNativeTuple_simple_disjoint T.val k A hA
  obtain ⟨I,_⟩ := F.exists_prescribed_native_marked_descriptor q T.val k A C
    hDeck hA hpaths (fun e => (hCut e).2.1) (fun e => (hCut e).2.2)
    (fun c => (hCh c).1) root Q hP H₀ hκ.1 hκ.2.1 hκ.2.2 hf
  have hm := area_of_graph k (P := Q) A hA D I he
  obtain ⟨ρ,hT,hLabel⟩ := exists_original_complete_marked_representation T R k hf
    P Q H hCore (actual_cuspClass_card T.val k Q) hm
  obtain ⟨B,hB,⟨J⟩⟩ := transport l k (Q := Q) ρ hT hLabel A hA
  exact ⟨B,hB,⟨J.trans I.symm⟩⟩

end Trinion.Sewn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
