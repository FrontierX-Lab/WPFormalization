import Papers.WP.Proof.RandomGeometry.V5BCNative.RootCutGeometry.Diagram
import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.CutLength

/-! The actual old RootBoundary predicate supplies the genuine two-sided
cut at EVERY black port of the SAME Source, including the surviving child. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootCutGeometry
open Common VertexRoot P0RootProposal RootForestAddresses RootForestEdges RootForestGeometry DecorationPath
open WP.V5.Brownian.BC.Geometry

theorem actual_source_selected_cut (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m))
    (hAddr : ∀ z : RootAddressCarrier d,
      (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z)
    (j : BlackPort d.1) :
    CutPair (.inr w)
      (e.symm (Sum.inl (portInterior d.1 (mark_associatedCount_pos d.1 m) j))) (portSide d.1 j)
      (e.symm (Sum.inr ⟨j,firstChildVertex (rootGraftedData d m) j⟩)) 0 := by
  let hp := mark_associatedCount_pos d.1 m
  let i := portInterior d.1 hp j
  obtain ⟨v,hv,_,hCut⟩ := hd.2.2.2.2.1 j
  have hpair := portInterior_paired (rootGraftedData d m) hp j
  obtain ⟨u,hu,hcut⟩ := hCut i (portSide d.1 j) 0 hpair
  have hue : u=e.symm (Sum.inl i) := by
    apply Subtype.ext
    exact hu.trans (actual_source_patch_address w d m e hAddr i).symm
  have hve : v=e.symm (Sum.inr ⟨j,firstChildVertex (rootGraftedData d m) j⟩) := by
    apply Subtype.ext
    exact hv.trans (actual_source_first_address w d hd m e hAddr j).symm
  simpa only [hue,hve] using hcut

end WP.V5.Brownian.BC.RootCutGeometry
