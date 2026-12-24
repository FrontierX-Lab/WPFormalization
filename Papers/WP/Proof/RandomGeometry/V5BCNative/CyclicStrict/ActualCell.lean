import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.FreeIff
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.NullBoundary
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.CutRules

/-! Actual BlobPatchCell equivalence away from the two null right-angle
boundaries, for the SAME actual coordinates, optional red leaf, vertices,
paired edges and lambda cut conditions. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem strict_patchIncoming_of_free_rules (p : PatchShape) (x : Coordinates p.shape)
    (hfree : StrictAdmissible 0 p.shape x) (hrules : PatchCutRules p x)
    (hne : rootOpposite p.shape x ≠ Real.pi/2) :
    StrictAdmissible (patchIncomingType p) p.shape x := by
  rcases p with ⟨s,red⟩
  cases s with
  | nil => exact patchIncomingType_bounds ⟨.nil,red⟩
  | node u l r =>
    cases u
    by_cases hred : RootPortRed ⟨.node () l r,red⟩
    · simpa only [patchIncomingType,if_pos hred] using hfree
    · have hNN := patchCutRules_headNonobtuse l r red x hred hrules
      have hle := (headNonobtuse_rootOpposite_iff l r x hfree).mp hNN
      have hlt : rootOpposite (.node () l r) x < Real.pi/2 := lt_of_le_of_ne hle hne
      apply (strict_root_iff (.node () l r) _ x).mpr
      have hb := patchIncomingType_bounds (⟨.node () l r,red⟩ : PatchShape)
      refine ⟨hb.1,hb.2,hfree,?_⟩
      simp only [patchIncomingType,if_neg hred]
      linarith

theorem successor_blobPatchCell_iff (p : PatchShape) (x : Coordinates p.shape)
    (hold : rootOpposite p.shape x ≠ Real.pi/2)
    (hnew : rootOpposite (successorShape p.shape) (successorCoordinates p.shape x) ≠ Real.pi/2) :
    BlobPatchCell (successorPatch p) (successorCoordinates p.shape x) ↔ BlobPatchCell p x := by
  refine Iff.trans (blobPatchCell_iff_rules (successorPatch p) _) ?_
  refine Iff.trans ?_ (blobPatchCell_iff_rules p x).symm
  constructor
  · rintro ⟨hstrict,hcount,hrules⟩
    have hfree : StrictAdmissible 0 p.shape x :=
      (successorCoordinates_free_iff p.shape x).mp
        (strict_free (successorShape p.shape) _ _ hstrict)
    have hrulesOld := (successor_patchCutRules p x 0 hfree).mp hrules
    exact ⟨strict_patchIncoming_of_free_rules p x hfree hrulesOld hold,
      by simpa only [successorPatch_associatedCount] using hcount,hrulesOld⟩
  · rintro ⟨hstrict,hcount,hrules⟩
    have hfree := successorCoordinates_free p.shape x (patchIncomingType p) hstrict
    have hrulesNew := (successor_patchCutRules p x (patchIncomingType p) hstrict).mpr hrules
    exact ⟨strict_patchIncoming_of_free_rules (successorPatch p) _ hfree hrulesNew hnew,
      by simpa only [successorPatch_associatedCount] using hcount,hrulesNew⟩

theorem angleVolume_ae_successor_cell_iff (p : PatchShape) :
    ∀ᵐ x ∂angleVolume p.shape,
      BlobPatchCell (successorPatch p) (successorCoordinates p.shape x) ↔ BlobPatchCell p x := by
  have hnew := (successorCoordinates_measurePreserving p.shape).quasiMeasurePreserving.ae
    (angleVolume_ae_root_nonright (successorShape p.shape))
  filter_upwards [angleVolume_ae_root_nonright p.shape,hnew] with x hx hn
  exact successor_blobPatchCell_iff p x hx hn

theorem rootAngleReference_ae_successor_cell_iff :
    ∀ᵐ d ∂rootAngleReference,
      BlobPatchCell (successorRootBlob d).1 (successorRootBlob d).2 ↔ BlobPatchCell d.1 d.2 := by
  filter_upwards [rootAngleReference_ae_nonright,rootAngleReference_ae_successor_nonright] with d hx hn
  exact successor_blobPatchCell_iff d.1 d.2 hx hn

end WP.V5.Brownian.BC.CyclicReroot
