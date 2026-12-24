import Papers.WP.Proof.RandomGeometry.V5BCNative.CellMeasurable.Support

/-! The ordinary weak internal angle convention and the actual strict blob
cell give exactly the SAME measure. This is an own project-coordinate
boundary bridge, not a deferred independently published theorem. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def weakBlobPatchCell (p : PatchShape) (x : Coordinates p.shape) : Prop :=
  Admissible (patchIncomingType p) p.shape x ∧ 0 < associatedCount p ∧ PatchCutRules p x

def weakBlobPatchCellMeasure (p : PatchShape) : Measure (Coordinates p.shape) :=
  (angleVolume p.shape).restrict {x | weakBlobPatchCell p x}

theorem weak_blobCell_iff_ae (p : PatchShape) :
    ∀ᵐ x ∂angleVolume p.shape, weakBlobPatchCell p x ↔ BlobPatchCell p x := by
  filter_upwards [Common.Followup.angleVolume_ae_nonzero p.shape] with x hx
  change (Admissible (patchIncomingType p) p.shape x ∧ 0 < associatedCount p ∧ PatchCutRules p x) ↔
    (StrictAdmissible (patchIncomingType p) p.shape x ∧ 0 < associatedCount p ∧ PatchCutRules p x)
  constructor
  · rintro ⟨ha,hcount,hrules⟩
    exact ⟨Common.Followup.admissible_strict_of_nonzero p.shape _ x ha hx,hcount,hrules⟩
  · rintro ⟨ha,hcount,hrules⟩
    exact ⟨strictAdmissible_admissible p.shape _ x ha,hcount,hrules⟩

theorem weakBlobPatchCellMeasure_eq_actual (p : PatchShape) :
    weakBlobPatchCellMeasure p = patchCellMeasure p := by
  apply Measure.restrict_congr_set
  filter_upwards [weak_blobCell_iff_ae p] with x hx
  exact propext hx

end WP.V5.Brownian.BC.CyclicReroot
