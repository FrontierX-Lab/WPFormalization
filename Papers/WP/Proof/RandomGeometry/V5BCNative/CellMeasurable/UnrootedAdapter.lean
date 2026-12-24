import Papers.WP.Proof.RandomGeometry.V5BCNative.CellMeasurable.WeakAdapter

/-! An explicit weak finite Delaunay/cut domain with NO imposed incoming
half-angle restriction gives the SAME actual strict-rooted blob measure.
The incoming cut condition is the actual lambda predicate already included
among the boundary rules, and its equality case is proved null. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def unrootedBlobAngleCell (p : PatchShape) (x : Coordinates p.shape) : Prop :=
  Admissible 0 p.shape x ∧ 0 < associatedCount p ∧ PatchCutRules p x

def unrootedBlobAngleMeasure (p : PatchShape) : Measure (Coordinates p.shape) :=
  (angleVolume p.shape).restrict {x | unrootedBlobAngleCell p x}

theorem unrooted_blobCell_iff_ae (p : PatchShape) :
    ∀ᵐ x ∂angleVolume p.shape, unrootedBlobAngleCell p x ↔ BlobPatchCell p x := by
  filter_upwards [Common.Followup.angleVolume_ae_nonzero p.shape,
    angleVolume_ae_root_nonright p.shape] with x hx hn
  change (Admissible 0 p.shape x ∧ 0 < associatedCount p ∧ PatchCutRules p x) ↔
    (StrictAdmissible (patchIncomingType p) p.shape x ∧ 0 < associatedCount p ∧ PatchCutRules p x)
  constructor
  · rintro ⟨ha,hcount,hrules⟩
    have hfree := Common.Followup.admissible_strict_of_nonzero p.shape 0 x ha hx
    exact ⟨strict_patchIncoming_of_free_rules p x hfree hrules hn,hcount,hrules⟩
  · rintro ⟨ha,hcount,hrules⟩
    exact ⟨strictAdmissible_admissible p.shape 0 x (strict_free p.shape _ x ha),hcount,hrules⟩

theorem unrootedBlobAngleMeasure_eq_actual (p : PatchShape) :
    unrootedBlobAngleMeasure p = patchCellMeasure p := by
  apply Measure.restrict_congr_set
  filter_upwards [unrooted_blobCell_iff_ae p] with x hx
  exact propext hx

end WP.V5.Brownian.BC.CyclicReroot
