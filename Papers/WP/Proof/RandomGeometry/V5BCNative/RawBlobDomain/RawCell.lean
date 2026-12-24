import Papers.WP.Proof.RandomGeometry.V5BCNative.RawBlobDomain.RawCuts

/-! The published raw corner/cut-root angular domain and its actual
Lebesgue measure. The native incoming half-angle differs only on proved null
faces; equality is a theorem, not a coefficient-law Source field. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def RawBlobCell (p : PatchShape) (y : Coordinates p.shape) : Prop :=
  RawAdmissible p.shape 0 y ∧ 0<associatedCount p ∧ RawCutRules p y

def rawBlobAngleMeasure (p : PatchShape) : Measure (Coordinates p.shape) :=
  (angleVolume p.shape).restrict {y | RawBlobCell p y}

def rawBlobAngularVolume (p : PatchShape) : ℝ≥0∞ := rawBlobAngleMeasure p univ

theorem rawBlobCell_iff_free (p : PatchShape) (x : Coordinates p.shape) :
    RawBlobCell p (rawCoordinates p.shape x) ↔
      StrictAdmissible 0 p.shape x ∧ 0<associatedCount p ∧ PatchCutRules p x := by
  unfold RawBlobCell
  rw [rawAdmissible_iff_strict]
  constructor
  · rintro ⟨hs,hc,hr⟩
    exact ⟨hs,hc,(rawCutRules_iff_actual p 0 x hs).mp hr⟩
  · rintro ⟨hs,hc,hr⟩
    exact ⟨hs,hc,(rawCutRules_iff_actual p 0 x hs).mpr hr⟩

theorem measurableSet_rawBlobCell (p : PatchShape) : MeasurableSet {y | RawBlobCell p y} := by
  have he : {y | RawBlobCell p y} = (rawCoordinates p.shape) ⁻¹'
      {x | StrictAdmissible 0 p.shape x ∧ 0<associatedCount p ∧ PatchCutRules p x} := by
    ext y
    change RawBlobCell p y ↔
      StrictAdmissible 0 p.shape (rawCoordinates p.shape y) ∧ 0<associatedCount p ∧
        PatchCutRules p (rawCoordinates p.shape y)
    have h := rawBlobCell_iff_free p (rawCoordinates p.shape y)
    simpa only [rawCoordinates_twice] using h
  rw [he]
  exact ((measurableSet_strictAdmissible p.shape 0).inter
    ((measurable_const : Measurable (fun _ : Coordinates p.shape => 0<associatedCount p)).setOf.inter
      (measurableSet_patchCutRules p))).preimage (rawCoordinates p.shape).measurable

theorem rawBlobCell_iff_actual_ae (p : PatchShape) :
    ∀ᵐ x ∂angleVolume p.shape, RawBlobCell p (rawCoordinates p.shape x) ↔ BlobPatchCell p x := by
  filter_upwards [unrooted_blobCell_iff_ae p,Common.Followup.angleVolume_ae_nonzero p.shape] with x hu hz
  rw [rawBlobCell_iff_free]
  constructor
  · rintro ⟨hs,hc,hr⟩
    exact hu.mp ⟨strictAdmissible_admissible p.shape 0 x hs,hc,hr⟩
  · intro h
    have hh := hu.mpr h
    exact ⟨Common.Followup.admissible_strict_of_nonzero p.shape 0 x hh.1 hz,hh.2⟩

theorem rawBlobAngleMeasure_eq_map_actual (p : PatchShape) :
    rawBlobAngleMeasure p = (patchCellMeasure p).map (rawCoordinates p.shape) := by
  have hr : (angleVolume p.shape).restrict
      ((rawCoordinates p.shape) ⁻¹' {y | RawBlobCell p y}) = patchCellMeasure p := by
    apply Measure.restrict_congr_set
    filter_upwards [rawBlobCell_iff_actual_ae p] with x hx
    exact propext hx
  calc
    rawBlobAngleMeasure p = ((angleVolume p.shape).map (rawCoordinates p.shape)).restrict
        {y | RawBlobCell p y} := by rw [(rawCoordinates_measurePreserving p.shape).map_eq]; rfl
    _ = ((angleVolume p.shape).restrict ((rawCoordinates p.shape) ⁻¹' {y | RawBlobCell p y})).map
        (rawCoordinates p.shape) := (rawCoordinates p.shape).restrict_map _ _
    _ = (patchCellMeasure p).map (rawCoordinates p.shape) := congrArg (fun μ => μ.map (rawCoordinates p.shape)) hr

theorem rawBlobAngularVolume_eq_actual (p : PatchShape) :
    rawBlobAngularVolume p = patchAngularVolume p := by
  unfold rawBlobAngularVolume
  rw [rawBlobAngleMeasure_eq_map_actual]
  exact (rawCoordinates p.shape).measurableEmbedding.map_apply _ univ

end WP.V5.Brownian.BC.CyclicReroot
