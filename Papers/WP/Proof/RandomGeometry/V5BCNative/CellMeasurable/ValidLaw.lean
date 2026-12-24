import Papers.WP.Proof.RandomGeometry.V5BCNative.CellMeasurable.WeakAdapter

/-! The literal native law on the actual valid angular blob subtype.
It is the comap of the same q measure, with an exact proved forgetful
pushforward. No arbitrary probability-model or decoder field is added. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

abbrev ValidRootBlobSeed := {d : RootBlobSeed // BlobPatchCell d.1 d.2}

def validRootBlobLaw : Measure ValidRootBlobSeed := rootPatchQ.comap Subtype.val

theorem validRootBlobLaw_map : validRootBlobLaw.map Subtype.val = rootPatchQ := by
  have he : MeasurableEmbedding (Subtype.val : ValidRootBlobSeed → RootBlobSeed) :=
    MeasurableEmbedding.subtype_coe measurableSet_blobSeedCell
  have hm := he.map_comap rootPatchQ
  apply hm.trans
  have hr : Set.range (Subtype.val : ValidRootBlobSeed → RootBlobSeed) =
      {d : RootBlobSeed | BlobPatchCell d.1 d.2} := Subtype.range_val_subtype
  exact (congrArg rootPatchQ.restrict hr).trans
    (Measure.restrict_eq_self_of_ae_mem (s := {d : RootBlobSeed | BlobPatchCell d.1 d.2}) rootPatchQ_ae_blobCell)

theorem validRootBlobLaw_measurePreserving :
    MeasurePreserving (Subtype.val : ValidRootBlobSeed → RootBlobSeed) validRootBlobLaw rootPatchQ :=
  ⟨measurable_subtype_coe,validRootBlobLaw_map⟩

theorem validRootBlobLaw_probability [IsProbabilityMeasure rootPatchQ] :
    IsProbabilityMeasure validRootBlobLaw := by
  constructor
  have h := congrArg (fun μ : Measure RootBlobSeed => μ univ) validRootBlobLaw_map
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ] at h
  simpa only [measure_univ] using h

end WP.V5.Brownian.BC.CyclicReroot
