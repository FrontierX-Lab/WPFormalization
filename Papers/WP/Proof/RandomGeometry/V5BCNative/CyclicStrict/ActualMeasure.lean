import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.ActualCell

/-! Cyclic invariance of the SAME actual restricted angular blob-patch
measure and literal bounded-bias normalization. No total finite-mass or
BC/WP law-identification assertion is assumed or deduced here. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem successorCoordinates_patchCell_map (p : PatchShape) :
    (patchCellMeasure p).map (successorCoordinates p.shape) = patchCellMeasure (successorPatch p) := by
  have hr : (angleVolume p.shape).restrict {x | BlobPatchCell p x} =
      (angleVolume p.shape).restrict
        ((successorCoordinates p.shape) ⁻¹'
          {y : Coordinates (successorShape p.shape) | BlobPatchCell (successorPatch p) y}) := by
    apply Measure.restrict_congr_set
    filter_upwards [angleVolume_ae_successor_cell_iff p] with x hx
    exact propext hx.symm
  change ((angleVolume p.shape).restrict {x | BlobPatchCell p x}).map (successorCoordinates p.shape) =
    (angleVolume (successorShape p.shape)).restrict
      {y : Coordinates (successorShape p.shape) | BlobPatchCell (successorPatch p) y}
  have hm : (angleVolume p.shape).map (successorCoordinates p.shape) =
      angleVolume (successorShape p.shape) := (successorCoordinates_measurePreserving p.shape).map_eq
  calc
    _ = ((angleVolume p.shape).restrict ((successorCoordinates p.shape) ⁻¹'
          {y : Coordinates (successorShape p.shape) | BlobPatchCell (successorPatch p) y})).map
        (successorCoordinates p.shape) :=
      congrArg (fun μ : Measure (Coordinates p.shape) => μ.map (successorCoordinates p.shape)) hr
    _ = ((angleVolume p.shape).map (successorCoordinates p.shape)).restrict
        {y : Coordinates (successorShape p.shape) | BlobPatchCell (successorPatch p) y} :=
      ((successorCoordinates p.shape).restrict_map (angleVolume p.shape) _).symm
    _ = (angleVolume (successorShape p.shape)).restrict
        {y : Coordinates (successorShape p.shape) | BlobPatchCell (successorPatch p) y} :=
      congrArg (fun μ : Measure (Coordinates (successorShape p.shape)) => μ.restrict
        {y | BlobPatchCell (successorPatch p) y}) hm

def rootPatchFiber (p : PatchShape) : Measure RootBlobSeed :=
  (patchCellMeasure p).map (fun x => (⟨p,x⟩ : RootBlobSeed))

theorem successorRootBlob_patchFiber (p : PatchShape) :
    (rootPatchFiber p).map successorRootBlob = rootPatchFiber (successorPatch p) := by
  let inc : Coordinates (successorShape p.shape) → RootBlobSeed := fun x => ⟨successorPatch p,x⟩
  have hinc : Measurable inc := WP.V5.BC.measurable_sigma_inclusion (successorPatch p)
  rw [rootPatchFiber,Measure.map_map measurable_successorRootBlob (WP.V5.BC.measurable_sigma_inclusion p)]
  change (patchCellMeasure p).map (inc ∘ successorCoordinates p.shape) = _
  calc
    _ = ((patchCellMeasure p).map (successorCoordinates p.shape)).map inc :=
      (Measure.map_map hinc (successorCoordinates p.shape).measurable).symm
    _ = (patchCellMeasure (successorPatch p)).map inc :=
      congrArg (fun μ => μ.map inc) (successorCoordinates_patchCell_map p)
    _ = _ := rfl

theorem successorRootBlob_rootPatch_map : rootPatchMeasure.map successorRootBlob = rootPatchMeasure := by
  change (Measure.sum (fun p => patchWeight p • rootPatchFiber p)).map successorRootBlob =
    Measure.sum (fun p => patchWeight p • rootPatchFiber p)
  rw [Measure.map_sum measurable_successorRootBlob.aemeasurable]
  simp_rw [Measure.map_smul _ measurable_successorRootBlob.aemeasurable,successorRootBlob_patchFiber]
  have h (p : PatchShape) : patchWeight p • rootPatchFiber (successorPatch p) =
      patchWeight (successorPatchEquiv p) • rootPatchFiber (successorPatchEquiv p) := by
    rw [successorPatchEquiv_apply,successorPatch_patchWeight]
  simp_rw [h]
  exact Measure.sum_comp_equiv successorPatchEquiv (fun p => patchWeight p • rootPatchFiber p)

theorem successorRootBlob_rootPatch_measurePreserving :
    MeasurePreserving successorRootBlob rootPatchMeasure rootPatchMeasure :=
  ⟨measurable_successorRootBlob,successorRootBlob_rootPatch_map⟩

theorem successorRootBlob_biasDensity (d : RootBlobSeed) :
    ENNReal.ofReal (rootBias (successorRootBlob d).1) = ENNReal.ofReal (rootBias d.1) :=
  congrArg ENNReal.ofReal (successorPatch_rootBias d.1)

theorem successorRootBlob_biasedRootPatch_map :
    biasedRootPatchMeasure.map successorRootBlob = biasedRootPatchMeasure := by
  have hd : (fun d : RootBlobSeed => ENNReal.ofReal (rootBias d.1)) ∘ successorRootBlob =
      (fun d : RootBlobSeed => ENNReal.ofReal (rootBias d.1)) :=
    funext successorRootBlob_biasDensity
  change (rootPatchMeasure.withDensity (fun d => ENNReal.ofReal (rootBias d.1))).map successorRootBlob = _
  rw [← hd,← WP.V5.BC.withDensity_map_pullback rootPatchMeasure successorRootBlob
    measurable_successorRootBlob _ measurable_rootBias,successorRootBlob_rootPatch_map]
  rfl

theorem successorRootBlob_rootPatchQ_map : rootPatchQ.map successorRootBlob = rootPatchQ := by
  rw [rootPatchQ,Measure.map_smul _ measurable_successorRootBlob.aemeasurable,
    successorRootBlob_biasedRootPatch_map]

end WP.V5.Brownian.BC.CyclicReroot
