import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCoordinates.Coordinates

/-! The global finite-coordinate Jacobian on actual native patch shapes.
These are angular reference measures, not probabilities and not cut-cell
root laws. Actual BlobPatchCell preservation is not assumed or concluded. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def rootAngleFiber (p : PatchShape) : Measure RootBlobSeed :=
  (angleVolume p.shape).map (fun x => (⟨p,x⟩ : RootBlobSeed))

def rootAngleReference : Measure RootBlobSeed := Measure.sum rootAngleFiber

theorem successorRootBlob_fiber (p : PatchShape) :
    (rootAngleFiber p).map successorRootBlob = rootAngleFiber (successorPatch p) := by
  let inc : Coordinates (successorShape p.shape) → RootBlobSeed :=
    fun x => ⟨successorPatch p,x⟩
  have hinc : Measurable inc := WP.V5.BC.measurable_sigma_inclusion (successorPatch p)
  rw [rootAngleFiber,Measure.map_map measurable_successorRootBlob (WP.V5.BC.measurable_sigma_inclusion p)]
  have h := (successorCoordinates_measurePreserving p.shape).map_eq
  change (angleVolume p.shape).map (successorCoordinates p.shape) =
    angleVolume (successorShape p.shape) at h
  change (angleVolume p.shape).map (inc ∘ successorCoordinates p.shape) = _
  calc
    _ = ((angleVolume p.shape).map (successorCoordinates p.shape)).map inc :=
      (Measure.map_map hinc (successorCoordinates p.shape).measurable).symm
    _ = (angleVolume (successorShape p.shape)).map inc := congrArg (fun μ => μ.map inc) h
    _ = _ := rfl

theorem successorRootBlob_reference_map : rootAngleReference.map successorRootBlob = rootAngleReference := by
  rw [rootAngleReference,Measure.map_sum measurable_successorRootBlob.aemeasurable]
  simp_rw [successorRootBlob_fiber]
  change Measure.sum (rootAngleFiber ∘ successorPatchEquiv) = Measure.sum rootAngleFiber
  exact Measure.sum_comp_equiv successorPatchEquiv rootAngleFiber

theorem successorRootBlob_reference_measurePreserving :
    MeasurePreserving successorRootBlob rootAngleReference rootAngleReference :=
  ⟨measurable_successorRootBlob,successorRootBlob_reference_map⟩

theorem successorPatch_patchWeight (p : PatchShape) : patchWeight (successorPatch p) = patchWeight p := by
  simp only [patchWeight,successorPatch_redBit,successorPatch_blackPorts]

def rootWeightedReference : Measure RootBlobSeed :=
  Measure.sum (fun p => patchWeight p • rootAngleFiber p)

theorem successorRootBlob_weighted_reference_map :
    rootWeightedReference.map successorRootBlob = rootWeightedReference := by
  rw [rootWeightedReference,Measure.map_sum measurable_successorRootBlob.aemeasurable]
  simp_rw [Measure.map_smul _ measurable_successorRootBlob.aemeasurable,successorRootBlob_fiber]
  have h (p : PatchShape) : patchWeight p • rootAngleFiber (successorPatch p) =
      patchWeight (successorPatchEquiv p) • rootAngleFiber (successorPatchEquiv p) := by
    rw [successorPatchEquiv_apply,successorPatch_patchWeight]
  simp_rw [h]
  exact Measure.sum_comp_equiv successorPatchEquiv (fun p => patchWeight p • rootAngleFiber p)

end WP.V5.Brownian.BC.CyclicReroot
