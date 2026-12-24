import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.ActualMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.RedSlots.RedRank

/-! A full measure identity on the SAME actual angular cells, rather than
just equality of scalar sector masses. The inverse is the fixed literal
coordinate/shape reroot bijection, not a free decoder. -/
noncomputable section
namespace WP.V5.Brownian.BC.RedSlotDisintegration
open Common VertexRoot CyclicReroot RedSlots MeasureTheory Set

/-- The actual inverse global angular reroot. No cycle period is assumed. -/
def predecessorRootBlob : RootBlobSeed → RootBlobSeed := successorRootBlobEquiv.symm

theorem predecessor_successor (d : RootBlobSeed) : predecessorRootBlob (successorRootBlob d)=d :=
  successorRootBlobEquiv.symm_apply_apply d

theorem measurable_predecessorRootBlob : Measurable predecessorRootBlob := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  obtain ⟨q,rfl⟩ := successorPatchEquiv.surjective p
  change Measurable (fun y : Coordinates (successorShape q.shape) =>
    predecessorRootBlob ⟨successorPatch q,y⟩)
  have hm : Measurable (fun y : Coordinates (successorShape q.shape) =>
      (⟨q,(successorCoordinates q.shape).symm y⟩ : RootBlobSeed)) :=
    (WP.V5.BC.measurable_sigma_inclusion q).comp (successorCoordinates q.shape).symm.measurable
  have he (y : Coordinates (successorShape q.shape)) :
      predecessorRootBlob ⟨successorPatch q,y⟩=⟨q,(successorCoordinates q.shape).symm y⟩ := by
    apply successorRootBlobEquiv.injective
    rw [show predecessorRootBlob=successorRootBlobEquiv.symm by rfl,Equiv.apply_symm_apply]
    change (⟨successorPatch q,y⟩ : RootBlobSeed)=
      ⟨successorPatch q,successorCoordinates q.shape ((successorCoordinates q.shape).symm y)⟩
    exact congrArg (Sigma.mk (successorPatch q))
      ((successorCoordinates q.shape).apply_symm_apply y).symm
  convert hm using 1
  funext y
  exact he y

/-- EXACT actual restricted angular measures, including all coordinates.
This is the missing upgrade beyond equal red-rank sector masses. -/
theorem actual_predecessor_sector (K i : ℕ) (hi : i<K) :
    (rootPatchMeasure.restrict (redSector K i)).map predecessorRootBlob=
      rootPatchMeasure.restrict (redSector K (i+1)) := by
  have hm := Measure.restrict_map (μ := rootPatchMeasure) measurable_successorRootBlob
    (measurableSet_redSector K i)
  rw [successorRootBlob_rootPatch_map,successor_redSector_preimage K i hi] at hm
  have he := congrArg (fun μ : Measure RootBlobSeed => μ.map predecessorRootBlob) hm
  rw [Measure.map_map measurable_predecessorRootBlob measurable_successorRootBlob] at he
  have hf : predecessorRootBlob ∘ successorRootBlob=id := funext predecessor_successor
  rw [hf,Measure.map_id] at he
  exact he

end WP.V5.Brownian.BC.RedSlotDisintegration
