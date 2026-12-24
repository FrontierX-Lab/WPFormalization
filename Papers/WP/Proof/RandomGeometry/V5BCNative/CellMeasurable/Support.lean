import Papers.WP.Proof.RandomGeometry.V5BCNative.CellMeasurable.MeasurableCells
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootBias.Bounds

/-! The actual restricted angular patch measures and their literal
bounded-bias/full-mark normalizations are concentrated on the actual
BlobPatchCell, without an added geometric validity field. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem rootPatchMeasure_ae_blobCell :
    ∀ᵐ d ∂rootPatchMeasure, BlobPatchCell d.1 d.2 := by
  apply Measure.ae_sum_iff.mpr
  intro p
  apply Measure.ae_smul_measure
  apply (ae_map_iff (WP.V5.BC.measurable_sigma_inclusion p).aemeasurable measurableSet_blobSeedCell).mpr
  exact ae_restrict_mem (measurableSet_blobPatchCell p)

theorem biasedRootPatchMeasure_ae_blobCell :
    ∀ᵐ d ∂biasedRootPatchMeasure, BlobPatchCell d.1 d.2 :=
  (Measure.absolutelyContinuous_of_le RootBias.biased_le_raw).ae_le rootPatchMeasure_ae_blobCell

theorem rootPatchQ_ae_blobCell : ∀ᵐ d ∂rootPatchQ, BlobPatchCell d.1 d.2 :=
  Measure.ae_smul_measure biasedRootPatchMeasure_ae_blobCell _

theorem rootDecorationQ_ae_blobCell :
    ∀ᵐ d : RootDecoration ∂rootDecorationQ, BlobPatchCell d.1 d.2.1 := by
  have h : ∀ᵐ d ∂rootDecorationQ.map forgetRootMark, BlobPatchCell d.1 d.2 := by
    rw [rootDecorationQ_forget]
    exact rootPatchQ_ae_blobCell
  exact ae_of_ae_map measurable_forgetRootMark.aemeasurable h

end WP.V5.Brownian.BC.CyclicReroot
