import Papers.WP.Proof.Local.GenuineCutModuli.MarkedCutReadout
import Papers.WP.Proof.Local.GenuineCutModuli.PieceWPKernel

/-! The original joint marked parameter space has its physical length
variables and all original child Fenchel–Nielsen coordinates. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 440000

open MeasureTheory
open scoped MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (J : ClassicalBorderedSlices W₀)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

/-- Insert the independent positive edge lengths and the full literal
marked coordinates in each child slice. -/
def markedCutOfJointCoordinates (x : PositiveLengths r)
    (z : ∀ c : Fin D.components, PositiveFNDomain (D.genus c) (D.boundaryCount c)) :
    MarkedParameters W₀ D st :=
  ⟨x, fun c => ((J.typeSource _ _ (st c)).family.coordinates _
    (cutLengthFace D x c).nonnegative).chart.symm (z c)⟩

/-- The original varying-length marked parameters are measurable when
their actual ordered edge lengths and actual child coordinates are. -/
theorem measurable_markedCutOfJointCoordinates {Y : Type*} [MeasurableSpace Y]
    (x : Y → PositiveLengths r) (z : ∀ c : Fin D.components,
      Y → PositiveFNDomain (D.genus c) (D.boundaryCount c))
    (hx : Measurable x) (hz : ∀ c, Measurable (z c)) :
    Measurable (fun y => markedCutOfJointCoordinates W₀ J D st (x y) (fun c => z c y)) := by
  apply measurable_comap_iff.mpr
  apply (measurable_subtype_coe.comp hx).prodMk
  apply measurable_pi_iff.mpr
  intro c
  let C := J.joint _ _ (st c) (zeroSlots D c)
  have h := C.chart.symm.measurable.comp (((measurable_cutLengthFace D c).comp hx).prodMk (hz c))
  convert h using 1
  funext y
  apply C.chart.injective
  change C.chart (markedSlice (pieceReference W₀ D st c) (cutLengthFace D (x y) c)
    (((J.typeSource _ _ (st c)).family.coordinates _
      (cutLengthFace D (x y) c).nonnegative).chart.symm (z c y))) =
    C.chart (C.chart.symm (cutLengthFace D (x y) c,z c y))
  rw [C.chart_slice,MeasurableEquiv.apply_symm_apply,Homeomorph.apply_symm_apply]

end WP.V5.GenuineChildCut
