import Papers.WP.Proof.Spectral.CriticalMatching.CutCuspBands.BandAtlasEquality
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspClasses
import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.PeriodBandImage

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CutCuspBands
open Set MeasureTheory
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CuspObservation WP.V5.Stage1.MovingObservation
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open scoped UpperHalfPlane MatrixGroups

/-- The GENUINE existing cut-subgroup inclusion maps the WHOLE original
period-one annulus to the SAME ambient band's literal projection. The
physical height endpoints and the closed seam are preserved exactly. -/
theorem finite_cut_actual_band_image (Δ : Subgroup SL(2,ℝ))
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (γ : FiniteCut.pieceGroup Δ F z)
    (P : SL(2,ℝ)) (hf : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1) (a b : ℝ) :
    FiniteCut.ambientMap Δ F z ''
      actualCuspBand (FiniteCut.pieceGroup Δ F z) γ P 1 hf a b=
        actualCuspBand Δ ⟨γ.val,FiniteCut.pieceGroup_le Δ F z γ.property⟩ P 1 hf a b := by
  rw [actualCuspBand_eq_projected_period,actualCuspBand_eq_projected_period,Set.image_image]
  rfl

/-- SAME actual finite cut, SAME target labelled source: the target annular
observation is genuinely cuspidal-orthogonal. The old geometric root-closure
proof promotes primitivity; the actual source's exhaustive peripheral system
then supplies the atlas label/conjugator, rather than an identity field. -/
theorem finite_cut_cusp_band_target_orthogonal (Γ : SurfaceGroup) {n : ℕ}
    (C : LabelledCuspGeometry Γ n) [DiscreteTopology C.lift.group] [IsCancelSMul C.lift.group ℍ]
    (F : Finset (Classes.Primitive C.lift.group)) (z : ℍ) (hz : z∈FiniteCut.cutOpen C.lift.group F)
    (γ : FiniteCut.pieceGroup C.lift.group F z)
    (hγ : γ∈primitiveParabolics (FiniteCut.pieceGroup C.lift.group F z))
    (P : SL(2,ℝ)) (hf : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1)
    (e E : ℝ) (he : 0<e) (heE : e<E) (hE : E<1/4)
    (hA : MeasurableSet (FiniteCut.ambientMap C.lift.group F z ''
      actualCuspBand (FiniteCut.pieceGroup C.lift.group F z) γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)))
    (hfin : ActualPDE.surfaceArea C.lift.group (FiniteCut.ambientMap C.lift.group F z ''
      actualCuspBand (FiniteCut.pieceGroup C.lift.group F z) γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e))≠⊤) :
    normalizedObservationL2 C.lift.group (FiniteCut.ambientMap C.lift.group F z ''
      actualCuspBand (FiniteCut.pieceGroup C.lift.group F z) γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)) hA hfin ∈
        (Cusps.cuspidalSubspace C.atlas)ᗮ := by
  let δ : C.lift.group := ⟨γ.val,FiniteCut.pieceGroup_le C.lift.group F z γ.property⟩
  have hδ : δ∈primitiveParabolics C.lift.group :=
    (FiniteCut.promotePieceParabolic C.lift.group F z hz ⟨γ,hγ⟩).property
  let A := FiniteCut.ambientMap C.lift.group F z ''
    actualCuspBand (FiniteCut.pieceGroup C.lift.group F z) γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)
  let B := actualCuspBand C.lift.group δ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)
  have hAB : A=B := finite_cut_actual_band_image C.lift.group F z γ P hf _ _
  have hB : MeasurableSet B := hAB ▸ hA
  have hfinB : ActualPDE.surfaceArea C.lift.group B≠⊤ := hAB ▸ hfin
  have hvec (V : Set (ActualPDE.Surface C.lift.group)) (hV : MeasurableSet V)
      (hfinV : ActualPDE.surfaceArea C.lift.group V≠⊤) (hs : A=V) :
      normalizedObservationL2 C.lift.group A hA hfin=
        normalizedObservationL2 C.lift.group V hV hfinV := by
    cases hs
    rfl
  rw [hvec B hB hfinB hAB]
  exact labelled_primitive_band_cuspidal_orthogonal Γ C δ hδ P hf e E he heE hE hB hfinB

end WP.V5.Stage1.CutCuspBands
