import Papers.WP.Proof.Spectral.CriticalMatching.CutCuspBands.FiniteCutBandImage
import Papers.WP.Proof.Spectral.CriticalMatching.CuspObservation.ActualAnnuli

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CutCuspBands
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CuspObservation
open scoped UpperHalfPlane MatrixGroups

/-- The physical closed band is exactly the already defined original
unoriented cusp-class annulus, independent of a chosen normal frame. -/
theorem primitive_band_eq_closed_class (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (γ : Δ) (hγ : γ∈primitiveParabolics Δ)
    (P : SL(2,ℝ)) (hf : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1)
    (e E : ℝ) (he : 0<e) (heE : e<E) (hE : E<1/4) :
    actualCuspBand Δ γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)=
      actualClosedCuspAnnulus Δ (Quotient.mk (parabolicCuspSetoid Δ) ⟨γ,hγ⟩) e E := by
  change actualCuspBand Δ γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)=
    closure (cuspRegion Δ E γ)\cuspRegion Δ e γ
  exact (closed_annulus_eq_actualCuspBand Δ γ hγ P 1 hf (by norm_num) e E he heE hE).symm

/-- The target's SAME physical annulus has its actual positive finite area,
not a symbolic or independently normalized annular measure. -/
theorem primitive_band_actual_geometry (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (γ : Δ) (hγ : γ∈primitiveParabolics Δ)
    (P : SL(2,ℝ)) (hf : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1)
    (e E : ℝ) (he : 0<e) (heE : e<E) (hE : E<1/4) :
    MeasurableSet (actualCuspBand Δ γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)) ∧
    ActualPDE.surfaceArea Δ (actualCuspBand Δ γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e))=
      ENNReal.ofReal (2*(Real.sinh E-Real.sinh e)) ∧
    0<ActualPDE.surfaceArea Δ (actualCuspBand Δ γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)) ∧
    ActualPDE.surfaceArea Δ (actualCuspBand Δ γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e))≠⊤ := by
  rw [primitive_band_eq_closed_class Δ γ hγ P hf e E he heE hE]
  exact ⟨(actualClosedCuspAnnulus_closed Δ _ e E).measurableSet,
    actualClosedCuspAnnulus_area Δ _ e E he heE hE,
    actualClosedCuspAnnulus_area_pos Δ _ e E he heE hE,
    actualClosedCuspAnnulus_area_finite Δ _ e E he heE hE⟩

/-- The image under the existing cut-subgroup map has the exact SAME
positive finite physical area. Source primitivity is promoted by the
already proved genuine cut geometry, with no primitive-image field. -/
theorem finite_cut_band_actual_geometry (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z∈FiniteCut.cutOpen Δ F)
    (γ : FiniteCut.pieceGroup Δ F z) (hγ : γ∈primitiveParabolics (FiniteCut.pieceGroup Δ F z))
    (P : SL(2,ℝ)) (hf : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1)
    (e E : ℝ) (he : 0<e) (heE : e<E) (hE : E<1/4) :
    let A := FiniteCut.ambientMap Δ F z ''
      actualCuspBand (FiniteCut.pieceGroup Δ F z) γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)
    MeasurableSet A ∧ ActualPDE.surfaceArea Δ A=ENNReal.ofReal (2*(Real.sinh E-Real.sinh e)) ∧
      0<ActualPDE.surfaceArea Δ A ∧ ActualPDE.surfaceArea Δ A≠⊤ := by
  dsimp only
  rw [finite_cut_actual_band_image Δ F z γ P hf]
  exact primitive_band_actual_geometry Δ _
    (FiniteCut.promotePieceParabolic Δ F z hz ⟨γ,hγ⟩).property P hf e E he heE hE

end WP.V5.Stage1.CutCuspBands
