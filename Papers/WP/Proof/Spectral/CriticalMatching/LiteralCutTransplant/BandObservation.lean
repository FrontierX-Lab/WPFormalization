import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ActualCoverArea
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.ActualAreaNorms
import Papers.WP.Proof.Spectral.CriticalMatching.CutCuspBands.FiniteCutBandImage

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.LiteralCutTransplant
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.IsometricTransplant WP.V5.Stage1.LocalTrialTransport
open WP.V5.Stage1.CutCuspBands WP.V5.Stage1.CuspObservation
open scoped UpperHalfPlane MatrixGroups

/-- The image of the actual restricted cover is its literal original
subgroup image, not an untracked existential target set. -/
theorem cut_transportedSet_eq_image (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : Set.InjOn (FiniteCut.ambientMap Δ F z) U)
    (A : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hAU : A ⊆ U) :
    transportedSet (cutCoverHomeomorph Δ F z U hU hinj) A=FiniteCut.ambientMap Δ F z '' A := by
  let e := cutCoverHomeomorph Δ F z U hU hinj
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x.val,hx,(cutCoverHomeomorph_coe Δ F z U hU hinj x).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨e ⟨x,hAU hx⟩,⟨⟨x,hAU hx⟩,hx,rfl⟩,
      cutCoverHomeomorph_coe Δ F z U hU hinj ⟨x,hAU hx⟩⟩

/-- The transplanted WHOLE cusp annulus is the SAME physical target band.
Only containment in the actual injective neighborhood is a premise; the
band equality, frame and map are supplied internally from actual geometry. -/
theorem cutCover_transported_band_eq_actual (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : Set.InjOn (FiniteCut.ambientMap Δ F z) U)
    (γ : FiniteCut.pieceGroup Δ F z) (P : SL(2,ℝ))
    (hf : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1) (a b : ℝ)
    (hAU : actualCuspBand (FiniteCut.pieceGroup Δ F z) γ P 1 hf a b ⊆ U) :
    transportedSet (cutCoverHomeomorph Δ F z U hU hinj)
      (actualCuspBand (FiniteCut.pieceGroup Δ F z) γ P 1 hf a b)=
        actualCuspBand Δ ⟨γ.val,FiniteCut.pieceGroup_le Δ F z γ.property⟩ P 1 hf a b :=
  (cut_transportedSet_eq_image Δ F z U hU hinj _ hAU).trans
    (finite_cut_actual_band_image Δ F z γ P hf a b)

/-- Exact original normalized observation for the literal actual covering.
Neither an observation identity nor an area/measure compatibility field is
assumed. All measure arguments concern the SAME actual source/target area. -/
theorem literal_cut_observation_eq (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : Set.InjOn (FiniteCut.ambientMap Δ F z) U)
    (A : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hfin : ActualPDE.surfaceArea (FiniteCut.pieceGroup Δ F z) A≠⊤)
    (hB : MeasurableSet (FiniteCut.ambientMap Δ F z '' A))
    (hfinB : ActualPDE.surfaceArea Δ (FiniteCut.ambientMap Δ F z '' A)≠⊤)
    (u : ActualPDE.Surface (FiniteCut.pieceGroup Δ F z) → ℂ)
    (hu : MemLp u 2 (ActualPDE.surfaceArea (FiniteCut.pieceGroup Δ F z)))
    (hFu : MemLp (transport (cutCoverHomeomorph Δ F z U hU hinj) (fun x => u x.val))
      2 (ActualPDE.surfaceArea Δ)) :
    inner ℂ (normalizedObservationL2 Δ (FiniteCut.ambientMap Δ F z '' A) hB hfinB)
      (hFu.toLp (transport (cutCoverHomeomorph Δ F z U hU hinj) (fun x => u x.val)))=
        inner ℂ (normalizedObservationL2 (FiniteCut.pieceGroup Δ F z) A hA hfin) (hu.toLp u) := by
  rw [WP.V5.Stage1.MovingObservation.actual_observation_inner_eq_integral,
    WP.V5.Stage1.MovingObservation.actual_observation_inner_eq_integral,
    cutCover_area_image Δ F z A hA (hinj.mono hAU)]
  have ht := setIntegral_transport hU (cutCoverHomeomorph_target_open Δ F z U hU)
    (cutCoverHomeomorph Δ F z U hU hinj) _ _
    (cutCoverHomeomorph_measurePreserving Δ F z U hU hinj) A hA hAU u
  rw [cut_transportedSet_eq_image Δ F z U hU hinj A hAU] at ht
  rw [ht]

end WP.V5.Stage1.LiteralCutTransplant
