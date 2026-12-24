import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.LocalDeckCharts
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ActualCoverArea

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.ReferenceCutModel
open Set Filter MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.IsometricTransplant
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- The literal model identification followed by the ORIGINAL cut covering,
restricted to its actual injectivity domain. -/
def modelCutCover (Γ Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface (FiniteCut.pieceGroup Δ F z))
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : InjOn (FiniteCut.ambientMap Δ F z) U) :
    (Φ ⁻¹' U) ≃ₜ (FiniteCut.ambientMap Δ F z '' U) :=
  (Φ.sets rfl).trans (cutCoverHomeomorph Δ F z U hU hinj)

theorem modelCutCover_coe (Γ Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface (FiniteCut.pieceGroup Δ F z))
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : InjOn (FiniteCut.ambientMap Δ F z) U) (x : Φ ⁻¹' U) :
    (modelCutCover Γ Δ F z Φ U hU hinj x).val=FiniteCut.ambientMap Δ F z (Φ x.val) := rfl

/-- Full actual area for the restriction of the already constructed complete
model identification. This is a measure-theoretic restriction theorem, not
an extra normal-source area field. -/
theorem restrictedModel_measurePreserving (Γ H : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology H] [IsCancelSMul H ℍ]
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface H)
    (hΦ : MeasurePreserving Φ (OrbitSurface.area Γ) (OrbitSurface.area H))
    (U : Set (OrbitSurface H)) (hU : MeasurableSet U) :
    MeasurePreserving (Φ.sets (s:=Φ ⁻¹' U) rfl)
      ((OrbitSurface.area Γ).comap Subtype.val) ((OrbitSurface.area H).comap Subtype.val) := by
  let e := Φ.sets (s:=Φ ⁻¹' U) rfl
  refine ⟨e.continuous.measurable,?_⟩
  apply (MeasurableEmbedding.subtype_coe hU).map_injective
  rw [Measure.map_map measurable_subtype_coe e.continuous.measurable,map_comap_subtype_coe hU]
  change Measure.map (Φ ∘ (Subtype.val : (Φ ⁻¹' U) → _))
    ((OrbitSurface.area Γ).comap Subtype.val)=_
  rw [←Measure.map_map Φ.continuous.measurable measurable_subtype_coe,
    map_comap_subtype_coe (Φ.continuous.measurable hU)]
  exact (hΦ.restrict_preimage hU).map_eq

theorem modelCutCover_measurePreserving (Γ Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface (FiniteCut.pieceGroup Δ F z))
    (hΦ : MeasurePreserving Φ (OrbitSurface.area Γ) (OrbitSurface.area (FiniteCut.pieceGroup Δ F z)))
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : InjOn (FiniteCut.ambientMap Δ F z) U) :
    MeasurePreserving (modelCutCover Γ Δ F z Φ U hU hinj)
      ((OrbitSurface.area Γ).comap Subtype.val) ((OrbitSurface.area Δ).comap Subtype.val) :=
  (cutCoverHomeomorph_measurePreserving Δ F z U hU hinj).comp
    (restrictedModel_measurePreserving Γ _ Φ hΦ U hU.measurableSet)

/-- A proved point formula for the complete model map supplies every actual
inverse Mobius germ of its composition with the cut covering. The matrices
are P inverse times an ORIGINAL ambient deck element. -/
theorem modelCutCover_local_mobius (Γ Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface (FiniteCut.pieceGroup Δ F z))
    (P : SL(2,ℝ))
    (hΦ : ∀ w : ℍ,Φ (OrbitSurface.projection Γ w)=OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) (P • w))
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : InjOn (FiniteCut.ambientMap Δ F z) U) :
    LocalMobiusInverse Γ Δ (modelCutCover Γ Δ F z Φ U hU hinj) := by
  intro w hw
  obtain ⟨δ,hδ⟩ := cutCoverHomeomorph_local_mobius Δ F z U hU hinj w hw
  refine ⟨P⁻¹*δ,?_⟩
  filter_upwards [hδ] with x hx
  obtain ⟨hxU,hxe⟩ := hx
  have he : Φ (OrbitSurface.projection Γ ((P⁻¹*(δ:SL(2,ℝ))) • x))=
      OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) ((δ:SL(2,ℝ)) • x) := by
    rw [hΦ]
    simp only [smul_smul,mul_inv_cancel_left]
  refine ⟨show Φ (OrbitSurface.projection Γ ((P⁻¹*(δ:SL(2,ℝ))) • x))∈U from he ▸ hxU,?_⟩
  rw [modelCutCover_coe,he]
  exact hxe

end WP.V5.Stage1.ReferenceCutModel
