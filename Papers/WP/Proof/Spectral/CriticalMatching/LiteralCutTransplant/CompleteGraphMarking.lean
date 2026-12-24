import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ActualCoverArea
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.LocalDeckCharts

/-! The original complete model marking composed with the actual cut cover.
This retains the same local Möbius chart, area and cut map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory Function
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1.IsometricTransplant WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups _root_.Topology

private def preimageHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (Φ : X ≃ₜ Y) (U : Set Y) : (Φ ⁻¹' U) ≃ₜ U where
  toEquiv :=
    { toFun := fun x => ⟨Φ x.val,x.property⟩
      invFun := fun y => ⟨Φ.symm y.val, by simpa only [mem_preimage,Φ.apply_symm_apply] using y.property⟩
      left_inv := fun x => Subtype.ext (Φ.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (Φ.apply_symm_apply y.val) }
  continuous_toFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The physical marking from the native model into the finite-area WP
surface, with the same original cut-subgroup covering as its second map. -/
def completeModelCutHomeomorph (Γ Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface (FiniteCut.pieceGroup Δ F z))
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : InjOn (FiniteCut.ambientMap Δ F z) U) :
    (Φ ⁻¹' U) ≃ₜ (FiniteCut.ambientMap Δ F z '' U) :=
  (preimageHomeomorph Φ U).trans (cutCoverHomeomorph Δ F z U hU hinj)

theorem completeModelCutHomeomorph_coe (Γ Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface (FiniteCut.pieceGroup Δ F z))
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : InjOn (FiniteCut.ambientMap Δ F z) U) (x : Φ ⁻¹' U) :
    (completeModelCutHomeomorph Γ Δ F z Φ U hU hinj x).val =
      FiniteCut.ambientMap Δ F z (Φ x.val) := rfl

/-- The real open marking preserves the actual restricted area, including
the complete cusps and the original bounded outward funnel strip. -/
theorem completeModelCutHomeomorph_measurePreserving (Γ Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface (FiniteCut.pieceGroup Δ F z))
    (hΦ : MeasurePreserving Φ (OrbitSurface.area Γ) (OrbitSurface.area (FiniteCut.pieceGroup Δ F z)))
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : InjOn (FiniteCut.ambientMap Δ F z) U) :
    MeasurePreserving (completeModelCutHomeomorph Γ Δ F z Φ U hU hinj)
      ((OrbitSurface.area Γ).comap Subtype.val) ((OrbitSurface.area Δ).comap Subtype.val) := by
  let H := FiniteCut.pieceGroup Δ F z
  let A : Set (OrbitSurface Γ) := Φ ⁻¹' U
  let a : A ≃ₜ U := preimageHomeomorph Φ U
  have ha : MeasurePreserving a ((OrbitSurface.area Γ).comap Subtype.val)
      ((OrbitSurface.area H).comap Subtype.val) := by
    have hu := hU.measurableSet
    have hA : MeasurableSet A := hu.preimage Φ.continuous.measurable
    let emb := MeasurableEmbedding.subtype_coe hu
    refine ⟨a.continuous.measurable,?_⟩
    apply emb.map_injective
    rw [Measure.map_map emb.measurable a.continuous.measurable, map_comap_subtype_coe hu]
    change Measure.map (Φ ∘ (Subtype.val : A → OrbitSurface Γ))
      ((OrbitSurface.area Γ).comap Subtype.val) = (OrbitSurface.area H).restrict U
    rw [← Measure.map_map Φ.continuous.measurable measurable_subtype_coe, map_comap_subtype_coe hA]
    have he := Φ.measurableEmbedding.restrict_map (OrbitSurface.area Γ) U
    rw [hΦ.map_eq] at he
    exact he.symm
  exact (cutCoverHomeomorph_measurePreserving Δ F z U hU hinj).comp ha

/-- A complete-model Möbius marking and the actual cut covering produce
the true single-SL inverse charts on the WP target. -/
theorem completeModelCutHomeomorph_local_mobius (Γ Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface (FiniteCut.pieceGroup Δ F z))
    (A : SL(2,ℝ))
    (hΦ : ∀ w : ℍ, Φ (OrbitSurface.projection Γ w) =
      OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) (A • w))
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : InjOn (FiniteCut.ambientMap Δ F z) U) :
    LocalMobiusInverse Γ Δ (completeModelCutHomeomorph Γ Δ F z Φ U hU hinj) := by
  intro w hw
  obtain ⟨q,hq,hmap⟩ := hw
  obtain ⟨t,ht⟩ := OrbitSurface.projection_surjective Γ (Φ.symm q)
  have ht' : Φ (OrbitSurface.projection Γ t) = q := by rw [ht,Φ.apply_symm_apply]
  have he : OrbitSurface.projection Δ w = OrbitSurface.projection Δ (A • t) := by
    calc
      _ = FiniteCut.ambientMap Δ F z q := hmap.symm
      _ = _ := by rw [← ht', hΦ, FiniteCut.ambientMap_project]
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Δ w (A • t)).mp he
  change (δ : SL(2,ℝ)) • w = A • t at hδ
  let B : SL(2,ℝ) := A⁻¹ * (δ : SL(2,ℝ))
  have hB : B • w = t := by rw [show B = A⁻¹ * (δ : SL(2,ℝ)) from rfl, mul_smul, hδ, inv_smul_smul]
  have hOpen : IsOpen (Φ ⁻¹' U) := hU.preimage Φ.continuous
  have hCont : Continuous (fun y : ℍ => OrbitSurface.projection Γ (B • y)) :=
    (OrbitSurface.continuous_projection Γ).comp (continuous_const_smul _)
  have hMem : OrbitSurface.projection Γ (B • w) ∈ Φ ⁻¹' U := by
    change Φ (OrbitSurface.projection Γ (B • w)) ∈ U
    rwa [hB,ht']
  refine ⟨B,?_⟩
  filter_upwards [(hOpen.preimage hCont).mem_nhds hMem] with y hy
  refine ⟨hy,?_⟩
  rw [completeModelCutHomeomorph_coe,hΦ,FiniteCut.ambientMap_project]
  have hAB : A • (B • y) = (δ : SL(2,ℝ)) • y := by
    rw [← mul_smul, show A * B = (δ : SL(2,ℝ)) by simp [B, ← mul_assoc]]
  rw [hAB]
  exact OrbitSurface.projection_smul Δ δ y

end WP.V5.Stage1.LiteralCutTransplant
