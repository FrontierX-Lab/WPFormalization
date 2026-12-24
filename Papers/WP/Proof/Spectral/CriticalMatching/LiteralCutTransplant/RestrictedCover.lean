import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorArea

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.LiteralCutTransplant
open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped UpperHalfPlane MatrixGroups

/-- Restrict the EXISTING actual cut-subgroup covering to a literal open set
where it is injective. No freely selected map or isometry dictionary occurs. -/
def cutCoverHomeomorph (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : Set.InjOn (FiniteCut.ambientMap Δ F z) U) :
    U ≃ₜ (FiniteCut.ambientMap Δ F z '' U) := by
  let f : U → (FiniteCut.ambientMap Δ F z '' U) := fun x =>
    ⟨FiniteCut.ambientMap Δ F z x.val,⟨x.val,x.property,rfl⟩⟩
  have hf : Continuous f := ((FiniteCut.ambientMap_continuous Δ F z).comp
    continuous_subtype_val).subtype_mk _
  have hfo : IsOpenMap f :=
    ((FiniteCut.ambientMap_open Δ F z).comp hU.isOpenEmbedding_subtypeVal.isOpenMap).codRestrict _
  have hbi : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hinj x.property y.property (congrArg Subtype.val hxy))
    · rintro ⟨p,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  exact (isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨(show IsOpenQuotientMap f from ⟨hbi.2,hf,hfo⟩).isQuotientMap,hbi.1⟩).homeomorph f

/-- Complete point formula: the restricted homeomorphism is the SAME original
ambient subgroup map, rather than an unrelated point equivalence. -/
theorem cutCoverHomeomorph_coe (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : Set.InjOn (FiniteCut.ambientMap Δ F z) U) (x : U) :
    (cutCoverHomeomorph Δ F z U hU hinj x).val=FiniteCut.ambientMap Δ F z x.val := rfl

theorem cutCoverHomeomorph_target_open (Δ : Subgroup SL(2,ℝ))
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U) :
    IsOpen (FiniteCut.ambientMap Δ F z '' U) := FiniteCut.ambientMap_open Δ F z U hU

end WP.V5.Stage1.LiteralCutTransplant
