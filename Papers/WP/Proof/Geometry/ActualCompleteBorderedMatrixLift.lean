import Papers.WP.Proof.Geometry.ActualCompleteBorderedGeometry
import Papers.WP.Proof.Geometry.CoherentSL.Source

/-! The complete bordered factory on an actual SL action can reuse the same
matrices in the source-native regular-neighborhood interfaces. -/

noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.CompleteFiniteType

open Set PrimitiveAxisBridge WP.V5.Local WP.V5.Local.Joint

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)

/-- The source deck lift of the actual complete orbit surface uses the
original matrix group and its already proved faithful action. -/
def completeBorderedGeometry_originalMatrixLift :
    SL2Lift (sourceDeck (completeBorderedGeometry Γ hf).surface) := by
  let Q := (completeBorderedGeometry Γ hf).surface
  let e : Γ ≃* sourceDeck Q := (deckEquiv Γ).trans (sourceDeckEquiv Q).symm
  refine ⟨Γ,e,?_⟩
  intro a
  apply pslToIsometryHom_injective
  apply IsometryEquiv.ext
  intro x
  change (a : SL(2, ℝ)) • x = (e a : PSL2) • x
  rw [← sourceDeckEquiv_action Q]
  let b : Q.Γ := deckEquiv Γ a
  have hAction : b.val x = (a : SL(2, ℝ)) • x := deckEquiv_apply Γ a x
  have he : sourceDeckEquiv Q (e a) = b := (sourceDeckEquiv Q).apply_symm_apply b
  exact hAction.symm.trans (congrArg (fun d : Q.Γ => d.val x) he.symm)

/-- The same source matrix lift has literally the original SL subgroup. -/
@[simp] theorem completeBorderedGeometry_originalMatrixLift_group :
    (completeBorderedGeometry_originalMatrixLift Γ hf).group = Γ := rfl

end WP.Geometry.HyperbolicModel.CompleteFiniteType
