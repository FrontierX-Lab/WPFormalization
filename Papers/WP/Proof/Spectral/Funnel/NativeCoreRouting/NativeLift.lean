import Papers.WP.Proof.Geometry.CoherentSL.Source
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveAxis

/-! OWN deterministic source lift of an already given effective actual SL
presentation. It retains the SAME literal matrix subgroup, not its full PSL
preimage, and consumes no spin-lift existence theorem or arbitrary choice.
The finite wall double is already such a presentation. -/
noncomputable section
set_option autoImplicit false
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.NativeCoreRouting
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

def sourceMatrixEquiv (S : QuotientSurface.{u}) (Delta : Subgroup SL(2,ℝ))
    [IsCancelSMul Delta ℍ] (hGroup : S.Γ=DeckGroup Delta) : Delta ≃* sourceDeck S :=
  (deckEquiv Delta).trans ((MulEquiv.subgroupCongr hGroup).symm.trans (sourceDeckEquiv S).symm)

lemma sourceMatrixEquiv_projects (S : QuotientSurface.{u}) (Delta : Subgroup SL(2,ℝ))
    [IsCancelSMul Delta ℍ] (hGroup : S.Γ=DeckGroup Delta) (a : Delta) :
    (QuotientGroup.mk (a:SL(2,ℝ)) : PSL2)=(sourceMatrixEquiv S Delta hGroup a:PSL2) := by
  apply pslToIsometryHom_injective
  apply IsometryEquiv.ext
  intro z
  change (a:SL(2,ℝ)) • z=(sourceMatrixEquiv S Delta hGroup a:PSL2) • z
  rw [←sourceDeckEquiv_action]
  simp only [sourceMatrixEquiv,MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
  rfl

/-- All original SL2Lift data are constructed from the actual effective
source group equality. No same-group or projection identity is postulated. -/
def sourceMatrixLift (S : QuotientSurface.{u}) (Delta : Subgroup SL(2,ℝ))
    [IsCancelSMul Delta ℍ] (hGroup : S.Γ=DeckGroup Delta) : SL2Lift (sourceDeck S) where
  group := Delta
  equivalence := sourceMatrixEquiv S Delta hGroup
  projects := sourceMatrixEquiv_projects S Delta hGroup

@[simp] lemma sourceMatrixLift_group (S : QuotientSurface.{u}) (Delta : Subgroup SL(2,ℝ))
    [IsCancelSMul Delta ℍ] (hGroup : S.Γ=DeckGroup Delta) :
    (sourceMatrixLift S Delta hGroup).group=Delta := rfl

end WP.V5.Spectral.NativeCoreRouting
