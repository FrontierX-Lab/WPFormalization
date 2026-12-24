import Papers.WP.Proof.Spectral.Funnel.NativeConjugacy.NativeDeckCoordinates
import Papers.WP.Proof.Geometry.CoherentSL.Primitive

/-! Native partial-core geometry to the literal coherent SL action. This
uses ONE actual group conjugator, not a second chosen curve catalog. -/
noncomputable section
set_option autoImplicit false
universe u
namespace WP.V5.Spectral.NativeSLPrimitiveProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Spectral.NativeCoreConjugacyProof WP.V5.Spectral.QuotientConjugacyProof
open WP.V5.Stage1.CoherentLift WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge Set
open scoped UpperHalfPlane MatrixGroups

lemma lift_deck_image (Lambda : SurfaceGroup) (l : SL2Lift Lambda.val.group) :
    DeckGroup l.group=Lambda.val.group.map pslToIsometryHom := by
  ext delta
  change (∃ a : l.group,deckAction l.group a=delta) ↔ _
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨l.equivalence a,(l.equivalence a).property,?_⟩
    apply IsometryEquiv.ext
    intro z
    exact lift_action Lambda.val.group l a z
  · rintro ⟨a,ha,rfl⟩
    refine ⟨l.equivalence.symm ⟨a,ha⟩,?_⟩
    apply IsometryEquiv.ext
    intro z
    have h:=lift_action Lambda.val.group l (l.equivalence.symm ⟨a,ha⟩) z
    change ((l.equivalence.symm ⟨a,ha⟩ : l.group) : SL(2,ℝ)) • z=a • z
    simpa only [MulEquiv.apply_symm_apply] using h.symm

variable {S : QuotientSurface.{u}} {Gamma Lambda : SurfaceGroup}
    (CS : CoreCoordinateRealization S Gamma) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (l : SL2Lift Lambda.val.group)

def nativeSLPlane : DeckIsometry := pslToIsometryHom (C*CS.coordinate⁻¹)

include hC in
lemma nativeSL_group_map : S.Γ.map (MulAut.conj (nativeSLPlane CS C)).toMonoidHom=DeckGroup l.group := by
  rw [lift_deck_image Lambda l,CS.group_eq]
  unfold nativeSLPlane
  rw [map_conjugate_hom]
  apply congrArg (fun K : Subgroup PSL2=>K.map pslToIsometryHom)
  rw [←hC,Subgroup.map_map]
  apply congrArg (fun f : PSL2→*PSL2=>Gamma.val.group.map f)
  apply MonoidHom.ext
  intro a
  change (C*CS.coordinate⁻¹)*(CS.coordinate*a*CS.coordinate⁻¹)*(C*CS.coordinate⁻¹)⁻¹=C*a*C⁻¹
  group

def nativeSLDeckEquiv : S.Γ ≃* DeckGroup l.group :=
  ((MulAut.conj (nativeSLPlane CS C)).subgroupMap S.Γ).trans
    (MulEquiv.subgroupCongr (nativeSL_group_map CS C hC l))

lemma nativeSL_deck_action (a : S.Γ) (z : ℍ) :
    (nativeSLDeckEquiv CS C hC l a).val (nativeSLPlane CS C z)=nativeSLPlane CS C (a.val z) := by
  change nativeSLPlane CS C (a.val ((nativeSLPlane CS C).symm (nativeSLPlane CS C z)))=_
  rw [(nativeSLPlane CS C).symm_apply_apply]

include hC in
lemma nativeSL_domain : nativeSLPlane CS C '' S.domain=CoreCover.coreDomain Lambda.val.group := by
  rw [CS.domain_eq,conjugate_coreDomain Gamma Lambda C hC,image_image]
  apply image_congr'
  intro z
  change (C*CS.coordinate⁻¹) • (CS.coordinate • z)=C • z
  simp only [smul_smul,mul_assoc,inv_mul_cancel,mul_one]

end WP.V5.Spectral.NativeSLPrimitiveProof
