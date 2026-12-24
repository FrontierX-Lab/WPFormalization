import Papers.WP.Proof.Spectral.Funnel.NativeConjugacy.NativeCorePoint

/-! Native deck/domain maps come from the SAME explicit plane coordinate.
No independent native group or projection matching is assumed. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.NativeCoreConjugacyProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Spectral.QuotientConjugacyProof Set
open WP.External.HyperbolicPacking
open scoped UpperHalfPlane MatrixGroups

lemma map_conjugate_hom {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G) (c : G) :
    (K.map f).map (MulAut.conj (f c)).toMonoidHom=(K.map (MulAut.conj c).toMonoidHom).map f := by
  have he : (MulAut.conj (f c)).toMonoidHom.comp f=f.comp (MulAut.conj c).toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change f c*f x*(f c)⁻¹=f (c*x*c⁻¹)
    simp only [map_mul,map_inv]
  rw [Subgroup.map_map,Subgroup.map_map,he]

variable {B E : BorderedGeometry.{u,v}} {Gamma Lambda : SurfaceGroup}

def nativePlane (CS : CoreCoordinateRealization B.surface Gamma)
    (CU : CoreCoordinateRealization E.surface Lambda) (C : PSL2) : DeckIsometry :=
  pslToIsometryHom (CU.coordinate*C*CS.coordinate⁻¹)

lemma native_group_map (CS : CoreCoordinateRealization B.surface Gamma)
    (CU : CoreCoordinateRealization E.surface Lambda) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    B.surface.Γ.map (MulAut.conj (nativePlane CS CU C)).toMonoidHom=E.surface.Γ := by
  rw [CS.group_eq,CU.group_eq]
  unfold nativePlane
  rw [map_conjugate_hom]
  apply congrArg (fun K : Subgroup PSL2 => K.map pslToIsometryHom)
  rw [←hC,Subgroup.map_map,Subgroup.map_map]
  apply congrArg (fun f : PSL2 →* PSL2 => Gamma.val.group.map f)
  apply MonoidHom.ext
  intro x
  change (CU.coordinate*C*CS.coordinate⁻¹)*(CS.coordinate*x*CS.coordinate⁻¹)*
    (CU.coordinate*C*CS.coordinate⁻¹)⁻¹=CU.coordinate*(C*x*C⁻¹)*CU.coordinate⁻¹
  group

def nativeDeckEquiv (CS : CoreCoordinateRealization B.surface Gamma)
    (CU : CoreCoordinateRealization E.surface Lambda) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) : B.surface.Γ ≃* E.surface.Γ :=
  ((MulAut.conj (nativePlane CS CU C)).subgroupMap B.surface.Γ).trans
    (MulEquiv.subgroupCongr (native_group_map CS CU C hC))

lemma native_deck_action (CS : CoreCoordinateRealization B.surface Gamma)
    (CU : CoreCoordinateRealization E.surface Lambda) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (a : B.surface.Γ) (z : ℍ) :
    (nativeDeckEquiv CS CU C hC a).val (nativePlane CS CU C z)=nativePlane CS CU C (a.val z) := by
  change nativePlane CS CU C (a.val ((nativePlane CS CU C).symm (nativePlane CS CU C z)))=_
  rw [(nativePlane CS CU C).symm_apply_apply]

lemma native_domain_map (CS : CoreCoordinateRealization B.surface Gamma)
    (CU : CoreCoordinateRealization E.surface Lambda) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    nativePlane CS CU C '' B.surface.domain=E.surface.domain := by
  rw [CS.domain_eq,CU.domain_eq,conjugate_coreDomain Gamma Lambda C hC,image_image,image_image]
  apply image_congr'
  intro z
  change (CU.coordinate*C*CS.coordinate⁻¹) • (CS.coordinate • z)=CU.coordinate • (C • z)
  simp only [smul_smul,mul_assoc,inv_mul_cancel,mul_one]

lemma native_projection (CS : CoreCoordinateRealization B.surface Gamma)
    (CU : CoreCoordinateRealization E.surface Lambda) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (z : ℍ) (hz : z∈B.surface.domain) :
    nativePointIsometry CS CU C hC (B.surface.project z)=E.surface.project (nativePlane CS CU C z) := by
  rw [CS.domain_eq] at hz
  obtain ⟨w,hw,rfl⟩:=hz
  rw [←CS.point_projection w hw,nativePointIsometry_apply,CS.point.symm_apply_apply]
  have hwC : C • w∈CoreCover.coreDomain Lambda.val.group := by
    rw [conjugate_coreDomain Gamma Lambda C hC]
    exact ⟨w,hw,rfl⟩
  change CU.point ⟨projection Lambda (C • w),_⟩=_
  rw [CU.point_projection (C • w) hwC]
  congr 1
  change CU.coordinate • (C • w)=(CU.coordinate*C*CS.coordinate⁻¹) • (CS.coordinate • w)
  simp only [smul_smul,mul_assoc,inv_mul_cancel,mul_one]

end WP.V5.Spectral.NativeCoreConjugacyProof
