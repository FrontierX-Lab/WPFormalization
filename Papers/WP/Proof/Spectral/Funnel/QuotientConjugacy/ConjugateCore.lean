import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateArea
import Papers.WP.Proof.Local.BorderedSource.CoreCoordinates
import Papers.WP.Proof.Local.ClusterHulls.HullTransport

/-! The SAME conjugator carries the actual axis hull, not an arbitrary chosen
core domain. This supplies physical-core transport before native model use. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.QuotientConjugacyProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Spectral.ConjugateExponentProof Set
open scoped UpperHalfPlane MatrixGroups

lemma conjugate_displacement_at (C g : PSL2) (z : ℍ) :
    dist (C • z) ((C*g*C⁻¹) • (C • z))=dist z (g • z) := by
  have he : (C*g*C⁻¹) • (C • z)=C • (g • z) := by
    simp only [smul_smul,mul_assoc,inv_mul_cancel,mul_one]
  rw [he]
  exact (isometry_smul ℍ C).dist_eq _ _

lemma conjugate_displacement_range (C g : PSL2) :
    range (fun z : ℍ => dist z ((C*g*C⁻¹) • z))=range (fun z : ℍ => dist z (g • z)) := by
  ext t
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨C⁻¹ • z,?_⟩
    have h:=conjugate_displacement_at C g (C⁻¹ • z)
    simpa only [smul_inv_smul] using h.symm
  · rintro ⟨z,rfl⟩
    exact ⟨C • z,conjugate_displacement_at C g z⟩

lemma conjugate_axisSet (C g : PSL2) :
    axisSet (C*g*C⁻¹)=(fun z : ℍ => C • z) '' axisSet g := by
  ext z
  have hdisp:=conjugate_displacement_at C g (C⁻¹ • z)
  simp only [smul_inv_smul] at hdisp
  change (dist z ((C*g*C⁻¹) • z)=sInf (range (fun x : ℍ => dist x ((C*g*C⁻¹) • x)))) ↔ _
  rw [conjugate_displacement_range]
  constructor
  · intro hz
    exact ⟨C⁻¹ • z,by change dist _ _=_; rw [←hdisp]; exact hz,smul_inv_smul C z⟩
  · rintro ⟨w,hw,rfl⟩
    rw [conjugate_displacement_at]
    exact hw

lemma isAxial_conjugate (C g : PSL2) (hg : IsAxial g) : IsAxial (C*g*C⁻¹) := by
  obtain ⟨a,ha,P,hP,ht⟩:=hg
  refine ⟨fun t => C • a t,(isometry_smul ℍ C).comp ha,P,hP,?_⟩
  intro t
  simp only [smul_smul,mul_assoc,inv_mul_cancel,mul_one]
  simpa only [smul_smul] using congrArg (fun z : ℍ => C • z) (ht t)

lemma conjugate_axialUnion (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    CoreCover.axialUnion Lambda.val.group=(fun z : ℍ => C • z) '' CoreCover.axialUnion Gamma.val.group := by
  ext z
  constructor
  · intro hz
    obtain ⟨b,hz⟩:=mem_iUnion.mp hz
    obtain ⟨hb,hz⟩:=mem_iUnion.mp hz
    let e:=conjugateDeckEquiv Gamma Lambda C hC
    let a:=e.symm b
    have he : (b:PSL2)=C*(a:PSL2)*C⁻¹ := by
      have h:=(conjugateDeckEquiv_coe Gamma Lambda C hC a)
      change (e a:PSL2)=_ at h
      simpa only [a,e.apply_symm_apply] using h
    have ha : IsAxial (a:PSL2) := by
      have h:=isAxial_conjugate C⁻¹ (b:PSL2) hb
      have he' : C⁻¹*(b:PSL2)*(C⁻¹)⁻¹=(a:PSL2) := by rw [he]; group
      rwa [he'] at h
    rw [he,conjugate_axisSet] at hz
    obtain ⟨w,hw,rfl⟩:=hz
    exact ⟨w,mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,hw⟩⟩,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨a,hw⟩:=mem_iUnion.mp hw
    obtain ⟨ha,hw⟩:=mem_iUnion.mp hw
    let b:=conjugateDeckEquiv Gamma Lambda C hC a
    have hb : IsAxial (b:PSL2) := by
      rw [conjugateDeckEquiv_coe]
      exact isAxial_conjugate C (a:PSL2) ha
    refine mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,?_⟩⟩
    rw [conjugateDeckEquiv_coe,conjugate_axisSet]
    exact ⟨w,hw,rfl⟩

lemma conjugate_coreDomain (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    CoreCover.coreDomain Lambda.val.group=(fun z : ℍ => C • z) '' CoreCover.coreDomain Gamma.val.group := by
  unfold CoreCover.coreDomain
  rw [conjugate_axialUnion Gamma Lambda C hC]
  let e : ℍ ≃ᵢ ℍ:=⟨(Homeomorph.smul C).toEquiv,isometry_smul ℍ C⟩
  exact ClusterHulls.hull_image e _

lemma conjugate_coreRegion (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    convexCoreRegion Lambda=conjugatePoint Gamma Lambda C hC '' convexCoreRegion Gamma := by
  unfold convexCoreRegion
  rw [conjugate_coreDomain Gamma Lambda C hC]
  rw [image_image,image_image]
  rfl

lemma conjugate_mem_coreRegion (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) (x : OrbitSurface Gamma) :
    x∈convexCoreRegion Gamma ↔ conjugatePoint Gamma Lambda C hC x∈convexCoreRegion Lambda := by
  rw [conjugate_coreRegion Gamma Lambda C hC]
  exact ((conjugatePointEquiv Gamma Lambda C hC).injective.mem_set_image).symm

def conjugateCoreEquiv (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    CorePoint Gamma ≃ CorePoint Lambda :=
  (conjugatePointEquiv Gamma Lambda C hC).subtypeEquiv
    (conjugate_mem_coreRegion Gamma Lambda C hC)

end WP.V5.Spectral.QuotientConjugacyProof
