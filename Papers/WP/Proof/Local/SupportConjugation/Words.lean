import Papers.WP.Proof.Local.SupportConjugation.Axes

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier

lemma isAxial_conjugate (g w : PSL2) (hw : IsAxial w) : IsAxial (g*w*g⁻¹) := by
  obtain ⟨a,ha,P,hP,ht⟩ := hw
  refine ⟨fun t => g • a t,(isometry_smul ℍ g).comp ha,P,hP,?_⟩
  intro t
  simp only [mul_smul,inv_smul_smul,ht]

lemma isAxial_conjugate_iff (g w : PSL2) : IsAxial (g*w*g⁻¹) ↔ IsAxial w := by
  constructor
  · intro hw
    have h := isAxial_conjugate g⁻¹ _ hw
    have he : g⁻¹*(g*w*g⁻¹)*(g⁻¹)⁻¹=w := by group
    rwa [he] at h
  · exact isAxial_conjugate g w

def conjugateWords (g : PSL2) (W : Finset PSL2) : Finset PSL2 :=
  W.image (fun w => g*w*g⁻¹)

/-- Exact actual-word indexing, retaining identities/parabolics outside the
axial subcatalogue rather than inventing closed geodesic representatives. -/
def axialWordEquiv (Gamma : SurfaceGroup) (g : Deck Gamma) (W : Finset PSL2) :
    axialWords W ≃ axialWords (conjugateWords (g : PSL2) W) :=
  Equiv.ofBijective (fun w => ⟨(g : PSL2)*w.val*(g : PSL2)⁻¹,
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w.val,(Finset.mem_filter.mp w.property).1,rfl⟩,
      isAxial_conjugate _ _ (Finset.mem_filter.mp w.property).2⟩⟩)
    ⟨by
      intro a b he
      apply Subtype.ext
      exact (MulAut.conj (g : PSL2)).injective (congrArg Subtype.val he),by
      rintro ⟨v,hv⟩
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
      have ha : IsAxial ((g : PSL2)*w*(g : PSL2)⁻¹) := he.symm ▸ (Finset.mem_filter.mp hv).2
      exact ⟨⟨w,Finset.mem_filter.mpr ⟨hw,(isAxial_conjugate_iff _ _).mp ha⟩⟩,Subtype.ext he⟩⟩

def conjugateFamily (Gamma : SurfaceGroup) (g : Deck Gamma) (W : Finset PSL2)
    (D : WordRootFamily Gamma W) : WordRootFamily Gamma (conjugateWords (g : PSL2) W) := by
  intro w
  let e := axialWordEquiv Gamma g W
  have he : (g : PSL2)*(e.symm w).val*(g : PSL2)⁻¹=w.val :=
    congrArg Subtype.val (e.apply_symm_apply w)
  exact he ▸ conjugateRoot Gamma g (D (e.symm w))

lemma root_transport (Gamma : SurfaceGroup) {u v : PSL2} (he : u=v)
    (D : WordRootData Gamma u) : (he ▸ D).root=D.root := by
  cases he
  rfl

lemma conjugateFamily_root (Gamma : SurfaceGroup) (g : Deck Gamma) (W : Finset PSL2)
    (D : WordRootFamily Gamma W) (w : axialWords W) :
    (conjugateFamily Gamma g W D (axialWordEquiv Gamma g W w)).root=
      conjugateAxis Gamma g (D w).root := by
  simp only [conjugateFamily,root_transport]
  change conjugateAxis Gamma g (D ((axialWordEquiv Gamma g W).symm (axialWordEquiv Gamma g W w))).root=_
  rw [Equiv.symm_apply_apply]

end WP.V5.Local.SupportConjugation
