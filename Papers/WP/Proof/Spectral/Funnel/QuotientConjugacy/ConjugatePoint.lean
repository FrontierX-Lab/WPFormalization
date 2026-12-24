import Papers.WP.Proof.Spectral.Funnel.ConjugateExponent.ActualConjugateExponent
import Papers.WP.Proof.Local.Representation.ConditionalMetric

/-! A literal ONE-PSL conjugator gives the actual quotient point equivalence.
No geometric-model identification is a field or chosen conclusion. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.QuotientConjugacyProof
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Spectral.ConjugateExponentProof
open scoped UpperHalfPlane MatrixGroups

lemma conjugate_map_inverse (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    Lambda.val.group.map (MulAut.conj C⁻¹).toMonoidHom=Gamma.val.group := by
  rw [←hC,Subgroup.map_map]
  have he : (MulAut.conj C⁻¹).toMonoidHom.comp (MulAut.conj C).toMonoidHom=MonoidHom.id PSL2 := by
    apply MonoidHom.ext
    intro x
    change C⁻¹*(C*x*C⁻¹)*(C⁻¹)⁻¹=x
    group
  rw [he,Subgroup.map_id]

lemma conjugate_deck_action (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (g : Gamma.val.group) (z : ℍ) :
    C • ((g:PSL2) • z)=(conjugateDeckEquiv Gamma Lambda C hC g : PSL2) • (C • z) := by
  rw [conjugateDeckEquiv_coe]
  simp only [smul_smul,mul_assoc,inv_mul_cancel,mul_one]

def conjugatePoint (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    OrbitSurface Gamma → OrbitSurface Lambda :=
  Quotient.map (fun z : ℍ => C • z) (by
    intro z w hzw
    obtain ⟨a,ha⟩:=MulAction.mem_orbit_iff.mp hzw
    exact MulAction.mem_orbit_iff.mpr ⟨conjugateDeckEquiv Gamma Lambda C hC a,
      (conjugate_deck_action Gamma Lambda C hC a w).symm.trans (congrArg (fun x : ℍ => C • x) ha)⟩)

@[simp] lemma conjugatePoint_projection (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) (z : ℍ) :
    conjugatePoint Gamma Lambda C hC (projection Gamma z)=projection Lambda (C • z) := rfl

/-- Both directions are fixed on EVERY covering representative. -/
def conjugatePointEquiv (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    OrbitSurface Gamma ≃ OrbitSurface Lambda where
  toFun:=conjugatePoint Gamma Lambda C hC
  invFun:=conjugatePoint Lambda Gamma C⁻¹ (conjugate_map_inverse Gamma Lambda C hC)
  left_inv:=by
    intro x
    obtain ⟨z,rfl⟩:=projection_surjective Gamma x
    simp only [conjugatePoint_projection,inv_smul_smul]
  right_inv:=by
    intro x
    obtain ⟨z,rfl⟩:=projection_surjective Lambda x
    simp only [conjugatePoint_projection,smul_inv_smul]

lemma continuous_conjugatePoint (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    Continuous (conjugatePoint Gamma Lambda C hC) := by
  apply (isOpenQuotientMap_projection Gamma).isQuotientMap.continuous_iff.mpr
  change Continuous (fun z : ℍ => projection Lambda (C • z))
  exact (continuous_projection Lambda).comp (isometry_smul ℍ C).continuous

lemma measurable_conjugatePoint (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    Measurable (conjugatePoint Gamma Lambda C hC) :=
  (continuous_conjugatePoint Gamma Lambda C hC).measurable

end WP.V5.Spectral.QuotientConjugacyProof
