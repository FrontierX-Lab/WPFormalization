import Papers.WP.Proof.Local.JointSupport.Comparison
import Papers.WP.Proof.Local.FrameConjugacy.Deck

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.SupportFibreConjugacy
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.FrameConjugacy WP.V5.Local.JointSupport
variable (Gamma Delta : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Delta.val.group)

include hC

/-- Literal subgroup membership, with the SAME whole-group conjugator. -/
theorem conjugate_mem_iff (a : PSL2) :
    C*a*C⁻¹ ∈ Delta.val.group ↔ a ∈ Gamma.val.group := by
  rw [←hC]
  constructor
  · rintro ⟨b,hb,he⟩
    have he' : b=a := (MulAut.conj C).injective he
    exact he' ▸ hb
  · intro ha
    exact ⟨a,ha,rfl⟩

/-- Root-frame reading gives literally the same subgroup, not just an
isomorphic finite point process. No window or displacement bound changes. -/
theorem reframedSurface_conjugacy (h : PSL2) :
    reframedSurface Delta (C*h)=reframedSurface Gamma h := by
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  ext a
  change ((C*h)*a*(C*h)⁻¹ ∈ Delta.val.group) ↔ h*a*h⁻¹ ∈ Gamma.val.group
  have he : (C*h)*a*(C*h)⁻¹=C*(h*a*h⁻¹)*C⁻¹ := by group
  rw [he,conjugate_mem_iff Gamma Delta C hC]

/-- EXACT original primitive configurations, including parabolics, both
orientations and all real window radii. -/
theorem framedConfiguration_conjugacy (R : ℝ) (h : PSL2) :
    framedConfiguration Delta R (C*h)=framedConfiguration Gamma R h := by
  unfold framedConfiguration
  rw [reframedSurface_conjugacy Gamma Delta C hC]

omit hC in
@[simp] theorem backTuple_conjugacy {j : ℕ} (h : PSL2) (a : Fin j → PSL2) :
    backTuple (C*h) a=fun i => C*(backTuple h a i)*C⁻¹ := by
  funext i
  dsimp [backTuple]
  group

end WP.V5.Local.SupportFibreConjugacy
