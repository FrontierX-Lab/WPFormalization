import Papers.WP.Proof.Local.ActualSignedFibre.Frame
import Papers.WP.Proof.Local.FrameConjugacy.Measure

/-! The actual frame conjugacy is a measurable equivalence. It transports
literal signed Bochner integrals, with no integrability or invariance field
assumed. The inherited fixed Haar/coherent classical scope is unchanged. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.ActualSignedFibre
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WordLines
open WP.V5.Local.FrameConjugacy WP.V5.Local.SupportFibreConjugacy

theorem conjugacy_inverse (Gamma Delta : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Delta.val.group) :
    Delta.val.group.map (MulAut.conj C⁻¹).toMonoidHom=Gamma.val.group := by
  rw [←hC,Subgroup.map_map]
  have hi : (MulAut.conj C⁻¹).toMonoidHom.comp (MulAut.conj C).toMonoidHom=MonoidHom.id PSL2 := by
    ext x
    change C⁻¹*(C*x*C⁻¹)*(C⁻¹)⁻¹=x
    group
  rw [hi,Subgroup.map_id]

def actualFrameEquiv (Gamma Delta : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Delta.val.group) :
    FrameBundle Gamma ≃ᵐ FrameBundle Delta where
  toFun := frameMap Gamma Delta C hC
  invFun := frameMap Delta Gamma C⁻¹ (conjugacy_inverse Gamma Delta C hC)
  left_inv := by
    intro fr
    refine Quotient.inductionOn fr ?_
    intro x
    change frameProjection Gamma (C⁻¹*(C*x))=frameProjection Gamma x
    rw [inv_mul_cancel_left]
  right_inv := by
    intro fr
    refine Quotient.inductionOn fr ?_
    intro x
    change frameProjection Delta (C*(C⁻¹*x))=frameProjection Delta x
    rw [mul_inv_cancel_left]
  measurable_toFun := measurable_frameMap Gamma Delta C hC
  measurable_invFun := measurable_frameMap Delta Gamma C⁻¹ (conjugacy_inverse Gamma Delta C hC)

theorem signedFrameValue_conjugacy (Gamma Delta : CoreGroup) (C : PSL2)
    (hC : Gamma.val.val.group.map (MulAut.conj C).toMonoidHom=Delta.val.val.group)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ) (fr : FrameBundle Gamma.val) :
    signedFrameValue Delta R j f (frameMap Gamma.val Delta.val C hC fr)=
      signedFrameValue Gamma R j f fr := by
  unfold signedFrameValue
  rw [quotientRawTupleValue_conjugacy Gamma Delta C hC,
    quotientRawTupleValue_conjugacy Gamma Delta C hC]

/-- All real tests use the SAME source measures and actual frame bijection.
Native bounded tests are separately proved integrable, so no default-zero
integral is used to bypass their mathematical obligations. -/
theorem signedFibre_conjugacy (Gamma Delta : CoreGroup) (C : PSL2)
    (hC : Gamma.val.val.group.map (MulAut.conj C).toMonoidHom=Delta.val.val.group)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ) :
    signedFibre Gamma R j f=signedFibre Delta R j f := by
  unfold signedFibre
  have hmp := actual_frameMap_measurePreserving Gamma.val Delta.val C hC
  have he : MeasurableEmbedding (frameMap Gamma.val Delta.val C hC) :=
    (actualFrameEquiv Gamma.val Delta.val C hC).measurableEmbedding
  rw [←hmp.integral_comp he (signedFrameValue Delta R j f)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun fr => (signedFrameValue_conjugacy Gamma Delta C hC R j f fr).symm)
end WP.V5.ActualSignedFibre
