import Papers.WP.Proof.Spectral.CriticalMatching.ReferenceCutModel.LiftedConjugacy
import Papers.WP.Proof.Spectral.Funnel.ConjugateExponent.ActualConjugateExponent
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.SLParabolicCompatibility
import Papers.WP.Proof.Spectral.CriticalMatching.CutCuspBands.PrimitiveAtlasMatch
import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.PeriodBandImage

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.ReferenceCutModel
open Set
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Spectral.ConjugateExponentProof WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Stage1.CutCuspBands WP.V5.Stage1.MovingObservation
open WP.V5.Stage1.MarkedPantsFamilyProposal
open scoped UpperHalfPlane MatrixGroups

/-- The actual full group correspondence, respecting both chosen coherent
SL lifts. No equality of different spin-lift matrix subgroups is asserted. -/
def completeLiftedDeckEquiv (Gamma Lambda : SurfaceGroup)
    (lGamma : SL2Lift (Deck Gamma)) (lLambda : SL2Lift (Deck Lambda)) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    lGamma.group ≃* lLambda.group :=
  lGamma.equivalence.trans ((conjugateDeckEquiv Gamma Lambda C hC).trans lLambda.equivalence.symm)

/-- The exact remaining SL ambiguity is only the central sign, not an
orientation-reversing PGL map or an independently selected deck element. -/
theorem completeLiftedDeckEquiv_sign (Gamma Lambda : SurfaceGroup)
    (lGamma : SL2Lift (Deck Gamma)) (lLambda : SL2Lift (Deck Lambda)) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (P : SL(2,ℝ)) (hP : (QuotientGroup.mk P : PSL2)=C) (γ : lGamma.group) :
    (completeLiftedDeckEquiv Gamma Lambda lGamma lLambda C hC γ : SL(2,ℝ))=P*γ*P⁻¹ ∨
      (completeLiftedDeckEquiv Gamma Lambda lGamma lLambda C hC γ : SL(2,ℝ))= -(P*γ*P⁻¹) := by
  apply sl_mk_eq_sign
  rw [lLambda.projects]
  dsimp only [completeLiftedDeckEquiv,MulEquiv.trans_apply]
  rw [lLambda.equivalence.apply_symm_apply]
  rw [conjugateDeckEquiv_coe,←lGamma.projects,←hP]
  rfl

theorem conjugate_period_one_frame (Γ H : Subgroup SL(2,ℝ)) (E : Γ ≃* H)
    (P : SL(2,ℝ))
    (hE : ∀ γ : Γ,(E γ : SL(2,ℝ))=P*γ*P⁻¹ ∨ (E γ : SL(2,ℝ))= -(P*γ*P⁻¹))
    (γ : Γ) (Q : SL(2,ℝ))
    (hf : inFrame Q γ=unipotent 1 ∨ inFrame Q γ=-unipotent 1) :
    inFrame (P*Q) (E γ)=unipotent 1 ∨ inFrame (P*Q) (E γ)=-unipotent 1 := by
  have hconj : inFrame (P*Q) (P*γ*P⁻¹)=inFrame Q γ := by
    dsimp [inFrame]
    group
  rcases hE γ with he|he
  · rw [he,hconj]
    exact hf
  · rw [he,inFrame_neg,hconj]
    rcases hf with h|h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl (by rw [h,neg_neg])

/-- Primitivity is transported through the actual full deck equivalence;
parabolicity is proved from the genuine normalized signed SL frame. -/
theorem conjugate_primitive_period_one (Γ H : Subgroup SL(2,ℝ)) (E : Γ ≃* H)
    (γ : Γ) (hγ : γ∈primitiveParabolics Γ) (Q : SL(2,ℝ))
    (hf : inFrame Q (E γ)=unipotent 1 ∨ inFrame Q (E γ)=-unipotent 1) :
    E γ∈primitiveParabolics H := by
  refine ⟨?_,matrix_parabolic_trace _ (signed_period_one_matrix_parabolic _ Q hf),?_⟩
  · intro he
    apply hγ.1
    exact E.injective (he.trans (map_one E).symm)
  · intro η k hk he
    apply hγ.2.2 (E.symm η) k hk
    apply E.injective
    simpa only [map_pow,E.apply_symm_apply] using he

/-- The WHOLE physical period band, with both endpoints and the closed seam,
is carried to the SAME target frame by the proved covering point formula. -/
theorem complete_model_band_image (Γ H : Subgroup SL(2,ℝ))
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface H) (P : SL(2,ℝ))
    (hΦ : ∀ w : ℍ,Φ (OrbitSurface.projection Γ w)=OrbitSurface.projection H (P • w))
    (γ : Γ) (δ : H) (Q : SL(2,ℝ))
    (hf : inFrame Q γ=unipotent 1 ∨ inFrame Q γ=-unipotent 1)
    (hf' : inFrame (P*Q) δ=unipotent 1 ∨ inFrame (P*Q) δ=-unipotent 1)
    (a b : ℝ) :
    Φ '' actualCuspBand Γ γ Q 1 hf a b=actualCuspBand H δ (P*Q) 1 hf' a b := by
  rw [actualCuspBand_eq_projected_period,actualCuspBand_eq_projected_period,image_image]
  apply Subset.antisymm
  · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    refine ⟨(P*Q) • horizontalCoordinates.symm p,⟨p,hp,rfl⟩,?_⟩
    change OrbitSurface.projection H ((P*Q) • horizontalCoordinates.symm p)=Φ (OrbitSurface.projection Γ (Q • horizontalCoordinates.symm p))
    rw [hΦ,smul_smul]
  · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    refine ⟨Q • horizontalCoordinates.symm p,⟨p,hp,rfl⟩,?_⟩
    change Φ (OrbitSurface.projection Γ (Q • horizontalCoordinates.symm p))=OrbitSurface.projection H ((P*Q) • horizontalCoordinates.symm p)
    rw [hΦ,smul_smul]

end WP.V5.Stage1.ReferenceCutModel
