import Papers.WP.Proof.Spectral.CriticalMatching.ReferenceCutModel.DeckBands

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.ModelCoreBudget
open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Stage1.ReferenceCutModel WP.V5.Stage1.MarkedPantsFamilyProposal
open scoped UpperHalfPlane MatrixGroups

/-- Signed coherent lifts preserve an arbitrary nonzero parabolic period,
including the reverse transfer needed for ALL normalized cusp frames. -/
theorem signed_frame_pullback (Γ H : Subgroup SL(2,ℝ)) (D : Γ ≃* H)
    (P : SL(2,ℝ))
    (hD : ∀ γ : Γ,(D γ : SL(2,ℝ))=P*γ*P⁻¹ ∨ (D γ : SL(2,ℝ))= -(P*γ*P⁻¹))
    (δ : H) (Q : SL(2,ℝ)) (q : ℝ)
    (hf : inFrame Q δ=unipotent q ∨ inFrame Q δ=-unipotent q) :
    inFrame (P⁻¹*Q) (D.symm δ)=unipotent q ∨
      inFrame (P⁻¹*Q) (D.symm δ)=-unipotent q := by
  have hconj : inFrame Q (P*(D.symm δ:SL(2,ℝ))*P⁻¹)=inFrame (P⁻¹*Q) (D.symm δ) := by
    dsimp [inFrame]
    group
  rcases hD (D.symm δ) with he|he
  · rw [D.apply_symm_apply] at he
    rw [he,hconj] at hf
    exact hf
  · rw [D.apply_symm_apply] at he
    rw [he,inFrame_neg,hconj] at hf
    rcases hf with hf|hf
    · exact Or.inr (by simpa only [neg_neg] using congrArg Neg.neg hf)
    · exact Or.inl (neg_injective hf)

/-- The normalized height bound transfers for EVERY actual deck parabolic,
EVERY signed frame, and EVERY lift of the SAME target point. -/
theorem full_normalized_height_transport (Γ H : Subgroup SL(2,ℝ))
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface H) (D : Γ ≃* H) (P : SL(2,ℝ))
    (hD : ∀ γ : Γ,(D γ : SL(2,ℝ))=P*γ*P⁻¹ ∨ (D γ : SL(2,ℝ))= -(P*γ*P⁻¹))
    (hΦ : ∀ w : ℍ,Φ (OrbitSurface.projection Γ w)=OrbitSurface.projection H (P • w))
    (p : OrbitSurface Γ) (T : ℝ)
    (hT : ∀ z : ℍ,OrbitSurface.projection Γ z=p →
      ∀ γ : Γ,γ≠1 → ∀ (Q : SL(2,ℝ)) (q : ℝ),q≠0 →
        (inFrame Q γ=unipotent q ∨ inFrame Q γ=-unipotent q) →
          Real.log ((Q⁻¹ • z).im/|q|)≤T) :
    ∀ z : ℍ,OrbitSurface.projection H z=Φ p →
      ∀ δ : H,δ≠1 → ∀ (Q : SL(2,ℝ)) (q : ℝ),q≠0 →
        (inFrame Q δ=unipotent q ∨ inFrame Q δ=-unipotent q) →
          Real.log ((Q⁻¹ • z).im/|q|)≤T := by
  intro z hz δ hδ Q q hq hf
  have hpre : OrbitSurface.projection Γ (P⁻¹ • z)=p := by
    apply Φ.injective
    rw [hΦ,smul_inv_smul]
    exact hz
  have hγ : D.symm δ≠1 := by
    intro he
    apply hδ
    simpa only [D.apply_symm_apply,map_one] using congrArg D he
  have hh := hT (P⁻¹ • z) hpre (D.symm δ) hγ (P⁻¹*Q) q hq
    (signed_frame_pullback Γ H D P hD δ Q q hf)
  simpa only [mul_inv_rev,inv_inv,mul_smul,smul_inv_smul] using hh

end WP.V5.Stage1.ModelCoreBudget
