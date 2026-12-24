import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.MarkedQuotient
import Papers.WP.Proof.Spectral.CriticalMatching.LocalTrialTransport.LiftTransport
import Papers.WP.Proof.Geometry.MarkedParabolicPants.RepresentationDefinitions

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.MarkedQuotientTransport
open Set
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.MarkedPantsFamilyProposal
open WP.V5.Stage1.LocalTrialTransport
open scoped UpperHalfPlane MatrixGroups

theorem lifted_quotient_image {Γ : Subgroup SL(2,ℝ)} (V : Set ℍ)
    (hi : ∀ (a : Γ) z, z∈V → a • z∈V) :
    liftedOpen Γ (OrbitSurface.projection Γ '' V) = ((↑) : ℍ → ℂ) '' V := by
  delta liftedOpen
  rw [projection_preimage_image Γ V hi]

/-- The inverse covering triangle is derived on EVERY preimage of the target
quotient open set, using proved saturation of the marked image. -/
theorem marked_inverse_cover {W : Type*} [Group W]
    (ρ₀ ρ₁ : W →* SL(2,ℝ)) (U : Set ℍ) (φ ψ : ℍ → ℍ)
    (hU : ∀ g z, z∈U → ρ₀ g • z∈U)
    (hφ : ∀ g z, z∈U → φ (ρ₀ g • z)=ρ₁ g • φ z)
    (hψ : ∀ z∈φ '' U, ψ z∈U ∧ φ (ψ z)=z)
    (e : (OrbitSurface.projection ρ₀.range '' U) ≃ₜ
      (OrbitSurface.projection ρ₁.range '' (φ '' U)))
    (he : ∀ x : U,
      (e (imageProjection (OrbitSurface.projection ρ₀.range) U x)).val =
        OrbitSurface.projection ρ₁.range (φ x.val)) :
    ∀ (z : ℍ) (hz : OrbitSurface.projection ρ₁.range z ∈
      OrbitSurface.projection ρ₁.range '' (φ '' U)),
      ∃ w : ℍ, planeExpression ψ (z:ℂ)=(w:ℂ) ∧
        OrbitSurface.projection ρ₀.range w = (e.symm ⟨OrbitSurface.projection ρ₁.range z,hz⟩).val := by
  intro z hz
  have hsat := projection_preimage_image ρ₁.range (φ '' U)
    (marked_image_invariant ρ₀ ρ₁ U φ hU hφ)
  have hz' : z∈φ '' U := by
    rw [←hsat]
    exact hz
  obtain ⟨hmem,hright⟩ := hψ z hz'
  refine ⟨ψ z,?_,?_⟩
  · delta planeExpression
    rw [dite_eq_left (show 0 < (z:ℂ).im from z.im_pos)]
  · have het : e (imageProjection (OrbitSurface.projection ρ₀.range) U ⟨ψ z,hmem⟩)=
        ⟨OrbitSurface.projection ρ₁.range z,hz⟩ := by
      apply Subtype.ext
      rw [he,hright]
    exact congrArg Subtype.val (e.symm_apply_eq.mpr het.symm).symm

/-- Every original smooth compact raw state is genuinely transported to the
actual second quotient. The smooth inverse, covering identification and image
saturation feed the already proved zero-extension theorem. -/
theorem marked_raw_compact_state {W : Type*} [Group W]
    (ρ₀ ρ₁ : W →* SL(2,ℝ))
    [DiscreteTopology ρ₀.range] [DiscreteTopology ρ₁.range] [IsCancelSMul ρ₁.range ℍ]
    (U : Set ℍ) (hUo : IsOpen U) (φ ψ : ℍ → ℍ)
    (ho : Topology.IsOpenEmbedding (fun z : U => φ z.val))
    (hU : ∀ g z, z∈U → ρ₀ g • z∈U)
    (hφ : ∀ g z, z∈U → φ (ρ₀ g • z)=ρ₁ g • φ z)
    (hψ : ∀ z∈φ '' U, ψ z∈U ∧ φ (ψ z)=z)
    (hsm : ContDiffOn ℝ (⊤ : ℕ∞) (planeExpression ψ) (((↑) : ℍ → ℂ) '' (φ '' U)))
    (u : ActualPDE.Surface ρ₀.range → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift ρ₀.range u)
      ActualPDE.upperHalfPlaneSet)
    (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ OrbitSurface.projection ρ₀.range '' U) :
    ∃ e : (OrbitSurface.projection ρ₀.range '' U) ≃ₜ
      (OrbitSurface.projection ρ₁.range '' (φ '' U)),
      (∀ x : U, (e (imageProjection (OrbitSurface.projection ρ₀.range) U x)).val=
        OrbitSurface.projection ρ₁.range (φ x.val)) ∧
      HasCompactSupport (transport e (fun x => u x.val)) ∧
      ActualPDE.IsSmoothSquareIntegrable ρ₁.range (transport e (fun x => u x.val)) ∧
      (∀ z : ℍ, OrbitSurface.projection ρ₁.range z ∈
          OrbitSurface.projection ρ₁.range '' (φ '' U) →
        ActualPDE.positiveHyperbolicExpression ρ₁.range (transport e (fun x => u x.val)) z =
          -((z.im^2 : ℝ):ℂ)*Laplacian.laplacian
            (ActualPDE.zeroExtendedLift ρ₀.range u ∘ planeExpression ψ) (z:ℂ)) := by
  obtain ⟨_,hVo,e,he⟩ := marked_quotient_homeomorph ρ₀ ρ₁ U hUo φ ho hU hφ
  have hcov := marked_inverse_cover ρ₀ ρ₁ U φ ψ hU hφ hψ e he
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (planeExpression ψ)
      (liftedOpen ρ₁.range (OrbitSurface.projection ρ₁.range '' (φ '' U))) := by
    rw [lifted_quotient_image (φ '' U) (marked_image_invariant ρ₀ ρ₁ U φ hU hφ)]
    exact hsm
  refine ⟨e,he,transport_compact e _ (restrict_compact u hc hs),?_,?_⟩
  · exact actual_transport_smooth_square_integrable ρ₀.range ρ₁.range hVo e u hu hc hs
      (planeExpression ψ) hsmooth hcov
  · intro z hz
    exact actual_transport_laplacian ρ₀.range ρ₁.range hVo e u (planeExpression ψ) hcov z hz

end WP.V5.Stage1.MarkedQuotientTransport
