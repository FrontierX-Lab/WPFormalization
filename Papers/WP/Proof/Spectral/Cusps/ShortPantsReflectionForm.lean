import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDoubleEnergy

/-! The true boundary reflection preserves the complete weak energy
whenever its literal upper-plane action descends to the quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 1500000 in
-- This estimate transports weak gradients and the actual fundamental-domain integral.
private theorem actual_reflection_weakEnergy_le (M : SL(2, ℝ))
    (σ : OrbitSurface Γ → OrbitSurface Γ) (hInv : Involutive σ)
    (hProj : ∀ x : ℍ, σ (OrbitSurface.projection Γ x) =
      OrbitSurface.projection Γ (frameReflection M x))
    (u : OrbitSurface Γ → ℂ) :
    weakEnergy Γ (u ∘ σ) ≤ weakEnergy Γ u := by
  by_cases h : ∃ gx gy, IsWeakGradient Γ u gx gy
  · obtain ⟨gx, gy, hg⟩ := h
    have hopen : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
    obtain ⟨Rx,Ry,hRef,hDen⟩ := actual_frameReflection_weakGradient M hopen
      (subset_rfl : upperPlane ⊆ upperPlane) (planeLift Γ u) gx gy hg
    have hSub : upperPlane ⊆ reflectedOpenSet M upperPlane := by
      intro p hp
      let x : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
      exact (mem_reflectedOpenSet_coords M upperPlane x).mpr (frameReflection M x).im_pos
    have heq : EqOn (planeLift Γ (u ∘ σ))
        ((planeLift Γ u) ∘ frameReflectionPlane M) upperPlane := by
      intro p hp
      let x : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
      change planeLift Γ (u ∘ σ) (x.re,x.im) =
        planeLift Γ u (frameReflectionPlane M (x.re,x.im))
      rw [frameReflectionPlane_actual, actual_planeLift_projection,actual_planeLift_projection]
      exact congrArg u (hProj x)
    have hR : IsWeakGradient Γ (u ∘ σ) Rx Ry :=
      weakGradientOn_congr_function hopen.measurableSet heq.symm (weakGradientOn_mono hSub hRef)
    rw [weakEnergy_eq_gradientEnergy Γ hR,weakEnergy_eq_gradientEnergy Γ hg]
    let D := OrbitSurface.fundamentalDomain Γ
    let R := reflectionLift M
    let A := (fun x : ℍ => R • x) '' D
    let F : ℍ → ℝ≥0∞ := fun x => ENNReal.ofReal
      (x.im ^ 2 * (‖Rx (x.re,x.im)‖ ^ 2 + ‖Ry (x.re,x.im)‖ ^ 2))
    have hEmb : MeasurableEmbedding (fun x : ℍ => R • x) := (Homeomorph.smul R).measurableEmbedding
    have hA : MeasurableSet A :=
      hEmb.measurableSet_image.mpr (OrbitSurface.measurable_fundamentalDomain Γ)
    have hCover : OrbitSurface.projection Γ '' A = univ := by
      apply eq_univ_of_forall
      intro q
      obtain ⟨x,hx,he⟩ := (show σ q ∈ OrbitSurface.projection Γ '' D by
        rw [OrbitSurface.image_fundamentalDomain]; trivial)
      refine ⟨R • x,⟨x,hx,rfl⟩,?_⟩
      rw [show R • x = frameReflection M x from reflectionLift_action M x, ← hProj, he,hInv]
    have hf := actual_whole_weak_density_aemeasurable Γ (u ∘ σ) Rx Ry hR
    have hi := actual_whole_weak_density_deck_invariant Γ (u ∘ σ) Rx Ry hR
    change (∫⁻ x in D, F x) ≤ _
    refine (actual_fundamentalDomain_lintegral_le_of_cover Γ A hA hCover F hf hi).trans_eq ?_
    have hMP : MeasurePreserving (fun x : ℍ => R • x) volume volume :=
      measurePreserving_smul R volume
    rw [← hMP.setLIntegral_comp_emb hEmb]
    apply lintegral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change F (R • x) = _
      rw [show R • x = frameReflection M x from reflectionLift_action M x]
      dsimp [F]
      rw [hDen,frameReflection_involutive]
  · have ht : weakEnergy Γ u = ⊤ := by
      unfold weakEnergy
      apply top_unique
      exact le_iInf fun gx => le_iInf fun gy => le_iInf fun hg => (h ⟨gx,gy,hg⟩).elim
    rw [ht]
    exact le_top

/-- The same involution preserves the actual weak form on all real and
complex representatives. The global gradient and its entire physical
energy transport through the genuine upstairs reflection. -/
theorem actual_reflection_weakEnergy_eq (M : SL(2, ℝ))
    (σ : OrbitSurface Γ → OrbitSurface Γ) (hInv : Involutive σ)
    (hProj : ∀ x : ℍ, σ (OrbitSurface.projection Γ x) =
      OrbitSurface.projection Γ (frameReflection M x))
    (u : OrbitSurface Γ → ℂ) :
    weakEnergy Γ (u ∘ σ) = weakEnergy Γ u := by
  apply le_antisymm (actual_reflection_weakEnergy_le Γ M σ hInv hProj u)
  have h := actual_reflection_weakEnergy_le Γ M σ hInv hProj (u ∘ σ)
  rw [show (u ∘ σ) ∘ σ = u from funext fun x => congrArg u (hInv x)] at h
  exact h

end WP.V5.Spectral.ShortPantsResidual
