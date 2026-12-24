import Papers.WP.Proof.Spectral.CriticalMatching.MovingArea.HyperbolicDensity
import Papers.WP.Proof.Spectral.CriticalMatching.LocalTrialTransport.PartialLaplacian

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.MovingArea
open Set MeasureTheory
open WP.V5.Stage1.LocalTrialTransport
open scoped UpperHalfPlane

/-- The genuine physical area Jacobian, computed from the actual real
coordinate derivative and the two Poincare heights. -/
def hyperbolicJacobian (Φ : ℂ → ℂ) (z : ℍ) : ℝ :=
  |(fderiv ℝ Φ (z:ℂ)).det| * z.im^2 / (Φ (z:ℂ)).im^2

/-- Measurable chart images follow from actual differentiability and
injectivity; no image-measurability field is required. -/
theorem coordinate_lift_chart_data (φ : ℍ → ℍ) (Φ : ℂ → ℂ)
    (hΦ : ∀ z : ℍ, Φ (z:ℂ)=(φ z:ℂ))
    (s : Set ℍ) (hs : MeasurableSet s) (hi : InjOn φ s)
    (hd : ∀ z ∈ ((↑) : ℍ → ℂ) '' s, DifferentiableAt ℝ Φ z) :
    MeasurableSet (((↑) : ℍ → ℂ) '' s) ∧
      InjOn Φ (((↑) : ℍ → ℂ) '' s) ∧
      (((↑) : ℍ → ℂ) '' (φ '' s)=Φ '' (((↑) : ℍ → ℂ) '' s)) ∧
      MeasurableSet (φ '' s) := by
  have hsC : MeasurableSet (((↑) : ℍ → ℂ) '' s) :=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hs
  have hiC : InjOn Φ (((↑) : ℍ → ℂ) '' s) := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    rw [hΦ,hΦ] at he
    exact congrArg UpperHalfPlane.coe (hi hz hw (UpperHalfPlane.coe_injective he))
  have him : ((↑) : ℍ → ℂ) '' (φ '' s)=Φ '' (((↑) : ℍ → ℂ) '' s) := by
    rw [image_image,image_image]
    congr 1
    funext z
    exact (hΦ z).symm
  have htargetC : MeasurableSet (Φ '' (((↑) : ℍ → ℂ) '' s)) :=
    measurable_image_of_fderivWithin hsC (fun z hz => (hd z hz).hasFDerivAt.hasFDerivWithinAt) hiC
  have htarget : MeasurableSet (φ '' s) :=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mp (him.symm ▸ htargetC)
  exact ⟨hsC,hiC,him,htarget⟩

theorem integral_image_hyperbolic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℍ → ℍ) (Φ : ℂ → ℂ)
    (hΦ : ∀ z : ℍ, Φ (z:ℂ)=(φ z:ℂ))
    (s : Set ℍ) (hs : MeasurableSet s) (hi : InjOn φ s)
    (hd : ∀ z ∈ ((↑) : ℍ → ℂ) '' s, DifferentiableAt ℝ Φ z)
    (g : ℍ → E) :
    (∫ w in φ '' s, g w ∂(volume : Measure ℍ)) =
      ∫ z in s, hyperbolicJacobian Φ z • g (φ z) ∂(volume : Measure ℍ) := by
  obtain ⟨hsC,hiC,him,htarget⟩ := coordinate_lift_chart_data φ Φ hΦ s hs hi hd
  rw [integral_hyperbolic_eq_complex _ htarget g,him]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hsC
    (fun z hz => (hd z hz).hasFDerivAt.hasFDerivWithinAt) hiC]
  rw [integral_hyperbolic_eq_complex s hs (fun z => hyperbolicJacobian Φ z • g (φ z))]
  apply setIntegral_congr_fun hsC
  rintro _ ⟨z,hz,rfl⟩
  simp only [hΦ,UpperHalfPlane.ofComplex_apply,smul_smul]
  congr 1
  delta hyperbolicJacobian euclideanDensity
  rw [hΦ]
  field_simp [(ne_of_gt z.im_pos),(ne_of_gt (φ z).im_pos)]
  rfl

theorem hyperbolicJacobian_nonneg (Φ : ℂ → ℂ) (z : ℍ) :
    0 ≤ hyperbolicJacobian Φ z := by
  delta hyperbolicJacobian
  positivity

/-- Continuity is derived from joint C∞ coordinates and the determinant map.
The denominator is the actual positive target height. -/
theorem hyperbolicJacobian_continuous {F : ℝ × ℂ → ℂ} {Ω : Set (ℝ × ℂ)}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ω)
    (hp : ∀ p ∈ Ω, 0 < (F p).im) :
    ContinuousOn (fun p : ℝ × ℂ =>
      |(fderiv ℝ (fun z => F (p.1,z)) p.2).det| * p.2.im^2 / (F p).im^2) Ω := by
  have hder := (spatial_fderiv_smooth hΩ hF).continuousOn
  have hdet := ContinuousLinearMap.continuous_det.comp_continuousOn hder
  apply ContinuousOn.div (hdet.abs.mul ((Complex.continuous_im.comp continuous_snd).continuousOn.pow 2))
    ((Complex.continuous_im.comp_continuousOn hF.continuousOn).pow 2)
  intro p hpΩ
  exact pow_ne_zero 2 (ne_of_gt (hp p hpΩ))

end WP.V5.Stage1.MovingArea
