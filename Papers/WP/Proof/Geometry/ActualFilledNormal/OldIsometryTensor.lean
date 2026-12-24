import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Mobius
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.GlobalHyperbolicIsometry

/-! The real differential of an actual old-upper-half-plane isometry
preserves the conformal length tensor, also when it reverses orientation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Spectral.FilledWeightCocycle

/-- The complex coordinate expression, using the actual old hyperbolic points. -/
def oldIsometryComplex (E : ℍ ≃ᵢ ℍ) (u : ℂ) : ℂ := (E (UpperHalfPlane.ofComplex u) : ℂ)

private theorem mobius_real_tangent (P : SL(2,ℝ)) (z : ℍ) :
    DifferentiableAt ℝ (mobiusComplex P) (z:ℂ) ∧ ∀ v : ℂ,
      ‖fderiv ℝ (mobiusComplex P) (z:ℂ) v‖ / (P • z).im = ‖v‖ / z.im := by
  have h := UpperHalfPlane.analyticAt_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ P) (by simp) z
  change AnalyticAt ℂ (mobiusComplex P) (z : ℂ) at h
  have hD := h.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  refine ⟨hD.differentiableAt,fun v => ?_⟩
  have hRatio : ‖deriv (mobiusComplex P) (z:ℂ)‖ / (P • z).im = 1/z.im := by
    apply (sq_eq_sq₀ (div_nonneg (norm_nonneg _) (P • z).im_pos.le)
      (one_div_nonneg.mpr z.im_pos.le)).mp
    calc
      _ = 1/(P • z).im^2 * ‖deriv (mobiusComplex P) (z:ℂ)‖^2 := by rw [div_pow]; ring
      _ = 1/z.im^2 := (mobius_hyperbolic_weight P z).symm
      _ = _ := by rw [div_pow,one_pow]
  rw [hD.fderiv]
  change ‖v * deriv (mobiusComplex P) (z:ℂ)‖ / (P • z).im = _
  rw [norm_mul,mul_div_assoc,hRatio]
  exact (div_eq_mul_one_div _ _).symm

/-- The original Poincaré tangent norm is preserved by the exact local
coordinate expression of the observed old isometry. -/
theorem old_isometry_real_tangent (E : ℍ ≃ᵢ ℍ) (z : ℍ) :
    DifferentiableAt ℝ (oldIsometryComplex E) (z : ℂ) ∧ ∀ v : ℂ,
      ‖fderiv ℝ (oldIsometryComplex E) (z:ℂ) v‖ / (E z).im = ‖v‖ / z.im := by
  obtain ⟨P,hP | hP⟩ := hyperbolic_isometry_eq_SL_or_reflection E E.isometry
  · have hEq : oldIsometryComplex E = mobiusComplex P := by
      funext u
      change (E (UpperHalfPlane.ofComplex u) : ℂ) = (P • UpperHalfPlane.ofComplex u : ℍ)
      rw [hP]
    rw [hEq,hP]
    exact mobius_real_tangent P z
  · let J : ℂ →L[ℝ] ℂ := - Complex.conjLIE.toLinearIsometry.toContinuousLinearMap
    have hJ (u : ℍ) : J (u:ℂ) = ((UpperHalfPlane.J • u : ℍ) : ℂ) := by
      rw [UpperHalfPlane.coe_J_smul]
      rfl
    have hIm : (UpperHalfPlane.J • z).im = z.im := by
      change ((UpperHalfPlane.J • z : ℍ) : ℂ).im = (z:ℂ).im
      rw [UpperHalfPlane.coe_J_smul,Complex.neg_im,Complex.conj_im,neg_neg]
    have hNorm (v : ℂ) : ‖J v‖ = ‖v‖ := by
      change ‖-((starRingEnd ℂ) v)‖ = _
      rw [norm_neg,Complex.norm_conj]
    have hGerm : oldIsometryComplex E =ᶠ[𝓝 (z:ℂ)] (mobiusComplex P) ∘ (J : ℂ → ℂ) := by
      have hNear : ∀ᶠ u : ℂ in 𝓝 (z:ℂ), 0 < u.im :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
      filter_upwards [hNear] with u hu
      have hU : (UpperHalfPlane.ofComplex u : ℂ) = u :=
        congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hu)
      have he : UpperHalfPlane.ofComplex (J u) = UpperHalfPlane.J • UpperHalfPlane.ofComplex u := by
        calc
          _ = UpperHalfPlane.ofComplex (J (UpperHalfPlane.ofComplex u : ℂ)) :=
            congrArg (UpperHalfPlane.ofComplex ∘ (J : ℂ → ℂ)) hU.symm
          _ = _ := by rw [hJ,UpperHalfPlane.ofComplex_apply]
      change (E (UpperHalfPlane.ofComplex u) : ℂ) = (P • UpperHalfPlane.ofComplex (J u) : ℍ)
      rw [hP,he]
    obtain ⟨hDiff,hTensor⟩ := mobius_real_tangent P (UpperHalfPlane.J • z)
    rw [← hJ z] at hDiff
    have hD := (hDiff.hasFDerivAt.comp (z:ℂ) J.hasFDerivAt).congr_of_eventuallyEq hGerm
    refine ⟨hD.differentiableAt,fun v => ?_⟩
    rw [hD.fderiv,hP]
    change ‖fderiv ℝ (mobiusComplex P) (J (z:ℂ)) (J v)‖ / (P • (UpperHalfPlane.J • z)).im = _
    rw [hJ z,hTensor,hNorm,hIm]

end WP.V5.Spectral.ActualFilledNormal
