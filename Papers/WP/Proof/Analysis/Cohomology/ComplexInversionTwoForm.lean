import Papers.WP.Proof.Analysis.Cohomology.ComplexInversionIntegral

/-! The same change of variables for the actual coefficient of a complex-valued
real 2-form, evaluated on the positively oriented basis `(1, I)`. -/

open MeasureTheory

noncomputable section

namespace WP.Geometry.ComplexInversion

theorem twoForm_realLinear_pullback
    (a : ℂ [⋀^Fin 2]→L[ℝ] ℂ) (A : ℂ →L[ℝ] ℂ) :
    a ![A 1, A Complex.I] = A.det • a ![1, Complex.I] := by
  have hr (b : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ) :
      b (A ∘ Complex.basisOneI) = A.det * b Complex.basisOneI := by
    conv_lhs => rw [b.eq_smul_basis_det Complex.basisOneI]
    simp only [AlternatingMap.smul_apply, smul_eq_mul]
    rw [show (A : ℂ → ℂ) = (A.toLinearMap : ℂ → ℂ) from rfl,
      Module.Basis.det_comp, Module.Basis.det_self, mul_one, mul_comm]
  have hb : A ∘ Complex.basisOneI = ![A 1, A Complex.I] := by
    funext k
    fin_cases k <;> simp [Complex.coe_basisOneI]
  apply Complex.ext
  · have h := hr (Complex.reLm.compAlternatingMap a.toAlternatingMap)
    rw [hb] at h
    simpa [Complex.coe_basisOneI] using h
  · have h := hr (Complex.imLm.compAlternatingMap a.toAlternatingMap)
    rw [hb] at h
    simpa [Complex.coe_basisOneI] using h

theorem twoForm_complex_mul (a : ℂ [⋀^Fin 2]→L[ℝ] ℂ) (c : ℂ) :
    a ![c, c * Complex.I] = ‖c‖ ^ 2 • a ![1, Complex.I] := by
  let A := (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ
  have hdet : A.det = ‖c‖ ^ 2 := by
    simp [A, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
      Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]
  simpa [A, hdet, mul_comm] using twoForm_realLinear_pullback a A

theorem twoForm_inverse_pullback
    (a : ℂ [⋀^Fin 2]→L[ℝ] ℂ) (z : ℂ) :
    a ![inverseDerivative z 1, inverseDerivative z Complex.I] =
      (‖z‖⁻¹ ^ 4 : ℝ) • a ![1, Complex.I] := by
  rw [twoForm_realLinear_pullback, inverseDerivative_det]

theorem twoForm_actual_inverse_pullback
    (a : ℂ [⋀^Fin 2]→L[ℝ] ℂ) (z : ℂ) (hz : z ≠ 0) :
    a ![fderiv ℝ (fun w : ℂ => w⁻¹) z 1,
        fderiv ℝ (fun w : ℂ => w⁻¹) z Complex.I] =
      (‖z‖⁻¹ ^ 4 : ℝ) • a ![1, Complex.I] := by
  rw [twoForm_realLinear_pullback, actual_inverse_jacobian z hz]

theorem twoForm_actual_inverse_comp
    (a : ℂ [⋀^Fin 2]→L[ℝ] ℂ) (z : ℂ) (hz : z ≠ 0) :
    (a.compContinuousLinearMap (fderiv ℝ (fun w : ℂ => w⁻¹) z)) ![1, Complex.I] =
      (‖z‖⁻¹ ^ 4 : ℝ) • a ![1, Complex.I] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  convert twoForm_actual_inverse_pullback a z hz using 2
  funext k
  fin_cases k <;> rfl

theorem integral_inverse_twoForm (ω : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℂ) :
    (∫ z : ℂ, ω (z⁻¹) ![inverseDerivative z 1, inverseDerivative z Complex.I]) =
      ∫ z : ℂ, ω z ![1, Complex.I] := by
  simp_rw [twoForm_inverse_pullback]
  exact integral_inverse (fun z : ℂ => ω z ![1, Complex.I])

theorem integrable_inverse_twoForm (ω : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℂ)
    (hω : Integrable (fun z => ω z ![1, Complex.I])) :
    Integrable (fun z : ℂ =>
      ω (z⁻¹) ![inverseDerivative z 1, inverseDerivative z Complex.I]) := by
  simp_rw [twoForm_inverse_pullback]
  exact integrable_inverse _ hω

/-- The integral uses the actual derivative, with no arbitrary value prescribed
at the puncture. Its value there is irrelevant by Lebesgue nullity. -/
theorem integral_actual_inverse_twoForm (ω : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℂ) :
    (∫ z : ℂ, ((ω (z⁻¹)).compContinuousLinearMap
      (fderiv ℝ (fun w : ℂ => w⁻¹) z)) ![1, Complex.I]) =
      ∫ z : ℂ, ω z ![1, Complex.I] := by
  calc
    _ = ∫ z : ℂ, (‖z‖⁻¹ ^ 4 : ℝ) • ω (z⁻¹) ![1, Complex.I] := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
      exact twoForm_actual_inverse_comp _ z hz
    _ = _ := integral_inverse (fun z : ℂ => ω z ![1, Complex.I])

theorem integrable_actual_inverse_twoForm (ω : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℂ)
    (hω : Integrable (fun z => ω z ![1, Complex.I])) :
    Integrable (fun z : ℂ => ((ω (z⁻¹)).compContinuousLinearMap
      (fderiv ℝ (fun w : ℂ => w⁻¹) z)) ![1, Complex.I]) := by
  apply (integrable_inverse _ hω).congr
  filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
  exact (twoForm_actual_inverse_comp _ z hz).symm

end WP.Geometry.ComplexInversion
