import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralResolventCalculus
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralPoissonInversion

/-! In the real energy coordinate the scalar measure of the original
bounded shift has the exact partial-resolvent Stieltjes transform. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped CStarAlgebra InnerProductSpace Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.CauchyJump

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The original real energy after undoing the bounded resolvent shift. -/
def realSpectralEnergy {R : V →L[ℂ] V} (t : spectrum ℝ R) : ℝ := t.val⁻¹-1

/-- Transport the scalar measure from the bounded shifted inverse to the
finite real spectrum. The possible endpoint at zero is outside this coordinate. -/
def measureInRealSpectralEnergy {R : V →L[ℂ] V}
    (η : Measure (spectrum ℝ R)) : Measure ℝ :=
  Measure.map realSpectralEnergy (η.restrict {t | t.val≠0})

omit [CompleteSpace V] in
theorem measurable_real_spectral_energy (R : V →L[ℂ] V) :
    Measurable (realSpectralEnergy (R:=R)) :=
  measurable_subtype_coe.inv.sub measurable_const

instance measureInRealSpectralEnergy_finite {R : V →L[ℂ] V}
    (η : Measure (spectrum ℝ R)) [IsFiniteMeasure η] :
    IsFiniteMeasure (measureInRealSpectralEnergy η) := by
  unfold measureInRealSpectralEnergy
  infer_instance

/-- The direct energy transport of the scalar measure represents every
nonreal original resolvent of the same partial operator. -/
theorem diagonal_energy_spectral_measure_of_original_shift
    (A : V →ₗ.[ℂ] V) (R : V →L[ℂ] V) (hR : IsSelfAdjoint R)
    (hShift : ∀ y : V, ∃ hy : R y∈A.domain, A ⟨R y,hy⟩+R y=y)
    (u : V) (η : Measure (spectrum ℝ R)) [IsFiniteMeasure η]
    (hCalc : ∀ f : C(spectrum ℝ R,ℝ), (∫ t,f t ∂η) = (⟪u,(cfcHom hR f) u⟫_ℂ).re)
    (z : ℂ) (hz : z.im≠0) (hA : IsResolventAt A z) :
    ⟪u,partialResolvent A z u⟫_ℂ =
      ∫ t : ℝ, ((t:ℂ)-z)⁻¹ ∂measureInRealSpectralEnergy η := by
  let S := spectrum ℝ R
  let energy (t : S) : ℝ := t.val⁻¹-1
  let P : Set S := {t | t.val≠0}
  have hP : MeasurableSet P := ((measurableSet_singleton (0:ℝ)).preimage measurable_subtype_coe).compl
  have hMeas : Measurable energy := measurable_real_spectral_energy R
  have hInt : ⟪u,partialResolvent A z u⟫_ℂ =
      ∫ t : S, (t.val:ℂ)/(1-(z+1)*(t.val:ℂ)) ∂η :=
    partial_resolvent_inner_eq_shifted_spectral_integral A R hR hShift z hz hA u η hCalc
  have hNZ (t : ℝ) : (t:ℂ)-z≠0 := by
    intro h
    have hI := congrArg Complex.im h
    rw [Complex.sub_im,Complex.ofReal_im,zero_sub,Complex.zero_im,neg_eq_zero] at hI
    exact hz hI
  have hc : Continuous (fun t : ℝ => ((t:ℂ)-z)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ hNZ
  change _ = ∫ t : ℝ, ((t:ℂ)-z)⁻¹ ∂Measure.map energy (η.restrict P)
  rw [hInt,integral_map hMeas.aemeasurable hc.aestronglyMeasurable,←integral_indicator hP]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    by_cases ht : t∈P
    · rw [indicator_of_mem ht]
      have hRe : t.val ≠ 0 := ht
      have hT : (t.val:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hRe
      have hD : 1-(z+1)*(t.val:ℂ) ≠ 0 := by
        intro h
        have hIm := congrArg Complex.im h
        have he : -(z.im*t.val)=0 := by simpa [Complex.sub_im,Complex.mul_im,Complex.add_im] using hIm
        exact hRe ((mul_eq_zero.mp (neg_eq_zero.mp he)).resolve_left hz)
      have hZ : ((energy t:ℝ):ℂ)-z≠0 := hNZ (energy t)
      change (t.val:ℂ)/(1-(z+1)*(t.val:ℂ)) = (((energy t:ℝ):ℂ)-z)⁻¹
      simp only [energy,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_inv] at hZ ⊢
      field_simp [hD,hT,hZ]
      ring
    · have he : t.val=0 := not_not.mp ht
      rw [indicator_of_notMem ht]
      change (t.val:ℂ)/(1-(z+1)*(t.val:ℂ))=0
      rw [he,Complex.ofReal_zero,zero_div]

/-- The scalar measure in the original energy variable represents every
diagonal nonreal resolvent of the original partial operator. -/
theorem exists_diagonal_energy_spectral_measure
    (A : V →ₗ.[ℂ] V) (R : V →L[ℂ] V) (hR : IsSelfAdjoint R)
    (hShift : ∀ y : V, ∃ hy : R y∈A.domain, A ⟨R y,hy⟩+R y=y)
    (u : V) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ∀ z : ℂ, z.im≠0 → IsResolventAt A z →
      ⟪u,partialResolvent A z u⟫_ℂ = ∫ t : ℝ, ((t:ℂ)-z)⁻¹ ∂ν := by
  obtain ⟨η,hη,_,hCalc⟩ := exists_scalar_spectral_measure R hR u
  let _ : IsFiniteMeasure η := hη
  exact ⟨measureInRealSpectralEnergy η,inferInstance,fun z hz hA =>
    diagonal_energy_spectral_measure_of_original_shift A R hR hShift u η hCalc z hz hA⟩

private theorem real_energy_resolvent_integrable (ν : Measure ℝ) [IsFiniteMeasure ν]
    (z : ℂ) (hz : z.im≠0) : Integrable (fun t : ℝ => ((t:ℂ)-z)⁻¹) ν := by
  have hNZ (t : ℝ) : (t:ℂ)-z≠0 := by
    intro h
    have hI := congrArg Complex.im h
    rw [Complex.sub_im,Complex.ofReal_im,zero_sub,Complex.zero_im,neg_eq_zero] at hI
    exact hz hI
  have hc : Continuous (fun t : ℝ => ((t:ℂ)-z)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ hNZ
  apply (integrable_const |z.im|⁻¹).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    rw [norm_inv]
    apply inv_le_inv₀ (norm_pos_iff.mpr (hNZ t)) (abs_pos.mpr hz) |>.mpr
    have h := Complex.abs_im_le_norm ((t:ℂ)-z)
    simpa [Complex.sub_im] using h

/-- The finite-measure diagonal jump is exactly the normalized positive
Poisson regularization, with the sign of the original `A-z` convention. -/
theorem diagonal_energy_spectral_measure_jump_eq_poisson
    (ν : Measure ℝ) [IsFiniteMeasure ν] (x ε : ℝ) (he : 0<ε) :
    (∫ t : ℝ, ((t:ℂ)-((x:ℂ)+Complex.I*(ε:ℂ)))⁻¹ ∂ν)-
      (∫ t : ℝ, ((t:ℂ)-((x:ℂ)-Complex.I*(ε:ℂ)))⁻¹ ∂ν) =
        2*(Real.pi:ℂ)*Complex.I*((∫ t,poissonDensity ε (x-t) ∂ν : ℝ):ℂ) := by
  have hp : ((x:ℂ)+Complex.I*(ε:ℂ)).im≠0 := by simp [Complex.add_im,Complex.mul_im,he.ne']
  have hm : ((x:ℂ)-Complex.I*(ε:ℂ)).im≠0 := by simp [Complex.sub_im,Complex.mul_im,he.ne']
  rw [←integral_sub (real_energy_resolvent_integrable ν _ hp) (real_energy_resolvent_integrable ν _ hm),
    ←integral_complex_ofReal,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change ((t:ℂ)-((x:ℂ)+Complex.I*(ε:ℂ)))⁻¹-
      ((t:ℂ)-((x:ℂ)-Complex.I*(ε:ℂ)))⁻¹ = _
    rw [← neg_sub ((x:ℂ)+Complex.I*(ε:ℂ)) (t:ℂ),← neg_sub ((x:ℂ)-Complex.I*(ε:ℂ)) (t:ℂ),inv_neg,inv_neg]
    rw [show -(((x:ℂ)+Complex.I*(ε:ℂ)-(t:ℂ))⁻¹)- -(((x:ℂ)-Complex.I*(ε:ℂ)-(t:ℂ))⁻¹) =
      -(((x:ℂ)+Complex.I*(ε:ℂ)-(t:ℂ))⁻¹-(((x:ℂ)-Complex.I*(ε:ℂ)-(t:ℂ))⁻¹)) by ring,
      resolvent_jump_eq_poissonDensity he x t]
    ring

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
