import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticPartialResolvent
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralComplexCalculus

/-! The scalar spectral measure of the literal bounded shifted inverse
represents every nonreal partial resolvent of the original operator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped CStarAlgebra InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The exact nonreal inverse of the given closed partial operator is the
reciprocal scalar function of its same bounded shift by one. -/
theorem partial_resolvent_eq_shifted_cfc
    (A : V →ₗ.[ℂ] V) (R : V →L[ℂ] V) (hR : IsSelfAdjoint R)
    (hShift : ∀ y : V, ∃ hy : R y∈A.domain, A ⟨R y,hy⟩+R y=y)
    (z : ℂ) (hz : z.im≠0) (hResolvent : IsResolventAt A z) :
    let f (r : ℂ) := r/(1-(z+1)*r)
    (ContinuousOn f (spectrum ℂ R)) ∧ partialResolvent A z=cfc f R := by
  dsimp only
  let f (r : ℂ) := r/(1-(z+1)*r)
  let k (r : ℂ) := 1-(z+1)*r
  have hK : Continuous k := continuous_const.sub (continuous_const.mul continuous_id)
  have hNZ (r : ℂ) (hr : r∈spectrum ℂ R) : k r≠0 := by
    rw [←hR.spectrumRestricts.algebraMap_image] at hr
    obtain ⟨t,_,rfl⟩ := hr
    intro h
    have hI := congrArg Complex.im h
    have he : -((z.im)*t)=0 := by
      simpa [k,Complex.sub_im,Complex.mul_im,Complex.add_im] using hI
    have ht : t=0 := (mul_eq_zero.mp (neg_eq_zero.mp he)).resolve_left hz
    simp [k,ht] at h
  have hInv : ContinuousOn (fun r => (k r)⁻¹) (spectrum ℂ R) := hK.continuousOn.inv₀ hNZ
  have hf : ContinuousOn f (spectrum ℂ R) := continuousOn_id.div hK.continuousOn hNZ
  refine ⟨hf,?_⟩
  let B := cfc (fun r => (k r)⁻¹) R
  have hKc : cfc k R=1-(z+1) • R := by
    rw [show k=(fun r : ℂ => 1-(z+1)*r) from rfl,
      cfc_sub (fun _ : ℂ => 1) (fun r : ℂ => (z+1)*r) R
        continuousOn_const (continuousOn_id.const_mul _),cfc_const_one ℂ R hR.isStarNormal,
      cfc_const_mul_id _ _ hR.isStarNormal]
  have hKB : (1-(z+1) • R)*B=1 := by
    rw [←hKc,show B=cfc (fun r => (k r)⁻¹) R from rfl,←cfc_mul _ _ _ hK.continuousOn hInv,
      ←cfc_one ℂ R]
    exact cfc_congr fun r hr => mul_inv_cancel₀ (hNZ r hr)
  have hRB : R*B=cfc f R := by
    calc
      _ = cfc (fun r : ℂ => r) R * cfc (fun r => (k r)⁻¹) R := by rw [cfc_id' ℂ R hR.isStarNormal]
      _ = _ := by
        have hMul := cfc_mul (fun r : ℂ => r) (fun r => (k r)⁻¹) R continuousOn_id hInv
        exact hMul.symm
  rw [←hRB]
  ext y
  have hBy : B y-(z+1) • R (B y)=y := by
    have h := congrArg (fun T : V →L[ℂ] V => T y) hKB
    exact h
  obtain ⟨hD,hAY⟩ := hShift (B y)
  let v : A.domain := ⟨R (B y),hD⟩
  have hAy : A v+R (B y)=B y := hAY
  have hEq : A v-z • (v : V)=y := by
    change A v-z • R (B y)=y
    rw [show A v=B y-R (B y) from eq_sub_of_add_eq hAy]
    have he : B y-R (B y)-z • R (B y)=B y-(z+1) • R (B y) := by
      rw [add_smul,one_smul]
      abel
    rw [he,hBy]
  have h := partialResolvent_left A z hResolvent v
  rw [hEq] at h
  exact h

/-- The original diagonal Cauchy transform is represented by the scalar
spectral measure of the same shifted inverse. -/
theorem partial_resolvent_inner_eq_shifted_spectral_integral
    (A : V →ₗ.[ℂ] V) (R : V →L[ℂ] V) (hR : IsSelfAdjoint R)
    (hShift : ∀ y : V, ∃ hy : R y∈A.domain, A ⟨R y,hy⟩+R y=y)
    (z : ℂ) (hz : z.im≠0) (hResolvent : IsResolventAt A z) (u : V)
    (ν : Measure (spectrum ℝ R)) [IsFiniteMeasure ν]
    (hν : ∀ f : C(spectrum ℝ R, ℝ),
      (∫ t,f t ∂ν) = (⟪u,(cfcHom hR f) u⟫_ℂ).re) :
    ⟪u,partialResolvent A z u⟫_ℂ =
      ∫ t : spectrum ℝ R, (t.val:ℂ)/(1-(z+1)*(t.val:ℂ)) ∂ν := by
  obtain ⟨h,he⟩ := partial_resolvent_eq_shifted_cfc A R hR hShift z hz hResolvent
  rw [he]
  exact (scalar_spectral_measure_integral_complex_cfc R hR u ν hν _ h).symm

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
