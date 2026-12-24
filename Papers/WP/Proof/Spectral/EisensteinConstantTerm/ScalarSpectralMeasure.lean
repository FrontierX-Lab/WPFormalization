import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Construction of the scalar spectral measure of a bounded
self-adjoint operator from its original continuous functional calculus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped CStarAlgebra CompactlySupported InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The continuous calculus of a self-adjoint operator has a finite scalar
spectral measure on its literal compact real spectrum for each vector. -/
theorem exists_scalar_spectral_measure
    (A : V →L[ℂ] V) (hA : IsSelfAdjoint A) (u : V) :
    ∃ ν : Measure (spectrum ℝ A), IsFiniteMeasure ν ∧ ν.real univ=‖u‖^2 ∧
      ∀ f : C(spectrum ℝ A, ℝ),
        (∫ t,f t ∂ν) = (⟪u,(cfcHom hA f) u⟫_ℂ).re := by
  let S := spectrum ℝ A
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (spectrum.isCompact A)
  let L : C_c(S, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (⟪u,(cfcHom hA f.toContinuousMap) u⟫_ℂ).re
      map_add' := by
        intro f g
        change (⟪u,(cfcHom hA (f.toContinuousMap+g.toContinuousMap)) u⟫_ℂ).re = _
        rw [map_add,add_apply,inner_add_right,Complex.add_re]
      map_smul' := by
        intro c f
        change (⟪u,(cfcHom hA (c • f.toContinuousMap)) u⟫_ℂ).re = _
        rw [map_smul,smul_apply]
        change (⟪u,(c : ℂ) • (cfcHom hA f.toContinuousMap) u⟫_ℂ).re =
          c * (⟪u,(cfcHom hA f.toContinuousMap) u⟫_ℂ).re
        simp only [inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] }
  have hPos (f : C_c(S, ℝ)) (hf : 0≤f) : 0≤L f := by
    let g : C(S, ℝ) := ⟨fun t => Real.sqrt (f t),Real.continuous_sqrt.comp f.continuous⟩
    have hg : star g*g=f.toContinuousMap := by
      ext t
      change Real.sqrt (f t)*Real.sqrt (f t)=f t
      exact Real.mul_self_sqrt (hf t)
    change 0 ≤ (⟪u,(cfcHom hA f.toContinuousMap) u⟫_ℂ).re
    rw [←hg,map_mul,map_star]
    change 0 ≤ (⟪u,(star (cfcHom hA g)) ((cfcHom hA g) u)⟫_ℂ).re
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    change 0 ≤ RCLike.re ⟪(cfcHom hA g) u,(cfcHom hA g) u⟫_ℂ
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
    positivity
  let P : C_c(S, ℝ) →ₚ[ℝ] ℝ :=
    { toLinearMap := L
      monotone' := by
        intro f g hfg
        have h := hPos (g-f) (sub_nonneg.mpr hfg)
        rw [map_sub] at h
        exact sub_nonneg.mp h }
  let ν := RealRMK.rieszMeasure P
  let hν : IsFiniteMeasure ν := inferInstance
  have hC (f : C(S, ℝ)) : (∫ t,f t ∂ν) = (⟪u,(cfcHom hA f) u⟫_ℂ).re := by
    let f₀ : C_c(S, ℝ) := ⟨f,HasCompactSupport.of_compactSpace f⟩
    exact RealRMK.integral_rieszMeasure P f₀
  have hMass : ν.real univ=‖u‖^2 := by
    have h := hC (1 : C(S, ℝ))
    have hId : (cfcHom hA (1 : C(S, ℝ))) u=u := by
      rw [map_one]
      rfl
    rw [hId] at h
    change (∫ t,(1 : C(S, ℝ)) t ∂ν) = RCLike.re ⟪u,u⟫_ℂ at h
    simpa only [ContinuousMap.one_apply,integral_const,smul_eq_mul,mul_one,
      ← norm_sq_eq_re_inner (𝕜 := ℂ)] using h
  exact ⟨ν,hν,hMass,hC⟩

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
