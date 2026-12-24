import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralMeasure
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

/-! The same scalar measure integrates complex continuous functions of the
bounded self-adjoint resolvent, using its real functional calculus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped CStarAlgebra ComplexConjugate InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The real scalar spectral measure represents the complex functional
calculus on the same original self-adjoint spectrum. -/
theorem scalar_spectral_measure_integral_complex_cfc
    (A : V →L[ℂ] V) (hA : IsSelfAdjoint A) (u : V)
    (ν : Measure (spectrum ℝ A)) [IsFiniteMeasure ν]
    (hν : ∀ f : C(spectrum ℝ A, ℝ),
      (∫ t,f t ∂ν) = (⟪u,(cfcHom hA f) u⟫_ℂ).re)
    (q : ℂ → ℂ) (hq : ContinuousOn q (spectrum ℂ A)) :
    (∫ t : spectrum ℝ A, q (t.val : ℂ) ∂ν) = ⟪u,(cfc q A) u⟫_ℂ := by
  let S := spectrum ℝ A
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (spectrum.isCompact A)
  let qr (t : ℝ) := (q (t:ℂ)).re
  let qi (t : ℝ) := (q (t:ℂ)).im
  have hOf : MapsTo (fun t : ℝ => (t:ℂ)) S (spectrum ℂ A) :=
    fun _ hx => spectrum.algebraMap_mem ℂ hx
  have hqr : ContinuousOn qr S := Complex.continuous_re.comp_continuousOn
    (hq.comp Complex.continuous_ofReal.continuousOn hOf)
  have hqi : ContinuousOn qi S := Complex.continuous_im.comp_continuousOn
    (hq.comp Complex.continuous_ofReal.continuousOn hOf)
  have hReal (f : ℝ→ℝ) (hf : ContinuousOn f S) :
      ((∫ t : S,f t ∂ν : ℝ):ℂ)=⟪u,(cfc f A) u⟫_ℂ := by
    let f₀ : C(S, ℝ) := ⟨fun t => f t,continuousOn_iff_continuous_domRestrict.mp hf⟩
    have he : cfc f A = cfcHom hA f₀ := cfc_apply f A hA hf
    have hc : IsSelfAdjoint (cfc f A) := cfc_predicate _ _
    have hIm : (⟪u,(cfc f A) u⟫_ℂ).im=0 := by
      have hC : conj ⟪u,(cfc f A) u⟫_ℂ=⟪u,(cfc f A) u⟫_ℂ := by
        rw [inner_conj_symm]
        exact hc.isSymmetric u u
      exact (RCLike.conj_eq_iff_im (K := ℂ)).mp hC
    apply Complex.ext
    · rw [Complex.ofReal_re,he]
      change (∫ t : spectrum ℝ A,f₀ t ∂ν) = _
      exact hν f₀
    · simp only [Complex.ofReal_im,hIm]
  have hSpec : spectrum ℂ A = (fun t : ℝ => (t:ℂ)) '' S := hA.spectrumRestricts.algebraMap_image.symm
  let r (t : ℂ) := (qr t.re : ℂ)
  let j (t : ℂ) := (qi t.re : ℂ)
  have hMaps : MapsTo Complex.re (spectrum ℂ A) S := by
    rw [hSpec]
    rintro _ ⟨t,ht,rfl⟩
    simpa only [Complex.ofReal_re] using ht
  have hr : ContinuousOn r (spectrum ℂ A) := Complex.continuous_ofReal.comp_continuousOn
    (hqr.comp Complex.continuous_re.continuousOn hMaps)
  have hj : ContinuousOn j (spectrum ℂ A) := Complex.continuous_ofReal.comp_continuousOn
    (hqi.comp Complex.continuous_re.continuousOn hMaps)
  have hCfc : cfc q A = cfc qr A + Complex.I • cfc qi A := by
    rw [cfc_real_eq_complex qr hA,cfc_real_eq_complex qi hA]
    change cfc q A = cfc r A + Complex.I • cfc j A
    have hIj : ContinuousOn (fun t : ℂ => Complex.I • j t) (spectrum ℂ A) := hj.const_smul Complex.I
    rw [←cfc_smul Complex.I j A hj,←cfc_add (a := A) r (fun t : ℂ => Complex.I • j t) hr hIj]
    apply cfc_congr
    intro t ht
    rw [hSpec] at ht
    obtain ⟨x,_,rfl⟩ := ht
    simp only [r,j,qr,qi,Complex.ofReal_re,smul_eq_mul]
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  let fr (t : S) := (qr t : ℂ)
  let fi (t : S) := (qi t : ℂ)
  have hfr : Continuous fr := Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp hqr)
  have hfi : Continuous fi := Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp hqi)
  have hdecomp (t : S) : q (t.val : ℂ) = fr t+Complex.I*fi t := by
    change q (t.val:ℂ)=((q (t.val:ℂ)).re:ℂ)+Complex.I*((q (t.val:ℂ)).im:ℂ)
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  simp_rw [hdecomp]
  have hfrI : Integrable fr ν := hfr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfiI : Integrable (fun t => Complex.I*fi t) ν :=
    (hfi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul Complex.I
  rw [integral_add hfrI hfiI,integral_const_mul]
  rw [hCfc,add_apply,smul_apply,inner_add_right,inner_smul_right]
  have hIreal (f : ℝ→ℝ) (hf : ContinuousOn f S) :
      (∫ t : S,(f t:ℂ) ∂ν)=⟪u,(cfc f A) u⟫_ℂ := by
    rw [integral_complex_ofReal]
    exact hReal f hf
  exact congrArg₂ (fun a b : ℂ => a+Complex.I*b) (hIreal qr hqr) (hIreal qi hqi)

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
