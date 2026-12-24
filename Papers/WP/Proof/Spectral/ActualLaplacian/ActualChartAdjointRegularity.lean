import Papers.WP.Proof.Spectral.ActualLaplacian.ActualAdjointWeakEquation
import Papers.WP.Proof.Spectral.ActualLaplacian.ActualChartLocalL2
import Math.Analysis.WeakElliptic.WeakLocallyL2Regularity

noncomputable section

open Filter MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ContDiff ComplexConjugate ENNReal Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.FilledWeightCocycle

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Every original localized weak eigenvector has a smooth representative in
the actual Euclidean quotient coordinates, on that same L² class. -/
theorem actual_adjoint_forced_local_smooth_complex
    (f : H Γ) (eigenvalue : ℂ) (source : ActualPDE.Surface Γ → ℂ)
    (hSource : ActualPDE.IsSmoothSquareIntegrable Γ source) (hSourceMeas : Measurable source)
    (hf : (f, eigenvalue • f + hSource.2.toLp source) ∈ (compactCoreGraph Γ).adjoint)
    (p : ActualPDE.Surface Γ) (z : ℂ) (hz : z ∈ (chartAt ℂ p).target) :
    ∃ r > 0, ball z r ⊆ (chartAt ℂ p).target ∧
      ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧
      u =ᵐ[volume.restrict (ball z r)] (fun w => conj (f ((chartAt ℂ p).symm w))) ∧
      EqOn (Laplacian.laplacian u) (fun w =>
        (-conj eigenvalue / (w.im : ℂ) ^ 2) * u w -
          conj (source ((chartAt ℂ p).symm w)) / (w.im : ℂ) ^ 2) (ball z r) := by
  let e := chartAt ℂ p
  let u (w : ℂ) := conj (f (e.symm w))
  let V (w : ℂ) := -conj eigenvalue / (w.im : ℂ) ^ 2
  have hV : ContDiffOn ℝ ∞ V e.target := by
    have hIm : ContDiff ℝ ∞ (fun w : ℂ => (w.im : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff
    have hN : ContDiffOn ℝ ∞ (fun _ : ℂ => -conj eigenvalue) e.target := contDiffOn_const
    have hI : ContDiffOn ℝ ∞ (fun w : ℂ => ((w.im : ℂ)^2)⁻¹) e.target :=
      (hIm.pow 2).contDiffOn.inv
        (fun w hw => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (oldChart_target_im Γ p w hw).ne'))
    simpa only [V,div_eq_mul_inv] using hN.mul hI
  let c (w : ℂ) := -conj (source (e.symm w)) / (w.im : ℂ) ^ 2
  let conjCLM : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
  have hLift : ContDiffOn ℝ ∞ (fun w => source (e.symm w)) e.target := by
    apply (hSource.1.mono (fun w hw => oldChart_target_im Γ p w hw)).congr
    intro w hw
    have hp := oldChart_target_im Γ p w hw
    have hi := oldChart_inverse Γ p w
    simp only [UpperHalfPlane.ofComplex_apply_of_im_pos hp] at hi
    simp only [e, hi, ActualPDE.zeroExtendedLift, dite_eq_left hp]
  have hRecip : ContDiffOn ℝ ∞ (fun w : ℂ => 1 / w.im ^ 2) e.target :=
    contDiffOn_const.div (Complex.imCLM.contDiff.pow 2).contDiffOn
      (fun w hw => pow_ne_zero _ (oldChart_target_im Γ p w hw).ne')
  have hC : ContDiffOn ℝ ∞ c e.target := by
    apply ((conjCLM.contDiff.comp_contDiffOn hLift).neg.mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hRecip)).congr
    intro w _
    change -conj (source (e.symm w)) / (w.im : ℂ) ^ 2 =
      -conj (source (e.symm w)) * ((1 / w.im ^ 2 : ℝ) : ℂ)
    push_cast
    rw [div_eq_mul_inv, one_div]
  obtain ⟨r, hr, hB, a, ha, hAE, hP⟩ :=
    WP.Analysis.WeakElliptic.local_smooth_representative_of_locallyL2_forced_weak_tests
      e.open_target hV hC (fun K hK hKW => chart_compact_pullback_memLp Γ p f hK hKW)
      (actual_adjoint_weak_forced_equation_complex Γ f eigenvalue source hSourceMeas hSource.2 hf p) z hz
  refine ⟨r, hr, hB, a, ha, hAE, ?_⟩
  intro w hw
  simpa only [Pi.add_apply, Pi.mul_apply, V, c, neg_div, sub_eq_add_neg] using hP hw

/-- Every original localized weak eigenvector has a smooth representative in
the actual Euclidean quotient coordinates, on that same L² class. -/
theorem actual_adjoint_forced_local_smooth
    (f : H Γ) (eigenvalue : ℝ) (source : ActualPDE.Surface Γ → ℂ)
    (hSource : ActualPDE.IsSmoothSquareIntegrable Γ source) (hSourceMeas : Measurable source)
    (hf : (f, (eigenvalue : ℂ) • f + hSource.2.toLp source) ∈ (compactCoreGraph Γ).adjoint)
    (p : ActualPDE.Surface Γ) (z : ℂ) (hz : z ∈ (chartAt ℂ p).target) :
    ∃ r > 0, ball z r ⊆ (chartAt ℂ p).target ∧
      ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧
      u =ᵐ[volume.restrict (ball z r)] (fun w => conj (f ((chartAt ℂ p).symm w))) ∧
      EqOn (Laplacian.laplacian u) (fun w =>
        (-(eigenvalue : ℂ) / (w.im : ℂ) ^ 2) * u w -
          conj (source ((chartAt ℂ p).symm w)) / (w.im : ℂ) ^ 2) (ball z r) := by
  simpa only [Complex.conj_ofReal] using actual_adjoint_forced_local_smooth_complex Γ f
    (eigenvalue : ℂ) source hSource hSourceMeas hf p z hz

/-- Every original localized weak eigenvector has a smooth representative in
the actual Euclidean quotient coordinates, on that same L² class. -/
theorem actual_adjoint_eigen_local_smooth
    (f : H Γ) (eigenvalue : ℝ) (hf : (f, (eigenvalue : ℂ) • f) ∈ (compactCoreGraph Γ).adjoint)
    (p : ActualPDE.Surface Γ) (z : ℂ) (hz : z ∈ (chartAt ℂ p).target) :
    ∃ r > 0, ball z r ⊆ (chartAt ℂ p).target ∧
      ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧
      u =ᵐ[volume.restrict (ball z r)] (fun w => conj (f ((chartAt ℂ p).symm w))) ∧
      EqOn (Laplacian.laplacian u) (fun w => (-(eigenvalue : ℂ) / (w.im : ℂ) ^ 2) * u w) (ball z r) := by
  have hZ : ActualPDE.IsSmoothSquareIntegrable Γ (0 : ActualPDE.Surface Γ → ℂ) :=
    ⟨by
      have h : ActualPDE.zeroExtendedLift Γ (0 : ActualPDE.Surface Γ → ℂ) = 0 := by
        funext w
        simp [ActualPDE.zeroExtendedLift]
      rw [h]
      exact contDiffOn_const, MemLp.zero⟩
  have hf' : (f, (eigenvalue : ℂ) • f + hZ.2.toLp 0) ∈ (compactCoreGraph Γ).adjoint := by
    simpa using hf
  simpa using actual_adjoint_forced_local_smooth Γ f eigenvalue 0 hZ measurable_const hf' p z hz

end WP.V5.Task2.CriticalMoving.ActualOperator
