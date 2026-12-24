import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.SourceTargets
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierGeometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ModelZeta
open Complex Set
open WP WP.External WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.FunnelPingPongProof

lemma actual_model_exponent_gt_half (s : Waist) : 1 / 2 < modelExponent s.val := by
  exact (hecke_exponent_estimates.2.2.2.1 _ (source_waist_parameter_gt_two s.val s.property)).1

lemma real_parameter_of_quadratic (lam : ℝ) (z : ℂ) (hz : z∈rightHalfPlane (1/2))
    (he : (lam:ℂ)=z*(1-z)) : z.im=0 ∧ lam≤1/4 := by
  have hi := congrArg Complex.im he
  simp only [Complex.ofReal_im,Complex.mul_im,Complex.sub_im,Complex.one_im,
    Complex.sub_re,Complex.one_re,zero_sub] at hi
  have hzr : 1/2<z.re := hz
  have hne : 1-2*z.re≠0 := by linarith
  have hmul : z.im*(1-2*z.re)=0 := by nlinarith
  have hzi : z.im=0 := (mul_eq_zero.mp hmul).resolve_right hne
  refine ⟨hzi,?_⟩
  have hr := congrArg Complex.re he
  simp only [Complex.ofReal_re,Complex.mul_re,Complex.sub_re,Complex.one_re,
    Complex.sub_im,Complex.one_im,hzi,sub_zero,mul_zero] at hr
  nlinarith [sq_nonneg (z.re-1/2)]

/-- The actual source spectrum identifies the single right-half-plane zero.
The independent fixed-surface divisor component remains a pure hypothesis. -/
lemma source_zeta_divisor_data {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (F : ActualFunnelFamily) (Z : Waist→ℂ→ℂ)
    (hDiv : ActualRightDivisorTarget F Z) :
    ∀ s : Waist,
      Z s (modelExponent s.val)=0 ∧ deriv (Z s) (modelExponent s.val)≠0 ∧
      ∀z∈rightHalfPlane (1/2),z≠(modelExponent s.val:ℂ)→Z s z≠0 := by
  intro s
  let := F.discrete s
  let := F.free s
  obtain ⟨hE,_hBounds,hEig,hMult,hOnly,_hMeasure⟩ :=
    source_all_funnel_spectra Dsrc.slices F (by decide) s
  rw [hE] at hEig hMult hOnly
  have hd := actual_model_exponent_gt_half s
  have hpoint : (modelExponent s.val:ℂ)∈rightHalfPlane (1/2) := hd
  have hPoly : (modelEnergy s.val:ℂ)=
      (modelExponent s.val:ℂ)*(1-(modelExponent s.val:ℂ)) := by
    simp only [modelEnergy,modelExponent]
    push_cast
    rfl
  have hZero : Z s (modelExponent s.val)=0 :=
    ((hDiv s _ hpoint).1).mpr ⟨modelEnergy s.val,hEig,hPoly⟩
  have hSimple : deriv (Z s) (modelExponent s.val)≠0 :=
    (hDiv s _ hpoint).2 _ hEig hPoly hMult
  have hOther : ∀z∈rightHalfPlane (1/2),z≠(modelExponent s.val:ℂ)→Z s z≠0 := by
    intro z hz hne hzero
    obtain ⟨lam,hLam,hEq⟩ := ((hDiv s z hz).1).mp hzero
    have hquarter := (real_parameter_of_quadratic lam z hz hEq).2
    have hvalue := (hOnly lam hquarter).mp hLam
    rw [hvalue] at hEq
    have hfac : spectralFactor s.val z=0 := by
      unfold spectralFactor
      rw [hEq,sub_self]
    rw [spectral_factor_eq_poles] at hfac
    rcases mul_eq_zero.mp hfac with hr|hr
    · exact hne (sub_eq_zero.mp hr)
    · exact mirror_pole_ne s.val hd z hz (sub_eq_zero.mp hr)
  exact ⟨hZero,hSimple,hOther⟩

/-- OWN fixed-model regularization. Continuation and divisor components are
explicit pure hypotheses. The paper uniform pinching assertion is not assumed. -/
theorem source_regularized_model_pointwise {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (F : ActualFunnelFamily) (Z : Waist→ℂ→ℂ)
    (hCont : ActualZetaContinuation Z) (hDiv : ActualRightDivisorTarget F Z) :
    ∀ s : Waist,
      AnalyticOnNhd ℂ (regularizedZeta (Z s) s.val) (rightHalfPlane (1/2)) ∧
      (∀z∈rightHalfPlane (1/2),regularizedZeta (Z s) s.val z≠0) ∧
      ∀z:ℂ,z≠(modelExponent s.val:ℂ) →
        regularizedZeta (Z s) s.val z=Z s z/(waistFactor s.val z*spectralFactor s.val z) := by
  intro s
  obtain ⟨hZero,hSimple,hOther⟩ := source_zeta_divisor_data G H A Bsrc Wsrc Dsrc F Z hDiv s
  have hMain := regularized_zeta_analytic_nonzero (Z s) s.val s.property
    (actual_model_exponent_gt_half s) (hCont s).1 hZero hSimple hOther
  exact ⟨hMain.1,hMain.2,fun z hz=>regularized_zeta_eq_quotient (Z s) s.val hZero z hz⟩

/-- The actual model logarithmic derivative has the precise spectral and waist
terms. The constructed error is holomorphic even at the spectral zero. -/
theorem source_zeta_logDeriv_decomposition {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (F : ActualFunnelFamily) (Z : Waist→ℂ→ℂ)
    (hCont : ActualZetaContinuation Z) (hDiv : ActualRightDivisorTarget F Z) :
    ∀ s : Waist,
      AnalyticOnNhd ℂ (regularizedError (Z s) s.val) (rightHalfPlane (1/2)) ∧
      ∀z∈rightHalfPlane (1/2),z≠(modelExponent s.val:ℂ)→
        logDeriv (Z s) z=(2*z-1)/spectralFactor s.val z+
          waistLogSeries s.val z+regularizedError (Z s) s.val z := by
  intro s
  obtain ⟨hZero,hSimple,hOther⟩ := source_zeta_divisor_data G H A Bsrc Wsrc Dsrc F Z hDiv s
  have hd := actual_model_exponent_gt_half s
  exact ⟨regularized_error_analytic (Z s) s.val s.property hd (hCont s).1 hZero hSimple hOther,
    fun z hz hne=>zeta_logDeriv_decomposition (Z s) s.val s.property hd
      (hCont s).1 hZero hSimple hOther z hz hne⟩

end WP.V5.Spectral.ModelZeta
